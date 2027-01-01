import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD


section


namespace OptOther15

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## Zero-gate selection between two constant words -/

def muxConstBit (s : Wire) (a b : Bool) : Wire :=
  if a = b then constBit a else if a then s else (1 : Wire) + s

def muxNatWord (n : ℕ) (s : Wire) (a b : ℕ) : Word n :=
  Vector.ofFn fun i : Fin n => muxConstBit s (a.testBit i.val) (b.testBit i.val)

theorem muxConstBit_eval (env : Environment K) (s : Wire) (a b : Bool) :
    (muxConstBit s a b).eval env =
      (if s.eval env = 1 then constBit a else constBit b).eval env := by
  unfold muxConstBit
  by_cases hab : a = b
  · subst hab
    simp [muxConstBit]
  · rw [if_neg hab]
    cases a <;> cases b
    · exact absurd rfl hab
    · rw [if_neg (by decide : ¬(false = true))]
      have hs := f2_cases (s.eval env)
      rcases hs with hs0 | hs1
      · rw [if_neg (by rw [hs0]; decide)]
        simp [constBit, Expression.eval, hs0]
      · rw [if_pos hs1]
        have h11 : (1 : K) + 1 = 0 := by decide
        simp [constBit, Expression.eval, hs1, h11]
    · rw [if_pos rfl]
      have hs := f2_cases (s.eval env)
      rcases hs with hs0 | hs1
      · rw [if_neg (by rw [hs0]; decide)]
        simp [constBit, Expression.eval, hs0]
      · rw [if_pos hs1]
        simp [constBit, Expression.eval, hs1]
    · exact absurd rfl hab

theorem muxNatWord_eval (env : Environment K) (n : ℕ) (s : Wire) (a b : ℕ) :
    wordVal env (muxNatWord n s a b) =
      if s.eval env = 1 then a % 2 ^ n else b % 2 ^ n := by
  by_cases hs : s.eval env = 1
  · rw [if_pos hs]
    rw [← wordVal_constWord env n a]
    apply wordVal_ext
    intro i hi
    simp only [muxNatWord, Vector.getElem_ofFn, constWord]
    have h := muxConstBit_eval env s (a.testBit i) (b.testBit i)
    rw [h, if_pos hs]
  · rw [if_neg hs]
    rw [← wordVal_constWord env n b]
    apply wordVal_ext
    intro i hi
    simp only [muxNatWord, Vector.getElem_ofFn, constWord]
    have h := muxConstBit_eval env s (a.testBit i) (b.testBit i)
    rw [h, if_neg hs]

theorem muxNatWord_affine {n : ℕ} (s : Wire) (a b : ℕ) (hs : Affine s) :
    GF2Core.AffineW (muxNatWord n s a b) := by
  intro i hi
  simp only [muxNatWord, Vector.getElem_ofFn, muxConstBit]
  split_ifs with hab ha
  · cases a.testBit i <;> exact affine_const _
  · exact hs
  · exact affine_add (affine_const 1) hs

theorem muxNatWord_reads {k n : ℕ} (s : Wire) (a b : ℕ) (hs : Reads k s) :
    ReadsW k (muxNatWord n s a b) := by
  intro i hi
  simp only [muxNatWord, Vector.getElem_ofFn, muxConstBit]
  split_ifs with hab ha
  · cases a.testBit i <;> exact Reads.const k _
  · exact hs
  · exact Reads.add (Reads.const k 1) hs

/-! ## Integer residues for constant RNS branches -/

def modRes (v : ℤ) (m : ℕ) : ℕ := (v % (m : ℤ)).toNat

theorem modRes_lt (v : ℤ) {m : ℕ} (hm : 0 < m) : modRes v m < m := by
  unfold modRes
  have hnn : 0 ≤ v % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hm))
  have hlt := Int.emod_lt_of_pos v (by exact_mod_cast hm : (0 : ℤ) < (m : ℤ))
  have hcast : (((v % (m : ℤ)).toNat : ℕ) : ℤ) = v % (m : ℤ) := Int.toNat_of_nonneg hnn
  exact_mod_cast (show ((v % (m : ℤ)).toNat : ℤ) < (m : ℤ) by rw [hcast]; exact hlt)

theorem modRes_modEq (v : ℤ) {m : ℕ} (hm : 0 < m) :
    ((modRes v m : ℕ) : ℤ) ≡ v [ZMOD (m : ℤ)] := by
  unfold modRes
  have hnn : 0 ≤ v % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hm))
  have hcast : (((v % (m : ℤ)).toNat : ℕ) : ℤ) = v % (m : ℤ) := Int.toNat_of_nonneg hnn
  rw [hcast, Int.ModEq]
  exact Int.emod_emod v (m : ℤ)

theorem modRes_mod_pow (v : ℤ) {m n : ℕ} (hm : 0 < m) (hle : m ≤ 2 ^ n) :
    modRes v m % 2 ^ n = modRes v m :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le (modRes_lt v hm) hle)

theorem mers_pos {w : ℕ} (hw : 1 ≤ w) : 0 < 2 ^ w - 1 := by
  have h : 2 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw
    simpa using this
  omega

theorem ferm_pos (w : ℕ) : 0 < 2 ^ w + 1 := by positivity

theorem ferm_le_pow (w : ℕ) : 2 ^ w + 1 ≤ 2 ^ (w + 1) := by
  rw [pow_succ]
  have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  omega

def pairMuxConst (s : Wire) (v1 v2 : ℤ) : (ws : List ℕ) → PairVec ws
  | [] => .nil
  | w :: ws =>
      .cons
        (muxNatWord w s (modRes v1 (2 ^ w - 1)) (modRes v2 (2 ^ w - 1)))
        (muxNatWord (w + 1) s (modRes v1 (2 ^ w + 1)) (modRes v2 (2 ^ w + 1)))
        (pairMuxConst s v1 v2 ws)

def fermMuxConst (s : Wire) (v1 v2 : ℤ) : (ws : List ℕ) → FermVec ws
  | [] => .nil
  | w :: ws =>
      .cons
        (muxNatWord (w + 1) s (modRes v1 (2 ^ w + 1)) (modRes v2 (2 ^ w + 1)))
        (fermMuxConst s v1 v2 ws)

def muxRnsConst (s : Wire) (v1 v2 : ℤ) : RnsVal where
  p2 := muxNatWord pow2W s (modRes v1 (2 ^ pow2W)) (modRes v2 (2 ^ pow2W))
  pairs := pairMuxConst s v1 v2 pairWs
  ferms := fermMuxConst s v1 v2 fermWs

theorem pairMuxConst_affine (s : Wire) (v1 v2 : ℤ) (hs : Affine s) :
    ∀ ws, PairAffine (pairMuxConst s v1 v2 ws)
  | [] => trivial
  | w :: ws =>
      ⟨muxNatWord_affine s _ _ hs,
       muxNatWord_affine s _ _ hs,
       pairMuxConst_affine s v1 v2 hs ws⟩

theorem fermMuxConst_affine (s : Wire) (v1 v2 : ℤ) (hs : Affine s) :
    ∀ ws, FermAffine (fermMuxConst s v1 v2 ws)
  | [] => trivial
  | w :: ws =>
      ⟨muxNatWord_affine s _ _ hs, fermMuxConst_affine s v1 v2 hs ws⟩

theorem muxRnsConst_affine (s : Wire) (v1 v2 : ℤ) (hs : Affine s) :
    RnsAffine (muxRnsConst s v1 v2) :=
  ⟨muxNatWord_affine s _ _ hs, pairMuxConst_affine s v1 v2 hs pairWs,
   fermMuxConst_affine s v1 v2 hs fermWs⟩

theorem pairMuxConst_reads {k : ℕ} (s : Wire) (v1 v2 : ℤ) (hs : Reads k s) :
    ∀ ws, PairReads k (pairMuxConst s v1 v2 ws)
  | [] => trivial
  | w :: ws =>
      ⟨muxNatWord_reads s _ _ hs, muxNatWord_reads s _ _ hs,
       pairMuxConst_reads s v1 v2 hs ws⟩

theorem fermMuxConst_reads {k : ℕ} (s : Wire) (v1 v2 : ℤ) (hs : Reads k s) :
    ∀ ws, FermReads k (fermMuxConst s v1 v2 ws)
  | [] => trivial
  | w :: ws =>
      ⟨muxNatWord_reads s _ _ hs, fermMuxConst_reads s v1 v2 hs ws⟩

theorem muxRnsConst_reads {k : ℕ} (s : Wire) (v1 v2 : ℤ) (hs : Reads k s) :
    RnsReads k (muxRnsConst s v1 v2) :=
  ⟨muxNatWord_reads s _ _ hs, pairMuxConst_reads s v1 v2 hs pairWs,
   fermMuxConst_reads s v1 v2 hs fermWs⟩

private theorem muxNatWord_rep (env : Environment K) (n : ℕ) (s : Wire) (v : ℤ) (m : ℕ)
    (hm : 0 < m) (hle : m ≤ 2 ^ n) :
    (wordVal env (muxNatWord n s (modRes v m) (modRes v m)) : ℤ) ≡ v [ZMOD (m : ℤ)] := by
  rw [muxNatWord_eval]
  by_cases hs : s.eval env = 1
  · rw [if_pos hs, modRes_mod_pow v hm hle]
    exact modRes_modEq v hm
  · rw [if_neg hs, modRes_mod_pow v hm hle]
    exact modRes_modEq v hm

theorem pairMuxConst_represents (env : Environment K) (s : Wire) (v1 v2 : ℤ) :
    ∀ {ws : List ℕ} (hws : AllPos ws),
      PairRepresents env (pairMuxConst s v1 v2 ws) (if s.eval env = 1 then v1 else v2)
  | [], _ => trivial
  | w :: ws, hws => by
      have hw := hws w (List.mem_cons_self ..)
      refine ⟨?_, ?_, pairMuxConst_represents env s v1 v2 (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩
      · rw [muxNatWord_eval]
        by_cases hs : s.eval env = 1
        · rw [if_pos hs, if_pos hs, modRes_mod_pow v1 (mers_pos hw) (Nat.sub_le _ _)]
          exact modRes_modEq v1 (mers_pos hw)
        · rw [if_neg hs, if_neg hs, modRes_mod_pow v2 (mers_pos hw) (Nat.sub_le _ _)]
          exact modRes_modEq v2 (mers_pos hw)
      · rw [muxNatWord_eval]
        by_cases hs : s.eval env = 1
        · rw [if_pos hs, if_pos hs, modRes_mod_pow v1 (ferm_pos w) (ferm_le_pow w)]
          exact modRes_modEq v1 (ferm_pos w)
        · rw [if_neg hs, if_neg hs, modRes_mod_pow v2 (ferm_pos w) (ferm_le_pow w)]
          exact modRes_modEq v2 (ferm_pos w)

theorem fermMuxConst_represents (env : Environment K) (s : Wire) (v1 v2 : ℤ) :
    ∀ {ws : List ℕ} (hws : AllPos ws),
      FermRepresents env (fermMuxConst s v1 v2 ws) (if s.eval env = 1 then v1 else v2)
  | [], _ => trivial
  | w :: ws, hws => by
      refine ⟨?_, fermMuxConst_represents env s v1 v2 (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩
      rw [muxNatWord_eval]
      by_cases hs : s.eval env = 1
      · rw [if_pos hs, if_pos hs, modRes_mod_pow v1 (ferm_pos w) (ferm_le_pow w)]
        exact modRes_modEq v1 (ferm_pos w)
      · rw [if_neg hs, if_neg hs, modRes_mod_pow v2 (ferm_pos w) (ferm_le_pow w)]
        exact modRes_modEq v2 (ferm_pos w)

theorem muxRnsConst_represents (env : Environment K) (s : Wire) (v1 v2 : ℤ) :
    RnsRepresents env (muxRnsConst s v1 v2) (if s.eval env = 1 then v1 else v2) := by
  refine ⟨?_, pairMuxConst_represents env s v1 v2 pairWs_pos,
    fermMuxConst_represents env s v1 v2 fermWs_pos⟩
  unfold muxRnsConst
  rw [muxNatWord_eval]
  by_cases hs : s.eval env = 1
  · rw [if_pos hs, if_pos hs, modRes_mod_pow v1 (Nat.two_pow_pos pow2W) (le_refl _)]
    exact modRes_modEq v1 (Nat.two_pow_pos pow2W)
  · rw [if_neg hs, if_neg hs, modRes_mod_pow v2 (Nat.two_pow_pos pow2W) (le_refl _)]
    exact modRes_modEq v2 (Nat.two_pow_pos pow2W)

end OptOther15

end

section


namespace OptOther15

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-! ## Zero-gate selection among three constants, for two disjoint selectors -/

def muxConstBit3 (s1 s2 : Wire) (a b c : Bool) : Wire :=
  constBit c + (if a = c then (0 : Wire) else s1) + (if b = c then (0 : Wire) else s2)

private theorem affine_constBit3 (b : Bool) : Affine (constBit b) := by
  cases b <;> exact affine_const _

theorem muxConstBit3_eval (env : Environment K) (s1 s2 : Wire) (a b c : Bool)
    (hdisj : ¬(s1.eval env = 1 ∧ s2.eval env = 1)) :
    (muxConstBit3 s1 s2 a b c).eval env =
      (if s1.eval env = 1 then constBit a else if s2.eval env = 1 then constBit b else constBit c).eval env := by
  unfold muxConstBit3
  have h11 : (1 : K) + 1 = 0 := by decide
  by_cases h1 : s1.eval env = 1
  · by_cases h2 : s2.eval env = 1
    · exact absurd ⟨h1, h2⟩ hdisj
    · have h20 : s2.eval env = 0 := by
        rcases f2_cases (s2.eval env) with h | h
        · exact h
        · exact absurd h h2
      cases a <;> cases b <;> cases c <;>
        simp [constBit, Expression.eval, h1, h2, h20, h11]
  · have h10 : s1.eval env = 0 := by
      rcases f2_cases (s1.eval env) with h | h
      · exact h
      · exact absurd h h1
    by_cases h2 : s2.eval env = 1
    · cases a <;> cases b <;> cases c <;>
        simp [constBit, Expression.eval, h1, h2, h10, h11]
    · have h20 : s2.eval env = 0 := by
        rcases f2_cases (s2.eval env) with h | h
        · exact h
        · exact absurd h h2
      cases a <;> cases b <;> cases c <;>
        simp [constBit, Expression.eval, h1, h2, h10, h20, h11]

theorem muxConstBit3_affine {s1 s2 : Wire} (h1 : Affine s1) (h2 : Affine s2) (a b c : Bool) :
    Affine (muxConstBit3 s1 s2 a b c) := by
  unfold muxConstBit3
  apply affine_add
  · apply affine_add
    · exact affine_constBit3 c
    · split_ifs
      · exact affine_const _
      · exact h1
  · split_ifs
    · exact affine_const _
    · exact h2

theorem muxConstBit3_reads {k : ℕ} {s1 s2 : Wire} (h1 : Reads k s1) (h2 : Reads k s2) (a b c : Bool) :
    Reads k (muxConstBit3 s1 s2 a b c) := by
  unfold muxConstBit3
  apply Reads.add
  · apply Reads.add
    · cases c <;> exact Reads.const k _
    · split_ifs
      · exact Reads.const k _
      · exact h1
  · split_ifs
    · exact Reads.const k _
    · exact h2

def muxNatWord3 (n : ℕ) (s1 s2 : Wire) (a b c : ℕ) : Word n :=
  Vector.ofFn fun i : Fin n =>
    muxConstBit3 s1 s2 (a.testBit i.val) (b.testBit i.val) (c.testBit i.val)

theorem muxNatWord3_eval (env : Environment K) (n : ℕ) (s1 s2 : Wire) (a b c : ℕ)
    (hdisj : ¬(s1.eval env = 1 ∧ s2.eval env = 1)) :
    wordVal env (muxNatWord3 n s1 s2 a b c) =
      if s1.eval env = 1 then a % 2 ^ n
      else if s2.eval env = 1 then b % 2 ^ n else c % 2 ^ n := by
  by_cases h1 : s1.eval env = 1
  · rw [if_pos h1]
    rw [← wordVal_constWord env n a]
    apply wordVal_ext
    intro i hi
    simp only [muxNatWord3, Vector.getElem_ofFn, constWord]
    rw [muxConstBit3_eval env s1 s2 _ _ _ hdisj, if_pos h1]
  · by_cases h2 : s2.eval env = 1
    · rw [if_neg h1, if_pos h2]
      rw [← wordVal_constWord env n b]
      apply wordVal_ext
      intro i hi
      simp only [muxNatWord3, Vector.getElem_ofFn, constWord]
      rw [muxConstBit3_eval env s1 s2 _ _ _ hdisj, if_neg h1, if_pos h2]
    · rw [if_neg h1, if_neg h2]
      rw [← wordVal_constWord env n c]
      apply wordVal_ext
      intro i hi
      simp only [muxNatWord3, Vector.getElem_ofFn, constWord]
      rw [muxConstBit3_eval env s1 s2 _ _ _ hdisj, if_neg h1, if_neg h2]

theorem muxNatWord3_affine {n : ℕ} {s1 s2 : Wire} (h1 : Affine s1) (h2 : Affine s2)
    (a b c : ℕ) : GF2Core.AffineW (muxNatWord3 n s1 s2 a b c) := by
  intro i hi
  simp only [muxNatWord3, Vector.getElem_ofFn]
  exact muxConstBit3_affine h1 h2 _ _ _

theorem muxNatWord3_reads {k n : ℕ} {s1 s2 : Wire} (h1 : Reads k s1) (h2 : Reads k s2)
    (a b c : ℕ) : ReadsW k (muxNatWord3 n s1 s2 a b c) := by
  intro i hi
  simp only [muxNatWord3, Vector.getElem_ofFn]
  exact muxConstBit3_reads h1 h2 _ _ _

def pairMuxConst3 (s1 s2 : Wire) (v1 v2 v3 : ℤ) : (ws : List ℕ) → PairVec ws
  | [] => .nil
  | w :: ws =>
      .cons
        (muxNatWord3 w s1 s2 (modRes v1 (2 ^ w - 1)) (modRes v2 (2 ^ w - 1)) (modRes v3 (2 ^ w - 1)))
        (muxNatWord3 (w + 1) s1 s2 (modRes v1 (2 ^ w + 1)) (modRes v2 (2 ^ w + 1)) (modRes v3 (2 ^ w + 1)))
        (pairMuxConst3 s1 s2 v1 v2 v3 ws)

def fermMuxConst3 (s1 s2 : Wire) (v1 v2 v3 : ℤ) : (ws : List ℕ) → FermVec ws
  | [] => .nil
  | w :: ws =>
      .cons
        (muxNatWord3 (w + 1) s1 s2 (modRes v1 (2 ^ w + 1)) (modRes v2 (2 ^ w + 1)) (modRes v3 (2 ^ w + 1)))
        (fermMuxConst3 s1 s2 v1 v2 v3 ws)

def muxRnsConst3 (s1 s2 : Wire) (v1 v2 v3 : ℤ) : RnsVal where
  p2 := muxNatWord3 pow2W s1 s2 (modRes v1 (2 ^ pow2W)) (modRes v2 (2 ^ pow2W)) (modRes v3 (2 ^ pow2W))
  pairs := pairMuxConst3 s1 s2 v1 v2 v3 pairWs
  ferms := fermMuxConst3 s1 s2 v1 v2 v3 fermWs

theorem pairMuxConst3_affine (s1 s2 : Wire) (v1 v2 v3 : ℤ)
    (h1 : Affine s1) (h2 : Affine s2) : ∀ ws, PairAffine (pairMuxConst3 s1 s2 v1 v2 v3 ws)
  | [] => trivial
  | w :: ws =>
      ⟨muxNatWord3_affine h1 h2 _ _ _,
       muxNatWord3_affine h1 h2 _ _ _,
       pairMuxConst3_affine s1 s2 v1 v2 v3 h1 h2 ws⟩

theorem fermMuxConst3_affine (s1 s2 : Wire) (v1 v2 v3 : ℤ)
    (h1 : Affine s1) (h2 : Affine s2) : ∀ ws, FermAffine (fermMuxConst3 s1 s2 v1 v2 v3 ws)
  | [] => trivial
  | w :: ws =>
      ⟨muxNatWord3_affine h1 h2 _ _ _, fermMuxConst3_affine s1 s2 v1 v2 v3 h1 h2 ws⟩

theorem muxRnsConst3_affine (s1 s2 : Wire) (v1 v2 v3 : ℤ)
    (h1 : Affine s1) (h2 : Affine s2) : RnsAffine (muxRnsConst3 s1 s2 v1 v2 v3) :=
  ⟨muxNatWord3_affine h1 h2 _ _ _,
   pairMuxConst3_affine s1 s2 v1 v2 v3 h1 h2 pairWs,
   fermMuxConst3_affine s1 s2 v1 v2 v3 h1 h2 fermWs⟩

theorem pairMuxConst3_reads {k : ℕ} (s1 s2 : Wire) (v1 v2 v3 : ℤ)
    (h1 : Reads k s1) (h2 : Reads k s2) : ∀ ws, PairReads k (pairMuxConst3 s1 s2 v1 v2 v3 ws)
  | [] => trivial
  | w :: ws =>
      ⟨muxNatWord3_reads h1 h2 _ _ _,
       muxNatWord3_reads h1 h2 _ _ _,
       pairMuxConst3_reads s1 s2 v1 v2 v3 h1 h2 ws⟩

theorem fermMuxConst3_reads {k : ℕ} (s1 s2 : Wire) (v1 v2 v3 : ℤ)
    (h1 : Reads k s1) (h2 : Reads k s2) : ∀ ws, FermReads k (fermMuxConst3 s1 s2 v1 v2 v3 ws)
  | [] => trivial
  | w :: ws =>
      ⟨muxNatWord3_reads h1 h2 _ _ _, fermMuxConst3_reads s1 s2 v1 v2 v3 h1 h2 ws⟩

theorem muxRnsConst3_reads {k : ℕ} (s1 s2 : Wire) (v1 v2 v3 : ℤ)
    (h1 : Reads k s1) (h2 : Reads k s2) : RnsReads k (muxRnsConst3 s1 s2 v1 v2 v3) :=
  ⟨muxNatWord3_reads h1 h2 _ _ _,
   pairMuxConst3_reads s1 s2 v1 v2 v3 h1 h2 pairWs,
   fermMuxConst3_reads s1 s2 v1 v2 v3 h1 h2 fermWs⟩

theorem pairMuxConst3_represents (env : Environment K) (s1 s2 : Wire) (v1 v2 v3 : ℤ)
    (hdisj : ¬(s1.eval env = 1 ∧ s2.eval env = 1)) :
    ∀ {ws : List ℕ} (hws : AllPos ws),
      PairRepresents env (pairMuxConst3 s1 s2 v1 v2 v3 ws)
        (if s1.eval env = 1 then v1 else if s2.eval env = 1 then v2 else v3)
  | [], _ => trivial
  | w :: ws, hws => by
      have hw := hws w (List.mem_cons_self ..)
      refine ⟨?_, ?_, pairMuxConst3_represents env s1 s2 v1 v2 v3 hdisj
        (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩
      · rw [muxNatWord3_eval env _ s1 s2 _ _ _ hdisj]
        by_cases hs1 : s1.eval env = 1
        · rw [if_pos hs1, if_pos hs1, modRes_mod_pow v1 (mers_pos hw) (Nat.sub_le _ _)]
          exact modRes_modEq v1 (mers_pos hw)
        · by_cases hs2 : s2.eval env = 1
          · rw [if_neg hs1, if_pos hs2, if_neg hs1, if_pos hs2,
              modRes_mod_pow v2 (mers_pos hw) (Nat.sub_le _ _)]
            exact modRes_modEq v2 (mers_pos hw)
          · rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg hs2,
              modRes_mod_pow v3 (mers_pos hw) (Nat.sub_le _ _)]
            exact modRes_modEq v3 (mers_pos hw)
      · rw [muxNatWord3_eval env _ s1 s2 _ _ _ hdisj]
        by_cases hs1 : s1.eval env = 1
        · rw [if_pos hs1, if_pos hs1, modRes_mod_pow v1 (ferm_pos w) (ferm_le_pow w)]
          exact modRes_modEq v1 (ferm_pos w)
        · by_cases hs2 : s2.eval env = 1
          · rw [if_neg hs1, if_pos hs2, if_neg hs1, if_pos hs2,
              modRes_mod_pow v2 (ferm_pos w) (ferm_le_pow w)]
            exact modRes_modEq v2 (ferm_pos w)
          · rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg hs2,
              modRes_mod_pow v3 (ferm_pos w) (ferm_le_pow w)]
            exact modRes_modEq v3 (ferm_pos w)

theorem fermMuxConst3_represents (env : Environment K) (s1 s2 : Wire) (v1 v2 v3 : ℤ)
    (hdisj : ¬(s1.eval env = 1 ∧ s2.eval env = 1)) :
    ∀ {ws : List ℕ} (hws : AllPos ws),
      FermRepresents env (fermMuxConst3 s1 s2 v1 v2 v3 ws)
        (if s1.eval env = 1 then v1 else if s2.eval env = 1 then v2 else v3)
  | [], _ => trivial
  | w :: ws, hws => by
      refine ⟨?_, fermMuxConst3_represents env s1 s2 v1 v2 v3 hdisj
        (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩
      rw [muxNatWord3_eval env _ s1 s2 _ _ _ hdisj]
      by_cases hs1 : s1.eval env = 1
      · rw [if_pos hs1, if_pos hs1, modRes_mod_pow v1 (ferm_pos w) (ferm_le_pow w)]
        exact modRes_modEq v1 (ferm_pos w)
      · by_cases hs2 : s2.eval env = 1
        · rw [if_neg hs1, if_pos hs2, if_neg hs1, if_pos hs2,
            modRes_mod_pow v2 (ferm_pos w) (ferm_le_pow w)]
          exact modRes_modEq v2 (ferm_pos w)
        · rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg hs2,
            modRes_mod_pow v3 (ferm_pos w) (ferm_le_pow w)]
          exact modRes_modEq v3 (ferm_pos w)

theorem muxRnsConst3_represents (env : Environment K) (s1 s2 : Wire) (v1 v2 v3 : ℤ)
    (hdisj : ¬(s1.eval env = 1 ∧ s2.eval env = 1)) :
    RnsRepresents env (muxRnsConst3 s1 s2 v1 v2 v3)
      (if s1.eval env = 1 then v1 else if s2.eval env = 1 then v2 else v3) := by
  refine ⟨?_, pairMuxConst3_represents env s1 s2 v1 v2 v3 hdisj pairWs_pos,
    fermMuxConst3_represents env s1 s2 v1 v2 v3 hdisj fermWs_pos⟩
  unfold muxRnsConst3
  rw [muxNatWord3_eval env _ s1 s2 _ _ _ hdisj]
  by_cases hs1 : s1.eval env = 1
  · rw [if_pos hs1, if_pos hs1, modRes_mod_pow v1 (Nat.two_pow_pos pow2W) (le_refl _)]
    exact modRes_modEq v1 (Nat.two_pow_pos pow2W)
  · by_cases hs2 : s2.eval env = 1
    · rw [if_neg hs1, if_pos hs2, if_neg hs1, if_pos hs2,
        modRes_mod_pow v2 (Nat.two_pow_pos pow2W) (le_refl _)]
      exact modRes_modEq v2 (Nat.two_pow_pos pow2W)
    · rw [if_neg hs1, if_neg hs2, if_neg hs1, if_neg hs2,
        modRes_mod_pow v3 (Nat.two_pow_pos pow2W) (le_refl _)]
      exact modRes_modEq v3 (Nat.two_pow_pos pow2W)

end OptOther15

end
