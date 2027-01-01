import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ConstMuxOpt
import Solution.BabyJubJubScalarMulGF2.DiscardCarry
import Solution.BabyJubJubScalarMulGF2.DiscardCarrySound
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace OptOther15

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.DiscardCarry

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem count_eta (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl
private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change Count.mk _ _ = Count.mk _ _
  simp [Nat.add_assoc]
private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem list_sum_one (a : ℤ) : ([a] : List ℤ).sum = a := by
  rw [List.sum_cons, List.sum_nil, add_zero]

private theorem q_lt_254' : q < 2 ^ 254 := by decide

private theorem wordVal_const_lt (env : Environment K) {c : ℕ} (hc : c < q) :
    wordVal env (constWord 254 c) = c := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt (lt_trans hc q_lt_254')]

/-! ## Negated constant RNS representations -/

private theorem negModConst_lt (k : ModKind) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    negModConst k w c < modVal k w :=
  Nat.mod_lt _ (modVal_pos k hw)

def negPairConst (c : ℕ) : (ws : List ℕ) → PairVec ws
  | [] => .nil
  | w :: ws =>
    .cons (constWord w (negModConst .mers w c))
      (constWord (w + 1) (negModConst .ferm w c))
      (negPairConst c ws)

def negFermConst (c : ℕ) : (ws : List ℕ) → FermVec ws
  | [] => .nil
  | w :: ws =>
    .cons (constWord (w + 1) (negModConst .ferm w c)) (negFermConst c ws)

def negConstRns (c : ℕ) : RnsVal where
  p2 := constWord pow2W (negModConst .pow2 pow2W c)
  pairs := negPairConst c pairWs
  ferms := negFermConst c fermWs

theorem negPairConst_affine (c : ℕ) : ∀ ws, PairAffine (negPairConst c ws)
  | [] => trivial
  | w :: ws => ⟨affine_constWord w _, affine_constWord (w + 1) _, negPairConst_affine c ws⟩

theorem negFermConst_affine (c : ℕ) : ∀ ws, FermAffine (negFermConst c ws)
  | [] => trivial
  | w :: ws => ⟨affine_constWord (w + 1) _, negFermConst_affine c ws⟩

theorem negConstRns_affine (c : ℕ) : RnsAffine (negConstRns c) :=
  ⟨affine_constWord pow2W _, negPairConst_affine c pairWs, negFermConst_affine c fermWs⟩

theorem negPairConst_reads (m c : ℕ) : ∀ ws, PairReads m (negPairConst c ws)
  | [] => trivial
  | w :: ws => ⟨reads_constWord m w _, reads_constWord m (w + 1) _, negPairConst_reads m c ws⟩

theorem negFermConst_reads (m c : ℕ) : ∀ ws, FermReads m (negFermConst c ws)
  | [] => trivial
  | w :: ws => ⟨reads_constWord m (w + 1) _, negFermConst_reads m c ws⟩

theorem negConstRns_reads (m c : ℕ) : RnsReads m (negConstRns c) :=
  ⟨reads_constWord m pow2W _, negPairConst_reads m c pairWs, negFermConst_reads m c fermWs⟩

private theorem negConstWord_mod_pow2 (env : Environment K) (w : ℕ) (hw : 1 ≤ w) (c : ℕ) :
    (wordVal env (constWord w (negModConst .pow2 w c)) : ℤ) ≡
      -(c : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
  have hlt : negModConst .pow2 w c < 2 ^ w := by
    simpa [modVal] using negModConst_lt .pow2 hw c
  rw [wordVal_constWord, Nat.mod_eq_of_lt hlt]
  exact negModConst_mod .pow2 hw c

private theorem negConstWord_mod_mers (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    (wordVal env (constWord w (negModConst .mers w c)) : ℤ) ≡
      -(c : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hlt : negModConst .mers w c < 2 ^ w := by
    have h := negModConst_lt .mers hw c
    simp only [modVal] at h
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    omega
  rw [wordVal_constWord, Nat.mod_eq_of_lt hlt]
  exact negModConst_mod .mers hw c

private theorem negConstWord_mod_ferm (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    (wordVal env (constWord (w + 1) (negModConst .ferm w c)) : ℤ) ≡
      -(c : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hlt : negModConst .ferm w c < 2 ^ (w + 1) := by
    have h := negModConst_lt .ferm hw c
    simp only [modVal] at h
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have h2 : 2 ^ w + 1 ≤ 2 ^ (w + 1) := by
      rw [pow_succ]; omega
    omega
  rw [wordVal_constWord, Nat.mod_eq_of_lt hlt]
  exact negModConst_mod .ferm hw c

theorem negPairConst_represents (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws), PairRepresents env (negPairConst c ws) (-(c : ℤ))
  | [], _ => trivial
  | w :: ws, hws =>
    ⟨negConstWord_mod_mers env (hws w (List.mem_cons_self ..)) c,
     negConstWord_mod_ferm env (hws w (List.mem_cons_self ..)) c,
     negPairConst_represents env c (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩

theorem negFermConst_represents (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws), FermRepresents env (negFermConst c ws) (-(c : ℤ))
  | [], _ => trivial
  | w :: ws, hws =>
    ⟨negConstWord_mod_ferm env (hws w (List.mem_cons_self ..)) c,
     negFermConst_represents env c (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩

theorem negConstRns_represents (env : Environment K) (c : ℕ) :
    RnsRepresents env (negConstRns c) (-(c : ℤ)) :=
  ⟨negConstWord_mod_pow2 env pow2W pow2W_pos c,
   negPairConst_represents env c pairWs_pos,
   negFermConst_represents env c fermWs_pos⟩

/-! ## `modSubQDiscardBorrow` -/

def modSubQDiscardBorrow (a b : Word 254) : Circuit K (Word 254 × Wire) := do
  let (d, cout) ← subWord a b
  let u ← rippleSum d (maskConst 254 (1 + cout) q) 0
  pure (u, 1 + cout)

def modSubQDiscardBorrowCost : Count := ⟨507,507⟩

theorem modSubQDiscardBorrow_cost (a b : Word 254) :
    CostIs (modSubQDiscardBorrow a b) modSubQDiscardBorrowCost := by
  unfold modSubQDiscardBorrow modSubQDiscardBorrowCost
  exact costIs_eq
    (CostIs.bind (subWord_cost a b) fun r =>
     CostIs.bind (rippleSum_cost r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
     CostIs.pure (u, 1 + r.2))
    (by change (⟨254,254⟩ : Count) + ⟨253,253⟩ = ⟨507,507⟩; rfl)

theorem modSubQDiscardBorrow_elab (a b : Word 254) :
    ElabSpec (modSubQDiscardBorrow a b) 507 := by
  unfold modSubQDiscardBorrow
  exact (ElabSpec.bind (subWord_elab a b) fun r =>
    ElabSpec.bind (rippleSum_elab r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
    ElabSpec.pure (u, 1 + r.2)).eq (by omega)

theorem modSubQDiscardBorrow_checked {aff : Prop} (a b : Word 254)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (modSubQDiscardBorrow a b) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) := by
  unfold modSubQDiscardBorrow
  refine Checked.bind (subWord_checked a b ha hb) fun r hr => ?_
  refine Checked.bind (rippleSum_checked r.1 (maskConst 254 (1 + r.2) q) 0
    (fun h => (hr h).1) (fun h => affine_maskConst 254 (affine_add (affine_const 1) (hr h).2) q)
    (fun _ => affine_const 0)) fun u hu => ?_
  exact Checked.pure (u, 1 + r.2) (fun h => ⟨hu h, affine_add (affine_const 1) (hr h).2⟩)

theorem modSubQDiscardBorrow_safe {k : ℕ} (a b : Word 254)
    (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (modSubQDiscardBorrow a b) (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2) := by
  unfold modSubQDiscardBorrow
  refine Safe.bind (subWord_safe a b ha hb) fun k1 h1 r hr => ?_
  refine Safe.bind (rippleSum_safe r.1 (maskConst 254 (1 + r.2) q) 0
    hr.1 (reads_maskConst 254 ((Reads.const k1 1).add hr.2) q) (Reads.const k1 0)) fun k2 h2 u hu => ?_
  exact Safe.pure (u, 1 + r.2) fun k3 h3 =>
    ⟨(hu.mono h3), (Reads.add (Reads.const k2 1) (hr.2.mono h2)).mono h3⟩

private theorem modSubQ_math' {va vb vd vr c1 c2 : ℕ}
    (ha : va < q) (hb : vb < q) (hvd : vd < 2 ^ 254) (hvr : vr < 2 ^ 254)
    (hc1 : c1 = 0 ∨ c1 = 1) (hc2 : c2 = 0 ∨ c2 = 1)
    (h1 : va + 2 ^ 254 = vd + vb + 2 ^ 254 * c1)
    (h2 : vd + (1 - c1) * q = vr + 2 ^ 254 * c2) :
    vr = (if va ≥ vb then va - vb else va + q - vb) ∧ vr < q := by
  have hq : q < 2 ^ 254 := q_lt_254'
  rcases hc1 with rfl | rfl
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.one_mul] at h1 h2
    have hlt : va < vb := by omega
    rcases hc2 with rfl | rfl
    · simp at h2; omega
    · simp only [Nat.mul_one] at h2
      have hvr_eq : vr = va + q - vb := by omega
      rw [if_neg (by omega)]
      exact ⟨hvr_eq, by omega⟩
  · simp only [Nat.mul_one, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h1 h2
    have hge : va ≥ vb := by omega
    rcases hc2 with rfl | rfl
    · simp only [Nat.mul_zero, Nat.add_zero] at h2
      rw [if_pos hge]
      exact ⟨by omega, by omega⟩
    · simp only [Nat.mul_one] at h2; omega

private theorem modSubQ_math'_wrap {va vb vd c1 : ℕ}
    (ha : va < q) (hb : vb < q) (hvd : vd < 2 ^ 254)
    (hc1 : c1 = 0 ∨ c1 = 1)
    (h1 : va + 2 ^ 254 = vd + vb + 2 ^ 254 * c1) :
    c1 = if va ≥ vb then 1 else 0 := by
  have hq : q < 2 ^ 254 := q_lt_254'
  rcases hc1 with rfl | rfl
  · simp only [Nat.mul_zero, Nat.add_zero] at h1
    have hlt : va < vb := by omega
    rw [if_neg (by omega)]
  · simp only [Nat.mul_one] at h1
    have hge : va ≥ vb := by omega
    rw [if_pos hge]

def ModSubQDiscardBorrowSpec (env : Environment K) (a b : Word 254)
    (res : Word 254 × Wire) : Prop :=
  wordVal env res.1 < q ∧
  wordVal env res.1 = (if wordVal env a ≥ wordVal env b then wordVal env a - wordVal env b
    else wordVal env a + q - wordVal env b) ∧
  (res.2.eval env).val = (if wordVal env a ≥ wordVal env b then 0 else 1)

theorem modSubQDiscardBorrow_sound (env : Environment K) (a b : Word 254)
    (ha : wordVal env a < q) (hb : wordVal env b < q) :
    soundJudge env (modSubQDiscardBorrow a b) (ModSubQDiscardBorrowSpec env a b) := by
  unfold modSubQDiscardBorrow ModSubQDiscardBorrowSpec
  refine soundJudge.bind (subWord_sound env a b) fun r hr => ?_
  refine soundJudge.bind (rippleSum_sound env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c, hc, hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254'] at hr2
  have h0 : ((0 : Wire).eval env).val = 0 := rfl
  have hnot : ((1 + r.2).eval env).val = 1 - (r.2.eval env).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env).val = 0 ∨ (r.2.eval env).val = 1 := by have := f2_val_lt (r.2.eval env); omega
  have hm := modSubQ_math' ha hb (wordVal_lt env r.1) (wordVal_lt env r2) hc1 hc hr hr2
  have hw := modSubQ_math'_wrap ha hb (wordVal_lt env r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env).val) = if wordVal env a ≥ wordVal env b then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env a ≥ wordVal env b <;> simp [hge]
  exact soundJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

theorem modSubQDiscardBorrow_complete (env : ProverEnvironment K) (a b : Word 254)
    (ha : wordVal env.toEnvironment a < q) (hb : wordVal env.toEnvironment b < q) :
    completeJudge env (modSubQDiscardBorrow a b) (fun res =>
      wordVal env.toEnvironment res.1 < q ∧
      wordVal env.toEnvironment res.1 = (if wordVal env.toEnvironment a ≥ wordVal env.toEnvironment b
        then wordVal env.toEnvironment a - wordVal env.toEnvironment b
        else wordVal env.toEnvironment a + q - wordVal env.toEnvironment b) ∧
      (res.2.eval env.toEnvironment).val = (if wordVal env.toEnvironment a ≥ wordVal env.toEnvironment b then 0 else 1)) := by
  unfold modSubQDiscardBorrow
  refine completeJudge.bind (subWord_complete env a b) fun r hr => ?_
  refine completeJudge.bind (rippleSum_complete env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c, hc, hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254'] at hr2
  have h0 : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
  have hnot : ((1 + r.2).eval env.toEnvironment).val = 1 - (r.2.eval env.toEnvironment).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env.toEnvironment).val = 0 ∨ (r.2.eval env.toEnvironment).val = 1 := by
    have := f2_val_lt (r.2.eval env.toEnvironment); omega
  have hm := modSubQ_math' ha hb (wordVal_lt env.toEnvironment r.1) (wordVal_lt env.toEnvironment r2) hc1 hc hr hr2
  have hw := modSubQ_math'_wrap ha hb (wordVal_lt env.toEnvironment r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env.toEnvironment).val) =
      if wordVal env.toEnvironment a ≥ wordVal env.toEnvironment b then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env.toEnvironment a ≥ wordVal env.toEnvironment b <;> simp [hge]
  exact completeJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

/-! ## Constant-operand `modSubQDiscardBorrow` specializations -/

def modSubQDiscardBorrowConstRight (a : Word 254) (c : ℕ) : Circuit K (Word 254 × Wire) := do
  let (d, cout) ← subConstRight a c
  let u ← rippleSum d (maskConst 254 (1 + cout) q) 0
  pure (u, 1 + cout)

def modSubQDiscardBorrowConstRightCost : Count := ⟨506, 506⟩

theorem modSubQDiscardBorrowConstRight_cost (a : Word 254) (c : ℕ) :
    CostIs (modSubQDiscardBorrowConstRight a c) modSubQDiscardBorrowConstRightCost := by
  unfold modSubQDiscardBorrowConstRight modSubQDiscardBorrowConstRightCost
  exact costIs_eq
    (CostIs.bind (subConstRight_cost a c) fun r =>
     CostIs.bind (rippleSum_cost r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
     CostIs.pure (u, 1 + r.2))
    (by change (⟨254 - 1, 254 - 1⟩ : Count) + ⟨253, 253⟩ = ⟨506, 506⟩; rfl)

theorem modSubQDiscardBorrowConstRight_elab (a : Word 254) (c : ℕ) :
    ElabSpec (modSubQDiscardBorrowConstRight a c) 506 := by
  unfold modSubQDiscardBorrowConstRight
  exact (ElabSpec.bind (subConstRight_elab a c) fun r =>
    ElabSpec.bind (rippleSum_elab r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
    ElabSpec.pure (u, 1 + r.2)).eq (by omega)

theorem modSubQDiscardBorrowConstRight_checked {aff : Prop} (a : Word 254) (c : ℕ)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (modSubQDiscardBorrowConstRight a c) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) := by
  unfold modSubQDiscardBorrowConstRight
  refine Checked.bind (subConstRight_checked a c ha) fun r hr => ?_
  refine Checked.bind (rippleSum_checked r.1 (maskConst 254 (1 + r.2) q) 0
    (fun h => (hr h).1) (fun h => affine_maskConst 254 (affine_add (affine_const 1) (hr h).2) q)
    (fun _ => affine_const 0)) fun u hu => ?_
  exact Checked.pure (u, 1 + r.2) (fun h => ⟨hu h, affine_add (affine_const 1) (hr h).2⟩)

theorem modSubQDiscardBorrowConstRight_safe {k : ℕ} (a : Word 254) (c : ℕ)
    (ha : ReadsW k a) :
    Safe k (modSubQDiscardBorrowConstRight a c) (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2) := by
  unfold modSubQDiscardBorrowConstRight
  refine Safe.bind (subConstRight_safe a c ha) fun k1 h1 r hr => ?_
  refine Safe.bind (rippleSum_safe r.1 (maskConst 254 (1 + r.2) q) 0
    hr.1 (reads_maskConst 254 ((Reads.const k1 1).add hr.2) q) (Reads.const k1 0)) fun k2 h2 u hu => ?_
  exact Safe.pure (u, 1 + r.2) fun k3 h3 =>
    ⟨(hu.mono h3), (Reads.add (Reads.const k2 1) (hr.2.mono h2)).mono h3⟩

theorem modSubQDiscardBorrowConstRight_sound (env : Environment K) (a : Word 254) (c : ℕ)
    (ha : wordVal env a < q) (hc : c < q) :
    soundJudge env (modSubQDiscardBorrowConstRight a c)
      (ModSubQDiscardBorrowSpec env a (constWord 254 c)) := by
  unfold modSubQDiscardBorrowConstRight ModSubQDiscardBorrowSpec
  have hb : wordVal env (constWord 254 c) < q := by rw [wordVal_const_lt env hc]; exact hc
  refine soundJudge.bind (subConstRight_sound env a c) fun r hr => ?_
  refine soundJudge.bind (rippleSum_sound env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c2, hc2, hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254'] at hr2
  have h0 : ((0 : Wire).eval env).val = 0 := rfl
  have hnot : ((1 + r.2).eval env).val = 1 - (r.2.eval env).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env).val = 0 ∨ (r.2.eval env).val = 1 := by have := f2_val_lt (r.2.eval env); omega
  have hm := modSubQ_math' ha hb (wordVal_lt env r.1) (wordVal_lt env r2) hc1 hc2 hr hr2
  have hw := modSubQ_math'_wrap ha hb (wordVal_lt env r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env).val) = if wordVal env a ≥ wordVal env (constWord 254 c) then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env a ≥ wordVal env (constWord 254 c) <;> simp [hge]
  exact soundJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

theorem modSubQDiscardBorrowConstRight_complete (env : ProverEnvironment K) (a : Word 254) (c : ℕ)
    (ha : wordVal env.toEnvironment a < q) (hc : c < q) :
    completeJudge env (modSubQDiscardBorrowConstRight a c)
      (fun res => ModSubQDiscardBorrowSpec env.toEnvironment a (constWord 254 c) res) := by
  unfold modSubQDiscardBorrowConstRight ModSubQDiscardBorrowSpec
  have hb : wordVal env.toEnvironment (constWord 254 c) < q := by
    rw [wordVal_const_lt env.toEnvironment hc]; exact hc
  refine completeJudge.bind (subConstRight_complete env a c) fun r hr => ?_
  refine completeJudge.bind (rippleSum_complete env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c2, hc2, hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254'] at hr2
  have h0 : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
  have hnot : ((1 + r.2).eval env.toEnvironment).val = 1 - (r.2.eval env.toEnvironment).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env.toEnvironment).val = 0 ∨ (r.2.eval env.toEnvironment).val = 1 := by
    have := f2_val_lt (r.2.eval env.toEnvironment); omega
  have hm := modSubQ_math' ha hb (wordVal_lt env.toEnvironment r.1) (wordVal_lt env.toEnvironment r2) hc1 hc2 hr hr2
  have hw := modSubQ_math'_wrap ha hb (wordVal_lt env.toEnvironment r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env.toEnvironment).val) =
      if wordVal env.toEnvironment a ≥ wordVal env.toEnvironment (constWord 254 c) then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env.toEnvironment a ≥ wordVal env.toEnvironment (constWord 254 c) <;> simp [hge]
  exact completeJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

def modSubQDiscardBorrowConstLeft (c : ℕ) (b : Word 254) : Circuit K (Word 254 × Wire) := do
  let (d, cout) ← subConstLeft c b
  let u ← rippleSum d (maskConst 254 (1 + cout) q) 0
  pure (u, 1 + cout)

def modSubQDiscardBorrowConstLeftCost : Count := ⟨506, 506⟩

theorem modSubQDiscardBorrowConstLeft_cost (c : ℕ) (b : Word 254) :
    CostIs (modSubQDiscardBorrowConstLeft c b) modSubQDiscardBorrowConstLeftCost := by
  unfold modSubQDiscardBorrowConstLeft modSubQDiscardBorrowConstLeftCost
  exact costIs_eq
    (CostIs.bind (subConstLeft_cost c b) fun r =>
     CostIs.bind (rippleSum_cost r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
     CostIs.pure (u, 1 + r.2))
    (by change (⟨254 - 1, 254 - 1⟩ : Count) + ⟨253, 253⟩ = ⟨506, 506⟩; rfl)

theorem modSubQDiscardBorrowConstLeft_elab (c : ℕ) (b : Word 254) :
    ElabSpec (modSubQDiscardBorrowConstLeft c b) 506 := by
  unfold modSubQDiscardBorrowConstLeft
  exact (ElabSpec.bind (subConstLeft_elab c b) fun r =>
    ElabSpec.bind (rippleSum_elab r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
    ElabSpec.pure (u, 1 + r.2)).eq (by omega)

theorem modSubQDiscardBorrowConstLeft_checked {aff : Prop} (c : ℕ) (b : Word 254)
    (hb : aff → GF2Core.AffineW b) :
    Checked aff (modSubQDiscardBorrowConstLeft c b) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) := by
  unfold modSubQDiscardBorrowConstLeft
  refine Checked.bind (subConstLeft_checked c b hb) fun r hr => ?_
  refine Checked.bind (rippleSum_checked r.1 (maskConst 254 (1 + r.2) q) 0
    (fun h => (hr h).1) (fun h => affine_maskConst 254 (affine_add (affine_const 1) (hr h).2) q)
    (fun _ => affine_const 0)) fun u hu => ?_
  exact Checked.pure (u, 1 + r.2) (fun h => ⟨hu h, affine_add (affine_const 1) (hr h).2⟩)

theorem modSubQDiscardBorrowConstLeft_safe {k : ℕ} (c : ℕ) (b : Word 254)
    (hb : ReadsW k b) :
    Safe k (modSubQDiscardBorrowConstLeft c b) (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2) := by
  unfold modSubQDiscardBorrowConstLeft
  refine Safe.bind (subConstLeft_safe c b hb) fun k1 h1 r hr => ?_
  refine Safe.bind (rippleSum_safe r.1 (maskConst 254 (1 + r.2) q) 0
    hr.1 (reads_maskConst 254 ((Reads.const k1 1).add hr.2) q) (Reads.const k1 0)) fun k2 h2 u hu => ?_
  exact Safe.pure (u, 1 + r.2) fun k3 h3 =>
    ⟨(hu.mono h3), (Reads.add (Reads.const k2 1) (hr.2.mono h2)).mono h3⟩

theorem modSubQDiscardBorrowConstLeft_sound (env : Environment K) (c : ℕ) (b : Word 254)
    (hc : c < q) (hb : wordVal env b < q) :
    soundJudge env (modSubQDiscardBorrowConstLeft c b)
      (ModSubQDiscardBorrowSpec env (constWord 254 c) b) := by
  unfold modSubQDiscardBorrowConstLeft ModSubQDiscardBorrowSpec
  have hc' : wordVal env (constWord 254 c) < q := by rw [wordVal_const_lt env hc]; exact hc
  refine soundJudge.bind (subConstLeft_sound env c b) fun r hr => ?_
  refine soundJudge.bind (rippleSum_sound env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c2, hc2, hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254'] at hr2
  have h0 : ((0 : Wire).eval env).val = 0 := rfl
  have hnot : ((1 + r.2).eval env).val = 1 - (r.2.eval env).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env).val = 0 ∨ (r.2.eval env).val = 1 := by have := f2_val_lt (r.2.eval env); omega
  have hm := modSubQ_math' hc' hb (wordVal_lt env r.1) (wordVal_lt env r2) hc1 hc2 hr hr2
  have hw := modSubQ_math'_wrap hc' hb (wordVal_lt env r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env).val) = if wordVal env (constWord 254 c) ≥ wordVal env b then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env (constWord 254 c) ≥ wordVal env b <;> simp [hge]
  exact soundJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

theorem modSubQDiscardBorrowConstLeft_complete (env : ProverEnvironment K) (c : ℕ) (b : Word 254)
    (hc : c < q) (hb : wordVal env.toEnvironment b < q) :
    completeJudge env (modSubQDiscardBorrowConstLeft c b)
      (fun res => ModSubQDiscardBorrowSpec env.toEnvironment (constWord 254 c) b res) := by
  unfold modSubQDiscardBorrowConstLeft ModSubQDiscardBorrowSpec
  have hc' : wordVal env.toEnvironment (constWord 254 c) < q := by
    rw [wordVal_const_lt env.toEnvironment hc]; exact hc
  refine completeJudge.bind (subConstLeft_complete env c b) fun r hr => ?_
  refine completeJudge.bind (rippleSum_complete env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c2, hc2, hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254'] at hr2
  have h0 : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
  have hnot : ((1 + r.2).eval env.toEnvironment).val = 1 - (r.2.eval env.toEnvironment).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env.toEnvironment).val = 0 ∨ (r.2.eval env.toEnvironment).val = 1 := by
    have := f2_val_lt (r.2.eval env.toEnvironment); omega
  have hm := modSubQ_math' hc' hb (wordVal_lt env.toEnvironment r.1) (wordVal_lt env.toEnvironment r2) hc1 hc2 hr hr2
  have hw := modSubQ_math'_wrap hc' hb (wordVal_lt env.toEnvironment r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env.toEnvironment).val) =
      if wordVal env.toEnvironment (constWord 254 c) ≥ wordVal env.toEnvironment b then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env.toEnvironment (constWord 254 c) ≥ wordVal env.toEnvironment b <;> simp [hge]
  exact completeJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

/-! ## RNS of `(a - c) mod q` given an RNS of `a` -/

def rnsModSubQConst (a : Word 254) (aR : RnsVal) (c : ℕ) : Circuit K (Word 254 × Wire × RnsVal) := do
  let (r, wrap) ← modSubQDiscardBorrowConstRight a c
  let kR := muxRnsConst wrap (-((q - c : ℕ) : ℤ)) (c : ℤ)
  let rR ← rnsSub aR kR
  pure (r, wrap, rR)

def rnsModSubQConstCost : Count :=
  modSubQDiscardBorrowConstRightCost + rnsSubCost

def rnsModSubQConstElab : ℕ := 506 + rnsSubElab

theorem rnsModSubQConst_cost (a : Word 254) (aR : RnsVal) (c : ℕ) :
    CostIs (rnsModSubQConst a aR c) rnsModSubQConstCost := by
  unfold rnsModSubQConst
  exact costIs_eq
    (CostIs.bind (modSubQDiscardBorrowConstRight_cost a c) fun rw =>
     CostIs.bind (rnsSub_cost aR (muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ))) fun rR =>
     CostIs.pure (rw.1, rw.2, rR))
    (by simp only [rnsModSubQConstCost, count_add_assoc, count_add_zero])

theorem rnsModSubQConst_elab (a : Word 254) (aR : RnsVal) (c : ℕ) :
    ElabSpec (rnsModSubQConst a aR c) rnsModSubQConstElab := by
  unfold rnsModSubQConst
  exact (ElabSpec.bind (modSubQDiscardBorrowConstRight_elab a c) fun rw =>
    ElabSpec.bind (rnsSub_elab aR (muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ))) fun rR =>
    ElabSpec.pure (rw.1, rw.2, rR)).eq (by
      simp only [rnsModSubQConstElab, rnsSubElab]; omega)

theorem rnsModSubQConst_checked {aff : Prop} (a : Word 254) (aR : RnsVal) (c : ℕ)
    (ha : aff → GF2Core.AffineW a) (haR : aff → RnsAffine aR) :
    Checked aff (rnsModSubQConst a aR c) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2.1 ∧ RnsAffine r.2.2) := by
  unfold rnsModSubQConst
  refine Checked.bind (modSubQDiscardBorrowConstRight_checked a c ha) fun rw hrw => ?_
  refine Checked.bind (rnsSub_checked (a := aR)
    (b := muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ)) haR
    (fun h => muxRnsConst_affine rw.2 _ _ (hrw h).2)) fun rR hrR => ?_
  exact Checked.pure (rw.1, rw.2, rR) (fun h => ⟨(hrw h).1, (hrw h).2, hrR h⟩)

theorem rnsModSubQConst_safe {k : ℕ} (a : Word 254) (aR : RnsVal) (c : ℕ)
    (ha : ReadsW k a) (haR : RnsReads k aR) :
    Safe k (rnsModSubQConst a aR c) (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2.1 ∧ RnsReads k' r.2.2) := by
  unfold rnsModSubQConst
  refine Safe.bind (modSubQDiscardBorrowConstRight_safe a c ha) fun k1 h1 rw hrw => ?_
  have hkR : RnsReads k1 (muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ)) :=
    muxRnsConst_reads rw.2 _ _ hrw.2
  refine Safe.bind (rnsSub_safe (rnsReads_mono h1 haR) hkR) fun k3 h3 rR hrR => ?_
  exact Safe.pure (rw.1, rw.2, rR) fun k4 h4 =>
    ⟨hrw.1.mono (by omega), hrw.2.mono (by omega), rnsReads_mono h4 hrR⟩

private theorem rnsModSubQConst_val (env : Environment K) {a : Word 254} {c vr : ℕ} (ha : wordVal env a < q) (hc : c < q)
    (hvr : vr = if wordVal env a ≥ c then wordVal env a - c else wordVal env a + q - c) :
    (vr : ℤ) = (wordVal env a : ℤ) - (if (if wordVal env a ≥ c then 0 else 1) = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) := by
  by_cases hge : wordVal env a ≥ c
  · rw [hvr, if_pos hge, if_pos hge, if_neg (by decide : ¬ (0 = (1 : ℕ)))]
    have hsub : c ≤ wordVal env a := hge
    rw [Nat.cast_sub hsub]
  · rw [hvr, if_neg hge, if_neg hge, if_pos rfl]
    have hle : c ≤ q := le_of_lt hc
    have h1 : wordVal env a + q - c = wordVal env a + (q - c) := by omega
    rw [h1, Nat.cast_add, Nat.cast_sub hle]
    ring

theorem rnsModSubQConst_sound (env : Environment K) (a : Word 254) (aR : RnsVal) (c : ℕ)
    (ha : wordVal env a < q) (hc : c < q)
    (haR : RnsRepresents env aR (wordVal env a)) :
    soundJudge env (rnsModSubQConst a aR c) (fun r =>
      wordVal env r.1 < q ∧
      wordVal env r.1 = (if wordVal env a ≥ c then wordVal env a - c else wordVal env a + q - c) ∧
      (r.2.1.eval env).val = (if wordVal env a ≥ c then 0 else 1) ∧
      RnsRepresents env r.2.2 (wordVal env r.1)) := by
  unfold rnsModSubQConst
  refine soundJudge.bind (modSubQDiscardBorrowConstRight_sound env a c ha hc) fun rw hrw => ?_
  obtain ⟨hrlt, hreq, hwrap⟩ := hrw
  rw [wordVal_const_lt env hc] at hreq hwrap
  have hkR : RnsRepresents env (muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ))
      (if rw.2.eval env = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) :=
    muxRnsConst_represents env rw.2 _ _
  refine soundJudge.bind (rnsSub_sound env haR hkR) fun rR hrR => ?_
  have hsel : (if rw.2.eval env = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) =
      (if (if wordVal env a ≥ c then 0 else 1) = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) := by
    have hval := hwrap
    by_cases hge : wordVal env a ≥ c
    · have hval0 : (rw.2.eval env).val = 0 := by rw [hval, if_pos hge]
      have hne : rw.2.eval env ≠ 1 := by
        intro h
        have hv : (rw.2.eval env).val = 1 := by rw [h]; decide
        omega
      rw [if_neg hne]; simp [hge]
    · have h1 : (rw.2.eval env).val = 1 := by rw [hval, if_neg hge]
      have he : rw.2.eval env = 1 := (f2_eval_eq_one_iff _).mpr h1
      rw [if_pos he]; simp [hge]
  rw [hsel] at hrR
  have hval := rnsModSubQConst_val env ha hc hreq
  rw [← hval] at hrR
  exact soundJudge.pure (rw.1, rw.2, rR) ⟨hrlt, hreq, hwrap, hrR⟩

theorem rnsModSubQConst_complete (env : ProverEnvironment K) (a : Word 254) (aR : RnsVal) (c : ℕ)
    (ha : wordVal env.toEnvironment a < q) (hc : c < q)
    (haR : RnsRepresents env.toEnvironment aR (wordVal env.toEnvironment a)) :
    completeJudge env (rnsModSubQConst a aR c) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      wordVal env.toEnvironment r.1 = (if wordVal env.toEnvironment a ≥ c then wordVal env.toEnvironment a - c
        else wordVal env.toEnvironment a + q - c) ∧
      (r.2.1.eval env.toEnvironment).val = (if wordVal env.toEnvironment a ≥ c then 0 else 1) ∧
      RnsRepresents env.toEnvironment r.2.2 (wordVal env.toEnvironment r.1)) := by
  unfold rnsModSubQConst
  refine completeJudge.bind (modSubQDiscardBorrowConstRight_complete env a c ha hc) fun rw hrw => ?_
  obtain ⟨hrlt, hreq, hwrap⟩ := hrw
  rw [wordVal_const_lt env.toEnvironment hc] at hreq hwrap
  have hkR : RnsRepresents env.toEnvironment (muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ))
      (if rw.2.eval env.toEnvironment = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) :=
    muxRnsConst_represents env.toEnvironment rw.2 _ _
  refine completeJudge.bind (rnsSub_complete env haR hkR) fun rR hrR => ?_
  have hsel : (if rw.2.eval env.toEnvironment = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) =
      (if (if wordVal env.toEnvironment a ≥ c then 0 else 1) = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) := by
    have hval := hwrap
    by_cases hge : wordVal env.toEnvironment a ≥ c
    · have hval0 : (rw.2.eval env.toEnvironment).val = 0 := by rw [hval, if_pos hge]
      have hne : rw.2.eval env.toEnvironment ≠ 1 := by
        intro h
        have hv : (rw.2.eval env.toEnvironment).val = 1 := by rw [h]; decide
        omega
      rw [if_neg hne]; simp [hge]
    · have h1 : (rw.2.eval env.toEnvironment).val = 1 := by rw [hval, if_neg hge]
      have he : rw.2.eval env.toEnvironment = 1 := (f2_eval_eq_one_iff _).mpr h1
      rw [if_pos he]; simp [hge]
  rw [hsel] at hrR
  have hval := rnsModSubQConst_val env.toEnvironment ha hc hreq
  rw [← hval] at hrR
  exact completeJudge.pure (rw.1, rw.2, rR) ⟨hrlt, hreq, hwrap, hrR⟩

/-! ## Quadratic assertion taking both right operands as RNS values -/

def assertMulModEqRnsBC254 (a : Word 254) (bRns cRns : RnsVal) (k : Word 254) : Circuit K Unit := do
  let aR ← toRns a
  let kR ← toRns k
  rnsAssertQuadLinZeroP2 (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 0

def assertMulModEqRnsBC254Cost : Count :=
  toRnsCost 254 + toRnsCost 254 + rnsAssertQuadLinZeroP2Cost 29 .mul 0 1 q 0

def assertMulModEqRnsBC254Elab : ℕ :=
  toRnsElab 254 + toRnsElab 254 + rnsAssertQuadLinZeroP2Elab 29 .mul 0 1 q 0

theorem assertMulModEqRnsBC254_cost (a : Word 254) (bRns cRns : RnsVal) (k : Word 254) :
    CostIs (assertMulModEqRnsBC254 a bRns cRns k) assertMulModEqRnsBC254Cost :=
  costIs_eq
    (CostIs.bind (toRns_cost a) fun aR =>
     CostIs.bind (toRns_cost k) fun kR =>
     costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 29 .mul 0 1 q 0)
       (rnsAssertQuadLinZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 0) rfl)
    (by simp only [assertMulModEqRnsBC254Cost, count_add_assoc])

theorem assertMulModEqRnsBC254_elab (a : Word 254) (bRns cRns : RnsVal) (k : Word 254) :
    ElabSpec (assertMulModEqRnsBC254 a bRns cRns k) assertMulModEqRnsBC254Elab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab a) fun aR =>
     ElabSpec.bind (toRns_elab k) fun kR =>
     ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 29 .mul 0 1 q 0)
       (rnsAssertQuadLinZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 0) rfl)
    (by simp only [assertMulModEqRnsBC254Elab, Nat.add_assoc])

theorem assertMulModEqRnsBC254_checked {aff : Prop} (a : Word 254) (bRns cRns : RnsVal) (k : Word 254)
    (ha : aff → GF2Core.AffineW a) (hbR : aff → RnsAffine bRns)
    (hcR : aff → RnsAffine cRns) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertMulModEqRnsBC254 a bRns cRns k) (fun _ => True) :=
  Checked.bind (toRns_checked ha) fun aR haR =>
  Checked.bind (toRns_checked hk) fun kR hkR =>
  rnsAssertQuadLinZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 0
    (fun h => ⟨haR h, hbR h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp at hx; subst hx; exact hcR h) hkR

theorem assertMulModEqRnsBC254_safe {m : ℕ} (a : Word 254) (bRns cRns : RnsVal) (k : Word 254)
    (ha : ReadsW m a) (hbR : RnsReads m bRns) (hcR : RnsReads m cRns) (hk : ReadsW m k) :
    Safe m (assertMulModEqRnsBC254 a bRns cRns k) (fun _ _ => True) :=
  Safe.bind (toRns_safe ha) fun _ hm1 aR haR =>
  Safe.bind (toRns_safe (readsW_mono hk hm1)) fun _ hm2 kR hkR =>
  have h12 : m ≤ _ := le_trans hm1 hm2
  rnsAssertQuadLinZeroP2_safe (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 0
    ⟨rnsReads_mono hm2 haR, rnsReads_mono h12 hbR⟩
    (fun _ hx => by simp at hx)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h12 hcR) hkR

private theorem q_lt_49_248_Z : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := by
  have : q < 49 * 2 ^ 248 := by decide
  exact_mod_cast this

set_option exponentiation.threshold 600 in
private theorem rnsLimitTrunc29_gt_100 : 100 * 2 ^ 502 < rnsLimitTrunc 29 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

set_option exponentiation.threshold 600 in
private theorem mulModEq_abs_bound29 {a b c k : ℕ}
    (ha : a < 2 ^ 254) (hb : b < q) (hc : c < 2 ^ 254) (hk : k < 2 ^ 254) :
    2 * |(a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLimitTrunc 29 : ℤ) := by
  set E : ℤ := (a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)
  have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (q : ℤ) := by exact_mod_cast hb
  have hcZ : (c : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hc
  have hkZ : (k : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hk
  have hqZ : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := q_lt_49_248_Z
  have hab : (a : ℤ) * (b : ℤ) < (q : ℤ) * (2 ^ 254 : ℤ) := by
    calc (a : ℤ) * (b : ℤ) < (2 ^ 254 : ℤ) * (q : ℤ) :=
          mul_lt_mul'' haZ hbZ (by positivity) (by positivity)
      _ = (q : ℤ) * (2 ^ 254 : ℤ) := mul_comm _ _
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (show 0 < q by decide)
  have hqk : (q : ℤ) * (k : ℤ) < (q : ℤ) * (2 ^ 254 : ℤ) :=
    mul_lt_mul_of_pos_left hkZ hqpos
  have hc0 : 0 ≤ (c : ℤ) := by positivity
  have hqk0 : 0 ≤ (q : ℤ) * (k : ℤ) := by positivity
  have hab0 : 0 ≤ (a : ℤ) * (b : ℤ) := by positivity
  have hq254 : (q : ℤ) * (2 ^ 254 : ℤ) < 49 * (2 ^ 502 : ℤ) := by
    calc (q : ℤ) * (2 ^ 254 : ℤ) < (49 * (2 ^ 248 : ℤ)) * (2 ^ 254 : ℤ) :=
          mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 49 * (2 ^ 502 : ℤ) := by rw [mul_assoc, ← pow_add]
  have hupper : E < 49 * (2 ^ 502 : ℤ) := by
    dsimp [E]; linarith [hab, hc0, hqk0, hq254]
  have hlower : -E < 49 * (2 ^ 502 : ℤ) + (2 ^ 254 : ℤ) := by
    have h1 : -E ≤ (c : ℤ) + (q : ℤ) * (k : ℤ) := by dsimp [E]; linarith [hab0]
    linarith [hqk, hcZ, hq254]
  have hsmall : (2 : ℤ) ^ 254 < 2 ^ 502 := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide) (by decide)
  have habs : |E| < 50 * (2 ^ 502 : ℤ) := by
    rw [abs_lt]; constructor
    · linarith [hlower, hsmall]
    · linarith [hupper]
  have h2 : 2 * |E| < 100 * (2 ^ 502 : ℤ) := by linarith
  have hL : 100 * (2 ^ 502 : ℤ) < (rnsLimitTrunc 29 : ℤ) := by exact_mod_cast rnsLimitTrunc29_gt_100
  linarith

theorem assertMulModEqRnsBC254_sound (env : Environment K) (a b c : Word 254)
    (bRns cRns : RnsVal) (k : Word 254)
    (hbR : RnsRepresents env bRns (wordVal env b))
    (hcR : RnsRepresents env cRns (wordVal env c))
    (hb : wordVal env b < q) :
    soundJudge env (assertMulModEqRnsBC254 a bRns cRns k) (fun _ =>
      wordVal env a * wordVal env b = wordVal env k * q + wordVal env c) := by
  unfold assertMulModEqRnsBC254
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) a) fun aR haR => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) k) fun kR hkR => ?_
  have habs : 2 * |((wordVal env a : ℤ) * (wordVal env b : ℤ)) + ([] : List ℤ).sum -
      ([(wordVal env c : ℤ)] : List ℤ).sum - (q : ℤ) * (wordVal env k : ℤ) + 0| < (rnsLimitTrunc 29 : ℤ) := by
    rw [List.sum_nil, add_zero, list_sum_one, add_zero]
    exact mulModEq_abs_bound29 (wordVal_lt env a) hb (wordVal_lt env c) (wordVal_lt env k)
  refine soundJudge.weaken (rnsAssertQuadLinZeroP2_sound env (pw := 29) (by decide) (by simp [pow2W])
    (.mul aR bRns) [] [cRns] kR q 0
    ((wordVal env a : ℤ) * (wordVal env b : ℤ)) (wordVal env k : ℤ) [] [(wordVal env c : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR habs)
    fun _ h => ?_
  rw [List.sum_nil, add_zero, list_sum_one, add_zero] at h
  have hZ : (wordVal env a : ℤ) * (wordVal env b : ℤ) = (wordVal env k : ℤ) * (q : ℤ) + (wordVal env c : ℤ) := by
    linarith only [h]
  exact_mod_cast hZ

theorem assertMulModEqRnsBC254_complete (env : ProverEnvironment K) (a b c : Word 254)
    (bRns cRns : RnsVal) (k : Word 254)
    (hbR : RnsRepresents env.toEnvironment bRns (wordVal env.toEnvironment b))
    (hcR : RnsRepresents env.toEnvironment cRns (wordVal env.toEnvironment c))
    (heq : wordVal env.toEnvironment a * wordVal env.toEnvironment b =
      wordVal env.toEnvironment k * q + wordVal env.toEnvironment c) :
    completeJudge env (assertMulModEqRnsBC254 a bRns cRns k) (fun _ => True) := by
  unfold assertMulModEqRnsBC254
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) a) fun aR haR => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) k) fun kR hkR => ?_
  have hZ : (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ) =
      (wordVal env.toEnvironment k : ℤ) * (q : ℤ) + (wordVal env.toEnvironment c : ℤ) := by
    exact_mod_cast heq
  exact rnsAssertQuadLinZeroP2_complete env (pw := 29) (by decide) (by simp [pow2W])
    (.mul aR bRns) [] [cRns] kR q 0
    ((wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ))
    (wordVal env.toEnvironment k : ℤ) [] [(wordVal env.toEnvironment c : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR
    (by rw [List.sum_nil, add_zero, list_sum_one, add_zero]; linarith only [hZ])


/-! ## Quadratic assertion taking the left and right-result operands as RNS values -/

def assertMulModEqRnsAC254 (aRns : RnsVal) (b : Word 254) (cRns : RnsVal) (k : Word 254) : Circuit K Unit := do
  let bR ← toRns b
  let kR ← toRns k
  rnsAssertQuadLinZeroP2 (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bR) [] [cRns] kR q 0

def assertMulModEqRnsAC254Cost : Count :=
  toRnsCost 254 + toRnsCost 254 + rnsAssertQuadLinZeroP2Cost 29 .mul 0 1 q 0

def assertMulModEqRnsAC254Elab : ℕ :=
  toRnsElab 254 + toRnsElab 254 + rnsAssertQuadLinZeroP2Elab 29 .mul 0 1 q 0

theorem assertMulModEqRnsAC254_cost (aRns : RnsVal) (b : Word 254) (cRns : RnsVal) (k : Word 254) :
    CostIs (assertMulModEqRnsAC254 aRns b cRns k) assertMulModEqRnsAC254Cost :=
  costIs_eq
    (CostIs.bind (toRns_cost b) fun bR =>
     CostIs.bind (toRns_cost k) fun kR =>
     costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 29 .mul 0 1 q 0)
       (rnsAssertQuadLinZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bR) [] [cRns] kR q 0) rfl)
    (by simp only [assertMulModEqRnsAC254Cost, count_add_assoc])

theorem assertMulModEqRnsAC254_elab (aRns : RnsVal) (b : Word 254) (cRns : RnsVal) (k : Word 254) :
    ElabSpec (assertMulModEqRnsAC254 aRns b cRns k) assertMulModEqRnsAC254Elab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab b) fun bR =>
     ElabSpec.bind (toRns_elab k) fun kR =>
     ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 29 .mul 0 1 q 0)
       (rnsAssertQuadLinZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bR) [] [cRns] kR q 0) rfl)
    (by simp only [assertMulModEqRnsAC254Elab, Nat.add_assoc])

theorem assertMulModEqRnsAC254_checked {aff : Prop} (aRns : RnsVal) (b : Word 254) (cRns : RnsVal) (k : Word 254)
    (haR : aff → RnsAffine aRns) (hb : aff → GF2Core.AffineW b)
    (hcR : aff → RnsAffine cRns) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertMulModEqRnsAC254 aRns b cRns k) (fun _ => True) :=
  Checked.bind (toRns_checked hb) fun bR hbR =>
  Checked.bind (toRns_checked hk) fun kR hkR =>
  rnsAssertQuadLinZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bR) [] [cRns] kR q 0
    (fun h => ⟨haR h, hbR h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp at hx; subst hx; exact hcR h) hkR

theorem assertMulModEqRnsAC254_safe {m : ℕ} (aRns : RnsVal) (b : Word 254) (cRns : RnsVal) (k : Word 254)
    (haR : RnsReads m aRns) (hb : ReadsW m b) (hcR : RnsReads m cRns) (hk : ReadsW m k) :
    Safe m (assertMulModEqRnsAC254 aRns b cRns k) (fun _ _ => True) :=
  Safe.bind (toRns_safe hb) fun _ hm1 bR hbR =>
  Safe.bind (toRns_safe (readsW_mono hk hm1)) fun _ hm2 kR hkR =>
  have h12 : m ≤ _ := le_trans hm1 hm2
  rnsAssertQuadLinZeroP2_safe (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bR) [] [cRns] kR q 0
    ⟨rnsReads_mono (le_trans hm1 hm2) haR, rnsReads_mono hm2 hbR⟩
    (fun _ hx => by simp at hx)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h12 hcR) hkR

theorem assertMulModEqRnsAC254_sound (env : Environment K) (a b c : Word 254)
    (aRns cRns : RnsVal) (k : Word 254)
    (haR : RnsRepresents env aRns (wordVal env a))
    (hcR : RnsRepresents env cRns (wordVal env c))
    (hb : wordVal env b < q) :
    soundJudge env (assertMulModEqRnsAC254 aRns b cRns k) (fun _ =>
      wordVal env a * wordVal env b = wordVal env k * q + wordVal env c) := by
  unfold assertMulModEqRnsAC254
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) b) fun bR hbR => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) k) fun kR hkR => ?_
  have habs : 2 * |((wordVal env a : ℤ) * (wordVal env b : ℤ)) + ([] : List ℤ).sum -
      ([(wordVal env c : ℤ)] : List ℤ).sum - (q : ℤ) * (wordVal env k : ℤ) + 0| < (rnsLimitTrunc 29 : ℤ) := by
    rw [List.sum_nil, add_zero, list_sum_one, add_zero]
    exact mulModEq_abs_bound29 (wordVal_lt env a) hb (wordVal_lt env c) (wordVal_lt env k)
  refine soundJudge.weaken (rnsAssertQuadLinZeroP2_sound env (pw := 29) (by decide) (by simp [pow2W])
    (.mul aRns bR) [] [cRns] kR q 0
    ((wordVal env a : ℤ) * (wordVal env b : ℤ)) (wordVal env k : ℤ) [] [(wordVal env c : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR habs)
    fun _ h => ?_
  rw [List.sum_nil, add_zero, list_sum_one, add_zero] at h
  have hZ : (wordVal env a : ℤ) * (wordVal env b : ℤ) = (wordVal env k : ℤ) * (q : ℤ) + (wordVal env c : ℤ) := by
    linarith only [h]
  exact_mod_cast hZ

theorem assertMulModEqRnsAC254_complete (env : ProverEnvironment K) (a b c : Word 254)
    (aRns cRns : RnsVal) (k : Word 254)
    (haR : RnsRepresents env.toEnvironment aRns (wordVal env.toEnvironment a))
    (hcR : RnsRepresents env.toEnvironment cRns (wordVal env.toEnvironment c))
    (heq : wordVal env.toEnvironment a * wordVal env.toEnvironment b =
      wordVal env.toEnvironment k * q + wordVal env.toEnvironment c) :
    completeJudge env (assertMulModEqRnsAC254 aRns b cRns k) (fun _ => True) := by
  unfold assertMulModEqRnsAC254
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) b) fun bR hbR => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) k) fun kR hkR => ?_
  have hZ : (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ) =
      (wordVal env.toEnvironment k : ℤ) * (q : ℤ) + (wordVal env.toEnvironment c : ℤ) := by
    exact_mod_cast heq
  exact rnsAssertQuadLinZeroP2_complete env (pw := 29) (by decide) (by simp [pow2W])
    (.mul aRns bR) [] [cRns] kR q 0
    ((wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ))
    (wordVal env.toEnvironment k : ℤ) [] [(wordVal env.toEnvironment c : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR
    (by rw [List.sum_nil, add_zero, list_sum_one, add_zero]; linarith only [hZ])


end OptOther15
