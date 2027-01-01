import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.GF2RnsMod
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem count_ext' (a b : Count) (ha : a.allocations = b.allocations)
    (hc : a.constraints = b.constraints) : a = b := by
  cases a; cases b; simp_all

/-- Select the first word and recover the other by characteristic-two addition. -/
def oddSwapWords (v b : Word 126) : Circuit K (Word 126 × Word 126) := do
  let a ← muxWord v[0] v b
  pure (a, xorWord (xorWord v b) a)

/-- The same selector exchanges both complete point wires, including infinity. -/
def oddSwapPoints (sel : Wire) (p q : MontWire) : Circuit K (MontWire × MontWire) := do
  let a ← muxMont sel p q
  pure (a, (xorWord (xorWord p.1 q.1) a.1,
    xorWord (xorWord p.2.1 q.2.1) a.2.1, p.2.2 + q.2.2 + a.2.2))



attribute [local irreducible] muxWord muxMont

theorem oddSwapWords_cost (v b : Word 126) : CostIs (oddSwapWords v b) ⟨126,126⟩ := by
  unfold oddSwapWords
  exact costIs_eq (CostIs.bind (muxWord_cost v[0] v b) fun a => CostIs.pure _) (by decide +kernel)

theorem oddSwapPoints_cost (s : Wire) (p q : MontWire) : CostIs (oddSwapPoints s p q) ⟨509,509⟩ := by
  unfold oddSwapPoints
  exact costIs_eq (CostIs.bind (muxMont_cost s p q) fun a => CostIs.pure _) (by decide +kernel)

/-- Recover the underlying Montgomery wire of an RNS-carrying point. -/
def montOfRns (m : MontRnsWire) : MontWire := (m.1, m.2.1, m.2.2.1)

/-! ## Zero-gate complement of a word/vector mux -/

def muxWordPair {n : ℕ} (s : Wire) (x y : Word n) : Circuit K (Word n × Word n) := do
  let a ← muxWord s x y
  pure (a, xorWord (xorWord x y) a)

private theorem wordVal_bit_eq_of_wordVal_eq (env : Environment K) {n : ℕ} (a b : Word n)
    (h : wordVal env a = wordVal env b) (i : Fin n) :
    a[i.val].eval env = b[i.val].eval env := by
  have ha := wordVal_testBit env a i.val i.isLt
  have hb := wordVal_testBit env b i.val i.isLt
  rw [h] at ha
  have hdec : decide (a[i.val].eval env = 1) = decide (b[i.val].eval env = 1) := ha.symm.trans hb
  rcases f2_cases (a[i.val].eval env) with h1 | h1 <;>
    rcases f2_cases (b[i.val].eval env) with h2 | h2 <;> simp_all

private theorem wordVal_xor_cancel_left (env : Environment K) {n : ℕ} (x y a : Word n)
    (ha : wordVal env a = wordVal env x) :
    wordVal env (xorWord (xorWord x y) a) = wordVal env y := by
  apply wordVal_ext
  intro i hi
  have hbit : (a[i]'(by omega)).eval env = (x[i]'(by omega)).eval env :=
    wordVal_bit_eq_of_wordVal_eq env a x ha ⟨i, hi⟩
  simp only [xorWord, Vector.getElem_ofFn, Expression.eval]
  rw [hbit]
  have hxx : (x[i]'(by omega)).eval env + (x[i]'(by omega)).eval env = 0 := by
    rcases f2_cases ((x[i]'(by omega)).eval env) with h | h <;> simp [h, show (1 : K) + 1 = 0 by decide]
  rw [add_comm ((x[i]'(by omega)).eval env + (y[i]'(by omega)).eval env) ((x[i]'(by omega)).eval env), ← add_assoc, hxx, zero_add]

private theorem wordVal_xor_cancel_right (env : Environment K) {n : ℕ} (x y a : Word n)
    (ha : wordVal env a = wordVal env y) :
    wordVal env (xorWord (xorWord x y) a) = wordVal env x := by
  apply wordVal_ext
  intro i hi
  have hbit : (a[i]'(by omega)).eval env = (y[i]'(by omega)).eval env :=
    wordVal_bit_eq_of_wordVal_eq env a y ha ⟨i, hi⟩
  simp only [xorWord, Vector.getElem_ofFn, Expression.eval]
  rw [hbit]
  have hyy : (y[i]'(by omega)).eval env + (y[i]'(by omega)).eval env = 0 := by
    rcases f2_cases ((y[i]'(by omega)).eval env) with h | h <;> simp [h, show (1 : K) + 1 = 0 by decide]
  rw [add_assoc, hyy, add_zero]

theorem muxWordPair_cost {n : ℕ} (s : Wire) (x y : Word n) :
    CostIs (muxWordPair s x y) ⟨n, n⟩ := by
  unfold muxWordPair
  exact costIs_eq (CostIs.bind (muxWord_cost s x y) fun a => CostIs.pure (a, xorWord (xorWord x y) a))
    rfl

theorem muxWordPair_elab {n : ℕ} (s : Wire) (x y : Word n) :
    ElabSpec (muxWordPair s x y) n :=
  ElabSpec.eq (ElabSpec.bind (muxWord_elab s x y) fun a => ElabSpec.pure (a, xorWord (xorWord x y) a)) (by omega)

theorem muxWordPair_checked {aff : Prop} {n : ℕ} (s : Wire) (x y : Word n)
    (hs : aff → Affine s) (hx : aff → GF2Core.AffineW x) (hy : aff → GF2Core.AffineW y) :
    Checked aff (muxWordPair s x y) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  unfold muxWordPair
  refine Checked.bind (muxWord_checked s x y hs hx hy) fun a ha => ?_
  exact Checked.pure (a, xorWord (xorWord x y) a) fun h =>
    ⟨ha h, affine_xorWord (affine_xorWord (hx h) (hy h)) (ha h)⟩

theorem muxWordPair_safe {n k : ℕ} (s : Wire) (x y : Word n)
    (hs : Reads k s) (hx : ReadsW k x) (hy : ReadsW k y) :
    Safe k (muxWordPair s x y) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  unfold muxWordPair
  refine Safe.bind (muxWord_safe s x y hs hx hy) fun k1 hk1 a ha => ?_
  refine Safe.pure (a, xorWord (xorWord x y) a) fun _ hk2 => ?_
  have hx2 := hx.mono (le_trans hk1 hk2)
  have hy2 := hy.mono (le_trans hk1 hk2)
  exact ⟨ha.mono hk2, reads_xorWord (reads_xorWord hx2 hy2) (ha.mono hk2)⟩

theorem muxWordPair_sound (env : Environment K) {n : ℕ} (s : Wire) (x y : Word n) :
    soundJudge env (muxWordPair s x y) (fun r =>
      wordVal env r.1 = (if s.eval env = 1 then wordVal env x else wordVal env y) ∧
      wordVal env r.2 = (if s.eval env = 1 then wordVal env y else wordVal env x)) := by
  unfold muxWordPair
  refine soundJudge.bind (muxWord_sound env s x y) fun a ha => ?_
  refine soundJudge.pure (a, xorWord (xorWord x y) a) ?_
  constructor
  · exact ha
  · by_cases hs : s.eval env = 1
    · rw [if_pos hs] at ha ⊢
      rw [wordVal_xor_cancel_left env x y a ha]
    · rw [if_neg hs] at ha ⊢
      rw [wordVal_xor_cancel_right env x y a ha]

theorem muxWordPair_complete (env : ProverEnvironment K) {n : ℕ} (s : Wire) (x y : Word n) :
    completeJudge env (muxWordPair s x y) (fun r =>
      wordVal env.toEnvironment r.1 = (if s.eval env.toEnvironment = 1 then wordVal env.toEnvironment x else wordVal env.toEnvironment y) ∧
      wordVal env.toEnvironment r.2 = (if s.eval env.toEnvironment = 1 then wordVal env.toEnvironment y else wordVal env.toEnvironment x)) := by
  unfold muxWordPair
  refine completeJudge.bind (muxWord_complete env s x y) fun a ha => ?_
  refine completeJudge.pure (a, xorWord (xorWord x y) a) ?_
  constructor
  · exact ha
  · by_cases hs : s.eval env.toEnvironment = 1
    · rw [if_pos hs] at ha ⊢
      rw [wordVal_xor_cancel_left env.toEnvironment x y a ha]
    · rw [if_neg hs] at ha ⊢
      rw [wordVal_xor_cancel_right env.toEnvironment x y a ha]

def pairMuxPair (sel : Wire) : {ws : List ℕ} → PairVec ws → PairVec ws → Circuit K (PairVec ws × PairVec ws)
  | [], .nil, .nil => pure (PairVec.nil, PairVec.nil)
  | _ :: _, .cons am af ar, .cons bm bf br => do
    let (am', bm') ← muxWordPair sel am bm
    let (af', bf') ← muxWordPair sel af bf
    let (ar', br') ← pairMuxPair sel ar br
    pure (.cons am' af' ar', .cons bm' bf' br')

theorem pairMuxPair_cost (sel : Wire) :
    ∀ {ws : List ℕ} (a b : PairVec ws),
      CostIs (pairMuxPair sel a b) ⟨pairMuxWidth ws, pairMuxWidth ws⟩
  | [], .nil, .nil => costIs_eq (CostIs.pure (PairVec.nil, PairVec.nil)) rfl
  | _ :: _, .cons am af ar, .cons bm bf br => by
    unfold pairMuxPair
    refine costIs_eq (CostIs.bind (muxWordPair_cost sel am bm) fun pm =>
      CostIs.bind (muxWordPair_cost sel af bf) fun pf =>
      CostIs.bind (pairMuxPair_cost sel ar br) fun pr =>
      CostIs.pure (PairVec.cons pm.1 pf.1 pr.1, PairVec.cons pm.2 pf.2 pr.2)) ?_
    apply count_ext' <;> simp only [pairMuxWidth, Count.add_allocations, Count.add_constraints, Count.zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add]

theorem pairMuxPair_elab (sel : Wire) :
    ∀ {ws : List ℕ} (a b : PairVec ws),
      ElabSpec (pairMuxPair sel a b) (pairMuxWidth ws)
  | [], .nil, .nil => ElabSpec.pure _
  | _ :: _, .cons am af ar, .cons bm bf br => by
    unfold pairMuxPair
    refine ElabSpec.eq (ElabSpec.bind (muxWordPair_elab sel am bm) fun pm =>
      ElabSpec.bind (muxWordPair_elab sel af bf) fun pf =>
      ElabSpec.bind (pairMuxPair_elab sel ar br) fun pr =>
      ElabSpec.pure (PairVec.cons pm.1 pf.1 pr.1, PairVec.cons pm.2 pf.2 pr.2)) ?_
    simp only [pairMuxWidth, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add]

theorem pairMuxPair_checked {aff : Prop} (sel : Wire) (hsel : aff → Affine sel) :
    ∀ {ws : List ℕ} {a b : PairVec ws},
      (aff → PairAffine a) → (aff → PairAffine b) →
      Checked aff (pairMuxPair sel a b) (fun r => PairAffine r.1 ∧ PairAffine r.2)
  | [], .nil, .nil, _, _ => Checked.pure _ fun _ => ⟨trivial, trivial⟩
  | _ :: _, .cons am af ar, .cons bm bf br, ha, hb => by
    unfold pairMuxPair
    refine Checked.bind (muxWordPair_checked sel am bm hsel (fun h => (ha h).1) (fun h => (hb h).1)) fun pm hpm => ?_
    refine Checked.bind (muxWordPair_checked sel af bf hsel (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun pf hpf => ?_
    refine Checked.bind (pairMuxPair_checked sel hsel (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun pr hpr => ?_
    exact Checked.pure _ fun h =>
      ⟨⟨(hpm h).1, (hpf h).1, (hpr h).1⟩, ⟨(hpm h).2, (hpf h).2, (hpr h).2⟩⟩

theorem pairMuxPair_safe {n : ℕ} (sel : Wire) (hsel : Reads n sel) :
    ∀ {ws : List ℕ} {a b : PairVec ws},
      PairReads n a → PairReads n b →
      Safe n (pairMuxPair sel a b) (fun m r => PairReads m r.1 ∧ PairReads m r.2)
  | [], .nil, .nil, _, _ => Safe.pure _ fun _ _ => ⟨trivial, trivial⟩
  | _ :: _, .cons am af ar, .cons bm bf br, ha, hb => by
    unfold pairMuxPair
    refine Safe.bind (muxWordPair_safe sel am bm hsel ha.1 hb.1) fun _ hm1 pm hpm => ?_
    refine Safe.bind (muxWordPair_safe sel af bf (hsel.mono hm1)
      (fun i hi => (ha.2.1 i hi).mono hm1) (fun i hi => (hb.2.1 i hi).mono hm1)) fun _ hm2 pf hpf => ?_
    refine Safe.bind (pairMuxPair_safe sel (hsel.mono (le_trans hm1 hm2))
      (pairReads_mono (le_trans hm1 hm2) ha.2.2)
      (pairReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 pr hpr => ?_
    refine Safe.pure _ fun _ hm4 => ?_
    have h1 : _ ≤ _ := le_trans hm2 (le_trans hm3 hm4)
    have h2 : _ ≤ _ := le_trans hm3 hm4
    exact ⟨⟨fun i hi => (hpm.1 i hi).mono h1, fun i hi => (hpf.1 i hi).mono h2, pairReads_mono hm4 hpr.1⟩,
           ⟨fun i hi => (hpm.2 i hi).mono h1, fun i hi => (hpf.2 i hi).mono h2, pairReads_mono hm4 hpr.2⟩⟩

private theorem modEq_ite_of_wordVal_eq {s : Prop} [Decidable s] {a' x y : ℕ} {vx vy : ℤ} {m : ℕ}
    (hval : a' = if s then x else y)
    (hx : (x : ℤ) ≡ vx [ZMOD m]) (hy : (y : ℤ) ≡ vy [ZMOD m]) :
    (a' : ℤ) ≡ (if s then vx else vy) [ZMOD m] := by
  by_cases hs : s
  · rw [if_pos hs] at hval ⊢
    rw [hval]; exact hx
  · rw [if_neg hs] at hval ⊢
    rw [hval]; exact hy

theorem pairMuxPair_sound (env : Environment K) (sel : Wire) :
    ∀ {ws : List ℕ} {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env a va → PairRepresents env b vb →
      soundJudge env (pairMuxPair sel a b) (fun r =>
        PairRepresents env r.1 (if sel.eval env = 1 then va else vb) ∧
        PairRepresents env r.2 (if sel.eval env = 1 then vb else va))
  | [], .nil, .nil, _, _, _, _ => soundJudge.pure _ ⟨trivial, trivial⟩
  | _ :: _, .cons am af ar, .cons bm bf br, va, vb, ha, hb => by
    unfold pairMuxPair
    refine soundJudge.bind (muxWordPair_sound env sel am bm) fun pm hpm => ?_
    refine soundJudge.bind (muxWordPair_sound env sel af bf) fun pf hpf => ?_
    refine soundJudge.bind (pairMuxPair_sound env sel ha.2.2 hb.2.2) fun pr hpr => ?_
    refine soundJudge.pure (PairVec.cons pm.1 pf.1 pr.1, PairVec.cons pm.2 pf.2 pr.2) ?_
    exact ⟨⟨modEq_ite_of_wordVal_eq hpm.1 ha.1 hb.1,
            modEq_ite_of_wordVal_eq hpf.1 ha.2.1 hb.2.1,
            hpr.1⟩,
           ⟨modEq_ite_of_wordVal_eq hpm.2 hb.1 ha.1,
            modEq_ite_of_wordVal_eq hpf.2 hb.2.1 ha.2.1,
            hpr.2⟩⟩

theorem pairMuxPair_complete (env : ProverEnvironment K) (sel : Wire) :
    ∀ {ws : List ℕ} {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env.toEnvironment a va → PairRepresents env.toEnvironment b vb →
      completeJudge env (pairMuxPair sel a b) (fun r =>
        PairRepresents env.toEnvironment r.1 (if sel.eval env.toEnvironment = 1 then va else vb) ∧
        PairRepresents env.toEnvironment r.2 (if sel.eval env.toEnvironment = 1 then vb else va))
  | [], .nil, .nil, _, _, _, _ => completeJudge.pure _ ⟨trivial, trivial⟩
  | _ :: _, .cons am af ar, .cons bm bf br, va, vb, ha, hb => by
    unfold pairMuxPair
    refine completeJudge.bind (muxWordPair_complete env sel am bm) fun pm hpm => ?_
    refine completeJudge.bind (muxWordPair_complete env sel af bf) fun pf hpf => ?_
    refine completeJudge.bind (pairMuxPair_complete env sel ha.2.2 hb.2.2) fun pr hpr => ?_
    refine completeJudge.pure (PairVec.cons pm.1 pf.1 pr.1, PairVec.cons pm.2 pf.2 pr.2) ?_
    exact ⟨⟨modEq_ite_of_wordVal_eq hpm.1 ha.1 hb.1,
            modEq_ite_of_wordVal_eq hpf.1 ha.2.1 hb.2.1,
            hpr.1⟩,
           ⟨modEq_ite_of_wordVal_eq hpm.2 hb.1 ha.1,
            modEq_ite_of_wordVal_eq hpf.2 hb.2.1 ha.2.1,
            hpr.2⟩⟩

def fermMuxPair (sel : Wire) : {ws : List ℕ} → FermVec ws → FermVec ws → Circuit K (FermVec ws × FermVec ws)
  | [], .nil, .nil => pure (FermVec.nil, FermVec.nil)
  | _ :: _, .cons af ar, .cons bf br => do
    let (af', bf') ← muxWordPair sel af bf
    let (ar', br') ← fermMuxPair sel ar br
    pure (.cons af' ar', .cons bf' br')

theorem fermMuxPair_cost (sel : Wire) :
    ∀ {ws : List ℕ} (a b : FermVec ws),
      CostIs (fermMuxPair sel a b) ⟨fermMuxWidth ws, fermMuxWidth ws⟩
  | [], .nil, .nil => costIs_eq (CostIs.pure (FermVec.nil, FermVec.nil)) rfl
  | _ :: _, .cons af ar, .cons bf br => by
    unfold fermMuxPair
    refine costIs_eq (CostIs.bind (muxWordPair_cost sel af bf) fun pf =>
      CostIs.bind (fermMuxPair_cost sel ar br) fun pr =>
      CostIs.pure (FermVec.cons pf.1 pr.1, FermVec.cons pf.2 pr.2)) ?_
    apply count_ext' <;> simp only [fermMuxWidth, Count.add_allocations, Count.add_constraints, Count.zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add]

theorem fermMuxPair_elab (sel : Wire) :
    ∀ {ws : List ℕ} (a b : FermVec ws),
      ElabSpec (fermMuxPair sel a b) (fermMuxWidth ws)
  | [], .nil, .nil => ElabSpec.pure _
  | _ :: _, .cons af ar, .cons bf br => by
    unfold fermMuxPair
    refine ElabSpec.eq (ElabSpec.bind (muxWordPair_elab sel af bf) fun pf =>
      ElabSpec.bind (fermMuxPair_elab sel ar br) fun pr =>
      ElabSpec.pure (FermVec.cons pf.1 pr.1, FermVec.cons pf.2 pr.2)) ?_
    simp only [fermMuxWidth, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add]

theorem fermMuxPair_checked {aff : Prop} (sel : Wire) (hsel : aff → Affine sel) :
    ∀ {ws : List ℕ} {a b : FermVec ws},
      (aff → FermAffine a) → (aff → FermAffine b) →
      Checked aff (fermMuxPair sel a b) (fun r => FermAffine r.1 ∧ FermAffine r.2)
  | [], .nil, .nil, _, _ => Checked.pure _ fun _ => ⟨trivial, trivial⟩
  | _ :: _, .cons af ar, .cons bf br, ha, hb => by
    unfold fermMuxPair
    refine Checked.bind (muxWordPair_checked sel af bf hsel (fun h => (ha h).1) (fun h => (hb h).1)) fun pf hpf => ?_
    refine Checked.bind (fermMuxPair_checked sel hsel (fun h => (ha h).2) (fun h => (hb h).2)) fun pr hpr => ?_
    exact Checked.pure _ fun h =>
      ⟨⟨(hpf h).1, (hpr h).1⟩, ⟨(hpf h).2, (hpr h).2⟩⟩

theorem fermMuxPair_safe {n : ℕ} (sel : Wire) (hsel : Reads n sel) :
    ∀ {ws : List ℕ} {a b : FermVec ws},
      FermReads n a → FermReads n b →
      Safe n (fermMuxPair sel a b) (fun m r => FermReads m r.1 ∧ FermReads m r.2)
  | [], .nil, .nil, _, _ => Safe.pure _ fun _ _ => ⟨trivial, trivial⟩
  | _ :: _, .cons af ar, .cons bf br, ha, hb => by
    unfold fermMuxPair
    refine Safe.bind (muxWordPair_safe sel af bf hsel ha.1 hb.1) fun _ hm1 pf hpf => ?_
    refine Safe.bind (fermMuxPair_safe sel (hsel.mono hm1)
      (fermReads_mono hm1 ha.2) (fermReads_mono hm1 hb.2)) fun _ hm2 pr hpr => ?_
    refine Safe.pure _ fun _ hm3 => ?_
    have h1 : _ ≤ _ := le_trans hm2 hm3
    exact ⟨⟨fun i hi => (hpf.1 i hi).mono h1, fermReads_mono hm3 hpr.1⟩,
           ⟨fun i hi => (hpf.2 i hi).mono h1, fermReads_mono hm3 hpr.2⟩⟩

theorem fermMuxPair_sound (env : Environment K) (sel : Wire) :
    ∀ {ws : List ℕ} {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env a va → FermRepresents env b vb →
      soundJudge env (fermMuxPair sel a b) (fun r =>
        FermRepresents env r.1 (if sel.eval env = 1 then va else vb) ∧
        FermRepresents env r.2 (if sel.eval env = 1 then vb else va))
  | [], .nil, .nil, _, _, _, _ => soundJudge.pure _ ⟨trivial, trivial⟩
  | _ :: _, .cons af ar, .cons bf br, va, vb, ha, hb => by
    unfold fermMuxPair
    refine soundJudge.bind (muxWordPair_sound env sel af bf) fun pf hpf => ?_
    refine soundJudge.bind (fermMuxPair_sound env sel ha.2 hb.2) fun pr hpr => ?_
    refine soundJudge.pure (FermVec.cons pf.1 pr.1, FermVec.cons pf.2 pr.2) ?_
    exact ⟨⟨modEq_ite_of_wordVal_eq hpf.1 ha.1 hb.1, hpr.1⟩,
           ⟨modEq_ite_of_wordVal_eq hpf.2 hb.1 ha.1, hpr.2⟩⟩

theorem fermMuxPair_complete (env : ProverEnvironment K) (sel : Wire) :
    ∀ {ws : List ℕ} {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env.toEnvironment a va → FermRepresents env.toEnvironment b vb →
      completeJudge env (fermMuxPair sel a b) (fun r =>
        FermRepresents env.toEnvironment r.1 (if sel.eval env.toEnvironment = 1 then va else vb) ∧
        FermRepresents env.toEnvironment r.2 (if sel.eval env.toEnvironment = 1 then vb else va))
  | [], .nil, .nil, _, _, _, _ => completeJudge.pure _ ⟨trivial, trivial⟩
  | _ :: _, .cons af ar, .cons bf br, va, vb, ha, hb => by
    unfold fermMuxPair
    refine completeJudge.bind (muxWordPair_complete env sel af bf) fun pf hpf => ?_
    refine completeJudge.bind (fermMuxPair_complete env sel ha.2 hb.2) fun pr hpr => ?_
    refine completeJudge.pure (FermVec.cons pf.1 pr.1, FermVec.cons pf.2 pr.2) ?_
    exact ⟨⟨modEq_ite_of_wordVal_eq hpf.1 ha.1 hb.1, hpr.1⟩,
           ⟨modEq_ite_of_wordVal_eq hpf.2 hb.1 ha.1, hpr.2⟩⟩

def muxRnsPair (sel : Wire) (a b : RnsVal) : Circuit K (RnsVal × RnsVal) := do
  let (ap, bp) ← muxWordPair sel a.p2 b.p2
  let (am, bm) ← pairMuxPair sel a.pairs b.pairs
  let (af, bf) ← fermMuxPair sel a.ferms b.ferms
  pure (({ p2 := ap, pairs := am, ferms := af } : RnsVal), ({ p2 := bp, pairs := bm, ferms := bf } : RnsVal))

theorem muxRnsPair_cost (sel : Wire) (a b : RnsVal) :
    CostIs (muxRnsPair sel a b) ⟨muxRnsWidth, muxRnsWidth⟩ := by
  unfold muxRnsPair
  refine costIs_eq (CostIs.bind (muxWordPair_cost sel a.p2 b.p2) fun pp =>
    CostIs.bind (pairMuxPair_cost sel a.pairs b.pairs) fun pm =>
    CostIs.bind (fermMuxPair_cost sel a.ferms b.ferms) fun pf =>
    CostIs.pure (({ p2 := pp.1, pairs := pm.1, ferms := pf.1 } : RnsVal), ({ p2 := pp.2, pairs := pm.2, ferms := pf.2 } : RnsVal))) ?_
  apply count_ext' <;> simp only [muxRnsWidth, Count.add_allocations, Count.add_constraints, Count.zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add]

theorem muxRnsPair_elab (sel : Wire) (a b : RnsVal) :
    ElabSpec (muxRnsPair sel a b) muxRnsWidth := by
  unfold muxRnsPair
  refine ElabSpec.eq (ElabSpec.bind (muxWordPair_elab sel a.p2 b.p2) fun pp =>
    ElabSpec.bind (pairMuxPair_elab sel a.pairs b.pairs) fun pm =>
    ElabSpec.bind (fermMuxPair_elab sel a.ferms b.ferms) fun pf =>
    ElabSpec.pure (({ p2 := pp.1, pairs := pm.1, ferms := pf.1 } : RnsVal), ({ p2 := pp.2, pairs := pm.2, ferms := pf.2 } : RnsVal))) ?_
  simp only [muxRnsWidth, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add]

theorem muxRnsPair_checked {aff : Prop} (sel : Wire) (a b : RnsVal)
    (hsel : aff → Affine sel) (ha : aff → RnsAffine a) (hb : aff → RnsAffine b) :
    Checked aff (muxRnsPair sel a b) (fun r => RnsAffine r.1 ∧ RnsAffine r.2) := by
  unfold muxRnsPair
  refine Checked.bind (muxWordPair_checked sel a.p2 b.p2 hsel (fun h => (ha h).1) (fun h => (hb h).1)) fun pp hpp => ?_
  refine Checked.bind (pairMuxPair_checked sel hsel (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun pm hpm => ?_
  refine Checked.bind (fermMuxPair_checked sel hsel (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun pf hpf => ?_
  exact Checked.pure _ fun h =>
    ⟨⟨(hpp h).1, (hpm h).1, (hpf h).1⟩, ⟨(hpp h).2, (hpm h).2, (hpf h).2⟩⟩

theorem muxRnsPair_safe {n : ℕ} (sel : Wire) (a b : RnsVal)
    (hsel : Reads n sel) (ha : RnsReads n a) (hb : RnsReads n b) :
    Safe n (muxRnsPair sel a b) (fun m r => RnsReads m r.1 ∧ RnsReads m r.2) := by
  unfold muxRnsPair
  refine Safe.bind (muxWordPair_safe sel a.p2 b.p2 hsel ha.1 hb.1) fun _ hm1 pp hpp => ?_
  refine Safe.bind (pairMuxPair_safe sel (hsel.mono hm1)
    (pairReads_mono hm1 ha.2.1) (pairReads_mono hm1 hb.2.1)) fun _ hm2 pm hpm => ?_
  refine Safe.bind (fermMuxPair_safe sel (hsel.mono (le_trans hm1 hm2))
    (fermReads_mono (le_trans hm1 hm2) ha.2.2)
    (fermReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 pf hpf => ?_
  refine Safe.pure _ fun _ hm4 => ?_
  have h1 : _ ≤ _ := le_trans hm2 (le_trans hm3 hm4)
  have h2 : _ ≤ _ := le_trans hm3 hm4
  dsimp only [RnsReads]
  exact ⟨⟨fun i hi => (hpp.1 i hi).mono h1, pairReads_mono (le_trans hm3 hm4) hpm.1, fermReads_mono hm4 hpf.1⟩,
         ⟨fun i hi => (hpp.2 i hi).mono h1, pairReads_mono (le_trans hm3 hm4) hpm.2, fermReads_mono hm4 hpf.2⟩⟩

theorem muxRnsPair_sound (env : Environment K) (sel : Wire) (a b : RnsVal) (va vb : ℤ)
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb) :
    soundJudge env (muxRnsPair sel a b) (fun r =>
      RnsRepresents env r.1 (if sel.eval env = 1 then va else vb) ∧
      RnsRepresents env r.2 (if sel.eval env = 1 then vb else va)) := by
  unfold muxRnsPair
  refine soundJudge.bind (muxWordPair_sound env sel a.p2 b.p2) fun pp hpp => ?_
  refine soundJudge.bind (pairMuxPair_sound env sel ha.2.1 hb.2.1) fun pm hpm => ?_
  refine soundJudge.bind (fermMuxPair_sound env sel ha.2.2 hb.2.2) fun pf hpf => ?_
  refine soundJudge.pure (({ p2 := pp.1, pairs := pm.1, ferms := pf.1 } : RnsVal), ({ p2 := pp.2, pairs := pm.2, ferms := pf.2 } : RnsVal)) ?_
  dsimp only [RnsRepresents]
  exact ⟨⟨modEq_ite_of_wordVal_eq hpp.1 ha.1 hb.1, hpm.1, hpf.1⟩,
         ⟨modEq_ite_of_wordVal_eq hpp.2 hb.1 ha.1, hpm.2, hpf.2⟩⟩

theorem muxRnsPair_complete (env : ProverEnvironment K) (sel : Wire) (a b : RnsVal) (va vb : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb) :
    completeJudge env (muxRnsPair sel a b) (fun r =>
      RnsRepresents env.toEnvironment r.1 (if sel.eval env.toEnvironment = 1 then va else vb) ∧
      RnsRepresents env.toEnvironment r.2 (if sel.eval env.toEnvironment = 1 then vb else va)) := by
  unfold muxRnsPair
  refine completeJudge.bind (muxWordPair_complete env sel a.p2 b.p2) fun pp hpp => ?_
  refine completeJudge.bind (pairMuxPair_complete env sel ha.2.1 hb.2.1) fun pm hpm => ?_
  refine completeJudge.bind (fermMuxPair_complete env sel ha.2.2 hb.2.2) fun pf hpf => ?_
  refine completeJudge.pure (({ p2 := pp.1, pairs := pm.1, ferms := pf.1 } : RnsVal), ({ p2 := pp.2, pairs := pm.2, ferms := pf.2 } : RnsVal)) ?_
  dsimp only [RnsRepresents]
  exact ⟨⟨modEq_ite_of_wordVal_eq hpp.1 ha.1 hb.1, hpm.1, hpf.1⟩,
         ⟨modEq_ite_of_wordVal_eq hpp.2 hb.1 ha.1, hpm.2, hpf.2⟩⟩

/-- The parity swap that also exchanges the cached RNS representations. -/
def oddSwapPointsRns (sel : Wire) (p q : MontRnsWire) : Circuit K (MontRnsWire × MontRnsWire) := do
  let a ← muxMont sel (montOfRns p) (montOfRns q)
  let b := (xorWord (xorWord p.1 q.1) a.1,
    xorWord (xorWord p.2.1 q.2.1) a.2.1, p.2.2.1 + q.2.2.1 + a.2.2)
  let (aUR, bUR) ← muxRnsPair sel p.2.2.2.1 q.2.2.2.1
  let (aVR, bVR) ← muxRnsPair sel p.2.2.2.2 q.2.2.2.2
  pure ((a.1, a.2.1, a.2.2, aUR, aVR), (b.1, b.2.1, b.2.2, bUR, bVR))

def oddSwapPointsRnsCostA : ℕ := 509 + 2 * muxRnsWidth
def oddSwapPointsRnsCostC : ℕ := 509 + 2 * muxRnsWidth

theorem oddSwapPointsRns_cost (s : Wire) (p q : MontRnsWire) :
    CostIs (oddSwapPointsRns s p q) ⟨oddSwapPointsRnsCostA, oddSwapPointsRnsCostC⟩ := by
  unfold oddSwapPointsRns oddSwapPointsRnsCostA oddSwapPointsRnsCostC
  refine costIs_eq (CostIs.bind (muxMont_cost s (montOfRns p) (montOfRns q)) fun a =>
    CostIs.bind (muxRnsPair_cost s p.2.2.2.1 q.2.2.2.1) fun pu =>
    CostIs.bind (muxRnsPair_cost s p.2.2.2.2 q.2.2.2.2) fun pv =>
    CostIs.pure _) ?_
  apply count_ext' <;>
    simp only [muxRnsWidth, Count.add_allocations, Count.add_constraints, Count.zero] <;>
    omega

theorem oddSwapPointsRns_elab (s : Wire) (p q : MontRnsWire) :
    ElabSpec (oddSwapPointsRns s p q) oddSwapPointsRnsCostA := by
  unfold oddSwapPointsRns oddSwapPointsRnsCostA
  refine (ElabSpec.bind (muxMont_elab s (montOfRns p) (montOfRns q)) fun a =>
    ElabSpec.bind (muxRnsPair_elab s p.2.2.2.1 q.2.2.2.1) fun pu =>
    ElabSpec.bind (muxRnsPair_elab s p.2.2.2.2 q.2.2.2.2) fun pv =>
    ElabSpec.pure _).eq ?_
  simp only [muxRnsWidth]
  omega

theorem oddSwapPointsRns_checked {aff : Prop} (s : Wire) (p q : MontRnsWire)
    (hs : aff → Affine s) (hp : aff → AffineMR p) (hq : aff → AffineMR q) :
    Checked aff (oddSwapPointsRns s p q) (fun r => AffineMR r.1 ∧ AffineMR r.2) := by
  unfold oddSwapPointsRns
  refine Checked.bind (muxMont_checked s (montOfRns p) (montOfRns q) hs
    (fun h => ⟨(hp h).1, (hp h).2.1, (hp h).2.2.1⟩)
    (fun h => ⟨(hq h).1, (hq h).2.1, (hq h).2.2.1⟩)) fun a ha => ?_
  refine Checked.bind (muxRnsPair_checked s p.2.2.2.1 q.2.2.2.1 hs (fun h => (hp h).2.2.2.1) (fun h => (hq h).2.2.2.1)) fun pu hpu => ?_
  refine Checked.bind (muxRnsPair_checked s p.2.2.2.2 q.2.2.2.2 hs (fun h => (hp h).2.2.2.2) (fun h => (hq h).2.2.2.2)) fun pv hpv => ?_
  refine Checked.pure _ fun h => ?_
  dsimp only
  exact ⟨⟨(ha h).1, (ha h).2.1, (ha h).2.2, (hpu h).1, (hpv h).1⟩,
    ⟨affine_xorWord (affine_xorWord (hp h).1 (hq h).1) (ha h).1,
     affine_xorWord (affine_xorWord (hp h).2.1 (hq h).2.1) (ha h).2.1,
     affine_add (affine_add (hp h).2.2.1 (hq h).2.2.1) (ha h).2.2,
     (hpu h).2, (hpv h).2⟩⟩

theorem oddSwapPointsRns_safe {n : ℕ} (s : Wire) (p q : MontRnsWire)
    (hs : Reads n s) (hp : ReadsMR n p) (hq : ReadsMR n q) :
    Safe n (oddSwapPointsRns s p q) (fun m r => ReadsMR m r.1 ∧ ReadsMR m r.2) := by
  unfold oddSwapPointsRns
  refine Safe.bind (muxMont_safe s (montOfRns p) (montOfRns q) hs
    ⟨hp.1, hp.2.1, hp.2.2.1⟩ ⟨hq.1, hq.2.1, hq.2.2.1⟩) fun _ h1 a ha => ?_
  refine Safe.bind (muxRnsPair_safe s p.2.2.2.1 q.2.2.2.1 (hs.mono h1)
    (rnsReads_mono h1 hp.2.2.2.1) (rnsReads_mono h1 hq.2.2.2.1)) fun _ h2 pu hpu => ?_
  refine Safe.bind (muxRnsPair_safe s p.2.2.2.2 q.2.2.2.2 (hs.mono (le_trans h1 h2))
    (rnsReads_mono (le_trans h1 h2) hp.2.2.2.2) (rnsReads_mono (le_trans h1 h2) hq.2.2.2.2)) fun _ h3 pv hpv => ?_
  refine Safe.pure _ fun _ h4 => ?_
  have h1f : _ ≤ _ := le_trans h2 (le_trans h3 h4)
  have h2f : _ ≤ _ := le_trans h3 h4
  have hnf : n ≤ _ := le_trans h1 (le_trans h2 (le_trans h3 h4))
  dsimp only [ReadsMR]
  exact ⟨⟨readsW_mono ha.1 h1f, readsW_mono ha.2.1 h1f, ha.2.2.mono h1f,
      rnsReads_mono h2f hpu.1, rnsReads_mono h4 hpv.1⟩,
    ⟨reads_xorWord (reads_xorWord (readsW_mono hp.1 hnf) (readsW_mono hq.1 hnf)) (readsW_mono ha.1 h1f),
     reads_xorWord (reads_xorWord (readsW_mono hp.2.1 hnf) (readsW_mono hq.2.1 hnf)) (readsW_mono ha.2.1 h1f),
     Reads.add (Reads.add (hp.2.2.1.mono hnf) (hq.2.2.1.mono hnf)) (ha.2.2.mono h1f),
     rnsReads_mono h2f hpu.2, rnsReads_mono h4 hpv.2⟩⟩






end GF2BatchTileTree
