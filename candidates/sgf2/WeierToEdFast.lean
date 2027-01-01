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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.DiscardCarry
import Solution.BabyJubJubScalarMulGF2.DiscardCarrySound
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.WeierCurve

namespace OptOther12

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Signed5Recode
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd
open Solution.BabyJubJubScalarMulGF2.WeierTable17
open Solution.BabyJubJubScalarMulGF2.DiscardCarry

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem count_eta (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl

private theorem q_lt_254' : q < 2 ^ 254 := by decide

private theorem A3_lt_254 : A3_nat < 2 ^ 254 := lt_trans A3_nat_lt_q q_lt_254'

private theorem wordVal_const_A3 (env : Environment K) :
    wordVal env (constWord 254 A3_nat) = A3_nat := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt A3_lt_254]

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
  have hb : wordVal env (constWord 254 c) < q := by rw [wordVal_constWord, Nat.mod_eq_of_lt (lt_trans hc q_lt_254')]; exact hc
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
    rw [wordVal_constWord, Nat.mod_eq_of_lt (lt_trans hc q_lt_254')]; exact hc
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

private theorem A3_mod' : A3_nat % 2 ^ 254 = A3_nat := Nat.mod_eq_of_lt A3_lt_254

private theorem modSubQ_A3_fq' (env : Environment K) {a b uM : Word 254}
    (ha : wordVal env a < q) (hb : wordVal env b = A3_nat)
    (hspec : wordVal env uM = if wordVal env a ≥ wordVal env b then wordVal env a - wordVal env b
      else wordVal env a + q - wordVal env b) :
    (wordVal env uM : Fq) = (wordVal env a : Fq) - A3 := by
  have hq_cast : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  by_cases hge : wordVal env a ≥ wordVal env b
  · rw [hspec, if_pos hge, hb]
    have hge' : A3_nat ≤ wordVal env a := by omega
    rw [Nat.cast_sub hge']; rfl
  · rw [hspec, if_neg hge, hb]
    have hge' : A3_nat ≤ wordVal env a + q := by have := A3_nat_lt_q; omega
    rw [Nat.cast_sub hge', Nat.cast_add, hq_cast, _root_.add_zero]; rfl



























end OptOther12
