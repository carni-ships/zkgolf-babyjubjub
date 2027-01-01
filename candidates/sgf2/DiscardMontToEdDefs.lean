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
import Solution.BabyJubJubScalarMulGF2.ConstSkip
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.MontToEdOpt
import Solution.BabyJubJubScalarMulGF2.MontToEdShift2
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace OptOther15

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba254
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.DiscardCarry

attribute [local irreducible] constWord toRns 

/-! ## Quadratic assertion with constant bias `2` for the shifted numerator -/

private theorem count_add_assoc_b2 (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem list_sum_one_b2 (a : ℤ) : ([a] : List ℤ).sum = a := by
  rw [List.sum_cons, List.sum_nil, add_zero]

def assertMulModEqRnsBC254Bias2 (a : Word 254) (bRns cRns : RnsVal) (k : Word 254) : Circuit K Unit := do
  let aR ← toRns a
  let kR ← toRns k
  rnsAssertQuadLinZeroP2 (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 2

def assertMulModEqRnsBC254Bias2Cost : Count :=
  toRnsCost 254 + toRnsCost 254 + rnsAssertQuadLinZeroP2Cost 29 .mul 0 1 q 2

def assertMulModEqRnsBC254Bias2Elab : ℕ :=
  toRnsElab 254 + toRnsElab 254 + rnsAssertQuadLinZeroP2Elab 29 .mul 0 1 q 2

theorem assertMulModEqRnsBC254Bias2_cost (a : Word 254) (bRns cRns : RnsVal) (k : Word 254) :
    CostIs (assertMulModEqRnsBC254Bias2 a bRns cRns k) assertMulModEqRnsBC254Bias2Cost :=
  costIs_eq
    (CostIs.bind (toRns_cost a) fun aR =>
     CostIs.bind (toRns_cost k) fun kR =>
     costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 29 .mul 0 1 q 2)
       (rnsAssertQuadLinZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 2) rfl)
    (by simp only [assertMulModEqRnsBC254Bias2Cost, count_add_assoc_b2])

theorem assertMulModEqRnsBC254Bias2_elab (a : Word 254) (bRns cRns : RnsVal) (k : Word 254) :
    ElabSpec (assertMulModEqRnsBC254Bias2 a bRns cRns k) assertMulModEqRnsBC254Bias2Elab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab a) fun aR =>
     ElabSpec.bind (toRns_elab k) fun kR =>
     ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 29 .mul 0 1 q 2)
       (rnsAssertQuadLinZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 2) rfl)
    (by simp only [assertMulModEqRnsBC254Bias2Elab, Nat.add_assoc])

theorem assertMulModEqRnsBC254Bias2_checked {aff : Prop} (a : Word 254) (bRns cRns : RnsVal) (k : Word 254)
    (ha : aff → GF2Core.AffineW a) (hbR : aff → RnsAffine bRns)
    (hcR : aff → RnsAffine cRns) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertMulModEqRnsBC254Bias2 a bRns cRns k) (fun _ => True) :=
  Checked.bind (toRns_checked ha) fun aR haR =>
  Checked.bind (toRns_checked hk) fun kR hkR =>
  rnsAssertQuadLinZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 2
    (fun h => ⟨haR h, hbR h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp at hx; subst hx; exact hcR h) hkR

theorem assertMulModEqRnsBC254Bias2_safe {m : ℕ} (a : Word 254) (bRns cRns : RnsVal) (k : Word 254)
    (ha : ReadsW m a) (hbR : RnsReads m bRns) (hcR : RnsReads m cRns) (hk : ReadsW m k) :
    Safe m (assertMulModEqRnsBC254Bias2 a bRns cRns k) (fun _ _ => True) :=
  Safe.bind (toRns_safe ha) fun _ hm1 aR haR =>
  Safe.bind (toRns_safe (readsW_mono hk hm1)) fun _ hm2 kR hkR =>
  have h12 : m ≤ _ := le_trans hm1 hm2
  rnsAssertQuadLinZeroP2_safe (pw := 29) (by decide) (by simp [pow2W]) (.mul aR bRns) [] [cRns] kR q 2
    ⟨rnsReads_mono hm2 haR, rnsReads_mono h12 hbR⟩
    (fun _ hx => by simp at hx)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h12 hcR) hkR

private theorem q_lt_49_248_Z_b2 : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := by
  have : q < 49 * 2 ^ 248 := by decide
  exact_mod_cast this

set_option exponentiation.threshold 600 in
private theorem rnsLimitTrunc29_gt_100_b2 : 100 * 2 ^ 502 + 8 < rnsLimitTrunc 29 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

set_option exponentiation.threshold 600 in
private theorem mulModEq_abs_bound29_bias2 {a b c k : ℕ}
    (ha : a < 2 ^ 254) (hb : b < q) (hc : c < 2 ^ 254) (hk : k < 2 ^ 254) :
    2 * |(a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ) + 2| < (rnsLimitTrunc 29 : ℤ) := by
  set E : ℤ := (a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)
  have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (q : ℤ) := by exact_mod_cast hb
  have hcZ : (c : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hc
  have hkZ : (k : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hk
  have hqZ : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := q_lt_49_248_Z_b2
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
  have hupper : E + 2 < 49 * (2 ^ 502 : ℤ) + 2 := by
    dsimp [E]; linarith [hab, hc0, hqk0, hq254]
  have hlower : -(E + 2) < 49 * (2 ^ 502 : ℤ) + (2 ^ 254 : ℤ) + 2 := by
    have h1 : -E ≤ (c : ℤ) + (q : ℤ) * (k : ℤ) := by dsimp [E]; linarith [hab0]
    linarith [hqk, hcZ, hq254]
  have hsmall : (2 : ℤ) ^ 254 < 2 ^ 502 := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide) (by decide)
  have habs : |E + 2| < 50 * (2 ^ 502 : ℤ) + 4 := by
    rw [abs_lt]; constructor
    · linarith [hlower, hsmall]
    · linarith [hupper]
  have h2 : 2 * |E + 2| < 100 * (2 ^ 502 : ℤ) + 8 := by linarith
  have hL : 100 * (2 ^ 502 : ℤ) + 8 < (rnsLimitTrunc 29 : ℤ) := by
    exact_mod_cast rnsLimitTrunc29_gt_100_b2
  linarith

theorem assertMulModEqRnsBC254Bias2_sound (env : Environment K) (a b c : Word 254)
    (bRns cRns : RnsVal) (k : Word 254)
    (hbR : RnsRepresents env bRns (wordVal env b))
    (hcR : RnsRepresents env cRns (wordVal env c))
    (hb : wordVal env b < q) :
    soundJudge env (assertMulModEqRnsBC254Bias2 a bRns cRns k) (fun _ =>
      wordVal env a * wordVal env b + 2 = wordVal env k * q + wordVal env c) := by
  unfold assertMulModEqRnsBC254Bias2
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) a) fun aR haR => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) k) fun kR hkR => ?_
  have habs : 2 * |((wordVal env a : ℤ) * (wordVal env b : ℤ)) + ([] : List ℤ).sum -
      ([(wordVal env c : ℤ)] : List ℤ).sum - (q : ℤ) * (wordVal env k : ℤ) + 2| < (rnsLimitTrunc 29 : ℤ) := by
    simp only [List.sum_nil, list_sum_one_b2, add_zero]
    exact mulModEq_abs_bound29_bias2 (wordVal_lt env a) hb (wordVal_lt env c) (wordVal_lt env k)
  refine soundJudge.weaken (rnsAssertQuadLinZeroP2_sound env (pw := 29) (by decide) (by simp [pow2W])
    (.mul aR bRns) [] [cRns] kR q 2
    ((wordVal env a : ℤ) * (wordVal env b : ℤ)) (wordVal env k : ℤ) [] [(wordVal env c : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR habs)
    fun _ h => ?_
  simp only [List.sum_nil, list_sum_one_b2, add_zero] at h
  have hZ : (wordVal env a : ℤ) * (wordVal env b : ℤ) + 2 = (wordVal env k : ℤ) * (q : ℤ) + (wordVal env c : ℤ) := by
    linarith only [h]
  exact_mod_cast hZ

theorem assertMulModEqRnsBC254Bias2_complete (env : ProverEnvironment K) (a b c : Word 254)
    (bRns cRns : RnsVal) (k : Word 254)
    (hbR : RnsRepresents env.toEnvironment bRns (wordVal env.toEnvironment b))
    (hcR : RnsRepresents env.toEnvironment cRns (wordVal env.toEnvironment c))
    (heq : wordVal env.toEnvironment a * wordVal env.toEnvironment b + 2 =
      wordVal env.toEnvironment k * q + wordVal env.toEnvironment c) :
    completeJudge env (assertMulModEqRnsBC254Bias2 a bRns cRns k) (fun _ => True) := by
  unfold assertMulModEqRnsBC254Bias2
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) a) fun aR haR => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) k) fun kR hkR => ?_
  have hZ : (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ) + 2 =
      (wordVal env.toEnvironment k : ℤ) * (q : ℤ) + (wordVal env.toEnvironment c : ℤ) := by
    exact_mod_cast heq
  exact rnsAssertQuadLinZeroP2_complete env (pw := 29) (by decide) (by simp [pow2W])
    (.mul aR bRns) [] [cRns] kR q 2
    ((wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ))
    (wordVal env.toEnvironment k : ℤ) [] [(wordVal env.toEnvironment c : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR
    (by simp only [List.sum_nil, list_sum_one_b2, add_zero]; linarith only [hZ])


theorem count_eta (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl
theorem one_lt_q : 1 < q := by decide
theorem q_sub_one_lt : q - 1 < q := by have := one_lt_q; omega
theorem one_lt_254 : 1 < 2 ^ 254 := by decide
theorem wordVal_const1 (env : Environment K) : wordVal env (constWord 254 1) = 1 := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt one_lt_254]
theorem wordVal_const0 (env : Environment K) : wordVal env (constWord 254 0) = 0 := by
  rw [wordVal_constWord]; simp

theorem zmod_eq_zero_iff_nat {a : ℕ} (ha : a < q) : (a : Fq) = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha] at h1
    simpa using h1
  · intro h; rw [h]; simp

theorem q_sub_one_fq : ((q - 1 : ℕ) : Fq) = -1 := by
  have hqcast : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  have hqpos : 0 < q := by decide
  have hsum : q - 1 + 1 = q := by omega
  have hcast := congrArg (fun n : ℕ => (n : Fq)) hsum
  rw [Nat.cast_add, Nat.cast_one, hqcast] at hcast
  linear_combination hcast

theorem fq_of_modSubQ_const (env : Environment K) {a r : Word 254} {c : ℕ}
    (ha : wordVal env a < q) (hc : c < q)
    (hr : wordVal env r = if wordVal env a ≥ c then wordVal env a - c else wordVal env a + q - c) :
    (wordVal env r : Fq) = (wordVal env a : Fq) - (c : Fq) := by
  have hq_cast : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  by_cases hge : wordVal env a ≥ c
  · rw [hr, if_pos hge]
    have hge' : c ≤ wordVal env a := hge
    rw [Nat.cast_sub hge']
  · rw [hr, if_neg hge]
    have hle : c ≤ q := le_of_lt hc
    have h1 : wordVal env a + q - c = wordVal env a + (q - c) := by omega
    have hqc : ((q - c : ℕ) : Fq) = - (c : Fq) := by
      have hsum : q - c + c = q := by omega
      have hcast := congrArg (fun n : ℕ => (n : Fq)) hsum
      rw [Nat.cast_add, hq_cast] at hcast
      linear_combination hcast
    rw [h1, Nat.cast_add, hqc]
    ring

def montToEdWithDiscardOptCostA : ℕ :=
  253 + 1 + 254 + muxRnsWidth + 508 + assertMulModEqRnsBC254Elab + 253 +
  OptSelector1.rnsModSubQConstQ1Elab + 254 + muxRnsWidth + 508 + assertMulModEqRnsBC254Bias2Elab + 253 + 254 + 254

def montToEdWithDiscardOptCostC : ℕ :=
  253 + 1 + 254 + muxRnsWidth + 0 + assertMulModEqRnsBC254Cost.constraints + 254 +
  OptSelector1.rnsModSubQConstQ1Cost.constraints + 254 + muxRnsWidth + 0 + assertMulModEqRnsBC254Bias2Cost.constraints + 254 + 254 + 254

def montToEdCircuitWithDiscardOpt (m : MontWire) (uR vR : RnsVal) : Circuit K (Word 254 × Word 254) := do
  let isV0 ← isZeroWordFast m.2.1
  let badV ← orGate m.2.2 isV0
  let denX ← muxWord badV (constWord 254 1) m.2.1
  let denXR ← muxRns badV (constRns 1) vR
  let (xRaw, kx) ← witnessPair508 (divModQIR508 m.1 denX)
  assertMulModEqRnsBC254 xRaw denXR uR kx
  assertLtQ xRaw
  let up ← OptSelector1.rnsModSubQConstQ1 m.1 uR
  let denY ← muxWord m.2.2 (constWord 254 1) up.1
  let denYR ← muxRns m.2.2 (constRns 1) up.2.2
  let (yRaw, ky) ← witnessPair508 (OptOther21.divModQShift2IR508 up.1 denY)
  assertMulModEqRnsBC254Bias2 yRaw denYR up.2.2 ky
  assertLtQ yRaw
  let xOut ← muxWord m.2.2 (constWord 254 0) xRaw
  let yOut ← muxWord m.2.2 (constWord 254 1) yRaw
  pure (xOut, yOut)

theorem montToEdCircuitWithDiscardOpt_cost (m : MontWire) (uR vR : RnsVal) :
    CostIs (montToEdCircuitWithDiscardOpt m uR vR) ⟨montToEdWithDiscardOptCostA, montToEdWithDiscardOptCostC⟩ :=
  costIs_eq
    (CostIs.bind (isZeroWordFast_cost m.2.1) fun isV0 =>
     CostIs.bind (orGate_cost m.2.2 isV0) fun badV =>
     CostIs.bind (muxWord_cost badV _ m.2.1) fun denX =>
     CostIs.bind (muxRns_cost badV (constRns 1) vR) fun denXR =>
     CostIs.bind (witnessPair508_cost _) fun px =>
     CostIs.bind (assertMulModEqRnsBC254_cost px.1 denXR uR px.2) fun _ =>
     CostIs.bind (assertLtQ_cost px.1) fun _ =>
     CostIs.bind (OptSelector1.rnsModSubQConstQ1_cost m.1 uR) fun up =>
     CostIs.bind (muxWord_cost m.2.2 _ up.1) fun denY =>
     CostIs.bind (muxRns_cost m.2.2 (constRns 1) up.2.2) fun denYR =>
     CostIs.bind (witnessPair508_cost _) fun py =>
     CostIs.bind (assertMulModEqRnsBC254Bias2_cost py.1 denYR up.2.2 py.2) fun _ =>
     CostIs.bind (assertLtQ_cost py.1) fun _ =>
     CostIs.bind (muxWord_cost m.2.2 _ px.1) fun _ =>
     CostIs.bind (muxWord_cost m.2.2 _ py.1) fun _ =>
     CostIs.pure _)
    (by
      rw [count_eta OptSelector1.rnsModSubQConstQ1Cost, count_eta assertMulModEqRnsBC254Cost,
        count_eta assertMulModEqRnsBC254Bias2Cost]
      simp only [montToEdWithDiscardOptCostA, montToEdWithDiscardOptCostC, count_add_mk, Count.zero,
        OptSelector1.rnsModSubQConstQ1Elab, assertMulModEqRnsBC254Elab, assertMulModEqRnsBC254Bias2Elab]
      congr 1 <;> linarith)

theorem montToEdCircuitWithDiscardOpt_elab (m : MontWire) (uR vR : RnsVal) :
    ElabSpec (montToEdCircuitWithDiscardOpt m uR vR) montToEdWithDiscardOptCostA :=
  ElabSpec.eq
    (ElabSpec.bind (isZeroWordFast_elab m.2.1) fun isV0 =>
     ElabSpec.bind (orGate_elab m.2.2 isV0) fun badV =>
     ElabSpec.bind (muxWord_elab badV _ m.2.1) fun denX =>
     ElabSpec.bind (muxRns_elab badV (constRns 1) vR) fun denXR =>
     ElabSpec.bind (witnessPair508_elab _) fun px =>
     ElabSpec.bind (assertMulModEqRnsBC254_elab px.1 denXR uR px.2) fun _ =>
     ElabSpec.bind (assertLtQ_elab px.1) fun _ =>
     ElabSpec.bind (OptSelector1.rnsModSubQConstQ1_elab m.1 uR) fun up =>
     ElabSpec.bind (muxWord_elab m.2.2 _ up.1) fun denY =>
     ElabSpec.bind (muxRns_elab m.2.2 (constRns 1) up.2.2) fun denYR =>
     ElabSpec.bind (witnessPair508_elab _) fun py =>
     ElabSpec.bind (assertMulModEqRnsBC254Bias2_elab py.1 denYR up.2.2 py.2) fun _ =>
     ElabSpec.bind (assertLtQ_elab py.1) fun _ =>
     ElabSpec.bind (muxWord_elab m.2.2 _ px.1) fun _ =>
     ElabSpec.bind (muxWord_elab m.2.2 _ py.1) fun _ =>
     ElabSpec.pure _)
    (by simp only [montToEdWithDiscardOptCostA]; omega)

theorem montToEdCircuitWithDiscardOpt_checked {aff : Prop} (m : MontWire) (uR vR : RnsVal)
    (hm : aff → AffineM m) (huR : aff → RnsAffine uR) (hvR : aff → RnsAffine vR) :
    Checked aff (montToEdCircuitWithDiscardOpt m uR vR) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (isZeroWordFast_checked m.2.1 (fun h => (hm h).2.1)) fun isV0 hisV0 =>
  Checked.bind (orGate_checked m.2.2 isV0 (fun h => (hm h).2.2) hisV0) fun badV hbadV =>
  Checked.bind (muxWord_checked badV _ m.2.1 hbadV (fun _ => affine_constWord 254 1) (fun h => (hm h).2.1)) fun denX hdenX =>
  Checked.bind (muxRns_checked badV (constRns 1) vR hbadV (fun _ => constRns_affine 1) hvR) fun denXR hdenXR =>
  Checked.bind (witnessPair508_checked _ (isIR_divModQIR508 m.1 denX)) fun px hpx =>
  Checked.bind (assertMulModEqRnsBC254_checked px.1 denXR uR px.2 (fun h => (hpx h).1) hdenXR huR (fun h => (hpx h).2)) fun _ _ =>
  Checked.bind (assertLtQ_checked px.1 (fun h => (hpx h).1)) fun _ _ =>
  Checked.bind (OptSelector1.rnsModSubQConstQ1_checked m.1 uR (fun h => (hm h).1) huR) fun up hup =>
  Checked.bind (muxWord_checked m.2.2 _ up.1 (fun h => (hm h).2.2) (fun _ => affine_constWord 254 1) (fun h => (hup h).1)) fun denY hdenY =>
  Checked.bind (muxRns_checked m.2.2 (constRns 1) up.2.2 (fun h => (hm h).2.2) (fun _ => constRns_affine 1) (fun h => (hup h).2.2)) fun denYR hdenYR =>
  Checked.bind (witnessPair508_checked _ (OptOther21.isIR_divModQShift2IR508 up.1 denY)) fun py hpy =>
  Checked.bind (assertMulModEqRnsBC254Bias2_checked py.1 denYR up.2.2 py.2 (fun h => (hpy h).1) hdenYR (fun h => (hup h).2.2) (fun h => (hpy h).2)) fun _ _ =>
  Checked.bind (assertLtQ_checked py.1 (fun h => (hpy h).1)) fun _ _ =>
  Checked.bind (muxWord_checked m.2.2 _ px.1 (fun h => (hm h).2.2) (fun _ => affine_constWord 254 0) (fun h => (hpx h).1)) fun xOut hxOut =>
  Checked.bind (muxWord_checked m.2.2 _ py.1 (fun h => (hm h).2.2) (fun _ => affine_constWord 254 1) (fun h => (hpy h).1)) fun yOut hyOut =>
  Checked.pure (xOut, yOut) fun h => ⟨hxOut h, hyOut h⟩

theorem montToEdCircuitWithDiscardOpt_safe {k : ℕ} (m : MontWire) (uR vR : RnsVal)
    (hm : ReadsM k m) (huR : RnsReads k uR) (hvR : RnsReads k vR) :
    Safe k (montToEdCircuitWithDiscardOpt m uR vR) (fun k' r => ReadsW k' r.1 ∧ ReadsW k' r.2) := by
  refine Safe.bind (isZeroWordFast_safe m.2.1 hm.2.1) fun m1 h1 isV0 hisV0 => ?_
  refine Safe.bind (orGate_safe m.2.2 isV0 (hm.2.2.mono h1) hisV0) fun m2 h2 badV hbadV => ?_
  refine Safe.bind (muxWord_safe badV _ m.2.1 hbadV (reads_constWord m2 254 1) (hm.2.1.mono (by omega))) fun m3 h3 denX hdenX => ?_
  refine Safe.bind (muxRns_safe badV (constRns 1) vR (hbadV.mono h3) (constRns_reads m3 1) (rnsReads_mono (by omega) hvR)) fun m4 h4 denXR hdenXR => ?_
  refine Safe.bind (witnessPair508_safe (divModQIR508 m.1 denX) (fun _ hk _ _ hag =>
    eval_divModQIR508_congr m.1 denX
      (fun i hi => (hm.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hdenX i hi).mono (by omega) _ _ hag))) fun m5 h5 px hpx => ?_
  refine Safe.bind (assertMulModEqRnsBC254_safe px.1 denXR uR px.2
    (hpx.1.mono (by omega)) (rnsReads_mono (by omega) hdenXR) (rnsReads_mono (by omega) huR) (hpx.2.mono (by omega))) fun m6 h6 _ _ => ?_
  refine Safe.bind (assertLtQ_safe px.1 (hpx.1.mono (by omega))) fun m7 h7 _ _ => ?_
  refine Safe.bind (OptSelector1.rnsModSubQConstQ1_safe m.1 uR (hm.1.mono (by omega)) (rnsReads_mono (by omega) huR)) fun m8 h8 up hup => ?_
  refine Safe.bind (muxWord_safe m.2.2 _ up.1 (hm.2.2.mono (by omega)) (reads_constWord m8 254 1) (hup.1.mono (by omega))) fun m9 h9 denY hdenY => ?_
  refine Safe.bind (muxRns_safe m.2.2 (constRns 1) up.2.2 (hm.2.2.mono (by omega)) (constRns_reads m9 1) (rnsReads_mono (by omega) hup.2.2)) fun m10 h10 denYR hdenYR => ?_
  refine Safe.bind (witnessPair508_safe (OptOther21.divModQShift2IR508 up.1 denY) (fun _ hk _ _ hag =>
    OptOther21.eval_divModQShift2IR508_congr up.1 denY
      (fun i hi => (hup.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hdenY i hi).mono (by omega) _ _ hag))) fun m11 h11 py hpy => ?_
  refine Safe.bind (assertMulModEqRnsBC254Bias2_safe py.1 denYR up.2.2 py.2
    (hpy.1.mono (by omega)) (rnsReads_mono (by omega) hdenYR) (rnsReads_mono (by omega) hup.2.2) (hpy.2.mono (by omega))) fun m12 h12 _ _ => ?_
  refine Safe.bind (assertLtQ_safe py.1 (hpy.1.mono (by omega))) fun m13 h13 _ _ => ?_
  refine Safe.bind (muxWord_safe m.2.2 _ px.1 (hm.2.2.mono (by omega)) (reads_constWord m13 254 0) (hpx.1.mono (by omega))) fun m14 h14 xOut hxOut => ?_
  refine Safe.bind (muxWord_safe m.2.2 _ py.1 (hm.2.2.mono (by omega)) (reads_constWord m14 254 1) (hpy.1.mono (by omega))) fun m15 h15 yOut hyOut => ?_
  exact Safe.pure (xOut, yOut) fun m16 h16 => ⟨hxOut.mono (by omega), hyOut.mono (by omega)⟩
