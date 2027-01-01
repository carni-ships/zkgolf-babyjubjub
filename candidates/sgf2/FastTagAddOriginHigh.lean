import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FastConstAssertHigh
import Solution.BabyJubJubScalarMulGF2.FastConstSub
import Solution.BabyJubJubScalarMulGF2.FastConstSubOpt
import Solution.BabyJubJubScalarMulGF2.FastFiniteAddHigh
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
import Solution.BabyJubJubScalarMulGF2.TagAddPreHigh
import Solution.BabyJubJubScalarMulGF2.TagGridFastAdd
import Solution.BabyJubJubScalarMulGF2.TagOrigin
namespace GF2BatchTileTree
open GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsOps GF2RnsExtra GF2RnsMod Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep Solution.BabyJubJubScalarMulGF2.WeierRnsStep Solution.BabyJubJubScalarMulGF2.WeierCurve Solution.BabyJubJubScalarMulGF2.Short
open Solution.BabyJubJubScalarMulGF2.MontComplete Solution.BabyJubJubScalarMulGF2.MontCurve Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.LowWordTwentyNine Solution.BabyJubJubScalarMulGF2.GF2Witgen Solution.BabyJubJubScalarMulGF2.GF2WitgenRns Solution.BabyJubJubScalarMulGF2.WeierWitgen Solution.BabyJubJubScalarMulGF2.GF2RnsNaf Solution.BabyJubJubScalarMulGF2.GF2RnsKara Solution.BabyJubJubScalarMulGF2.WeierRnsAdd
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private theorem pow2W_le_254 : pow2W ≤ 254 := by simp [pow2W]
private theorem pow2W_le_255 : pow2W ≤ 255 := by simp [pow2W]
private theorem pow2W_le_256 : pow2W ≤ 256 := by simp [pow2W]
private theorem list_sum_one (a : ℤ) : ([a] : List ℤ).sum = a := by simp [List.sum_cons]
private theorem assoc (a b c : Count) : (a + b) + c = a + (b + c) := by cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

theorem tagOrigin_x : tagOrigin.1 = tagUWord := rfl
theorem tagOrigin_y : tagOrigin.2.1 = tagVWord := rfl
theorem tagOrigin_xR : tagOrigin.2.2.2.1 = constRns tagUVal := rfl
theorem tagOrigin_yR : tagOrigin.2.2.2.2 = constRns tagVVal := rfl

attribute [local irreducible] tagUVal tagVVal tagUWord tagVWord tagOrigin



theorem rnsSubRightConst_tagV_cost (a : RnsVal) :
    CostIs (rnsSubRightConst tagVVal a) ⟨848, 848⟩ :=
  rnsSubRightConst_cost tagVVal
    (fun w hw => evalFermRows_sub_tagV_cost w (Or.inl hw))
    (fun w hw => evalFermRows_sub_tagV_cost w (Or.inr hw)) a
theorem rnsSubRightConst_tagV_elab (a : RnsVal) :
    ElabSpec (rnsSubRightConst tagVVal a) 848 :=
  rnsSubRightConst_elab tagVVal
    (fun w hw => evalFermRows_sub_tagV_elab w (Or.inl hw))
    (fun w hw => evalFermRows_sub_tagV_elab w (Or.inr hw)) a
theorem rnsSubRightConst_tagU_cost (a : RnsVal) :
    CostIs (rnsSubRightConstOpt tagUVal a) ⟨548, 548⟩ :=
  rnsSubRightConstOpt_tagU_cost a
theorem rnsSubRightConst_tagU_elab (a : RnsVal) :
    ElabSpec (rnsSubRightConstOpt tagUVal a) 548 :=
  rnsSubRightConstOpt_tagU_elab a

def tagAddPreHighOriginBias : ℤ := (dblBiasQ : ℤ) + (tagVVal : ℤ)

def tagAddPreHighOrigin (qm : MontWire) (u2R v2R : RnsVal) : Circuit K MontRnsWire := do
  let denSafeR ← rnsSubRightConstOpt tagUVal u2R
  let (lam, klam) ← witnessPair510 (weierAddLamIR tagUWord tagVWord qm.1 qm.2.1 0 0)
  let lamR ← toRns lam
  let klamR ← fastToRns klam
  rnsAssertQuadLinZeroP2 (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [v2R] klamR q tagAddPreHighOriginBias
  let (u3, u3R) ← highX3Origin lam qm.1 lamR u2R
  let (v3, v3R) ← montY3StepRnsSubRetOrigin lam u3 lamR u3R
  pure (u3, v3, 0, u3R, v3R)

def tagAddPreHighOriginCost : Count :=
  (⟨548, 548⟩ : Count) +
  ⟨510, 0⟩ + toRnsCost 254 + fastToRnsCost 256 +
  rnsAssertQuadLinZeroP2Cost 32 .mul 0 1 q tagAddPreHighOriginBias +
  highX3OriginCost + montY3StepRnsSubRetOriginCost

def tagAddPreHighOriginElab : ℕ :=
  548 + 510 + toRnsElab 254 + fastToRnsElab 256 +
  rnsAssertQuadLinZeroP2Elab 32 .mul 0 1 q tagAddPreHighOriginBias +
  highX3OriginElab + montY3StepRnsSubRetOriginElab


theorem tagAddPreHighOrigin_cost (qm : MontWire) (u2R v2R : RnsVal) :
    CostIs (tagAddPreHighOrigin qm u2R v2R) tagAddPreHighOriginCost := by
  unfold tagAddPreHighOrigin tagAddPreHighOriginCost
  refine costIs_eq (CostIs.bind (rnsSubRightConst_tagU_cost u2R) fun denSafeR =>
    CostIs.bind (witnessPair510_cost _) fun plam =>
    CostIs.bind (toRns_cost plam.1) fun lamR =>
    CostIs.bind (fastToRns_cost plam.2) fun klamR =>
    CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 32 .mul 0 1 q tagAddPreHighOriginBias) (rnsAssertQuadLinZeroP2_cost (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [v2R] klamR q tagAddPreHighOriginBias) rfl) fun _ =>
    CostIs.bind (highX3Origin_cost plam.1 qm.1 lamR u2R) fun pu3 =>
    CostIs.bind (montY3StepRnsSubRetOrigin_cost plam.1 pu3.1 lamR pu3.2) fun pv3 =>
    CostIs.pure _) ?_
  simp only [assoc, count_add_zero]

theorem tagAddPreHighOrigin_elab (qm : MontWire) (u2R v2R : RnsVal) :
    ElabSpec (tagAddPreHighOrigin qm u2R v2R) tagAddPreHighOriginElab := by
  unfold tagAddPreHighOrigin tagAddPreHighOriginElab
  exact (ElabSpec.bind (rnsSubRightConst_tagU_elab u2R) fun denSafeR =>
    ElabSpec.bind (witnessPair510_elab _) fun plam =>
    ElabSpec.bind (toRns_elab plam.1) fun lamR =>
    ElabSpec.bind (fastToRns_elab plam.2) fun klamR =>
    ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 32 .mul 0 1 q tagAddPreHighOriginBias) (rnsAssertQuadLinZeroP2_elab (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [v2R] klamR q tagAddPreHighOriginBias) rfl) fun _ =>
    ElabSpec.bind (highX3Origin_elab plam.1 qm.1 lamR u2R) fun pu3 =>
    ElabSpec.bind (montY3StepRnsSubRetOrigin_elab plam.1 pu3.1 lamR pu3.2) fun pv3 =>
    ElabSpec.pure _).eq (by dsimp only [tagAddPreHighOriginElab, tagAddPreHighOriginCost, highX3OriginElab, highX3OriginCost, montY3StepRnsSubRetOriginElab, montY3StepRnsSubRetOriginCost]; rfl)

theorem tagAddPreHighOrigin_checked {aff : Prop} (qm : MontWire) (u2R v2R : RnsVal)
    (hq : aff → AffineM qm) (hu2R : aff → RnsAffine u2R) (hv2R : aff → RnsAffine v2R) :
    Checked aff (tagAddPreHighOrigin qm u2R v2R) AffineMR := by
  unfold tagAddPreHighOrigin
  refine Checked.bind (rnsSubRightConstOpt_checked tagUVal hu2R) fun denSafeR hdenSafeR =>
  Checked.bind (witnessPair510_checked _ (isIR_weierAddLamIR tagUWord tagVWord qm.1 qm.2.1 0 0)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (fastToRns_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [v2R] klamR q tagAddPreHighOriginBias
    (fun h => ⟨hlamR h, hdenSafeR h⟩)
    (fun h x hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_singleton] at hx; subst x; exact hv2R h)
    hklamR) fun _ _ =>
  Checked.bind (highX3Origin_checked plam.1 qm.1 lamR u2R
    (fun h => (hplam h).1) hlamR hu2R) fun pu3 hpu3 =>
  Checked.bind (montY3StepRnsSubRetOrigin_checked plam.1 pu3.1 lamR pu3.2 hlamR (fun h => (hpu3 h).2)) fun pv3 hpv3 =>
  Checked.pure (pu3.1, pv3.1, 0, pu3.2, pv3.2) fun h =>
    ⟨(hpu3 h).1, (hpv3 h).1, affine_const 0, (hpu3 h).2, (hpv3 h).2⟩

theorem tagAddPreHighOrigin_safe {k : ℕ} (qm : MontWire) (u2R v2R : RnsVal)
    (hq : ReadsM k qm) (hu2R : RnsReads k u2R) (hv2R : RnsReads k v2R) :
    Safe k (tagAddPreHighOrigin qm u2R v2R) ReadsMR := by
  unfold tagAddPreHighOrigin
  refine Safe.bind (rnsSubRightConstOpt_safe tagUVal hu2R) fun _ h2 denSafeR hdenSafeR => ?_
  have hq2 := readsM_mono hq h2
  have hu2 := rnsReads_mono h2 hu2R
  have hv2 := rnsReads_mono h2 hv2R
  refine Safe.bind (witnessPair510_safe (weierAddLamIR tagUWord tagVWord qm.1 qm.2.1 0 0) (fun k' hk _ _ hag =>
    eval_weierAddLamIR_congr tagUWord tagVWord qm.1 qm.2.1 0 0
      (fun i hi => ((reads_tagUWord k) i hi).mono (le_trans h2 hk) _ _ hag)
      (fun i hi => ((reads_tagVWord k) i hi).mono (le_trans h2 hk) _ _ hag)
      (fun i hi => (hq2.1 i hi).mono hk _ _ hag)
      (fun i hi => (hq2.2.1 i hi).mono hk _ _ hag)
      ((Reads.const k 0).mono (le_trans h2 hk) _ _ hag)
      ((Reads.const k 0).mono (le_trans h2 hk) _ _ hag))) fun _ h3 plam hplam => ?_
  have hq3 := readsM_mono hq2 h3
  have hu3 := rnsReads_mono h3 hu2
  have hv3 := rnsReads_mono h3 hv2
  have hden3 := rnsReads_mono h3 hdenSafeR
  refine Safe.bind (toRns_safe hplam.1) fun _ h4 lamR hlamR => ?_
  refine Safe.bind (fastToRns_safe (readsW_mono hplam.2 h4)) fun _ h5 klamR hklamR => ?_
  have hq5 := readsM_mono hq3 (le_trans h4 h5)
  have hu5 := rnsReads_mono (le_trans h4 h5) hu3
  have hv5 := rnsReads_mono (le_trans h4 h5) hv3
  have hden5 := rnsReads_mono (le_trans h4 h5) hden3
  have hlamR5 := rnsReads_mono h5 hlamR
  have hklamR5 := hklamR
  have hplam5 := readsW_mono (readsW_mono hplam.1 h4) h5
  refine Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [v2R] klamR q tagAddPreHighOriginBias
    ⟨hlamR5, hden5⟩
    (fun x hx => by simp at hx)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst x; exact hv5)
    hklamR5) fun _ h6 _ _ => ?_
  have hq6 := readsM_mono hq5 h6
  have hu6 := rnsReads_mono h6 hu5
  have hlamR6 := rnsReads_mono h6 hlamR5
  have hplam6 := readsW_mono hplam5 h6
  refine Safe.bind (highX3Origin_safe plam.1 qm.1 lamR u2R
    hplam6 hq6.1 hlamR6 hu6) fun _ h7 pu3 hpu3 => ?_
  have hu3_7 := hpu3.1
  have hu3R_7 := hpu3.2
  have hlamR7 := rnsReads_mono h7 hlamR6
  refine Safe.bind (montY3StepRnsSubRetOrigin_safe plam.1 pu3.1 lamR pu3.2
    (readsW_mono hplam6 h7) hu3_7 hlamR7 hu3R_7) fun _ h8 pv3 hpv3 => ?_
  exact Safe.pure (pu3.1, pv3.1, 0, pu3.2, pv3.2) fun _ hk =>
    ⟨readsW_mono (readsW_mono hpu3.1 h8) hk, readsW_mono hpv3.1 hk, Reads.const _ 0,
      rnsReads_mono hk (rnsReads_mono h8 hpu3.2), rnsReads_mono hk hpv3.2⟩

private theorem rnsLimit_gt_Z : (13 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ) := by
  exact_mod_cast rnsLimit_gt

private theorem q_lt_2_254_Z : (q : ℤ) < (2 ^ 254 : ℤ) := by
  exact_mod_cast q_lt_2_254

private theorem q_lt_49_248_Z : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := by
  have : q < 49 * 2 ^ 248 := by decide
  exact_mod_cast this

private theorem q_mul_word255_lt {k : ℕ} (hk : k < 2 ^ 255) :
    (q : ℤ) * (k : ℤ) < 2 * (2 ^ 508 : ℤ) := by
  have hqZ : (q : ℤ) < (2 ^ 254 : ℤ) := q_lt_2_254_Z
  have hkZ : (k : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk
  calc (q : ℤ) * (k : ℤ)
      ≤ (q : ℤ) * (2 ^ 255 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hkZ) (Nat.cast_nonneg q)
    _ < (2 ^ 254 : ℤ) * (2 ^ 255 : ℤ) := mul_lt_mul_of_pos_right hqZ (by positivity)
    _ = 2 * (2 ^ 508 : ℤ) := by
        rw [← pow_add, show 254 + 255 = 508 + 1 by decide, pow_succ, mul_comm]

private theorem q_mul_word257_lt {k : ℕ} (hk : k < 2 ^ 257) :
    8 * ((q : ℤ) * (k : ℤ)) < 49 * (2 ^ 508 : ℤ) := by
  have hqZ : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := q_lt_49_248_Z
  have hkZ : (k : ℤ) < (2 ^ 257 : ℤ) := by exact_mod_cast hk
  have hmul : (q : ℤ) * (k : ℤ) < 49 * (2 ^ 505 : ℤ) :=
    calc (q : ℤ) * (k : ℤ)
        ≤ (q : ℤ) * (2 ^ 257 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hkZ) (Nat.cast_nonneg q)
      _ < (49 * (2 ^ 248 : ℤ)) * (2 ^ 257 : ℤ) := mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 49 * (2 ^ 505 : ℤ) := by rw [mul_assoc, ← pow_add]
  have h508 : (2 ^ 508 : ℤ) = 8 * (2 ^ 505 : ℤ) := by
    rw [show (508 : ℕ) = 3 + 505 by decide, pow_add, show (2 ^ 3 : ℤ) = 8 by decide]
  rw [h508]; linarith

private theorem mul_word254_lt {a b : ℕ} (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) :
    (a : ℤ) * (b : ℤ) < (2 ^ 508 : ℤ) := by
  have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hb
  calc (a : ℤ) * (b : ℤ)
      ≤ (a : ℤ) * (2 ^ 254 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hbZ) (Nat.cast_nonneg a)
    _ < (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) := mul_lt_mul_of_pos_right haZ (by positivity)
    _ = (2 ^ (254 + 254) : ℤ) := (pow_add (2 : ℤ) 254 254).symm

private theorem mul_word254_two254_lt {a : ℕ} (ha : a < 2 ^ 254) {d : ℤ}
    (hd : |d| < 2 * (2 ^ 254 : ℤ)) :
    |(a : ℤ) * d| < 2 * (2 ^ 508 : ℤ) := by
  have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
  have ha0 : 0 ≤ (a : ℤ) := Nat.cast_nonneg a
  rw [abs_mul, abs_of_nonneg ha0]
  calc (a : ℤ) * |d|
      ≤ (a : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_le_mul_of_nonneg_left (le_of_lt hd) ha0
    _ < (2 ^ 254 : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_lt_mul_of_pos_right haZ (by positivity)
    _ = 2 * (2 ^ 508 : ℤ) := by
        rw [mul_left_comm, ← pow_add, show 254 + 254 = 508 by decide]


private theorem rnsLimitTrunc32_gt_add_Z : (1065 * 2 ^ 508 : ℤ) < 100 * (rnsLimitTrunc 32 : ℤ) := by
  exact_mod_cast rnsLimitTrunc32_gt_add

private theorem dblBiasQ_gt_171_100 : 171 * 2 ^ 508 < 100 * dblBiasQ := by
  unfold dblBiasQ dblBiasK montANat q; decide

private theorem dblBiasQ_lt_172_100 : 100 * dblBiasQ < 172 * 2 ^ 508 := by
  unfold dblBiasQ dblBiasK montANat q; decide

private theorem q_mul_2_256_lt_303_add : 100 * (q * 2 ^ 256) < 303 * 2 ^ 508 := by
  unfold q; decide

private theorem lin_addLam28 {lden num kq dbias B L : ℤ}
    (hlden : |lden| < 2 * B) (hnum0 : -B < num) (hnum1 : num < 2 * B)
    (hkq0 : 0 ≤ kq) (hkq : 100 * kq < 303 * B)
    (hdb_lo : 171 * B < 100 * dbias) (hdb_hi : 100 * dbias < 172 * B)
    (hlcm : 1065 * B < 100 * L) :
    2 * |lden - num - kq + dbias| < L := by
  have hl1 : -(2 * B) < lden := (abs_lt.mp hlden).1
  have hl2 : lden < 2 * B := (abs_lt.mp hlden).2
  rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_lt]
  constructor <;> linarith

private theorem addLam_abs_bound (lam klam : ℕ) (denZ numZ : ℤ)
    (hlam : lam < 2 ^ 254) (hklam : klam < 2 ^ 256)
    (hden : |denZ| < 2 * (2 ^ 254 : ℤ))
    (hnum0 : -(2 ^ 508 : ℤ) < numZ) (hnum1 : numZ < 2 * (2 ^ 508 : ℤ)) :
    2 * |((lam : ℤ) * denZ) - numZ - (q : ℤ) * (klam : ℤ) + (dblBiasQ : ℤ)| < (rnsLimitTrunc 32 : ℤ) := by
  have hkq : (100 : ℤ) * ((q : ℤ) * (klam : ℤ)) < 303 * (2 ^ 508 : ℤ) := by
    have hkZ : (klam : ℤ) < (2 ^ 256 : ℤ) := by exact_mod_cast hklam
    have hmul : (q : ℤ) * (klam : ℤ) < (q : ℤ) * (2 ^ 256 : ℤ) :=
      mul_lt_mul_of_pos_left hkZ (by exact_mod_cast q_pos)
    have hq303 : (100 : ℤ) * ((q : ℤ) * (2 ^ 256 : ℤ)) < 303 * (2 ^ 508 : ℤ) := by
      exact_mod_cast q_mul_2_256_lt_303_add
    linarith
  exact lin_addLam28 (mul_word254_two254_lt hlam hden) hnum0 hnum1 (by positivity) hkq
    (by exact_mod_cast dblBiasQ_gt_171_100) (by exact_mod_cast dblBiasQ_lt_172_100) rnsLimitTrunc32_gt_add_Z



private theorem addLam_fq_of_Z (lam klam : ℕ) (denZ numZ : ℤ)
    (h : (lam : ℤ) * denZ - numZ - (q : ℤ) * (klam : ℤ) + (dblBiasQ : ℤ) = 0) :
    (denZ : Fq) * (lam : Fq) = (numZ : Fq) := by
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have hdb0 : ((dblBiasQ : ℤ) : Fq) = 0 := by exact_mod_cast dblBiasQ_cast_zero
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    hq0, hdb0, zero_mul, sub_zero, add_zero] at hc
  linear_combination hc


private theorem tagAdd_spec {P Q : Point} {wp wq : MontRep} {lam x3 y3 : Fq}
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRepValid P wp) (hq : WeierRepValid Q wq)
    (hi : wp.isInf = false) (hj : wq.isInf = false) (hne : wp.u ≠ wq.u)
    (hlam : (wq.u - wp.u) * lam = wq.v - wp.v)
    (hx3 : x3 = lam ^ 2 - wp.u - wq.u) (hy3 : y3 = lam * (wp.u - x3) - wp.v) :
    WeierRepValid (add P Q) ⟨x3, y3, false⟩ := by
  have h := weierAddComplete_spec hP hQ hp hq (lam := lam)
    (by simp [hi, hj, hne, hlam]) hx3 hy3
  simpa [hi, hj, hne] using h

theorem tagAddPreHighOrigin_sound (env : Environment K) (P Q : Point) (qm : MontWire)
    (u2R v2R : RnsVal)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValidNoLtX env P tagOrigin) (hq : WeierWireValid env Q qm)
    (hu2R : RnsRepresents env u2R (wordVal env qm.1 : ℤ))
    (hv2R : RnsRepresents env v2R (wordVal env qm.2.1 : ℤ))
    (hi : (montRepOfEnv env (project tagOrigin)).isInf = false)
    (hj : (montRepOfEnv env qm).isInf = false)
    (hne : (montRepOfEnv env (project tagOrigin)).u ≠ (montRepOfEnv env qm).u) :
    soundJudge env (tagAddPreHighOrigin qm u2R v2R) (fun r => WeierRnsWireValidNoLtX env (add P Q) r) :=
  soundJudge.bind (rnsSubRightConstOpt_tagU_sound env u2R (wordVal env qm.1) hu2R) fun denSafeR hdenSafeR =>
  soundJudge.bind (witnessPair510_sound env _) fun plam _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 plam.1) fun lamR hlamR =>
  soundJudge.bind (fastToRns_sound env pow2W_le_256 plam.2) fun klamR hklamR => by
    let numZ : ℤ := (wordVal env qm.2.1 : ℤ) - (wordVal env tagVWord : ℤ)
    let denZ : ℤ := (wordVal env qm.1 : ℤ) - (wordVal env tagUWord : ℤ)
    have hden_rep : RnsRepresents env denSafeR denZ := by
      change RnsRepresents env denSafeR ((wordVal env qm.1 : ℤ) - (wordVal env tagUWord : ℤ))
      rw [tagUWord_val]
      exact hdenSafeR
    have hden_abs : |denZ| < 2 * (2 ^ 254 : ℤ) := by
      have hp1 := wordVal_lt env tagUWord
      have hq1 := wordVal_lt env qm.1
      rw [abs_lt]
      dsimp only [denZ]
      constructor <;> omega
    have hnum_bounds : -(2 ^ 508 : ℤ) < numZ ∧ numZ < 2 * (2 ^ 508 : ℤ) := by
      have hp2 := wordVal_lt env tagVWord
      have hq2 := wordVal_lt env qm.2.1
      dsimp only [numZ]
      constructor <;> omega
    have htv : (wordVal env tagVWord : ℤ) = (tagVVal : ℤ) := by rw [tagVWord_val]
    have habs : 2 * |((wordVal env plam.1 : ℤ) * denZ) + ([] : List ℤ).sum -
        ([(wordVal env qm.2.1 : ℤ)] : List ℤ).sum -
        (q : ℤ) * (wordVal env plam.2 : ℤ) + tagAddPreHighOriginBias| < (rnsLimitTrunc 32 : ℤ) := by
      simp only [List.sum_nil, List.sum_cons, _root_.add_zero, zero_add, tagAddPreHighOriginBias]
      have h := addLam_abs_bound (wordVal env plam.1) (wordVal env plam.2) denZ numZ
        (wordVal_lt env plam.1) (wordVal_lt env plam.2) hden_abs hnum_bounds.1 hnum_bounds.2
      dsimp only [numZ] at h
      rw [← htv]
      convert h using 2 <;> ring
    refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 32) (by decide) (by simp [pow2W])
      (.mul lamR denSafeR) [] [v2R] klamR q tagAddPreHighOriginBias
      ((wordVal env plam.1 : ℤ) * denZ) (wordVal env plam.2 : ℤ)
      ([] : List ℤ) [(wordVal env qm.2.1 : ℤ)]
      ⟨(wordVal env plam.1 : ℤ), denZ, hlamR, hden_rep, rfl⟩
      List.Forall₂.nil
      (List.Forall₂.cons hv2R List.Forall₂.nil)
      hklamR habs) fun _ heqLam => ?_
    refine soundJudge.bind (highX3Origin_sound env plam.1 qm.1 lamR u2R hlamR hu2R) fun pu3 hpu3 => ?_
    rcases pu3 with ⟨u3, u3R⟩
    rcases hpu3 with ⟨hu3eq, hu3R⟩
    refine soundJudge.bind (montY3StepRnsSubRetOrigin_sound env plam.1 u3 lamR u3R hlamR hu3R) fun pv3 hpv3 => ?_
    rcases pv3 with ⟨v3, v3R⟩
    rcases hpv3 with ⟨hv3lt, hv3eq, hv3R⟩
    refine soundJudge.pure (u3, v3, 0, u3R, v3R)
      ⟨rfl, hv3lt, ?_, hu3R, hv3R⟩
    simp only [List.sum_nil, List.sum_cons, _root_.add_zero, zero_add, tagAddPreHighOriginBias] at heqLam
    have heqLam' : (wordVal env plam.1 : ℤ) * denZ - numZ - (q : ℤ) * (wordVal env plam.2 : ℤ) + (dblBiasQ : ℤ) = 0 := by
      dsimp only [numZ]
      rw [htv]
      linarith
    have hlam_fq := addLam_fq_of_Z (wordVal env plam.1) (wordVal env plam.2) denZ numZ heqLam'
    simp only [numZ, denZ, Int.cast_sub, Int.cast_natCast] at hlam_fq
    let wp0 : MontRep := montRepOfEnv env (project tagOrigin)
    let wq0 : MontRep := montRepOfEnv env qm
    have hUp : wp0.u = (wordVal env tagUWord : Fq) := by
      rw [show wp0.u = (wordVal env tagOrigin.1 : Fq) from rfl, tagOrigin_x]
    have hVp : wp0.v = (wordVal env tagVWord : Fq) := by
      rw [show wp0.v = (wordVal env tagOrigin.2.1 : Fq) from rfl, tagOrigin_y]
    have hUq : wq0.u = (wordVal env qm.1 : Fq) := rfl
    have hVq : wq0.v = (wordVal env qm.2.1 : Fq) := rfl
    have hlam0 : (wq0.u - wp0.u) * (wordVal env plam.1 : Fq) = wq0.v - wp0.v := by
      rw [hUp, hVp, hUq, hVq]; exact hlam_fq
    have hx3 : (wordVal env u3 : Fq) = (wordVal env plam.1 : Fq) ^ 2 - wp0.u - wq0.u := by
      rw [hUp, hUq]; exact hu3eq
    have hy3 : (wordVal env v3 : Fq) = (wordVal env plam.1 : Fq) *
        (wp0.u - (wordVal env u3 : Fq)) - wp0.v := by
      rw [hUp, hVp]; exact hv3eq
    have htag := tagAdd_spec hP hQ hp.2.2.1 hq.2.2 hi hj hne hlam0 hx3 hy3
    change WeierRepValid (add P Q) ⟨(wordVal env u3 : Fq), (wordVal env v3 : Fq), false⟩
    exact htag

theorem tagAddPreHighOrigin_complete (env : ProverEnvironment K) (P Q : Point) (qm : MontWire)
    (u2R v2R : RnsVal)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env.toEnvironment P tagOrigin) (hq : WeierWireValid env.toEnvironment Q qm)
    (hu2R : RnsRepresents env.toEnvironment u2R (wordVal env.toEnvironment qm.1 : ℤ))
    (hv2R : RnsRepresents env.toEnvironment v2R (wordVal env.toEnvironment qm.2.1 : ℤ))
    (hi : (montRepOfEnv env.toEnvironment (project tagOrigin)).isInf = false)
    (hj : (montRepOfEnv env.toEnvironment qm).isInf = false)
    (hne : (montRepOfEnv env.toEnvironment (project tagOrigin)).u ≠ (montRepOfEnv env.toEnvironment qm).u) :
    completeJudge env (tagAddPreHighOrigin qm u2R v2R) (fun r => WeierRnsWireValid env.toEnvironment (add P Q) r) :=
  completeJudge.bind (rnsSubRightConstOpt_tagU_complete env u2R (wordVal env.toEnvironment qm.1) hu2R) fun denSafeR hdenSafeR => by
    set E := env.toEnvironment
    have hUval : wordVal E tagOrigin.1 = tagUVal := by rw [tagOrigin_x]; exact tagUWord_val E
    have hVval : wordVal E tagOrigin.2.1 = tagVVal := by rw [tagOrigin_y]; exact tagVWord_val E
    have hden_ne : (0 : ℕ) = 0 →
        (if (0 : ℕ) = 0 then (wordVal E qm.1 : Fq) - (wordVal E tagOrigin.1 : Fq)
         else (2 * (wordVal E tagOrigin.2.1 : Fq))) ≠ 0 := by
      intro _
      rw [if_pos rfl]
      exact sub_ne_zero.mpr (Ne.symm hne)
    have hspec := weierAddLamRaw_spec hp.1 hp.2.1 hq.1 hq.2.1 hden_ne
    have heval := eval_weierAddLamIR tagUWord tagVWord qm.1 qm.2.1 0 0 env
    unfold weierAddLamValue at heval
    have hz : ((0 : Wire).eval E).val = 0 := rfl
    have hU1 : wordVal E tagOrigin.1 = wordVal E tagUWord := by rw [tagOrigin_x]
    have hV1 : wordVal E tagOrigin.2.1 = wordVal E tagVWord := by rw [tagOrigin_y]
    simp only [← show E = env.toEnvironment from rfl, hz] at heval
    rw [hU1, hV1] at hspec
    rcases hraw : weierAddLamRaw (wordVal E tagUWord) (wordVal E tagVWord) (wordVal E qm.1) (wordVal E qm.2.1)
      0 0 with ⟨vlam, vklam⟩
    rw [hraw] at hspec heval
    dsimp only at hspec heval
    refine completeJudge.bind (witnessPair510_complete env _
      (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun plam hplam => ?_
    have hlamLt : wordVal E plam.1 < q := by rw [hplam.1]; exact hspec.1
    refine completeJudge.bind (toRns_complete env pow2W_le_254 plam.1) fun lamR hlamR => ?_
    refine completeJudge.bind (fastToRns_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
    let numZ : ℤ := (wordVal E qm.2.1 : ℤ) - (wordVal E tagVWord : ℤ)
    let denZ : ℤ := (wordVal E qm.1 : ℤ) - (wordVal E tagUWord : ℤ)
    have hden_rep : RnsRepresents E denSafeR denZ := by
      change RnsRepresents E denSafeR ((wordVal E qm.1 : ℤ) - (wordVal E tagUWord : ℤ))
      rw [tagUWord_val]; exact hdenSafeR
    have htv : (wordVal E tagVWord : ℤ) = (tagVVal : ℤ) := by rw [tagVWord_val]
    have heqZ_old : (wordVal E plam.1 : ℤ) * denZ + ([] : List ℤ).sum - ([numZ] : List ℤ).sum -
        (q : ℤ) * (wordVal E plam.2 : ℤ) + (dblBiasQ : ℤ) = 0 := by
      rw [show ([] : List ℤ).sum = 0 from rfl]
      rw [list_sum_one, Int.add_zero]
      dsimp only [numZ, denZ]
      have hspec2 := hspec.2.2
      rw [← hplam.1, ← hplam.2] at hspec2
      have hZ := congrArg Int.ofNat hspec2
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ
      have hq_val : (q : ℤ) = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
      simp only [↓reduceIte] at hZ
      push_cast at hZ
      dsimp only [E] at hZ ⊢
      rw [hq_val]
      linarith only [hZ]
    have heqZ : (wordVal E plam.1 : ℤ) * denZ + ([] : List ℤ).sum -
        ([(wordVal E qm.2.1 : ℤ)] : List ℤ).sum -
        (q : ℤ) * (wordVal E plam.2 : ℤ) + tagAddPreHighOriginBias = 0 := by
      simp only [List.sum_nil, List.sum_cons, _root_.add_zero, zero_add, tagAddPreHighOriginBias]
      have h := heqZ_old
      rw [show ([] : List ℤ).sum = 0 from rfl] at h
      rw [list_sum_one, Int.add_zero] at h
      dsimp only [numZ] at h
      rw [htv] at h
      linarith
    refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 32) (by decide) (by simp [pow2W])
      (.mul lamR denSafeR) [] [v2R] klamR q tagAddPreHighOriginBias
      ((wordVal E plam.1 : ℤ) * denZ) (wordVal E plam.2 : ℤ)
      ([] : List ℤ) [(wordVal E qm.2.1 : ℤ)]
      ⟨(wordVal E plam.1 : ℤ), denZ, hlamR, hden_rep, rfl⟩
      List.Forall₂.nil
      (List.Forall₂.cons hv2R List.Forall₂.nil)
      hklamR heqZ) fun _ _ => ?_
    refine completeJudge.bind (highX3Origin_complete env plam.1 qm.1 lamR u2R
      hlamLt hq.1 hlamR hu2R) fun pu3 hpu3 => ?_
    rcases pu3 with ⟨u3, u3R⟩
    rcases hpu3 with ⟨hu3lt, hu3eq, hu3R⟩
    refine completeJudge.bind (montY3StepRnsSubRetOrigin_complete env plam.1 u3 lamR u3R
      hlamLt hu3lt hlamR hu3R) fun pv3 hpv3 => ?_
    rcases pv3 with ⟨v3, v3R⟩
    rcases hpv3 with ⟨hv3lt, hv3eq, hv3R⟩
    refine completeJudge.pure (u3, v3, 0, u3R, v3R)
      ⟨hu3lt, hv3lt, ?_, hu3R, hv3R⟩
    simp only [List.sum_nil, List.sum_cons, _root_.add_zero, zero_add, tagAddPreHighOriginBias] at heqZ
    have heqZ' : (wordVal E plam.1 : ℤ) * denZ - numZ - (q : ℤ) * (wordVal E plam.2 : ℤ) + (dblBiasQ : ℤ) = 0 := by
      dsimp only [numZ]
      rw [htv]
      linarith
    have hlam_fq := addLam_fq_of_Z (wordVal E plam.1) (wordVal E plam.2) denZ numZ heqZ'
    simp only [numZ, denZ, Int.cast_sub, Int.cast_natCast] at hlam_fq
    let wp0 : MontRep := montRepOfEnv E (project tagOrigin)
    let wq0 : MontRep := montRepOfEnv E qm
    have hUp : wp0.u = (wordVal E tagUWord : Fq) := by
      rw [show wp0.u = (wordVal E tagOrigin.1 : Fq) from rfl, tagOrigin_x]
    have hVp : wp0.v = (wordVal E tagVWord : Fq) := by
      rw [show wp0.v = (wordVal E tagOrigin.2.1 : Fq) from rfl, tagOrigin_y]
    have hUq : wq0.u = (wordVal E qm.1 : Fq) := rfl
    have hVq : wq0.v = (wordVal E qm.2.1 : Fq) := rfl
    have hlam0 : (wq0.u - wp0.u) * (wordVal E plam.1 : Fq) = wq0.v - wp0.v := by
      rw [hUp, hVp, hUq, hVq]; exact hlam_fq
    have hx3 : (wordVal E u3 : Fq) = (wordVal E plam.1 : Fq) ^ 2 - wp0.u - wq0.u := by
      rw [hUp, hUq]; exact hu3eq
    have hy3 : (wordVal E v3 : Fq) = (wordVal E plam.1 : Fq) *
        (wp0.u - (wordVal E u3 : Fq)) - wp0.v := by
      rw [hUp, hVp]; exact hv3eq
    have htag := tagAdd_spec hP hQ hp.2.2.1 hq.2.2 hi hj hne hlam0 hx3 hy3
    change WeierRepValid (add P Q) ⟨(wordVal E u3 : Fq), (wordVal E v3 : Fq), false⟩
    exact htag

def fastFiniteAddHighOrigin (q : MontRnsWire) : Circuit K MontRnsWire := do
  let r ← tagAddPreHighOrigin (project q) q.2.2.2.1 q.2.2.2.2
  assertLtQ r.1
  pure r

theorem tagAddPreHighOriginCost_eq : tagAddPreHighOriginCost = (⟨61175, 61257⟩ : Count) := by decide +kernel
theorem tagAddPreHighOriginElab_eq : tagAddPreHighOriginElab = 61175 := by decide +kernel

def fastFiniteAddHighOriginA := tagAddPreHighOriginCost.allocations + 253
def fastFiniteAddHighOriginC := tagAddPreHighOriginCost.constraints + 254

theorem fastFiniteAddHighOrigin_cost (q : MontRnsWire) :
    CostIs (fastFiniteAddHighOrigin q) ⟨fastFiniteAddHighOriginA, fastFiniteAddHighOriginC⟩ := by
  unfold fastFiniteAddHighOrigin fastFiniteAddHighOriginA fastFiniteAddHighOriginC
  exact costIs_eq (CostIs.bind (tagAddPreHighOrigin_cost (project q) q.2.2.2.1 q.2.2.2.2) fun r =>
    CostIs.bind (assertLtQ_cost r.1) fun _ => CostIs.pure r)
    (by rw [tagAddPreHighOriginCost_eq]; rfl)

theorem fastFiniteAddHighOrigin_elab (q : MontRnsWire) :
    ElabSpec (fastFiniteAddHighOrigin q) fastFiniteAddHighOriginA := by
  unfold fastFiniteAddHighOrigin fastFiniteAddHighOriginA
  exact (ElabSpec.bind (tagAddPreHighOrigin_elab (project q) q.2.2.2.1 q.2.2.2.2) fun r =>
    ElabSpec.bind (assertLtQ_elab r.1) fun _ => ElabSpec.pure r).eq (by
      rw [tagAddPreHighOriginCost_eq, tagAddPreHighOriginElab_eq])

theorem fastFiniteAddHighOrigin_checked {aff : Prop} (q : MontRnsWire) (hq : aff → AffineMR q) :
    Checked aff (fastFiniteAddHighOrigin q) AffineMR := by
  unfold fastFiniteAddHighOrigin
  refine Checked.bind (tagAddPreHighOrigin_checked (project q) q.2.2.2.1 q.2.2.2.2
    (fun h => project_affine (hq h)) (fun h => (hq h).2.2.2.1) (fun h => (hq h).2.2.2.2)) fun r hr =>
  Checked.bind (assertLtQ_checked r.1 (fun h => (hr h).1)) fun _ _ => Checked.pure r hr

theorem fastFiniteAddHighOrigin_safe {n : ℕ} (q : MontRnsWire) (hq : ReadsMR n q) :
    Safe n (fastFiniteAddHighOrigin q) ReadsMR := by
  unfold fastFiniteAddHighOrigin
  refine Safe.bind (tagAddPreHighOrigin_safe (project q) q.2.2.2.1 q.2.2.2.2
    (project_reads hq) hq.2.2.2.1 hq.2.2.2.2) fun k _ r hr =>
  Safe.bind (assertLtQ_safe r.1 hr.1) fun _ hk _ _ =>
  Safe.pure r fun _ hj => readsMR_mono hr (le_trans hk hj)

theorem fastFiniteAddHighOrigin_sound (e : Environment K) (P Q : Point) (q : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q) (hp : WeierRnsWireValid e P tagOrigin)
    (hq : WeierRnsWireValid e Q q)
    (hi : (montRepOfEnv e (project tagOrigin)).isInf = false)
    (hj : (montRepOfEnv e (project q)).isInf = false)
    (hne : (montRepOfEnv e (project tagOrigin)).u ≠ (montRepOfEnv e (project q)).u) :
    soundJudge e (fastFiniteAddHighOrigin q) (fun r => WeierRnsWireValid e (add P Q) r) :=
  soundJudge.bind (tagAddPreHighOrigin_sound e P Q (project q) q.2.2.2.1 q.2.2.2.2 hP hQ
    (weierRnsWireValid_to_noLtX hp) (project_valid hq) hq.2.2.2.1 hq.2.2.2.2 hi hj hne) fun r hr =>
  soundJudge.bind (assertLtQ_sound e r.1) fun _ hlt => soundJudge.pure r ⟨hlt, hr.2⟩

theorem fastFiniteAddHighOrigin_complete (e : ProverEnvironment K) (P Q : Point) (q : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q) (hp : WeierRnsWireValid e.toEnvironment P tagOrigin)
    (hq : WeierRnsWireValid e.toEnvironment Q q)
    (hi : (montRepOfEnv e.toEnvironment (project tagOrigin)).isInf = false)
    (hj : (montRepOfEnv e.toEnvironment (project q)).isInf = false)
    (hne : (montRepOfEnv e.toEnvironment (project tagOrigin)).u ≠ (montRepOfEnv e.toEnvironment (project q)).u) :
    completeJudge e (fastFiniteAddHighOrigin q) (fun r => WeierRnsWireValid e.toEnvironment (add P Q) r) :=
  completeJudge.bind (tagAddPreHighOrigin_complete e P Q (project q) q.2.2.2.1 q.2.2.2.2 hP hQ
    hp (project_valid hq) hq.2.2.2.1 hq.2.2.2.2 hi hj hne) fun r hr =>
  completeJudge.bind (assertLtQ_complete e r.1 hr.1) fun _ _ => completeJudge.pure r hr

theorem signedGridAddHighOrigin_sound (e : Environment K) (P Q S : Point) (s : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q) (hS : OnCurve S) (ann : TagAnn) (i j : ℕ)
    (hs : smul 2 S ≠ zero)
    (ha : WeierRnsWireValid e (tagAt P Q 0 0) tagOrigin)
    (hw : WeierRnsWireValid e (smul 2 S) s) :
    soundJudge e (fastFiniteAddHighOrigin s) (WeierRnsWireValid e (add (tagAt P Q 0 0) (smul 2 S))) := by
  have hsep := fastGrid_separate hP hQ hS ann 0 0 hs (project_valid hw).2.2 (project_valid ha).2.2
  exact fastFiniteAddHighOrigin_sound e (tagAt P Q 0 0) (smul 2 S) s (tagAt_on hP hQ 0 0) (smul_onCurve hS 2)
    ha hw hsep.2.1 hsep.1 (Ne.symm hsep.2.2)

theorem signedGridAddHighOrigin_complete (e : ProverEnvironment K) (P Q S : Point) (s : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q) (hS : OnCurve S) (ann : TagAnn) (i j : ℕ)
    (hs : smul 2 S ≠ zero)
    (ha : WeierRnsWireValid e.toEnvironment (tagAt P Q 0 0) tagOrigin)
    (hw : WeierRnsWireValid e.toEnvironment (smul 2 S) s) :
    completeJudge e (fastFiniteAddHighOrigin s) (fun r => WeierRnsWireValid e.toEnvironment (add (tagAt P Q 0 0) (smul 2 S)) r) := by
  have hsep := fastGrid_separate hP hQ hS ann 0 0 hs (project_valid hw).2.2 (project_valid ha).2.2
  exact fastFiniteAddHighOrigin_complete e (tagAt P Q 0 0) (smul 2 S) s (tagAt_on hP hQ 0 0) (smul_onCurve hS 2)
    ha hw hsep.2.1 hsep.1 (Ne.symm hsep.2.2)

end GF2BatchTileTree