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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TangentSquareNZ

namespace OptOther10
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd
open Solution.BabyJubJubScalarMulGF2.WeierTable17
open Solution.BabyJubJubScalarMulGF2.WeierTable17.PairTree
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open GF2BatchTileTree.HighWindow
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem pow2W_le_254 : pow2W ≤ 254 := by simp [pow2W]
private theorem pow2W_le_255 : pow2W ≤ 255 := by simp [pow2W]
private theorem pow2W_le_256 : pow2W ≤ 256 := by simp [pow2W]

private theorem count_eta (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl
private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

private theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') :
    ReadsW m' w := fun i hi => (hw i hi).mono h

private theorem list_sum_one (a : ℤ) : ([a] : List ℤ).sum = a := by
  rw [List.sum_cons, List.sum_nil, add_zero]

private theorem list_sum_two (a b : ℤ) : ([a, b] : List ℤ).sum = a + b := by
  rw [List.sum_cons, List.sum_cons, List.sum_nil, add_zero]

private theorem list_sum_three (a b c : ℤ) : ([a, b, c] : List ℤ).sum = a + (b + c) := by
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil, add_zero]

private theorem zmod_val_eq_iff {a b : ℕ} (ha : a < q) (hb : b < q) :
    (a : Fq) = (b : Fq) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    exact h1
  · intro h; rw [h]

private theorem zmod_eq_zero_iff_nat {a : ℕ} (ha : a < q) : (a : Fq) = 0 ↔ a = 0 := by
  simpa using zmod_val_eq_iff ha q_pos

private theorem f2_and_eq_one (a b : K) : a * b = 1 ↔ (a = 1 ∧ b = 1) := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;> decide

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

private theorem addLam_abs_bound {lam klam : ℕ} {denZ numZ : ℤ}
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


def tagAddPreHigh (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) : Circuit K MontRnsWire := do
  let denSafeR ← rnsSub u2R p.2.2.2.1
  let (lam, klam) ← witnessPair510 (weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 0 0)
  let lamR ← toRns lam
  let klamR ← fastToRns klam
  rnsAssertQuadLinZeroP2 (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [p.2.2.2.2] [v2R] klamR q (dblBiasQ : ℤ)
  let (u3, u3R) ← highX3NZ lam p.1 qm.1 lamR p.2.2.2.1 u2R
  let (v3, v3R) ← montY3StepRnsSubRet lam p.1 u3 p.2.1 lamR p.2.2.2.1 u3R p.2.2.2.2
  pure (u3, v3, 0, u3R, v3R)

def tagAddPreHighCost : Count :=
  rnsSubCost +
  ⟨510, 0⟩ + toRnsCost 254 + fastToRnsCost 256 +
  rnsAssertQuadLinZeroP2Cost 32 .mul 1 1 q (dblBiasQ : ℤ) +
  highX3NZCost + montY3StepRnsSubRetCost

def tagAddPreHighElab : ℕ :=
  rnsSubElab +
  510 + toRnsElab 254 + fastToRnsElab 256 +
  rnsAssertQuadLinZeroP2Elab 32 .mul 1 1 q (dblBiasQ : ℤ) +
  highX3NZElab + montY3StepRnsSubRetElab

theorem tagAddPreHigh_cost (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) :
    CostIs (tagAddPreHigh p qm u2R v2R) tagAddPreHighCost :=
  costIs_eq
    (CostIs.bind (rnsSub_cost u2R p.2.2.2.1) fun denSafeR =>
     CostIs.bind (witnessPair510_cost _) fun plam =>
     CostIs.bind (toRns_cost plam.1) fun lamR =>
     CostIs.bind (fastToRns_cost plam.2) fun klamR =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 32 .mul 1 1 q (dblBiasQ : ℤ))
       (rnsAssertQuadLinZeroP2_cost (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [p.2.2.2.2] [v2R] klamR q (dblBiasQ : ℤ)) rfl) fun _ =>
     CostIs.bind (highX3NZ_cost plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R) fun pu3 =>
     CostIs.bind (montY3StepRnsSubRet_cost plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2) fun pv3 =>
     CostIs.pure _)
    (by simp only [tagAddPreHighCost, count_add_zero, count_add_assoc])

theorem tagAddPreHigh_elab (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) :
    ElabSpec (tagAddPreHigh p qm u2R v2R) tagAddPreHighElab :=
  ElabSpec.eq
    (ElabSpec.bind (rnsSub_elab u2R p.2.2.2.1) fun denSafeR =>
     ElabSpec.bind (witnessPair510_elab _) fun plam =>
     ElabSpec.bind (toRns_elab plam.1) fun lamR =>
     ElabSpec.bind (fastToRns_elab plam.2) fun klamR =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 32 .mul 1 1 q (dblBiasQ : ℤ))
       (rnsAssertQuadLinZeroP2_elab (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [p.2.2.2.2] [v2R] klamR q (dblBiasQ : ℤ)) rfl) fun _ =>
     ElabSpec.bind (highX3NZ_elab plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R) fun pu3 =>
     ElabSpec.bind (montY3StepRnsSubRet_elab plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2) fun pv3 =>
     ElabSpec.pure _)
    (by simp only [tagAddPreHighElab, Nat.add_zero, Nat.add_assoc])

theorem tagAddPreHigh_checked {aff : Prop} (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal)
    (hp : aff → AffineMR p) (hq : aff → AffineM qm)
    (hu2R : aff → RnsAffine u2R) (hv2R : aff → RnsAffine v2R) :
    Checked aff (tagAddPreHigh p qm u2R v2R) AffineMR :=
  Checked.bind (rnsSub_checked hu2R (fun h => (hp h).2.2.2.1)) fun denSafeR hdenSafeR =>
  Checked.bind (witnessPair510_checked _ (isIR_weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 0 0)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (fastToRns_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [p.2.2.2.2] [v2R] klamR q (dblBiasQ : ℤ)
    (fun h => ⟨hlamR h, hdenSafeR h⟩)
    (fun h x hx => by simp only [List.mem_singleton] at hx; subst x; exact (hp h).2.2.2.2)
    (fun h x hx => by simp only [List.mem_singleton] at hx; subst x; exact hv2R h)
    hklamR) fun _ _ =>
  Checked.bind (highX3NZ_checked plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R
    (fun h => (hplam h).1) hlamR (fun h => (hp h).2.2.2.1) hu2R) fun pu3 hpu3 =>
  Checked.bind (montY3StepRnsSubRet_checked plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
    hlamR (fun h => (hp h).2.2.2.1) (fun h => (hpu3 h).2) (fun h => (hp h).2.2.2.2)) fun pv3 hpv3 =>
  Checked.pure (pu3.1, pv3.1, 0, pu3.2, pv3.2) fun h =>
    ⟨(hpu3 h).1, (hpv3 h).1, affine_const 0, (hpu3 h).2, (hpv3 h).2⟩

theorem tagAddPreHigh_safe {k : ℕ} (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal)
    (hp : ReadsMR k p) (hq : ReadsM k qm)
    (hu2R : RnsReads k u2R) (hv2R : RnsReads k v2R) :
    Safe k (tagAddPreHigh p qm u2R v2R) ReadsMR := by
  refine Safe.bind (rnsSub_safe hu2R hp.2.2.2.1) fun m22 h22 denSafeR hdenSafeR => ?_
  have hp22 := readsMR_mono hp h22; have hq22 := readsM_mono hq h22
  have hu2R22 := rnsReads_mono h22 hu2R; have hv2R22 := rnsReads_mono h22 hv2R
  refine Safe.bind (witnessPair510_safe (weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 0 0)
    (fun k' hk _ _ hag =>
      eval_weierAddLamIR_congr p.1 p.2.1 qm.1 qm.2.1 0 0
        (fun i hi => (hp22.1 i hi).mono hk _ _ hag)
        (fun i hi => (hp22.2.1 i hi).mono hk _ _ hag)
        (fun i hi => (hq22.1 i hi).mono hk _ _ hag)
        (fun i hi => (hq22.2.1 i hi).mono hk _ _ hag)
        ((Reads.const m22 0).mono hk _ _ hag)
        ((Reads.const m22 0).mono hk _ _ hag))) fun m27 h27 plam hplam => ?_
  have hp27 := readsMR_mono hp22 h27; have hq27 := readsM_mono hq22 h27
  have hu2R27 := rnsReads_mono h27 hu2R22; have hv2R27 := rnsReads_mono h27 hv2R22
  have hdenSafe27 := rnsReads_mono h27 hdenSafeR
  refine Safe.bind (toRns_safe hplam.1) fun m28 h28 lamR hlamR => ?_
  have hp28 := readsMR_mono hp27 h28; have hq28 := readsM_mono hq27 h28
  have hu2R28 := rnsReads_mono h28 hu2R27; have hv2R28 := rnsReads_mono h28 hv2R27
  have hdenSafe28 := rnsReads_mono h28 hdenSafe27
  have hplam28 := And.intro (readsW_mono hplam.1 h28) (readsW_mono hplam.2 h28)
  refine Safe.bind (fastToRns_safe hplam28.2) fun m29 h29 klamR hklamR => ?_
  have hp29 := readsMR_mono hp28 h29; have hq29 := readsM_mono hq28 h29
  have hu2R29 := rnsReads_mono h29 hu2R28; have hv2R29 := rnsReads_mono h29 hv2R28
  have hdenSafe29 := rnsReads_mono h29 hdenSafe28
  have hlamR29 := rnsReads_mono h29 hlamR; have hplam29 := readsW_mono hplam28.1 h29
  refine Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [p.2.2.2.2] [v2R] klamR q (dblBiasQ : ℤ)
    ⟨hlamR29, hdenSafe29⟩
    (fun x hx => by simp only [List.mem_singleton] at hx; subst x; exact hp29.2.2.2.2)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst x; exact hv2R29)
    hklamR) fun m30 h30 _ _ => ?_
  have hp31 := readsMR_mono hp29 h30; have hq31 := readsM_mono hq29 h30
  have hu2R31 := rnsReads_mono h30 hu2R29; have hv2R31 := rnsReads_mono h30 hv2R29
  have hlamR31 := rnsReads_mono h30 hlamR29; have hplam31 := readsW_mono hplam29 h30
  refine Safe.bind (highX3NZ_safe plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R
    hplam31 hp31.1 hq31.1 hlamR31 hp31.2.2.2.1 hu2R31) fun m32 h32 pu3 hpu3 => ?_
  have hp32 := readsMR_mono hp31 h32; have hq32 := readsM_mono hq31 h32
  have hu2R32 := rnsReads_mono h32 hu2R31; have hv2R32 := rnsReads_mono h32 hv2R31
  have hlamR32 := rnsReads_mono h32 hlamR31; have hplam32 := readsW_mono hplam31 h32
  refine Safe.bind (montY3StepRnsSubRet_safe plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
    hplam32 hp32.1 hpu3.1 hp32.2.1 hlamR32 hp32.2.2.2.1 hpu3.2 hp32.2.2.2.2) fun m33 h33 pv3 hpv3 => ?_
  have hu3_33 := readsW_mono hpu3.1 h33; have hu3R_33 := rnsReads_mono h33 hpu3.2
  exact Safe.pure (pu3.1, pv3.1, 0, pu3.2, pv3.2) fun _ hk =>
    ⟨readsW_mono hu3_33 hk, readsW_mono hpv3.1 hk, Reads.const _ 0,
      rnsReads_mono hk hu3R_33, rnsReads_mono hk hpv3.2⟩

private theorem addLam_fq_of_Z {lam klam : ℕ} {denZ numZ : ℤ}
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

theorem tagAddPreHigh_sound (env : Environment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (u2R v2R : RnsVal)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValidNoLtX env P p) (hq : WeierWireValid env Q qm)
    (hu2R : RnsRepresents env u2R (wordVal env qm.1 : ℤ))
    (hv2R : RnsRepresents env v2R (wordVal env qm.2.1 : ℤ)) 
    (hi : (montRepOfEnv env (p.1, p.2.1, p.2.2.1)).isInf = false)
    (hj : (montRepOfEnv env qm).isInf = false)
    (hne : (montRepOfEnv env (p.1, p.2.1, p.2.2.1)).u ≠ (montRepOfEnv env qm).u) :
    soundJudge env (tagAddPreHigh p qm u2R v2R) (fun r => WeierRnsWireValidNoLtX env (add P Q) r) :=
  soundJudge.bind (rnsSub_sound env hu2R hp.2.2.2.1) fun denSafeR hdenSafeR =>
  soundJudge.bind (witnessPair510_sound env _) fun plam _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 plam.1) fun lamR hlamR =>
  soundJudge.bind (fastToRns_sound env pow2W_le_256 plam.2) fun klamR hklamR => by
    set numZ : ℤ := (wordVal env qm.2.1 : ℤ) - (wordVal env p.2.1 : ℤ)
    set denZ : ℤ := (wordVal env qm.1 : ℤ) - (wordVal env p.1 : ℤ)
    have hden_rep : RnsRepresents env denSafeR denZ := hdenSafeR
    have hden_abs : |denZ| < 2 * (2 ^ 254 : ℤ) := by
      have hp1 := wordVal_lt env p.1
      have hq1 := wordVal_lt env qm.1
      rw [abs_lt]
      dsimp only [denZ]
      constructor <;> omega
    have hnum_bounds : -(2 ^ 508 : ℤ) < numZ ∧ numZ < 2 * (2 ^ 508 : ℤ) := by
      have hp2 := wordVal_lt env p.2.1
      have hq2 := wordVal_lt env qm.2.1
      dsimp only [numZ]
      constructor <;> omega
    have habs : 2 * |((wordVal env plam.1 : ℤ) * denZ) +
        ([(wordVal env p.2.1 : ℤ)] : List ℤ).sum -
        ([(wordVal env qm.2.1 : ℤ)] : List ℤ).sum -
        (q : ℤ) * (wordVal env plam.2 : ℤ) + (dblBiasQ : ℤ)| < (rnsLimitTrunc 32 : ℤ) := by
      rw [List.sum_cons, List.sum_nil, add_zero, List.sum_cons, List.sum_nil, add_zero]
      have h := addLam_abs_bound (wordVal_lt env plam.1) (wordVal_lt env plam.2) hden_abs hnum_bounds.1 hnum_bounds.2
      dsimp only [numZ] at h
      convert h using 2 <;> ring
    refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 32) (by decide) (by simp [pow2W])
      (.mul lamR denSafeR) [p.2.2.2.2] [v2R] klamR q (dblBiasQ : ℤ)
      ((wordVal env plam.1 : ℤ) * denZ) (wordVal env plam.2 : ℤ)
      [(wordVal env p.2.1 : ℤ)] [(wordVal env qm.2.1 : ℤ)]
      ⟨_, _, hlamR, hden_rep, rfl⟩
      (List.Forall₂.cons hp.2.2.2.2 List.Forall₂.nil)
      (List.Forall₂.cons hv2R List.Forall₂.nil)
      hklamR habs) fun _ heqLam => ?_
    refine soundJudge.bind (highX3NZ_sound env plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R hlamR hp.2.2.2.1 hu2R)
      fun pu3 ⟨hu3eq, hu3R⟩ => ?_
    refine soundJudge.bind (montY3StepRnsSubRet_sound env plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
      hlamR hp.2.2.2.1 hu3R hp.2.2.2.2) fun pv3 ⟨hv3lt, hv3eq, hv3R⟩ => ?_
    refine soundJudge.pure (pu3.1, pv3.1, 0, pu3.2, pv3.2)
      ⟨rfl, hv3lt, ?_, hu3R, hv3R⟩
    rw [List.sum_cons, List.sum_nil, add_zero, List.sum_cons, List.sum_nil, add_zero] at heqLam
    have heqLam' : (wordVal env plam.1 : ℤ) * denZ - numZ - (q : ℤ) * (wordVal env plam.2 : ℤ) + (dblBiasQ : ℤ) = 0 := by
      dsimp only [numZ]; linarith
    have hlam_fq := addLam_fq_of_Z heqLam'
    simp only [numZ, denZ, Int.cast_sub, Int.cast_natCast] at hlam_fq
    exact tagAdd_spec hP hQ hp.2.2.1 hq.2.2 hi hj hne hlam_fq hu3eq hv3eq

theorem tagAddPreHigh_complete (env : ProverEnvironment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (u2R v2R : RnsVal)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env.toEnvironment P p) (hq : WeierWireValid env.toEnvironment Q qm)
    (hu2R : RnsRepresents env.toEnvironment u2R (wordVal env.toEnvironment qm.1 : ℤ))
    (hv2R : RnsRepresents env.toEnvironment v2R (wordVal env.toEnvironment qm.2.1 : ℤ)) 
    (hi : (montRepOfEnv env.toEnvironment (p.1, p.2.1, p.2.2.1)).isInf = false)
    (hj : (montRepOfEnv env.toEnvironment qm).isInf = false)
    (hne : (montRepOfEnv env.toEnvironment (p.1, p.2.1, p.2.2.1)).u ≠ (montRepOfEnv env.toEnvironment qm).u) :
    completeJudge env (tagAddPreHigh p qm u2R v2R) (fun r => WeierRnsWireValid env.toEnvironment (add P Q) r) :=
  completeJudge.bind (rnsSub_complete env hu2R hp.2.2.2.1) fun denSafeR hdenSafeR => by
    set E := env.toEnvironment
    have hden_ne : (0 : ℕ) = 0 →
        (if (0 : ℕ) = 0 then (wordVal E qm.1 : Fq) - (wordVal E p.1 : Fq)
         else (2 * (wordVal E p.2.1 : Fq))) ≠ 0 := by
      intro _
      rw [if_pos rfl]
      exact sub_ne_zero.mpr (Ne.symm hne)
    have hspec := weierAddLamRaw_spec hp.1 hp.2.1 hq.1 hq.2.1 hden_ne
    have heval := eval_weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 0 0 env
    unfold weierAddLamValue at heval
    have hz : ((0 : Wire).eval E).val = 0 := rfl
    simp only [← show E = env.toEnvironment from rfl, hz] at heval
    rcases hraw : weierAddLamRaw (wordVal E p.1) (wordVal E p.2.1) (wordVal E qm.1) (wordVal E qm.2.1)
      0 0 with ⟨vlam, vklam⟩
    rw [hraw] at hspec heval
    dsimp only at hspec heval
    refine completeJudge.bind (witnessPair510_complete env _
      (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun plam hplam => ?_
    have hlamLt : wordVal E plam.1 < q := by rw [hplam.1]; exact hspec.1
    refine completeJudge.bind (toRns_complete env pow2W_le_254 plam.1) fun lamR hlamR => ?_
    refine completeJudge.bind (fastToRns_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
    set numZ : ℤ := (wordVal E qm.2.1 : ℤ) - (wordVal E p.2.1 : ℤ)
    set denZ : ℤ := (wordVal E qm.1 : ℤ) - (wordVal E p.1 : ℤ)
    have hden_rep : RnsRepresents E denSafeR denZ := hdenSafeR
    have heqZ_old : (wordVal E plam.1 : ℤ) * denZ + ([] : List ℤ).sum - ([numZ] : List ℤ).sum -
        (q : ℤ) * (wordVal E plam.2 : ℤ) + (dblBiasQ : ℤ) = 0 := by
      rw [List.sum_nil, add_zero, list_sum_one]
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
    have heqZ : (wordVal E plam.1 : ℤ) * denZ + ([(wordVal E p.2.1 : ℤ)] : List ℤ).sum -
        ([(wordVal E qm.2.1 : ℤ)] : List ℤ).sum -
        (q : ℤ) * (wordVal E plam.2 : ℤ) + (dblBiasQ : ℤ) = 0 := by
      rw [List.sum_cons, List.sum_nil, add_zero, List.sum_cons, List.sum_nil, add_zero]
      have h := heqZ_old
      rw [List.sum_nil, add_zero, list_sum_one] at h
      dsimp only [numZ] at h
      linarith
    refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 32) (by decide) (by simp [pow2W])
      (.mul lamR denSafeR) [p.2.2.2.2] [v2R] klamR q (dblBiasQ : ℤ)
      ((wordVal E plam.1 : ℤ) * denZ) (wordVal E plam.2 : ℤ)
      [(wordVal E p.2.1 : ℤ)] [(wordVal E qm.2.1 : ℤ)]
      ⟨_, _, hlamR, hden_rep, rfl⟩
      (List.Forall₂.cons hp.2.2.2.2 List.Forall₂.nil)
      (List.Forall₂.cons hv2R List.Forall₂.nil)
      hklamR heqZ) fun _ _ => ?_
    refine completeJudge.bind (highX3NZ_complete env plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R
      hlamLt hp.1 hq.1 hlamR hp.2.2.2.1 hu2R) fun pu3 ⟨hu3lt, hu3eq, hu3R⟩ => ?_
    refine completeJudge.bind (montY3StepRnsSubRet_complete env plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
      hlamLt hp.1 hu3lt hp.2.1 hlamR hp.2.2.2.1 hu3R hp.2.2.2.2) fun pv3 ⟨hv3lt, hv3eq, hv3R⟩ => ?_
    refine completeJudge.pure (pu3.1, pv3.1, 0, pu3.2, pv3.2)
      ⟨hu3lt, hv3lt, ?_, hu3R, hv3R⟩
    rw [List.sum_cons, List.sum_nil, add_zero, List.sum_cons, List.sum_nil, add_zero] at heqZ
    have heqZ' : (wordVal E plam.1 : ℤ) * denZ - numZ - (q : ℤ) * (wordVal E plam.2 : ℤ) + (dblBiasQ : ℤ) = 0 := by
      dsimp only [numZ]; linarith
    have hlam_fq := addLam_fq_of_Z heqZ'
    simp only [numZ, denZ, Int.cast_sub, Int.cast_natCast] at hlam_fq
    exact tagAdd_spec hP hQ hp.2.2.1 hq.2.2 hi hj hne hlam_fq hu3eq hv3eq







end OptOther10
