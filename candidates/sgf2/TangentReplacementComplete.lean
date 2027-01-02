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
import Solution.BabyJubJubScalarMulGF2.DoubleYHint
import Solution.BabyJubJubScalarMulGF2.DeferredDoubleY
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.TangentBase
import Solution.BabyJubJubScalarMulGF2.TangentReplacementDefs
import Solution.BabyJubJubScalarMulGF2.WeierWitgen
import Solution.BabyJubJubScalarMulGF2.ZeroMask

namespace Solution.BabyJubJubScalarMulGF2.TangentReplacementComplete

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1024

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.Short
open Solution.BabyJubJubScalarMulGF2.DeferredSelected
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open GF2BatchTileTree.HighWindow

attribute [local irreducible] toRns fastToRns rnsSub rnsAdd rnsSqr rnsMulConst rnsMul2 muxRns maskRns
  rnsAssertQuadLinZero rnsAssertQuadLinZeroP2 rnsAssertQuadLinNeg2CZero rnsAssertQuadLinNeg2CZeroP2
  rnsAssertQuadLinNeg2CZeroP2Skip rnsAssertQuadLinNeg2CZeroP2SkipShift32 rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero thinDoubleShift rnsSqrSkip pairSqrSkip pairFermSqrOrSkip tangentWindowCheckedNZ1F
  assertLtQ witnessPair509 constRns
  isZeroWord orGate muxWord isEqWord andGate
  weierX3IR montY3SubIR weierDblLamIR

private theorem pow2W_le_254 : pow2W ≤ 254 := by simp [pow2W]
private theorem pow2W_le_255 : pow2W ≤ 255 := by simp [pow2W]
private theorem pow2W_le_256 : pow2W ≤ 256 := by simp [pow2W]

private theorem count_eta (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl
private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

private theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') :
    ReadsW m' w := fun i hi => (hw i hi).mono h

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

private theorem mul_two_abs_lt {x L : ℤ} (h1 : -L < 2 * x) (h2 : 2 * x < L) :
    2 * |x| < L := by
  rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_lt]
  exact ⟨h1, h2⟩

private theorem lin_weier_x3 {sq x1 x2 x3 kq qz B B254 B514 L : ℤ}
    (hsq : sq < B) (hkq : kq < 2 * B) (h254 : B254 ≤ B) (h514 : B514 = 21 * B)
    (hx1 : x1 < B254) (hx2 : x2 < B254) (hx3 : x3 < B254) (hq : qz < B254)
    (hsq0 : 0 ≤ sq) (hkq0 : 0 ≤ kq) (hx10 : 0 ≤ x1) (hx20 : 0 ≤ x2) (hx30 : 0 ≤ x3)
    (hq0 : 0 < qz) (hlcm : B514 < L) (_hpos : 0 < B) :
    2 * |sq - (x1 + (x2 + x3)) - kq + 4 * qz| < L :=
  mul_two_abs_lt (by linarith) (by linarith)

private theorem rnsLimitTrunc31_gt_Z : (5 * 2 ^ 508 : ℤ) < (rnsLimitTrunc 31 : ℤ) := by
  exact_mod_cast rnsLimitTrunc31_gt

private theorem rnsLcmTrunc31_le_rnsLcm : rnsLimitTrunc 31 ≤ rnsLimit := by
  apply Nat.mul_le_mul_left
  have hdvd : rnsLcmTrunc 31 ∣ rnsLcm := by
    have hpow : 2 ^ 31 ∣ 2 ^ pow2W := Nat.pow_dvd_pow 2 (by simp [pow2W])
    unfold rnsLcmTrunc rnsModListTrunc rnsLcm rnsModList listLcm
    exact Nat.lcm_dvd (hpow.trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)
  exact Nat.le_of_dvd (by
    have := rnsLimit_gt; unfold rnsLimit at this; omega) hdvd

private theorem weier_x3_abs_bound {lam x1 x2 x3 k2 : ℕ}
    (hlam : lam < 2 ^ 254) (hx1 : x1 < 2 ^ 254) (hx2 : x2 < 2 ^ 254)
    (hx3 : x3 < 2 ^ 254) (hk2 : k2 < 2 ^ 255) :
    2 * |(lam : ℤ) * (lam : ℤ) - ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) -
      (q : ℤ) * (k2 : ℤ) + 4 * (q : ℤ)| < (rnsLimitTrunc 31 : ℤ) := by
  have h4 : 8 * (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
    have : 8 * 2 ^ 254 < 2 ^ 508 := by
      calc 8 * 2 ^ 254 = 2 ^ 3 * 2 ^ 254 := by norm_num
        _ = 2 ^ (3 + 254) := (pow_add 2 3 254).symm
        _ < 2 ^ 508 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast this
  have haux : ∀ (s k a b c qv B254 B : ℤ),
      0 ≤ s → s < B → 0 ≤ k → k < 2 * B →
      0 ≤ a → a < B254 → 0 ≤ b → b < B254 → 0 ≤ c → c < B254 →
      0 ≤ qv → qv < B254 → 8 * B254 < B →
      2 * |s - (a + (b + c)) - k + 4 * qv| < 5 * B := by
    intro s k a b c qv B254 B hs0 hs1 hk0 hk1 ha0 ha1 hb0 hb1 hc0 hc1 hq0 hq1 h8
    rw [show 2 * |s - (a + (b + c)) - k + 4 * qv| = |2 * (s - (a + (b + c)) - k + 4 * qv)| by
      rw [abs_mul]; norm_num]
    rw [abs_lt]; constructor <;> linarith
  exact lt_trans (haux _ _ _ _ _ _ (2 ^ 254) (2 ^ 508)
    (by positivity) (mul_word254_lt hlam hlam)
    (by positivity) (q_mul_word255_lt hk2)
    (by positivity) (by exact_mod_cast hx1)
    (by positivity) (by exact_mod_cast hx2)
    (by positivity) (by exact_mod_cast hx3)
    (by positivity) q_lt_2_254_Z h4) rnsLimitTrunc31_gt_Z

private theorem weier_x3_fq_of_Z {lam x1 x2 x3 k2 : ℕ}
    (h : (lam : ℤ) * (lam : ℤ) - ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) -
      (q : ℤ) * (k2 : ℤ) + 4 * (q : ℤ) = 0) :
    (x3 : Fq) = (lam : Fq) ^ 2 - (x1 : Fq) - (x2 : Fq) := by
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq0, zero_mul, sub_zero, mul_zero, add_zero] at hc
  linear_combination -hc

private theorem rnsLimitTrunc32_gt_Z : (10 * 2 ^ 508 : ℤ) < (rnsLimitTrunc 32 : ℤ) := by
  exact_mod_cast rnsLimitTrunc32_gt

private theorem dblBiasQ_gt_17_10_508 : 17 * 2 ^ 508 < 10 * dblBiasQ := by
  unfold dblBiasQ dblBiasK montANat q; decide

private theorem dblBiasQ_lt_18_10_508 : 10 * dblBiasQ < 18 * 2 ^ 508 := by
  unfold dblBiasQ dblBiasK montANat q; decide

private theorem q_mul_2_256_lt_303 : 100 * (q * 2 ^ 256) < 303 * 2 ^ 508 := by
  unfold q; decide

private theorem weier_dblLam_abs_bound {lam den u klam : ℕ}
    (hlam : lam < 2 ^ 254) (hden : den < 2 * 2 ^ 254)
    (hu : u < 2 ^ 254) (hklam : klam < 2 ^ 256) :
    2 * |(lam : ℤ) * (den : ℤ) - (3 : ℤ) * ((u : ℤ) * (u : ℤ)) -
      (q : ℤ) * (klam : ℤ) + ((dblBiasQ : ℤ) - (aW_nat : ℤ))| < (rnsLimitTrunc 32 : ℤ) := by
  have hprod : (lam : ℤ) * (den : ℤ) < 2 * (2 ^ 508 : ℤ) := by
    have hlamZ : (lam : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hlam
    have hdenZ : (den : ℤ) < 2 * (2 ^ 254 : ℤ) := by exact_mod_cast hden
    calc (lam : ℤ) * (den : ℤ)
        ≤ (lam : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_le_mul_of_nonneg_left (le_of_lt hdenZ) (Nat.cast_nonneg lam)
      _ < (2 ^ 254 : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_lt_mul_of_pos_right hlamZ (by positivity)
      _ = 2 * (2 ^ 508 : ℤ) := by rw [mul_left_comm, ← pow_add, show 254 + 254 = 508 by decide]
  have hkq : (100 : ℤ) * ((q : ℤ) * (klam : ℤ)) < 303 * (2 ^ 508 : ℤ) := by
    have hkZ : (klam : ℤ) < (2 ^ 256 : ℤ) := by exact_mod_cast hklam
    have hmul : (q : ℤ) * (klam : ℤ) < (q : ℤ) * (2 ^ 256 : ℤ) :=
      mul_lt_mul_of_pos_left hkZ (by exact_mod_cast q_pos)
    have hq303 : (100 : ℤ) * ((q : ℤ) * (2 ^ 256 : ℤ)) < 303 * (2 ^ 508 : ℤ) := by
      exact_mod_cast q_mul_2_256_lt_303
    linarith
  have hdb_lo : (17 : ℤ) * (2 ^ 508 : ℤ) < 10 * (dblBiasQ : ℤ) := by exact_mod_cast dblBiasQ_gt_17_10_508
  have hdb_hi : (10 : ℤ) * (dblBiasQ : ℤ) < 18 * (2 ^ 508 : ℤ) := by exact_mod_cast dblBiasQ_lt_18_10_508
  have haw100 : (100 : ℤ) * (aW_nat : ℤ) < (2 ^ 508 : ℤ) := by
    have h1 : 100 * aW_nat < 100 * q := Nat.mul_lt_mul_of_pos_left aW_nat_lt_q (by decide)
    have h2 : 100 * q < 128 * 2 ^ 254 := by
      have := q_lt_2_254; omega
    have h3 : 128 * 2 ^ 254 < 2 ^ 508 := by decide
    exact_mod_cast lt_trans (lt_trans h1 h2) h3
  have hu2 : (u : ℤ) * (u : ℤ) < (2 ^ 508 : ℤ) := mul_word254_lt hu hu
  have hprod0 : (0 : ℤ) ≤ (lam : ℤ) * (den : ℤ) := by positivity
  have hu20 : (0 : ℤ) ≤ (u : ℤ) * (u : ℤ) := by positivity
  have hkq0 : (0 : ℤ) ≤ (q : ℤ) * (klam : ℤ) := by positivity
  have haw0 : (0 : ℤ) ≤ (aW_nat : ℤ) := Nat.cast_nonneg _
  have hlcm := rnsLimitTrunc32_gt_Z
  have aux : ∀ {p u2 kq db aw B L : ℤ},
      0 ≤ p → p < 2 * B → 0 ≤ u2 → u2 < B → 0 ≤ kq → 100 * kq < 303 * B →
      17 * B < 10 * db → 10 * db < 18 * B → 0 ≤ aw → 100 * aw < B → 10 * B < L →
      2 * |p - 3 * u2 - kq + (db - aw)| < L := by
    intro p u2 kq db aw B L hp0 hp hu0 hu hkq0 hkq hdl hdh haw0 haw hL
    have hB : 0 < B := by linarith
    exact mul_two_abs_lt (by linarith) (by linarith)
  exact aux hprod0 hprod hu20 hu2 hkq0 hkq hdb_lo hdb_hi haw0 haw100 hlcm

private theorem weier_dblLam_fq_of_Z {lam den u klam : ℕ}
    (h : (lam : ℤ) * (den : ℤ) - (3 : ℤ) * ((u : ℤ) * (u : ℤ)) -
      (q : ℤ) * (klam : ℤ) + ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0) :
    (den : Fq) * (lam : Fq) = 3 * (u : Fq) ^ 2 + aW := by
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  have hdb0 : (dblBiasQ : Fq) = 0 := dblBiasQ_cast_zero
  rw [hq0, zero_mul, sub_zero, hdb0, zero_sub] at hc
  have haW_eq : (aW_nat : Fq) = aW := rfl
  rw [haW_eq] at hc
  linear_combination hc

private theorem nat_weier_dbl_lam_to_int {lam den klam vu : ℕ}
    (h : lam * den + dblBiasQ = klam * q + (3 * (vu * vu) + aW_nat)) :
    (lam : ℤ) * (den : ℤ) - (q : ℤ) * (klam : ℤ) -
      (3 : ℤ) * ((vu : ℤ) * (vu : ℤ)) + ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0 := by
  have hZ := congrArg Int.ofNat h
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ
  have hq_val : (q : ℤ) = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
  rw [hq_val]
  linarith only [hZ]

private theorem weierDblGuard_spec {P : Point} {w : MontRep} (hP : OnCurve P)
    (hw : WeierRepValid P w) {lam x3 y3 : Fq}
    (hlam : (if w.v = 0 then (1 : Fq) else 2 * w.v) * lam = 3 * w.u ^ 2 + aW)
    (hx3 : x3 = lam ^ 2 - 2 * w.u)
    (hy3 : y3 = lam * (w.u - x3) - w.v) :
    WeierRepValid (add P P) ⟨x3, y3, decide (w.isInf = true ∨ w.v = 0)⟩ := by
  by_cases hi : w.isInf = true
  · have hz := (montRepValid_isInf_iff (weierRepValid_iff.mp hw)).mp hi
    subst P
    rw [Solution.BabyJubJubScalarMulGF2.GroupLaw.zero_add, decide_eq_true (Or.inl hi)]
    exact weierRepValid_zero _ _
  · apply weierDblComplete_spec hP hw _ hx3 hy3
    simpa [hi] using hlam

private theorem bounded_residual (Q L X D Y : ℤ)
    (hQ : 0 ≤ Q) (hL : 0 ≤ L ∧ L < Q) (hX : 0 ≤ X ∧ X < Q)
    (hD : 0 ≤ D ∧ D < Q) (hY : 0 ≤ Y ∧ Y < Q) :
    |L * (X - D) - Y| ≤ Q^2 + Q := by
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hL.1 hX.1, mul_nonneg hL.1 hD.1,
    mul_nonneg (sub_nonneg.mpr (le_of_lt hL.2)) (sub_nonneg.mpr (le_of_lt hX.2)),
    mul_nonneg (sub_nonneg.mpr (le_of_lt hL.2)) (sub_nonneg.mpr (le_of_lt hD.2))]

attribute [local irreducible] GF2BatchTileTree.HighWindow.highX3Same
  Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawDigits
  Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawPair
  Solution.BabyJubJubScalarMulGF2.DeferredDoubleY.circuit

theorem doubleRetained_complete (env : ProverEnvironment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : WeierRnsWireValid env.toEnvironment P m)
    (hInf : (montRepOfEnv env.toEnvironment (m.1, m.2.1, m.2.2.1)).isInf = false)
    (hV : (montRepOfEnv env.toEnvironment (m.1, m.2.1, m.2.2.1)).v ≠ 0) :
    completeJudge env (doubleRetained m) (fun r =>
      wordVal env.toEnvironment r.1.1 < q ∧ r.2.1.LtQ env.toEnvironment ∧ (DoubleYHint.rawPair r.2.1 env).1 < q ∧
      WeierRepValid (add P P) ⟨(wordVal env.toEnvironment r.1.1 : Fq), ((DoubleYHint.rawPair r.2.1 env).1 : Fq), false⟩ ∧
      RnsRepresents env.toEnvironment r.1.2 (wordVal env.toEnvironment r.1.1) ∧
      ∃ y : ℤ, RnsRepresents env.toEnvironment r.2.2 y ∧
        y = ((DoubleYHint.rawPair r.2.1 env).1 : ℤ) + (q : ℤ)*(((DoubleYHint.rawPair r.2.1 env).2 : ℤ)-2^254) ∧
        |y| ≤ (q : ℤ)^2 + q) :=
  by
  unfold doubleRetained
  let isV0 : Wire := 0
  let outInf : Wire := 0
  have hvword : wordVal env.toEnvironment m.2.1 ≠ 0 := by
    intro h
    apply hV
    change (wordVal _ m.2.1 : Fq) = 0
    rw [h, Nat.cast_zero]
  have hisV0 : isV0.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment m.2.1 = 0 := by
    simp [isV0, Expression.eval, hvword]
  have houtInf : outInf.eval env.toEnvironment = 1 ↔ (m.2.2.1.eval env.toEnvironment = 1 ∨ isV0.eval env.toEnvironment = 1) := by
    simp only [montRepOfEnv, decide_eq_false_iff_not] at hInf
    simp [outInf, isV0, Expression.eval, hInf]
  refine completeJudge.bind (rnsSqrSkip_complete env (skip := 31) hm.2.2.2.1) fun u2R hu2R =>
  completeJudge.bind (thinDoubleShift_complete env hm.2.2.2.2) fun twoVR htwoVR =>
  by
    let denR := twoVR
    have hdenR := htwoVR.1
    have hbit0den : (denR.p2[0]'(by simp [pow2W])).eval env.toEnvironment = 0 := htwoVR.2
    have hv_ne : (isV0.eval env.toEnvironment).val = 0 → wordVal env.toEnvironment m.2.1 ≠ 0 := by
      intro h0 hv0
      have h1 : isV0.eval env.toEnvironment = 1 := hisV0.mpr hv0
      rw [h1] at h0; exact (by decide : ZMod.val (1 : K) ≠ 0) h0
    have hspec := weierDblLamRaw_spec hm.1 hm.2.1 hv_ne
    have heval := eval_weierDblLamIR m.1 m.2.1 isV0 env
    unfold weierDblLamValue at heval
    rcases hraw : weierDblLamRaw (wordVal env.toEnvironment m.1) (wordVal env.toEnvironment m.2.1)
      (isV0.eval env.toEnvironment).val with ⟨vlam, vklam⟩
    rw [hraw] at hspec heval
    dsimp only at hspec heval
    refine completeJudge.bind (witnessPair510_complete env _
      (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun plam hplam => ?_
    have hlamLt : wordVal env.toEnvironment plam.1 < q := by rw [hplam.1]; exact hspec.1
    refine completeJudge.bind (toRns_complete env pow2W_le_254 plam.1) fun lamR hlamR => ?_
    refine completeJudge.bind (fastToRnsSkip31_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
    have hden_eq_Z : (if isV0.eval env.toEnvironment = 1 then (1 : ℤ)
        else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) =
        ((if (isV0.eval env.toEnvironment).val = 0 then 2 * wordVal env.toEnvironment m.2.1 else 1 : ℕ) : ℤ) := by
      rcases f2_cases (isV0.eval env.toEnvironment) with h0 | h1
      · have hne : isV0.eval env.toEnvironment ≠ 1 := by rw [h0]; decide
        have hv0 : (isV0.eval env.toEnvironment).val = 0 := by rw [h0]; decide
        rw [if_neg hne, if_pos hv0]; push_cast; rfl
      · have hv1 : (isV0.eval env.toEnvironment).val ≠ 0 := by rw [h1]; decide
        rw [if_pos h1, if_neg hv1]; rfl
    have heqZ : (wordVal env.toEnvironment plam.1 : ℤ) *
        (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) -
        (q : ℤ) * (wordVal env.toEnvironment plam.2 : ℤ) -
        (3 : ℤ) * ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ)) -
        ((0 : ℕ) : ℤ) * (wordVal env.toEnvironment m.1 : ℤ) + ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0 := by
      rw [hden_eq_Z]
      have hnat := hspec.2.2
      rw [← hplam.1, ← hplam.2] at hnat
      have h0 := nat_weier_dbl_lam_to_int hnat
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      linarith only [h0]
    have hn : isV0.eval env.toEnvironment ≠ 1 := fun h => hvword (hisV0.mp h)
    have hden2 : (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) =
        2 * (wordVal env.toEnvironment m.2.1 : ℤ) := by
      rw [if_neg hn]
    have hz : tangentResidual env.toEnvironment plam.1 m.2.1 m.1 plam.2 = 0 := by
      unfold tangentResidual
      rw [hden2] at heqZ
      simp only [Nat.cast_zero, zero_mul, sub_zero] at heqZ
      ring_nf at heqZ ⊢
      linarith only [heqZ]
    refine completeJudge.bind (tangentWindowCheckedNZ1F_complete_word env plam.1 m.2.1 m.1 plam.2 hz) fun _ _ => ?_
    have hEzero : ((wordVal env.toEnvironment plam.1 : ℤ) *
        ((slopeD : ℤ) * (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)))) -
        ((slopeD * q : ℕ) : ℤ) * (wordVal env.toEnvironment plam.2 : ℤ) -
        ((slopeD * 3 : ℕ) : ℤ) * ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ)) +
        ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) = 0 := by
      rw [hden2]
      have hz' := hz
      unfold tangentResidual at hz'
      push_cast
      ring_nf at hz' ⊢
      linear_combination (slopeD : ℤ) * hz'
    refine completeJudge.bind (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_complete env 31
      lamR denR klamR u2R m.2.2.2.1
      (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
      (wordVal env.toEnvironment plam.1 : ℤ)
      ((slopeD : ℤ) * (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)))
      (wordVal env.toEnvironment plam.2 : ℤ)
      ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ))
      (wordVal env.toEnvironment m.1 : ℤ)
      (rnsRepresents_skip 31 env.toEnvironment hlamR)
      (rnsRepresents_skip 31 env.toEnvironment hdenR)
      hklamR hu2R
      (rnsRepresents_skip 31 env.toEnvironment hm.2.2.2.1)
      hbit0den hEzero) fun _ _ => ?_
    refine completeJudge.bind (OptTangent.doubleX3Same_complete env plam.1 m.1 lamR m.2.2.2.1
      hlamLt hm.1 hlamR hm.2.2.2.1) fun px3 ⟨hx3lt, hx3eq, hx3R⟩ => ?_
    refine completeJudge.bind (DeferredDoubleY.circuit_complete env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
      hlamLt hm.1 hx3lt hm.2.1 hlamR hm.2.2.2.1 hx3R hm.2.2.2.2) fun py3 ⟨hpyLt, hy3lt, _hvk, hy3eq, hy3R⟩ => ?_
    let y : ℤ := (wordVal env.toEnvironment plam.1 : ℤ) * ((wordVal env.toEnvironment m.1 : ℤ) - wordVal env.toEnvironment px3.1) - wordVal env.toEnvironment m.2.1
    have hbound : |y| ≤ (q : ℤ)^2 + q := by
      exact bounded_residual (q : ℤ) _ _ _ _ (Int.natCast_nonneg _)
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hlamLt⟩
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hm.1⟩
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hx3lt⟩
        ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hm.2.1⟩
    refine completeJudge.pure (px3, py3) ⟨hx3lt, hpyLt, hy3lt, ?_, hx3R, y, hy3R, hy3eq, hbound⟩
    set mr := montRepOfEnv env.toEnvironment (m.1, m.2.1, m.2.2.1)
    have hout_iff : outInf.eval env.toEnvironment = 1 ↔ (mr.isInf = true ∨ mr.v = 0) := by
      rw [houtInf, hisV0]; unfold mr montRepOfEnv
      simp only [decide_eq_true_eq, zmod_eq_zero_iff_nat hm.2.1]
    have hzero_iff : isV0.eval env.toEnvironment = 1 ↔ mr.v = 0 := by
      rw [hisV0]; unfold mr montRepOfEnv
      simp only [zmod_eq_zero_iff_nat hm.2.1]
    have hlam_fq := weier_dblLam_fq_of_Z (lam := wordVal env.toEnvironment plam.1)
      (den := if isV0.eval env.toEnvironment = 1 then 1 else 2 * wordVal env.toEnvironment m.2.1)
      (u := wordVal env.toEnvironment m.1) (klam := wordVal env.toEnvironment plam.2)
      (by
        have heqZ' := heqZ
        by_cases h1 : isV0.eval env.toEnvironment = 1
        · rw [if_pos h1] at heqZ' ⊢
          simp only [Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero] at heqZ' ⊢
          linarith only [heqZ']
        · rw [if_neg h1] at heqZ' ⊢
          simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_mul, sub_zero] at heqZ' ⊢
          linarith only [heqZ'])
    have hlam_eq : (if mr.v = 0 then (1 : Fq) else 2 * mr.v) *
        (wordVal env.toEnvironment plam.1 : Fq) =
        3 * mr.u ^ 2 + aW := by
      have hmu : (wordVal env.toEnvironment m.1 : Fq) = mr.u := rfl
      have hmv : (wordVal env.toEnvironment m.2.1 : Fq) = mr.v := rfl
      rw [hmu] at hlam_fq
      by_cases hi : mr.v = 0
      · have he := hzero_iff.mpr hi
        rw [if_pos hi]; rw [if_pos he, Nat.cast_one] at hlam_fq; exact hlam_fq
      · have he : isV0.eval env.toEnvironment ≠ 1 := fun h => hi (hzero_iff.mp h)
        rw [if_neg hi]; rw [if_neg he, Nat.cast_mul, Nat.cast_ofNat, hmv] at hlam_fq; exact hlam_fq
    have hu3_eq : (wordVal env.toEnvironment px3.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) ^ 2 - 2 * mr.u := by
      have hmu : (wordVal env.toEnvironment m.1 : Fq) = mr.u := rfl
      rw [hx3eq, hmu]; ring
    have hv3_eq : (wordVal env.toEnvironment py3.1.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) * (mr.u - (wordVal env.toEnvironment px3.1 : Fq)) - mr.v := by
      have he := congrArg (Int.cast : ℤ → Fq) hy3eq
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] at he
      have hq : (q : Fq) = 0 := ZMod.natCast_self q
      rw [hq, zero_mul, add_zero] at he
      exact he.symm
    have hspec2 := weierDblGuard_spec hP hm.2.2.1 hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env.toEnvironment = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env.toEnvironment ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [decide_eq_false hne, decide_eq_false hi]
    have hfalse : decide (mr.isInf = true ∨ mr.v = 0) = false := by
      simp only [hInf, Bool.false_eq_true, false_or, hV, decide_false]
    rw [hfalse] at hspec2
    exact hspec2



end Solution.BabyJubJubScalarMulGF2.TangentReplacementComplete
