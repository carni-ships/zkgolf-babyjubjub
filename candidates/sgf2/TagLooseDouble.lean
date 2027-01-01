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
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.WeierWitgen
import Solution.BabyJubJubScalarMulGF2.ZeroMask

/-!
# Short Weierstrass RNS Doubling & `x3` Step (`WeierRnsStep`)

Drops the `2 * A * u` linear term in doubling (`rnsAssertQuadLinNeg2CZero ... 0 ...`),
saving `3,469` allocs + `3,469` constraints = `6,938` per doubling.
-/

namespace Solution.BabyJubJubScalarMulGF2.Short

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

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

attribute [local irreducible] toRns rnsSub rnsAdd rnsSqr rnsMulConst rnsMul2 muxRns maskRns
  rnsAssertQuadLinZero rnsAssertQuadLinZeroP2 rnsAssertQuadLinNeg2CZero rnsAssertQuadLinNeg2CZeroP2 assertLtQ witnessPair509 constRns
  isZeroWord orGate muxWord isEqWord andGate
  weierX3IR montY3SubIR weierDblLamIR


open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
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

def WeierLoose (env : Environment K) (P : Point) (m : MontRnsWire) : Prop :=
  (wordVal env m.1 : Fq) = (wordVal env m.1 : Fq) ∧
  wordVal env m.2.1 < 2 ^ 254 ∧
  WeierRepValid P (montRepOfEnv env (m.1, m.2.1, m.2.2.1)) ∧
  RnsRepresents env m.2.2.2.1 (wordVal env m.1) ∧
  RnsRepresents env m.2.2.2.2 (wordVal env m.2.1)
























end Solution.BabyJubJubScalarMulGF2.Short
