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
import Solution.BabyJubJubScalarMulGF2.DeferredGuard
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.WeierWitgen
import Solution.BabyJubJubScalarMulGF2.ZeroMask


section







/-!
# Short Weierstrass RNS Doubling & `x3` Step (`WeierRnsStep`)

Drops the `2 * A * u` linear term in doubling (`rnsAssertQuadLinNeg2CZero ... 0 ...`),
saving `3,469` allocs + `3,469` constraints = `6,938` per doubling.
-/

namespace Solution.BabyJubJubScalarMulGF2.WeierRnsStep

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
open Solution.BabyJubJubScalarMulGF2.DeferredGuard
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierWitgen

attribute [local irreducible] toRns rnsSub rnsAdd rnsSqr rnsMulConst rnsMul2 muxRns maskRns
 rnsAssertQuadLinZero rnsAssertQuadLinZeroP2 rnsAssertQuadLinNeg2CZero rnsAssertQuadLinNeg2CZeroP2 assertLtQ witnessPair508 constRns
 isZeroWord orGate muxWord isEqWord andGate
 weierX3IR508 montY3SubIR weierDblLamIR

/-! ## 0. Small Helpers & Bounds -/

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

set_option exponentiation.threshold 600 in
private theorem weier_x3_abs_bound30 {lam x1 x2 x3 k2 : ℕ}
    (hlam : lam < 2 ^ 254) (hx1 : x1 < 2 ^ 254) (hx2 : x2 < 2 ^ 254)
    (hx3 : x3 < 2 ^ 254) (hk2 : k2 < 2 ^ 255) :
    2 * |(lam : ℤ) * (lam : ℤ) - ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) -
      (q : ℤ) * (k2 : ℤ) + 4 * (q : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
  set B : ℤ := 2 ^ 508
  set E : ℤ := (lam : ℤ) * (lam : ℤ) - ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) -
      (q : ℤ) * (k2 : ℤ) + 4 * (q : ℤ)
  have hsq : (lam : ℤ) * (lam : ℤ) < B := by
    dsimp [B]; exact mul_word254_lt hlam hlam
  have hsq0 : 0 ≤ (lam : ℤ) * (lam : ℤ) := by positivity
  have hx1Z : (x1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx1
  have hx2Z : (x2 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx2
  have hx3Z : (x3 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx3
  have hxsum0 : 0 ≤ (x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ)) := by positivity
  have hxsum : (x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ)) < 4 * (2 ^ 254 : ℤ) := by linarith
  have hqZ : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := q_lt_49_248_Z
  have hkZ : (k2 : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk2
  have hqk : (q : ℤ) * (k2 : ℤ) < 49 * (2 ^ 503 : ℤ) := by
    calc (q : ℤ) * (k2 : ℤ)
        ≤ (q : ℤ) * (2 ^ 255 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hkZ) (by positivity)
      _ < (49 * (2 ^ 248 : ℤ)) * (2 ^ 255 : ℤ) := mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 49 * (2 ^ 503 : ℤ) := by norm_num
  have hqk0 : 0 ≤ (q : ℤ) * (k2 : ℤ) := by positivity
  have h4q : 4 * (q : ℤ) < 4 * (2 ^ 254 : ℤ) := by linarith [q_lt_2_254_Z]
  have h4q0 : 0 ≤ 4 * (q : ℤ) := by positivity
  have hupper : 10 * E < 17 * B := by
    have hsmall : (10 : ℤ) * (4 * (2 ^ 254 : ℤ)) < 7 * B := by
      dsimp [B]; norm_num
    dsimp [E]
    have h1 : 10 * ((lam : ℤ) * (lam : ℤ)) < 10 * B := by linarith
    have h2 : 0 ≤ 10 * ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) := by positivity
    have h3 : 0 ≤ 10 * ((q : ℤ) * (k2 : ℤ)) := by positivity
    have h4 : 10 * (4 * (q : ℤ)) < 10 * (4 * (2 ^ 254 : ℤ)) := by linarith
    linarith
  have hlower : 10 * (-E) < 17 * B := by
    have hle : -E ≤ ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) + (q : ℤ) * (k2 : ℤ) := by
      dsimp [E]; linarith [h4q0, hsq0]
    have hnum : (10 : ℤ) * (4 * (2 ^ 254 : ℤ) + 49 * (2 ^ 503 : ℤ)) < 17 * B := by
      dsimp [B]; norm_num
    have hsum : 10 * (((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) + (q : ℤ) * (k2 : ℤ)) <
        10 * (4 * (2 ^ 254 : ℤ) + 49 * (2 ^ 503 : ℤ)) := by linarith
    linarith
  have h10 : 10 * |E| < 17 * B := by
    rcases le_total 0 E with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; linarith
  have hB : B = (2 ^ 508 : ℤ) := rfl
  have hscaled : 5 * (2 * |E|) < 17 * (2 ^ 508 : ℤ) := by linarith
  have hL : (17 * (2 ^ 508 : ℤ)) < 5 * (rnsLimitTrunc 30 : ℤ) := by
    exact_mod_cast rnsLimitTrunc30_gt_17_5
  linarith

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

/-! ## 1. `WeierRnsWireValid` & `toWeierRns` -/

def WeierRnsWireValid (env : Environment K) (P : Point) (m : MontRnsWire) : Prop :=
  wordVal env m.1 < q ∧ wordVal env m.2.1 < q ∧
  WeierRepValid P (montRepOfEnv env (m.1, m.2.1, m.2.2.1)) ∧
  RnsRepresents env m.2.2.2.1 (wordVal env m.1) ∧
  RnsRepresents env m.2.2.2.2 (wordVal env m.2.1)

def WeierRnsWireValidNoLtX (env : Environment K) (P : Point) (m : MontRnsWire) : Prop :=
  (wordVal env m.1 : Fq) = (wordVal env m.1 : Fq) ∧
  wordVal env m.2.1 < q ∧
  WeierRepValid P (montRepOfEnv env (m.1, m.2.1, m.2.2.1)) ∧
  RnsRepresents env m.2.2.2.1 (wordVal env m.1) ∧
  RnsRepresents env m.2.2.2.2 (wordVal env m.2.1)

theorem weierRnsWireValid_to_noLtX {env : Environment K} {P : Point} {m : MontRnsWire}
    (hm : WeierRnsWireValid env P m) : WeierRnsWireValidNoLtX env P m :=
  ⟨rfl, hm.2.1, hm.2.2⟩

theorem toWeierRns_sound (env : Environment K) (P : Point) (m : MontWire)
    (hm : wordVal env m.1 < q ∧ wordVal env m.2.1 < q ∧ WeierRepValid P (montRepOfEnv env m)) :
    soundJudge env (toMontRns m) (fun r => WeierRnsWireValid env P r) :=
  soundJudge.bind (toRns_sound env pow2W_le_254 m.1) fun uR huR =>
  soundJudge.bind (toRns_sound env pow2W_le_254 m.2.1) fun vR hvR =>
  soundJudge.pure (m.1, m.2.1, m.2.2, uR, vR) ⟨hm.1, hm.2.1, hm.2.2, huR, hvR⟩

theorem toWeierRns_complete (env : ProverEnvironment K) (P : Point) (m : MontWire)
    (hm : wordVal env.toEnvironment m.1 < q ∧ wordVal env.toEnvironment m.2.1 < q ∧
      WeierRepValid P (montRepOfEnv env.toEnvironment m)) :
    completeJudge env (toMontRns m) (fun r => WeierRnsWireValid env.toEnvironment P r) :=
  completeJudge.bind (toRns_complete env pow2W_le_254 m.1) fun uR huR =>
  completeJudge.bind (toRns_complete env pow2W_le_254 m.2.1) fun vR hvR =>
  completeJudge.pure (m.1, m.2.1, m.2.2, uR, vR) ⟨hm.1, hm.2.1, hm.2.2, huR, hvR⟩

theorem lam_lt_of_guard {env : Environment K} (lam : Word 254)
    (hg : ¬ (((1 : Wire) + lam[253]'(by decide)).eval env =
             ((1 : Wire) + lam[252]'(by decide)).eval env ∧
             ((1 : Wire) + lam[252]'(by decide)).eval env =
             ((1 : Wire) + lam[251]'(by decide)).eval env ∧
             ((1 : Wire) + lam[251]'(by decide)).eval env = ((0 : Wire).eval env))) :
    wordVal env lam < 7 * 2 ^ 251 := by
  have heq := wordVal_pop env lam
  rw [wordVal_pop env lam.pop, wordVal_pop env lam.pop.pop] at heq
  simp only [Vector.getElem_pop'] at heq
  have hlo := wordVal_lt env lam.pop.pop.pop
  have hval1 : ∀ x : K, x.val = 1 → x = 1 := by
    intro x hx; rcases f2_cases x with rfl | rfl <;> simp at hx ⊢
  have hne : ¬ (((lam[253]'(by decide)).eval env).val = 1 ∧
               ((lam[252]'(by decide)).eval env).val = 1 ∧
               ((lam[251]'(by decide)).eval env).val = 1) := by
    rintro ⟨h1,h2,h3⟩
    apply hg
    have e1 := hval1 _ h1; have e2 := hval1 _ h2; have e3 := hval1 _ h3
    simp only [Expression.eval, e1, e2, e3]
    decide
  have hb : ∀ x : K, x.val = 0 ∨ x.val = 1 := fun x => by have := f2_val_lt x; omega
  rcases hb ((lam[253]'(by decide)).eval env) with h253 | h253 <;>
  rcases hb ((lam[252]'(by decide)).eval env) with h252 | h252 <;>
  rcases hb ((lam[251]'(by decide)).eval env) with h251 | h251
  all_goals try (exfalso; exact hne ⟨h253, h252, h251⟩)
  all_goals (simp only [h253, h252, h251] at heq; norm_num at heq ⊢; omega)

private theorem f2_one_add_eq_zero {x : K} (h : (1 : K) + x = 0) : x = 1 := by
  rcases f2_cases x with rfl | rfl <;> simp_all

theorem guard_ok_of_lt {env : Environment K} (lam : Word 254)
    (hlam : wordVal env lam < 7 * 2 ^ 251) :
    ¬ (((1 : Wire) + lam[253]'(by decide)).eval env =
       ((1 : Wire) + lam[252]'(by decide)).eval env ∧
       ((1 : Wire) + lam[252]'(by decide)).eval env =
       ((1 : Wire) + lam[251]'(by decide)).eval env ∧
       ((1 : Wire) + lam[251]'(by decide)).eval env = ((0 : Wire).eval env)) := by
  intro hg
  have hc0 : ((1 : Wire) + lam[251]'(by decide)).eval env = 0 := hg.2.2
  have hc1 : ((1 : Wire) + lam[252]'(by decide)).eval env = 0 := by
    rw [hg.2.1]; exact hc0
  have hc2 : ((1 : Wire) + lam[253]'(by decide)).eval env = 0 := by
    rw [hg.1, hg.2.1]; exact hc0
  have e251 : (lam[251]'(by decide)).eval env = 1 :=
    f2_one_add_eq_zero (by simpa [Expression.eval] using hc0)
  have e252 : (lam[252]'(by decide)).eval env = 1 :=
    f2_one_add_eq_zero (by simpa [Expression.eval] using hc1)
  have e253 : (lam[253]'(by decide)).eval env = 1 :=
    f2_one_add_eq_zero (by simpa [Expression.eval] using hc2)
  have heq := wordVal_pop env lam
  rw [wordVal_pop env lam.pop, wordVal_pop env lam.pop.pop] at heq
  simp only [Vector.getElem_pop'] at heq
  have hlo := wordVal_lt env lam.pop.pop.pop
  rw [e251, e252, e253] at heq
  have hv1 : ((1 : K)).val = 1 := by decide
  simp only [hv1] at heq
  omega



/-! ## 2. `weierX3StepRnsRet` & `weierX3StepRnsRetNoLt` -/





































/-! ## 2b. `weierX3DblStepRnsRet` & `weierX3DblStepRnsRetNoLt` -/

def weierX3DblStepRnsRet (lam x1 : Word 254) (lamR x1R : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let (x3, k2) ← witnessPair508 (weierX3IR508 lam x1 x1)
  let x3R ← toRns x3
  let k2R ← toRns k2
  DeferredGuard.guard ((1 : Wire) + lam[253]'(by decide)) ((1 : Wire) + lam[252]'(by decide)) ((1 : Wire) + lam[251]'(by decide)) (0 : Wire)
  rnsAssertSqrDblX3ZeroP2 (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))
  assertLtQ x3
  pure (x3, x3R)

def weierX3DblStepRnsRetCost : Count :=
  ⟨508, 0⟩ + toRnsCost 254 + toRnsCost 254 + ⟨1, 2⟩ +
  rnsAssertSqrDblX3ZeroP2Cost 29 q (4 * (q : ℤ)) + ⟨253, 254⟩

def weierX3DblStepRnsRetElab : ℕ :=
  508 + toRnsElab 254 + toRnsElab 254 + 1 +
  rnsAssertSqrDblX3ZeroP2Elab 29 q (4 * (q : ℤ)) + 253

theorem weierX3DblStepRnsRet_cost (lam x1 : Word 254) (lamR x1R : RnsVal) :
    CostIs (weierX3DblStepRnsRet lam x1 lamR x1R) weierX3DblStepRnsRetCost :=
  costIs_eq
    (CostIs.bind (witnessPair508_cost _) fun p2 =>
     CostIs.bind (toRns_cost p2.1) fun x3R =>
     CostIs.bind (toRns_cost p2.2) fun k2R =>
     CostIs.bind (DeferredGuard.guard_cost _ _ _ _) fun _ =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertSqrDblX3ZeroP2Cost 29 q (4 * (q : ℤ)))
       (rnsAssertSqrDblX3ZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))) rfl) fun _ =>
     CostIs.bind (assertLtQ_cost p2.1) fun _ => CostIs.pure _)
    (by
      dsimp only [weierX3DblStepRnsRetCost]
      rw [count_eta (toRnsCost 254), count_eta (toRnsCost 254),
        count_eta (rnsAssertSqrDblX3ZeroP2Cost 29 q (4 * (q : ℤ)))]
      simp only [count_add_assoc, count_add_zero])

theorem weierX3DblStepRnsRet_elab (lam x1 : Word 254) (lamR x1R : RnsVal) :
    ElabSpec (weierX3DblStepRnsRet lam x1 lamR x1R) weierX3DblStepRnsRetElab :=
  ElabSpec.eq
    (ElabSpec.bind (witnessPair508_elab _) fun p2 =>
     ElabSpec.bind (toRns_elab p2.1) fun x3R =>
     ElabSpec.bind (toRns_elab p2.2) fun k2R =>
     ElabSpec.bind (DeferredGuard.guard_elab _ _ _ _) fun _ =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertSqrDblX3ZeroP2Elab 29 q (4 * (q : ℤ)))
       (rnsAssertSqrDblX3ZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))) rfl) fun _ =>
     ElabSpec.bind (assertLtQ_elab p2.1) fun _ => ElabSpec.pure _)
    (by dsimp only [weierX3DblStepRnsRetElab]; omega)

theorem weierX3DblStepRnsRet_checked {aff : Prop} (lam x1 : Word 254) (lamR x1R : RnsVal)
    (hlam : aff → GF2Core.AffineW lam)
    (hlamR : aff → RnsAffine lamR) (hx1R : aff → RnsAffine x1R) :
    Checked aff (weierX3DblStepRnsRet lam x1 lamR x1R)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (witnessPair508_checked _ (isIR_weierX3IR508 lam x1 x1)) fun p2 hp2 =>
  Checked.bind (toRns_checked (fun h => (hp2 h).1)) fun x3R hx3R =>
  Checked.bind (toRns_checked (fun h => (hp2 h).2)) fun k2R hk2R =>
  Checked.bind (DeferredGuard.guard_checked _ _ _ _
    (fun h => affine_add (affine_const 1) (hlam h 253 (by decide)))
    (fun h => affine_add (affine_const 1) (hlam h 252 (by decide)))
    (fun h => affine_add (affine_const 1) (hlam h 251 (by decide)))
    (fun _ => affine_const 0)) fun _ _ =>
  Checked.bind (rnsAssertSqrDblX3ZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))
    hlamR hx1R hx3R hk2R) fun _ _ =>
  Checked.bind (assertLtQ_checked p2.1 (fun h => (hp2 h).1)) fun _ _ =>
  Checked.pure (p2.1, x3R) (fun h => ⟨(hp2 h).1, hx3R h⟩)

theorem weierX3DblStepRnsRet_safe {m : ℕ} (lam x1 : Word 254) (lamR x1R : RnsVal)
    (hlam : ReadsW m lam) (hx1 : ReadsW m x1)
    (hlamR : RnsReads m lamR) (hx1R : RnsReads m x1R) :
    Safe m (weierX3DblStepRnsRet lam x1 lamR x1R) (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) := by
  refine Safe.bind (witnessPair508_safe (weierX3IR508 lam x1 x1) (fun k hk _ _ hag =>
    eval_weierX3IR508_congr lam x1 x1
      (fun i hi => (hlam i hi).mono hk _ _ hag)
      (fun i hi => (hx1 i hi).mono hk _ _ hag)
      (fun i hi => (hx1 i hi).mono hk _ _ hag))) fun m1 hm1 p2 hp2 => ?_
  refine Safe.bind (toRns_safe hp2.1) fun m2 hm2 x3R hx3R => ?_
  refine Safe.bind (toRns_safe (readsW_mono hp2.2 hm2)) fun m3 hm3 k2R hk2R => ?_
  have h12 : m ≤ m2 := le_trans hm1 hm2
  have h13 : m ≤ m3 := le_trans h12 hm3
  refine Safe.bind (DeferredGuard.guard_safe _ _ _ _
    (Reads.add (Reads.const m3 1) ((hlam 253 (by decide)).mono h13))
    (Reads.add (Reads.const m3 1) ((hlam 252 (by decide)).mono h13))
    (Reads.add (Reads.const m3 1) ((hlam 251 (by decide)).mono h13))
    (Reads.const m3 0)) fun m4 hm4 _ _ => ?_
  have h14 : m ≤ m4 := le_trans h13 hm4
  refine Safe.bind (rnsAssertSqrDblX3ZeroP2_safe (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))
    (rnsReads_mono h14 hlamR) (rnsReads_mono h14 hx1R) (rnsReads_mono (le_trans hm3 hm4) hx3R) (rnsReads_mono hm4 hk2R)) fun m5 hm5 _ _ => ?_
  refine Safe.bind (assertLtQ_safe p2.1 (readsW_mono hp2.1 (le_trans hm2 (le_trans hm3 (le_trans hm4 hm5))))) fun m6 hm6 _ _ => ?_
  have h16 : m1 ≤ m6 := le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6)))
  exact Safe.pure (p2.1, x3R) fun _ hk =>
    ⟨readsW_mono hp2.1 (le_trans h16 hk),
     rnsReads_mono (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 hk)))) hx3R⟩



theorem weierX3DblStepRnsRet_complete (env : ProverEnvironment K) (lam x1 : Word 254) (lamR x1R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx1R : RnsRepresents env.toEnvironment x1R (wordVal env.toEnvironment x1)) :
    completeJudge env (weierX3DblStepRnsRet lam x1 lamR x1R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) ^ 2 - (wordVal env.toEnvironment x1 : Fq) - (wordVal env.toEnvironment x1 : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold weierX3DblStepRnsRet
  have hspec := weierX3Raw_spec hlam hx1 hx1
  have heval := eval_weierX3IR508 lam x1 x1 env
  rcases hraw : weierX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x1) with ⟨vx3, vk2⟩
  rw [hraw] at hspec
  dsimp only at hspec
  have hk254 : vk2 < 2 ^ 254 := by
    have h := weierX3Raw_quotient_lt254 hlam hx1 hx1
    rw [hraw] at h
    exact h
  have heval' : (weierX3IR508 lam x1 x1).eval env = pairBitsVec508 vx3 vk2 := by
    rw [heval]; unfold weierX3Value508; have hraw' := hraw; unfold weierX3Raw at hraw'; dsimp only at hraw'; rcases Prod.mk.inj hraw' with ⟨h1, h2⟩; rw [h1, h2]
  clear heval; rename' heval' => heval
  refine completeJudge.bind (witnessPair508_complete env _ (lt_trans hspec.1 q_lt_2_254) hk254 heval) fun p2 hp2 => ?_
  have hx3lt : wordVal env.toEnvironment p2.1 < q := by rw [hp2.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q =
      wordVal env.toEnvironment p2.2 * q + wordVal env.toEnvironment p2.1 +
      wordVal env.toEnvironment x1 + wordVal env.toEnvironment x1 := by
    rw [hp2.1, hp2.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      (2 * (wordVal env.toEnvironment x1 : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + 4 * (q : ℤ) = 0 := by
    have hgen : ∀ a b d e f : ℕ, a * a + 4 * f = e * f + d + b + b →
        (a : ℤ) * a - (2 * b + d) - f * e + 4 * f = 0 := by
      intro a b d e f h; zify at h; linarith only [h]
    exact hgen _ _ _ _ _ hnat
  refine completeJudge.bind (toRns_complete env pow2W_le_254 p2.1) fun x3R hx3R => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_254 p2.2) fun k2R hk2R => ?_
  refine completeJudge.bind (DeferredGuard.guard_complete env _ _ _ _
    (guard_ok_of_lt lam (lt_trans hlam (by decide : q < 7 * 2 ^ 251)))) fun _ _ => ?_
  refine completeJudge.bind (rnsAssertSqrDblX3ZeroP2_complete env (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R
    q (4 * (q : ℤ)) (wordVal env.toEnvironment lam : ℤ) (wordVal env.toEnvironment x1 : ℤ)
    (wordVal env.toEnvironment p2.1 : ℤ) (wordVal env.toEnvironment p2.2 : ℤ)
    hlamR hx1R hx3R hk2R heqZ) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env p2.1 hx3lt) fun _ _ => ?_
  refine completeJudge.pure (p2.1, x3R) ⟨hx3lt, ?_, hx3R⟩
  have heqZ' : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      ((wordVal env.toEnvironment x1 : ℤ) + ((wordVal env.toEnvironment x1 : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ))) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + 4 * (q : ℤ) = 0 := by
    convert heqZ using 1; ring
  exact weier_x3_fq_of_Z heqZ'

def weierX3DblStepRnsRetNoLt (lam x1 : Word 254) (lamR x1R : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let (x3, k2) ← witnessPair508 (weierX3IR508 lam x1 x1)
  let x3R ← toRns x3
  let k2R ← toRns k2
  DeferredGuard.guard ((1 : Wire) + lam[253]'(by decide)) ((1 : Wire) + lam[252]'(by decide)) ((1 : Wire) + lam[251]'(by decide)) (0 : Wire)
  rnsAssertSqrDblX3ZeroP2 (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))
  pure (x3, x3R)

def weierX3DblStepRnsRetNoLtCost : Count :=
  ⟨508, 0⟩ + toRnsCost 254 + toRnsCost 254 + ⟨1, 2⟩ +
  rnsAssertSqrDblX3ZeroP2Cost 29 q (4 * (q : ℤ))

def weierX3DblStepRnsRetNoLtElab : ℕ :=
  508 + toRnsElab 254 + toRnsElab 254 + 1 +
  rnsAssertSqrDblX3ZeroP2Elab 29 q (4 * (q : ℤ))

theorem weierX3DblStepRnsRetNoLt_cost (lam x1 : Word 254) (lamR x1R : RnsVal) :
    CostIs (weierX3DblStepRnsRetNoLt lam x1 lamR x1R) weierX3DblStepRnsRetNoLtCost :=
  costIs_eq
    (CostIs.bind (witnessPair508_cost _) fun p2 =>
     CostIs.bind (toRns_cost p2.1) fun x3R =>
     CostIs.bind (toRns_cost p2.2) fun k2R =>
     CostIs.bind (DeferredGuard.guard_cost _ _ _ _) fun _ =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertSqrDblX3ZeroP2Cost 29 q (4 * (q : ℤ)))
       (rnsAssertSqrDblX3ZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))) rfl) fun _ =>
     CostIs.pure _)
    (by
      dsimp only [weierX3DblStepRnsRetNoLtCost]
      rw [count_eta (toRnsCost 254), count_eta (toRnsCost 254),
        count_eta (rnsAssertSqrDblX3ZeroP2Cost 29 q (4 * (q : ℤ)))]
      simp only [count_add_assoc, count_add_zero])

theorem weierX3DblStepRnsRetNoLt_elab (lam x1 : Word 254) (lamR x1R : RnsVal) :
    ElabSpec (weierX3DblStepRnsRetNoLt lam x1 lamR x1R) weierX3DblStepRnsRetNoLtElab :=
  ElabSpec.eq
    (ElabSpec.bind (witnessPair508_elab _) fun p2 =>
     ElabSpec.bind (toRns_elab p2.1) fun x3R =>
     ElabSpec.bind (toRns_elab p2.2) fun k2R =>
     ElabSpec.bind (DeferredGuard.guard_elab _ _ _ _) fun _ =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertSqrDblX3ZeroP2Elab 29 q (4 * (q : ℤ)))
       (rnsAssertSqrDblX3ZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))) rfl) fun _ =>
     ElabSpec.pure _)
    (by dsimp only [weierX3DblStepRnsRetNoLtElab]; omega)

theorem weierX3DblStepRnsRetNoLt_checked {aff : Prop} (lam x1 : Word 254) (lamR x1R : RnsVal)
    (hlam : aff → GF2Core.AffineW lam)
    (hlamR : aff → RnsAffine lamR) (hx1R : aff → RnsAffine x1R) :
    Checked aff (weierX3DblStepRnsRetNoLt lam x1 lamR x1R)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (witnessPair508_checked _ (isIR_weierX3IR508 lam x1 x1)) fun p2 hp2 =>
  Checked.bind (toRns_checked (fun h => (hp2 h).1)) fun x3R hx3R =>
  Checked.bind (toRns_checked (fun h => (hp2 h).2)) fun k2R hk2R =>
  Checked.bind (DeferredGuard.guard_checked _ _ _ _
    (fun h => affine_add (affine_const 1) (hlam h 253 (by decide)))
    (fun h => affine_add (affine_const 1) (hlam h 252 (by decide)))
    (fun h => affine_add (affine_const 1) (hlam h 251 (by decide)))
    (fun _ => affine_const 0)) fun _ _ =>
  Checked.bind (rnsAssertSqrDblX3ZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))
    hlamR hx1R hx3R hk2R) fun _ _ =>
  Checked.pure (p2.1, x3R) (fun h => ⟨(hp2 h).1, hx3R h⟩)

theorem weierX3DblStepRnsRetNoLt_safe {m : ℕ} (lam x1 : Word 254) (lamR x1R : RnsVal)
    (hlam : ReadsW m lam) (hx1 : ReadsW m x1)
    (hlamR : RnsReads m lamR) (hx1R : RnsReads m x1R) :
    Safe m (weierX3DblStepRnsRetNoLt lam x1 lamR x1R) (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) := by
  refine Safe.bind (witnessPair508_safe (weierX3IR508 lam x1 x1) (fun k hk _ _ hag =>
    eval_weierX3IR508_congr lam x1 x1
      (fun i hi => (hlam i hi).mono hk _ _ hag)
      (fun i hi => (hx1 i hi).mono hk _ _ hag)
      (fun i hi => (hx1 i hi).mono hk _ _ hag))) fun m1 hm1 p2 hp2 => ?_
  refine Safe.bind (toRns_safe hp2.1) fun m2 hm2 x3R hx3R => ?_
  refine Safe.bind (toRns_safe (readsW_mono hp2.2 hm2)) fun m3 hm3 k2R hk2R => ?_
  have h12 : m ≤ m2 := le_trans hm1 hm2
  have h13 : m ≤ m3 := le_trans h12 hm3
  refine Safe.bind (DeferredGuard.guard_safe _ _ _ _
    (Reads.add (Reads.const m3 1) ((hlam 253 (by decide)).mono h13))
    (Reads.add (Reads.const m3 1) ((hlam 252 (by decide)).mono h13))
    (Reads.add (Reads.const m3 1) ((hlam 251 (by decide)).mono h13))
    (Reads.const m3 0)) fun m4 hm4 _ _ => ?_
  have h14 : m ≤ m4 := le_trans h13 hm4
  refine Safe.bind (rnsAssertSqrDblX3ZeroP2_safe (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R q (4 * (q : ℤ))
    (rnsReads_mono h14 hlamR) (rnsReads_mono h14 hx1R) (rnsReads_mono (le_trans hm3 hm4) hx3R) (rnsReads_mono hm4 hk2R)) fun m5 hm5 _ _ => ?_
  have h15 : m1 ≤ m5 := le_trans hm2 (le_trans hm3 (le_trans hm4 hm5))
  exact Safe.pure (p2.1, x3R) fun _ hk =>
    ⟨readsW_mono hp2.1 (le_trans h15 hk),
     rnsReads_mono (le_trans hm3 (le_trans hm4 (le_trans hm5 hk))) hx3R⟩



theorem weierX3DblStepRnsRetNoLt_complete (env : ProverEnvironment K) (lam x1 : Word 254) (lamR x1R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx1R : RnsRepresents env.toEnvironment x1R (wordVal env.toEnvironment x1)) :
    completeJudge env (weierX3DblStepRnsRetNoLt lam x1 lamR x1R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) ^ 2 - (wordVal env.toEnvironment x1 : Fq) - (wordVal env.toEnvironment x1 : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold weierX3DblStepRnsRetNoLt
  have hspec := weierX3Raw_spec hlam hx1 hx1
  have heval := eval_weierX3IR508 lam x1 x1 env
  rcases hraw : weierX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x1) with ⟨vx3, vk2⟩
  rw [hraw] at hspec
  dsimp only at hspec
  have hk254 : vk2 < 2 ^ 254 := by
    have h := weierX3Raw_quotient_lt254 hlam hx1 hx1
    rw [hraw] at h
    exact h
  have heval' : (weierX3IR508 lam x1 x1).eval env = pairBitsVec508 vx3 vk2 := by
    rw [heval]; unfold weierX3Value508; have hraw' := hraw; unfold weierX3Raw at hraw'; dsimp only at hraw'; rcases Prod.mk.inj hraw' with ⟨h1, h2⟩; rw [h1, h2]
  clear heval; rename' heval' => heval
  refine completeJudge.bind (witnessPair508_complete env _ (lt_trans hspec.1 q_lt_2_254) hk254 heval) fun p2 hp2 => ?_
  have hx3lt : wordVal env.toEnvironment p2.1 < q := by rw [hp2.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q =
      wordVal env.toEnvironment p2.2 * q + wordVal env.toEnvironment p2.1 +
      wordVal env.toEnvironment x1 + wordVal env.toEnvironment x1 := by
    rw [hp2.1, hp2.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      (2 * (wordVal env.toEnvironment x1 : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + 4 * (q : ℤ) = 0 := by
    have hgen : ∀ a b d e f : ℕ, a * a + 4 * f = e * f + d + b + b →
        (a : ℤ) * a - (2 * b + d) - f * e + 4 * f = 0 := by
      intro a b d e f h; zify at h; linarith only [h]
    exact hgen _ _ _ _ _ hnat
  refine completeJudge.bind (toRns_complete env pow2W_le_254 p2.1) fun x3R hx3R => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_254 p2.2) fun k2R hk2R => ?_
  refine completeJudge.bind (DeferredGuard.guard_complete env _ _ _ _
    (guard_ok_of_lt lam (lt_trans hlam (by decide : q < 7 * 2 ^ 251)))) fun _ _ => ?_
  refine completeJudge.bind (rnsAssertSqrDblX3ZeroP2_complete env (pw := 29) (by decide) (by simp [pow2W]) lamR x1R x3R k2R
    q (4 * (q : ℤ)) (wordVal env.toEnvironment lam : ℤ) (wordVal env.toEnvironment x1 : ℤ)
    (wordVal env.toEnvironment p2.1 : ℤ) (wordVal env.toEnvironment p2.2 : ℤ)
    hlamR hx1R hx3R hk2R heqZ) fun _ _ => ?_
  refine completeJudge.pure (p2.1, x3R) ⟨hx3lt, ?_, hx3R⟩
  have heqZ' : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      ((wordVal env.toEnvironment x1 : ℤ) + ((wordVal env.toEnvironment x1 : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ))) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + 4 * (q : ℤ) = 0 := by
    convert heqZ using 1; ring
  exact weier_x3_fq_of_Z heqZ'

/-! ## 3. `weierDblRns` & `weierDblRnsNoLtX` -/


/-- If the input is infinity the output coordinates are unconstrained.
    The slope fallback can therefore depend only on the ordinate. -/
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

def weierDblRns (m : MontRnsWire) : Circuit K MontRnsWire := do
  let isV0 ← isZeroWord m.2.1
  let outInf ← orGate m.2.2.1 isV0
  let u2R ← rnsSqr m.2.2.2.1
  let twoVR ← thinDouble m.2.2.2.2
  let denR ← maskRns isV0 twoVR
  let (lam, klam) ← witnessPair510 (weierDblLamIR m.1 m.2.1 isV0)
  let lamR ← toRns lam
  let klamR ← toRns klam
  rnsAssertQuadLinNeg2CZeroP2 (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
  let (x3, x3R) ← weierX3DblStepRnsRet lam m.1 lamR m.2.2.2.1
  let (y3, y3R) ← montY3StepRnsSubRet lam m.1 x3 m.2.1 lamR m.2.2.2.1 x3R m.2.2.2.2
  pure (x3, y3, outInf, x3R, y3R)

def weierDblRnsCost : Count :=
  ⟨254, 254⟩ + ⟨1, 1⟩ +
  rnsSqrCost +
  thinDoubleCost + ⟨maskRnsWidth, maskRnsWidth⟩ +
  ⟨510, 0⟩ + toRnsCost 254 + toRnsCost 256 +
  rnsAssertQuadLinNeg2CZeroP2Cost 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) +
  weierX3DblStepRnsRetCost + montY3StepRnsSubRetCost

def weierDblRnsElab : ℕ :=
  254 + 1 +
  rnsSqrElab +
  thinDoubleElab + maskRnsWidth +
  510 + toRnsElab 254 + toRnsElab 256 +
  rnsAssertQuadLinNeg2CZeroP2Elab 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) +
  weierX3DblStepRnsRetElab + montY3StepRnsSubRetElab

theorem weierDblRnsCost_alloc : weierDblRnsCost.allocations = weierDblRnsElab := by rfl

theorem weierDblRns_cost (m : MontRnsWire) :
    CostIs (weierDblRns m) weierDblRnsCost :=
  costIs_eq
    (CostIs.bind (isZeroWord_cost m.2.1) fun isV0 =>
     CostIs.bind (orGate_cost m.2.2.1 isV0) fun outInf =>
     CostIs.bind (rnsSqr_cost m.2.2.2.1) fun u2R =>
     CostIs.bind (thinDouble_cost m.2.2.2.2) fun twoVR =>
     CostIs.bind (maskRns_cost isV0 twoVR) fun denR =>
     CostIs.bind (witnessPair510_cost _) fun plam =>
     CostIs.bind (toRns_cost plam.1) fun lamR =>
     CostIs.bind (toRns_cost plam.2) fun klamR =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinNeg2CZeroP2Cost 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) (rnsAssertQuadLinNeg2CZeroP2_cost (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) rfl) fun _ =>
     CostIs.bind (weierX3DblStepRnsRet_cost plam.1 m.1 lamR m.2.2.2.1) fun px3 =>
     CostIs.bind (montY3StepRnsSubRet_cost plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun _ =>
     CostIs.pure _)
    (by
      dsimp only [weierDblRnsCost]
      rw [count_eta rnsSqrCost, count_eta thinDoubleCost, count_eta (toRnsCost 254),
        count_eta (toRnsCost 256),
        count_eta (rnsAssertQuadLinNeg2CZeroP2Cost 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))),
        count_eta weierX3DblStepRnsRetCost, count_eta montY3StepRnsSubRetCost]
      simp only [count_add_assoc, count_add_zero])

theorem weierDblRns_elab (m : MontRnsWire) :
    ElabSpec (weierDblRns m) weierDblRnsElab :=
  ElabSpec.eq
    (ElabSpec.bind (isZeroWord_elab m.2.1) fun isV0 =>
     ElabSpec.bind (orGate_elab m.2.2.1 isV0) fun outInf =>
     ElabSpec.bind (rnsSqr_elab m.2.2.2.1) fun u2R =>
     ElabSpec.bind (thinDouble_elab m.2.2.2.2) fun twoVR =>
     ElabSpec.bind (maskRns_elab isV0 twoVR) fun denR =>
     ElabSpec.bind (witnessPair510_elab _) fun plam =>
     ElabSpec.bind (toRns_elab plam.1) fun lamR =>
     ElabSpec.bind (toRns_elab plam.2) fun klamR =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinNeg2CZeroP2Elab 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))))
      (rnsAssertQuadLinNeg2CZeroP2_elab (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) rfl) fun _ =>
     ElabSpec.bind (weierX3DblStepRnsRet_elab plam.1 m.1 lamR m.2.2.2.1) fun px3 =>
     ElabSpec.bind (montY3StepRnsSubRet_elab plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun _ =>
     ElabSpec.pure _)
    (by dsimp only [weierDblRnsElab]; omega)

theorem weierDblRns_checked {aff : Prop} (m : MontRnsWire) (hm : aff → AffineMR m) :
    Checked aff (weierDblRns m) AffineMR :=
  Checked.bind (isZeroWord_checked m.2.1 (fun h => (hm h).2.1)) fun isV0 hisV0 =>
  Checked.bind (orGate_checked m.2.2.1 isV0 (fun h => (hm h).2.2.1) hisV0) fun outInf houtInf =>
  Checked.bind (rnsSqr_checked (fun h => (hm h).2.2.2.1)) fun u2R hu2R =>
  Checked.bind (thinDouble_checked (fun h => (hm h).2.2.2.2)) fun twoVR htwoVR =>
  Checked.bind (maskRns_checked isV0 twoVR hisV0 htwoVR) fun denR hdenR =>
  Checked.bind (witnessPair510_checked _ (isIR_weierDblLamIR m.1 m.2.1 isV0)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (toRns_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (rnsAssertQuadLinNeg2CZeroP2_checked (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
    (fun h => ⟨hlamR h, hdenR h⟩) hklamR hu2R (fun h => (hm h).2.2.2.1)) fun _ _ =>
  Checked.bind (weierX3DblStepRnsRet_checked plam.1 m.1 lamR m.2.2.2.1
    (fun h => (hplam h).1) hlamR (fun h => (hm h).2.2.2.1)) fun px3 hpx3 =>
  Checked.bind (montY3StepRnsSubRet_checked plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hlamR (fun h => (hm h).2.2.2.1) (fun h => (hpx3 h).2) (fun h => (hm h).2.2.2.2)) fun py3 hpy3 =>
  Checked.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun h =>
    ⟨(hpx3 h).1, (hpy3 h).1, houtInf h, (hpx3 h).2, (hpy3 h).2⟩

theorem weierDblRns_safe {k : ℕ} (m : MontRnsWire) (hm : ReadsMR k m) :
    Safe k (weierDblRns m) ReadsMR := by
  refine Safe.bind (isZeroWord_safe m.2.1 hm.2.1) fun m1 h1 isV0 hisV0 => ?_
  have hm1 := readsMR_mono hm h1
  refine Safe.bind (orGate_safe m.2.2.1 isV0 hm1.2.2.1 hisV0) fun m2 h2 outInf houtInf => ?_
  have hm2 := readsMR_mono hm1 h2
  refine Safe.bind (rnsSqr_safe hm2.2.2.2.1) fun m3 h3 u2R hu2R => ?_
  have hm3 := readsMR_mono hm2 h3; have hout3 := houtInf.mono h3
  refine Safe.bind (thinDouble_safe hm3.2.2.2.2) fun m6 h6 twoVR htwoVR => ?_
  have hm6 := readsMR_mono hm3 h6; have hout6 := hout3.mono h6
  have hzero6 := hisV0.mono (le_trans h2 (le_trans h3 h6))
  have hu2_6 := rnsReads_mono h6 hu2R
  refine Safe.bind (maskRns_safe isV0 twoVR hzero6 htwoVR) fun m7 h7 denR hdenR => ?_
  have hm7 := readsMR_mono hm6 h7; have hout7 := hout6.mono h7
  refine Safe.bind (witnessPair510_safe (weierDblLamIR m.1 m.2.1 isV0) (fun k' hk _ _ hag =>
    eval_weierDblLamIR_congr m.1 m.2.1 isV0
      (fun i hi => (hm7.1 i hi).mono hk _ _ hag)
      (fun i hi => (hm7.2.1 i hi).mono hk _ _ hag)
      ((hzero6.mono h7).mono hk _ _ hag))) fun m8 h8 plam hplam => ?_
  have hm8 := readsMR_mono hm7 h8; have hout8 := hout7.mono h8
  have hden8 := rnsReads_mono h8 hdenR
  refine Safe.bind (toRns_safe hplam.1) fun m9 h9 lamR hlamR => ?_
  have hm9 := readsMR_mono hm8 h9; have hout9 := hout8.mono h9
  have hden9 := rnsReads_mono h9 hden8; have hplam9 := And.intro (readsW_mono hplam.1 h9) (readsW_mono hplam.2 h9)
  refine Safe.bind (toRns_safe hplam9.2) fun m10 h10 klamR hklamR => ?_
  have hm10 := readsMR_mono hm9 h10; have hout10 := hout9.mono h10
  have hden10 := rnsReads_mono h10 hden9; have hlamR10 := rnsReads_mono h10 hlamR
  have hplam10 := readsW_mono hplam9.1 h10
  have hu2_10 : RnsReads m10 u2R := rnsReads_mono (by omega) hu2_6
  refine Safe.bind (rnsAssertQuadLinNeg2CZeroP2_safe (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
    ⟨hlamR10, hden10⟩ hklamR hu2_10 hm10.2.2.2.1) fun m11 h11 _ _ => ?_
  have hm12 := readsMR_mono hm10 h11; have hout12 := hout10.mono h11
  have hlamR12 := rnsReads_mono h11 hlamR10; have hplam12 := readsW_mono hplam10 h11
  refine Safe.bind (weierX3DblStepRnsRet_safe plam.1 m.1 lamR m.2.2.2.1
    hplam12 hm12.1 hlamR12 hm12.2.2.2.1) fun m13 h13 px3 hpx3 => ?_
  have hm13 := readsMR_mono hm12 h13; have hout13 := hout12.mono h13
  have hlamR13 := rnsReads_mono h13 hlamR12; have hplam13 := readsW_mono hplam12 h13
  refine Safe.bind (montY3StepRnsSubRet_safe plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hplam13 hm13.1 hpx3.1 hm13.2.1 hlamR13 hm13.2.2.2.1 hpx3.2 hm13.2.2.2.2) fun m14 h14 py3 hpy3 => ?_
  exact Safe.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun _ hk =>
    ⟨readsW_mono hpx3.1 (le_trans h14 hk), readsW_mono hpy3.1 hk,
     hout13.mono (le_trans h14 hk),
     rnsReads_mono (le_trans h14 hk) hpx3.2, rnsReads_mono hk hpy3.2⟩



theorem weierDblRns_complete (env : ProverEnvironment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : WeierRnsWireValid env.toEnvironment P m) :
    completeJudge env (weierDblRns m) (fun r => WeierRnsWireValid env.toEnvironment (add P P) r) :=
  completeJudge.bind (isZeroWord_complete env m.2.1) fun isV0 hisV0 =>
  completeJudge.bind (orGate_complete env m.2.2.1 isV0) fun outInf houtInf =>
  completeJudge.bind (rnsSqr_complete env hm.2.2.2.1) fun u2R hu2R =>
  completeJudge.bind (thinDouble_complete env hm.2.2.2.2) fun twoVR htwoVR =>
  completeJudge.bind (maskRns_complete env isV0 twoVR htwoVR (by intro hz; rw [hisV0.mp hz]; simp)) fun denR hdenR => by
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
    refine completeJudge.bind (toRns_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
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
    refine completeJudge.bind (slopeP2_complete env (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1
      q 3 0 ((dblBiasQ : ℤ) - (aW_nat : ℤ))
      ((wordVal env.toEnvironment plam.1 : ℤ) *
        (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)))
      (wordVal env.toEnvironment plam.2 : ℤ)
      ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ))
      (wordVal env.toEnvironment m.1 : ℤ)
      ⟨_, _, hlamR, hdenR, by split <;> ring⟩ hklamR hu2R hm.2.2.2.1 heqZ) fun _ _ => ?_
    refine completeJudge.bind (weierX3DblStepRnsRet_complete env plam.1 m.1 lamR m.2.2.2.1
      hlamLt hm.1 hlamR hm.2.2.2.1) fun px3 ⟨hx3lt, hx3eq, hx3R⟩ => ?_
    refine completeJudge.bind (montY3StepRnsSubRet_complete env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
      hlamLt hm.1 hx3lt hm.2.1 hlamR hm.2.2.2.1 hx3R hm.2.2.2.2) fun py3 ⟨hy3lt, hy3eq, hy3R⟩ => ?_
    refine completeJudge.pure (px3.1, py3.1, outInf, px3.2, py3.2) ⟨hx3lt, hy3lt, ?_, hx3R, hy3R⟩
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
    have hv3_eq : (wordVal env.toEnvironment py3.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) * (mr.u - (wordVal env.toEnvironment px3.1 : Fq)) - mr.v := hy3eq
    have hspec2 := weierDblGuard_spec hP hm.2.2.1 hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env.toEnvironment = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env.toEnvironment ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [decide_eq_false hne, decide_eq_false hi]
    unfold montRepOfEnv
    rw [hdec]; exact hspec2



def weierDblRnsNoLtX (m : MontRnsWire) : Circuit K MontRnsWire := do
  let isV0 ← isZeroWord m.2.1
  let outInf ← orGate m.2.2.1 isV0
  let u2R ← rnsSqr m.2.2.2.1
  let twoVR ← thinDouble m.2.2.2.2
  let denR ← maskRns isV0 twoVR
  let (lam, klam) ← witnessPair510 (weierDblLamIR m.1 m.2.1 isV0)
  let lamR ← toRns lam
  let klamR ← toRns klam
  rnsAssertQuadLinNeg2CZeroP2 (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
  let (x3, x3R) ← weierX3DblStepRnsRetNoLt lam m.1 lamR m.2.2.2.1
  let (y3, y3R) ← montY3StepRnsSubRet lam m.1 x3 m.2.1 lamR m.2.2.2.1 x3R m.2.2.2.2
  pure (x3, y3, outInf, x3R, y3R)

def weierDblRnsNoLtXCost : Count :=
  ⟨254, 254⟩ + ⟨1, 1⟩ +
  rnsSqrCost +
  thinDoubleCost + ⟨maskRnsWidth, maskRnsWidth⟩ +
  ⟨510, 0⟩ + toRnsCost 254 + toRnsCost 256 +
  rnsAssertQuadLinNeg2CZeroP2Cost 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) +
  weierX3DblStepRnsRetNoLtCost + montY3StepRnsSubRetCost

def weierDblRnsNoLtXElab : ℕ :=
  254 + 1 +
  rnsSqrElab +
  thinDoubleElab + maskRnsWidth +
  510 + toRnsElab 254 + toRnsElab 256 +
  rnsAssertQuadLinNeg2CZeroP2Elab 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) +
  weierX3DblStepRnsRetNoLtElab + montY3StepRnsSubRetElab

theorem weierDblRnsNoLtXCost_alloc : weierDblRnsNoLtXCost.allocations = weierDblRnsNoLtXElab := by rfl

theorem weierDblRnsNoLtX_cost (m : MontRnsWire) :
    CostIs (weierDblRnsNoLtX m) weierDblRnsNoLtXCost :=
  costIs_eq
    (CostIs.bind (isZeroWord_cost m.2.1) fun isV0 =>
     CostIs.bind (orGate_cost m.2.2.1 isV0) fun outInf =>
     CostIs.bind (rnsSqr_cost m.2.2.2.1) fun u2R =>
     CostIs.bind (thinDouble_cost m.2.2.2.2) fun twoVR =>
     CostIs.bind (maskRns_cost isV0 twoVR) fun denR =>
     CostIs.bind (witnessPair510_cost _) fun plam =>
     CostIs.bind (toRns_cost plam.1) fun lamR =>
     CostIs.bind (toRns_cost plam.2) fun klamR =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinNeg2CZeroP2Cost 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) (rnsAssertQuadLinNeg2CZeroP2_cost (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) rfl) fun _ =>
     CostIs.bind (weierX3DblStepRnsRetNoLt_cost plam.1 m.1 lamR m.2.2.2.1) fun px3 =>
     CostIs.bind (montY3StepRnsSubRet_cost plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun _ =>
     CostIs.pure _)
    (by
      dsimp only [weierDblRnsNoLtXCost]
      rw [count_eta rnsSqrCost, count_eta thinDoubleCost, count_eta (toRnsCost 254),
        count_eta (toRnsCost 256),
        count_eta (rnsAssertQuadLinNeg2CZeroP2Cost 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))),
        count_eta weierX3DblStepRnsRetNoLtCost, count_eta montY3StepRnsSubRetCost]
      simp only [count_add_assoc, count_add_zero])

theorem weierDblRnsNoLtX_elab (m : MontRnsWire) :
    ElabSpec (weierDblRnsNoLtX m) weierDblRnsNoLtXElab :=
  ElabSpec.eq
    (ElabSpec.bind (isZeroWord_elab m.2.1) fun isV0 =>
     ElabSpec.bind (orGate_elab m.2.2.1 isV0) fun outInf =>
     ElabSpec.bind (rnsSqr_elab m.2.2.2.1) fun u2R =>
     ElabSpec.bind (thinDouble_elab m.2.2.2.2) fun twoVR =>
     ElabSpec.bind (maskRns_elab isV0 twoVR) fun denR =>
     ElabSpec.bind (witnessPair510_elab _) fun plam =>
     ElabSpec.bind (toRns_elab plam.1) fun lamR =>
     ElabSpec.bind (toRns_elab plam.2) fun klamR =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinNeg2CZeroP2Elab 32 .mul (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))))
      (rnsAssertQuadLinNeg2CZeroP2_elab (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) rfl) fun _ =>
     ElabSpec.bind (weierX3DblStepRnsRetNoLt_elab plam.1 m.1 lamR m.2.2.2.1) fun px3 =>
     ElabSpec.bind (montY3StepRnsSubRet_elab plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun _ =>
     ElabSpec.pure _)
    (by dsimp only [weierDblRnsNoLtXElab]; omega)

theorem weierDblRnsNoLtX_checked {aff : Prop} (m : MontRnsWire) (hm : aff → AffineMR m) :
    Checked aff (weierDblRnsNoLtX m) AffineMR :=
  Checked.bind (isZeroWord_checked m.2.1 (fun h => (hm h).2.1)) fun isV0 hisV0 =>
  Checked.bind (orGate_checked m.2.2.1 isV0 (fun h => (hm h).2.2.1) hisV0) fun outInf houtInf =>
  Checked.bind (rnsSqr_checked (fun h => (hm h).2.2.2.1)) fun u2R hu2R =>
  Checked.bind (thinDouble_checked (fun h => (hm h).2.2.2.2)) fun twoVR htwoVR =>
  Checked.bind (maskRns_checked isV0 twoVR hisV0 htwoVR) fun denR hdenR =>
  Checked.bind (witnessPair510_checked _ (isIR_weierDblLamIR m.1 m.2.1 isV0)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (toRns_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (rnsAssertQuadLinNeg2CZeroP2_checked (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
    (fun h => ⟨hlamR h, hdenR h⟩) hklamR hu2R (fun h => (hm h).2.2.2.1)) fun _ _ =>
  Checked.bind (weierX3DblStepRnsRetNoLt_checked plam.1 m.1 lamR m.2.2.2.1
    (fun h => (hplam h).1) hlamR (fun h => (hm h).2.2.2.1)) fun px3 hpx3 =>
  Checked.bind (montY3StepRnsSubRet_checked plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hlamR (fun h => (hm h).2.2.2.1) (fun h => (hpx3 h).2) (fun h => (hm h).2.2.2.2)) fun py3 hpy3 =>
  Checked.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun h =>
    ⟨(hpx3 h).1, (hpy3 h).1, houtInf h, (hpx3 h).2, (hpy3 h).2⟩

theorem weierDblRnsNoLtX_safe {k : ℕ} (m : MontRnsWire) (hm : ReadsMR k m) :
    Safe k (weierDblRnsNoLtX m) ReadsMR := by
  refine Safe.bind (isZeroWord_safe m.2.1 hm.2.1) fun m1 h1 isV0 hisV0 => ?_
  have hm1 := readsMR_mono hm h1
  refine Safe.bind (orGate_safe m.2.2.1 isV0 hm1.2.2.1 hisV0) fun m2 h2 outInf houtInf => ?_
  have hm2 := readsMR_mono hm1 h2
  refine Safe.bind (rnsSqr_safe hm2.2.2.2.1) fun m3 h3 u2R hu2R => ?_
  have hm3 := readsMR_mono hm2 h3; have hout3 := houtInf.mono h3
  refine Safe.bind (thinDouble_safe hm3.2.2.2.2) fun m6 h6 twoVR htwoVR => ?_
  have hm6 := readsMR_mono hm3 h6; have hout6 := hout3.mono h6
  have hzero6 := hisV0.mono (le_trans h2 (le_trans h3 h6))
  have hu2_6 := rnsReads_mono h6 hu2R
  refine Safe.bind (maskRns_safe isV0 twoVR hzero6 htwoVR) fun m7 h7 denR hdenR => ?_
  have hm7 := readsMR_mono hm6 h7; have hout7 := hout6.mono h7
  refine Safe.bind (witnessPair510_safe (weierDblLamIR m.1 m.2.1 isV0) (fun k' hk _ _ hag =>
    eval_weierDblLamIR_congr m.1 m.2.1 isV0
      (fun i hi => (hm7.1 i hi).mono hk _ _ hag)
      (fun i hi => (hm7.2.1 i hi).mono hk _ _ hag)
      ((hzero6.mono h7).mono hk _ _ hag))) fun m8 h8 plam hplam => ?_
  have hm8 := readsMR_mono hm7 h8; have hout8 := hout7.mono h8
  have hden8 := rnsReads_mono h8 hdenR
  refine Safe.bind (toRns_safe hplam.1) fun m9 h9 lamR hlamR => ?_
  have hm9 := readsMR_mono hm8 h9; have hout9 := hout8.mono h9
  have hden9 := rnsReads_mono h9 hden8; have hplam9 := And.intro (readsW_mono hplam.1 h9) (readsW_mono hplam.2 h9)
  refine Safe.bind (toRns_safe hplam9.2) fun m10 h10 klamR hklamR => ?_
  have hm10 := readsMR_mono hm9 h10; have hout10 := hout9.mono h10
  have hden10 := rnsReads_mono h10 hden9; have hlamR10 := rnsReads_mono h10 hlamR
  have hplam10 := readsW_mono hplam9.1 h10
  have hu2_10 : RnsReads m10 u2R := rnsReads_mono (by omega) hu2_6
  refine Safe.bind (rnsAssertQuadLinNeg2CZeroP2_safe (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1 (slopeD * q) (slopeD * 3) 0 ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
    ⟨hlamR10, hden10⟩ hklamR hu2_10 hm10.2.2.2.1) fun m11 h11 _ _ => ?_
  have hm12 := readsMR_mono hm10 h11; have hout12 := hout10.mono h11
  have hlamR12 := rnsReads_mono h11 hlamR10; have hplam12 := readsW_mono hplam10 h11
  refine Safe.bind (weierX3DblStepRnsRetNoLt_safe plam.1 m.1 lamR m.2.2.2.1
    hplam12 hm12.1 hlamR12 hm12.2.2.2.1) fun m13 h13 px3 hpx3 => ?_
  have hm13 := readsMR_mono hm12 h13; have hout13 := hout12.mono h13
  have hlamR13 := rnsReads_mono h13 hlamR12; have hplam13 := readsW_mono hplam12 h13
  refine Safe.bind (montY3StepRnsSubRet_safe plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hplam13 hm13.1 hpx3.1 hm13.2.1 hlamR13 hm13.2.2.2.1 hpx3.2 hm13.2.2.2.2) fun m14 h14 py3 hpy3 => ?_
  exact Safe.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun _ hk =>
    ⟨readsW_mono hpx3.1 (le_trans h14 hk), readsW_mono hpy3.1 hk,
     hout13.mono (le_trans h14 hk),
     rnsReads_mono (le_trans h14 hk) hpx3.2, rnsReads_mono hk hpy3.2⟩



theorem weierDblRnsNoLtX_complete (env : ProverEnvironment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : WeierRnsWireValid env.toEnvironment P m) :
    completeJudge env (weierDblRnsNoLtX m) (fun r => WeierRnsWireValid env.toEnvironment (add P P) r) :=
  completeJudge.bind (isZeroWord_complete env m.2.1) fun isV0 hisV0 =>
  completeJudge.bind (orGate_complete env m.2.2.1 isV0) fun outInf houtInf =>
  completeJudge.bind (rnsSqr_complete env hm.2.2.2.1) fun u2R hu2R =>
  completeJudge.bind (thinDouble_complete env hm.2.2.2.2) fun twoVR htwoVR =>
  completeJudge.bind (maskRns_complete env isV0 twoVR htwoVR (by intro hz; rw [hisV0.mp hz]; simp)) fun denR hdenR => by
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
    refine completeJudge.bind (toRns_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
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
    refine completeJudge.bind (slopeP2_complete env (by decide) (by simp [pow2W]) (.mul lamR denR) klamR u2R m.2.2.2.1
      q 3 0 ((dblBiasQ : ℤ) - (aW_nat : ℤ))
      ((wordVal env.toEnvironment plam.1 : ℤ) *
        (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)))
      (wordVal env.toEnvironment plam.2 : ℤ)
      ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ))
      (wordVal env.toEnvironment m.1 : ℤ)
      ⟨_, _, hlamR, hdenR, by split <;> ring⟩ hklamR hu2R hm.2.2.2.1 heqZ) fun _ _ => ?_
    refine completeJudge.bind (weierX3DblStepRnsRetNoLt_complete env plam.1 m.1 lamR m.2.2.2.1
      hlamLt hm.1 hlamR hm.2.2.2.1) fun px3 ⟨hx3lt, hx3eq, hx3R⟩ => ?_
    refine completeJudge.bind (montY3StepRnsSubRet_complete env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
      hlamLt hm.1 hx3lt hm.2.1 hlamR hm.2.2.2.1 hx3R hm.2.2.2.2) fun py3 ⟨hy3lt, hy3eq, hy3R⟩ => ?_
    refine completeJudge.pure (px3.1, py3.1, outInf, px3.2, py3.2) ⟨hx3lt, hy3lt, ?_, hx3R, hy3R⟩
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
    have hv3_eq : (wordVal env.toEnvironment py3.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) * (mr.u - (wordVal env.toEnvironment px3.1 : Fq)) - mr.v := hy3eq
    have hspec2 := weierDblGuard_spec hP hm.2.2.1 hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env.toEnvironment = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env.toEnvironment ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [decide_eq_false hne, decide_eq_false hi]
    unfold montRepOfEnv
    rw [hdec]; exact hspec2

end Solution.BabyJubJubScalarMulGF2.WeierRnsStep

end

section


/-!
# Tier-2A RNS-Carrying Montgomery Addition (`weierAddRns`)
-/

namespace Solution.BabyJubJubScalarMulGF2.WeierRnsAdd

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
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep

attribute [local irreducible] toRns rnsSub rnsSqr rnsMulConstAddConst rnsMul2 muxRns
 rnsAssertQuadLinZero rnsAssertQuadLinZeroP2 assertLtQ witnessPair509 constRns
 isZeroWord orGate muxWord isEqWord andGate
 montY3StepRnsSubRet montDblRns weierAddLamIR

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


/-! ## 6. `weierAddRns` (`179,286` allocs) -/















private theorem addLam_fq_of_Z {lam klam : ℕ} {denZ numZ : ℤ}
    (h : (lam : ℤ) * denZ - numZ - (q : ℤ) * (klam : ℤ) + (dblBiasQ : ℤ) = 0) :
    (denZ : Fq) * (lam : Fq) = (numZ : Fq) := by
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have hdb0 : ((dblBiasQ : ℤ) : Fq) = 0 := by exact_mod_cast dblBiasQ_cast_zero
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    hq0, hdb0, zero_mul, sub_zero, add_zero] at hc
  linear_combination hc

private theorem bool_eq_iff_eval (b : Bool) (w : K) (h : w = 1 ↔ b = true) :
    decide (w = 1) = b := by
  cases b <;> simp_all

private lemma lin_num_pos {u2 tu B : ℤ} (hu0 : 0 ≤ u2) (hu : u2 < B) (ht0 : 0 ≤ tu) (ht : tu < B) (h1 : 1 < B) :
    -B < 3 * u2 + tu + 1 ∧ 3 * u2 + tu + 1 < 4 * B := by
  constructor <;> linarith

private lemma lin_num_neg {v1 v2 B254 B : ℤ} (hv10 : 0 ≤ v1) (hv1 : v1 < B254)
    (hv20 : 0 ≤ v2) (hv2 : v2 < B254) (h254 : B254 < B) :
    -B < v2 - v1 ∧ v2 - v1 < 2 * B := by
  constructor <;> linarith

def WeierWireValid (env : Environment K) (P : Point) (m : MontWire) : Prop :=
  wordVal env m.1 < q ∧ wordVal env m.2.1 < q ∧ WeierRepValid P (montRepOfEnv env m)

private theorem mul_q_lt_19_32 {a : ℕ} (ha : a < q) :
    3 * ((a : ℤ) * (a : ℤ)) < 2 * (2 ^ 508 : ℤ) - (2 ^ 254 : ℤ) := by
  have haZ : (a : ℤ) < 49 * (2 ^ 248 : ℤ) := lt_trans (by exact_mod_cast ha) q_lt_49_248_Z
  have hsq : (a : ℤ) * (a : ℤ) < 2401 * (2 ^ 496 : ℤ) := by
    calc (a : ℤ) * (a : ℤ) ≤ (a : ℤ) * (49 * (2 ^ 248 : ℤ)) := mul_le_mul_of_nonneg_left (le_of_lt haZ) (Nat.cast_nonneg a)
      _ < (49 * (2 ^ 248 : ℤ)) * (49 * (2 ^ 248 : ℤ)) := mul_lt_mul_of_pos_right haZ (by positivity)
      _ = 2401 * (2 ^ 496 : ℤ) := by rw [mul_mul_mul_comm, ← pow_add]; norm_num
  have h508 : (2 ^ 508 : ℤ) = 4096 * (2 ^ 496 : ℤ) := by
    rw [show (508 : ℕ) = 12 + 496 by decide, pow_add, show (2 ^ 12 : ℤ) = 4096 by decide]
  have h254 : (2 ^ 254 : ℤ) < (2 ^ 496 : ℤ) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 254 < 496)
  have h2_508 : 2 * (2 ^ 508 : ℤ) = 8192 * (2 ^ 496 : ℤ) := by rw [h508]; ring
  have hpos : (0 : ℤ) < 2 ^ 496 := by positivity
  calc 3 * ((a : ℤ) * (a : ℤ))
      < 3 * (2401 * (2 ^ 496 : ℤ)) := mul_lt_mul_of_pos_left hsq (by decide)
    _ = 7203 * (2 ^ 496 : ℤ) := by ring
    _ < 8191 * (2 ^ 496 : ℤ) := mul_lt_mul_of_pos_right (by decide) hpos
    _ = 8192 * (2 ^ 496 : ℤ) - (2 ^ 496 : ℤ) := by ring
    _ < 2 * (2 ^ 508 : ℤ) - (2 ^ 254 : ℤ) := by rw [h2_508]; exact sub_lt_sub_left h254 _

private theorem lin_weier_num_pos {u2 aw B B254 : ℤ} (hu0 : 0 ≤ u2) (hu1 : 3 * u2 < 2 * B - B254)
    (haw0 : 0 ≤ aw) (haw1 : aw < B254) (hB0 : 0 ≤ B) :
    -B < 3 * u2 + aw ∧ 3 * u2 + aw < 2 * B :=
  ⟨by linarith, by linarith⟩





















































































end Solution.BabyJubJubScalarMulGF2.WeierRnsAdd


end
