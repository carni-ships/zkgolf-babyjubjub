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
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Solution.BabyJubJubScalarMulGF2.MontComplete
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

/-!
# Tier-2A RNS-Carrying Montgomery Doubling and Addition

Carries `(uR, vR)` in `MontRnsWire := Word 254 × Word 254 × Wire × RnsVal × RnsVal`
to eliminate repeated `toRns` conversions, `assertSqrModEqRnsWith`, and binary
field arithmetic from `montDblComplete` and `montAddComplete`:
- `montDblRns`: `158,617` allocs (down from `210,985`, saving `52,368`/dbl)
- `montAddRns`: `~179,286` allocs (down from `218,922`, saving `~39,636`/add)
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep

set_option maxRecDepth 8192
set_option exponentiation.threshold 600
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

attribute [local irreducible] toRns rnsSub rnsAdd rnsSqr rnsMulConst rnsMul2 muxRns
  rnsAssertQuadLinZero rnsAssertQuadLinZeroP2 rnsAssertQuadLinNeg2CZero assertLtQ witnessPair509 constRns
  isZeroWord orGate muxWord isEqWord andGate
  montX3IR montY3SubIR montDblLamIR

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

private theorem rnsLimit_gt_12_Z : (12 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ) := by
  have hpos : (0 : ℤ) < 2 ^ 508 := by positivity
  have hle : (12 : ℤ) * 2 ^ 508 < 13 * 2 ^ 508 :=
    mul_lt_mul_of_pos_right (by norm_num) hpos
  exact lt_trans hle rnsLimit_gt_Z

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

private theorem q_mul_word256_1000_lt {k : ℕ} (hk : k < 2 ^ 256) :
    1000 * ((q : ℤ) * (k : ℤ)) < 3063 * (2 ^ 508 : ℤ) := by
  have hqZ : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := q_lt_49_248_Z
  have hkZ : (k : ℤ) < (2 ^ 256 : ℤ) := by exact_mod_cast hk
  have hmul : (q : ℤ) * (k : ℤ) < 49 * (2 ^ 504 : ℤ) :=
    calc (q : ℤ) * (k : ℤ)
        ≤ (q : ℤ) * (2 ^ 256 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hkZ) (Nat.cast_nonneg q)
      _ < (49 * (2 ^ 248 : ℤ)) * (2 ^ 256 : ℤ) := mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 49 * (2 ^ 504 : ℤ) := by rw [mul_assoc, ← pow_add]
  have hB : (2 ^ 508 : ℤ) = 16 * (2 ^ 504 : ℤ) := by
    rw [show (508 : ℕ) = 4 + 504 by decide, pow_add]; norm_num
  have hpos : (0 : ℤ) < 2 ^ 504 := by positivity
  have h1 : 1000 * ((q : ℤ) * (k : ℤ)) < 1000 * (49 * (2 ^ 504 : ℤ)) :=
    mul_lt_mul_of_pos_left hmul (by norm_num)
  have h2 : 1000 * (49 * (2 ^ 504 : ℤ)) = 49000 * (2 ^ 504 : ℤ) := by ring
  have h3 : (49000 : ℤ) * (2 ^ 504 : ℤ) < 49008 * (2 ^ 504 : ℤ) :=
    mul_lt_mul_of_pos_right (by norm_num) hpos
  rw [hB]
  have h4 : (3063 : ℤ) * (16 * (2 ^ 504 : ℤ)) = 49008 * (2 ^ 504 : ℤ) := by ring
  rw [h4]
  linarith

private theorem q_mul_word255_1000_lt {k : ℕ} (hk : k < 2 ^ 255) :
    1000 * ((q : ℤ) * (k : ℤ)) < 1532 * (2 ^ 508 : ℤ) := by
  have hqZ : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := q_lt_49_248_Z
  have hkZ : (k : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk
  have hmul : (q : ℤ) * (k : ℤ) < 49 * (2 ^ 503 : ℤ) :=
    calc (q : ℤ) * (k : ℤ)
        ≤ (q : ℤ) * (2 ^ 255 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hkZ) (Nat.cast_nonneg q)
      _ < (49 * (2 ^ 248 : ℤ)) * (2 ^ 255 : ℤ) := mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 49 * (2 ^ 503 : ℤ) := by rw [mul_assoc, ← pow_add]
  have hB : (2 ^ 508 : ℤ) = 32 * (2 ^ 503 : ℤ) := by
    rw [show (508 : ℕ) = 5 + 503 by decide, pow_add]; norm_num
  have hpos : (0 : ℤ) < 2 ^ 503 := by positivity
  have h1 : 1000 * ((q : ℤ) * (k : ℤ)) < 1000 * (49 * (2 ^ 503 : ℤ)) :=
    mul_lt_mul_of_pos_left hmul (by norm_num)
  have h2 : 1000 * (49 * (2 ^ 503 : ℤ)) = 49000 * (2 ^ 503 : ℤ) := by ring
  have h3 : (49000 : ℤ) * (2 ^ 503 : ℤ) < 49024 * (2 ^ 503 : ℤ) :=
    mul_lt_mul_of_pos_right (by norm_num) hpos
  rw [hB]
  have h4 : (1532 : ℤ) * (32 * (2 ^ 503 : ℤ)) = 49024 * (2 ^ 503 : ℤ) := by ring
  rw [h4]
  linarith

private theorem dblBiasQ_gt_1715_1000 : 1715 * 2 ^ 508 < 1000 * dblBiasQ := by
  unfold dblBiasQ dblBiasK montANat q; decide

private theorem dblBiasQ_lt_1716_1000 : 1000 * dblBiasQ < 1716 * 2 ^ 508 := by
  unfold dblBiasQ dblBiasK montANat q; decide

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

private theorem rnsLimitTrunc31_gt6_Z : (6 * 2 ^ 508 : ℤ) < (rnsLimitTrunc 31 : ℤ) := by
  exact_mod_cast rnsLimitTrunc31_gt6

private theorem y3Sub_abs_bound {lam x1 x3 y1 y3 k3 : ℕ}
    (hlam : lam < 2 ^ 254) (hx1 : x1 < 2 ^ 254) (hx3 : x3 < 2 ^ 254)
    (hy1 : y1 < 2 ^ 254) (hy3 : y3 < 2 ^ 254)
    (hg : 2^251 ≤ k3 ∧ k3 < 15*2^251) :
    2 * |((lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ))) - ((y1 : ℤ) + (y3 : ℤ)) -
      (q : ℤ) * (k3 : ℤ) + (y3Bias : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
  set B : ℤ := 2 ^ 508
  set T : ℤ := 2 ^ 254
  set P : ℤ := 2 ^ 251
  set qP : ℤ := (q : ℤ) * P
  set a : ℤ := (lam : ℤ) * (x1 : ℤ)
  set b : ℤ := (lam : ℤ) * (x3 : ℤ)
  set kq : ℤ := (q : ℤ) * (k3 : ℤ)
  set yb : ℤ := (y3Bias : ℤ)
  set ys : ℤ := (y1 : ℤ) + (y3 : ℤ)
  set E : ℤ := (a - b) - ys - kq + yb
  have ha : a < B := by dsimp [a, B]; exact mul_word254_lt hlam hx1
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb : b < B := by dsimp [b, B]; exact mul_word254_lt hlam hx3
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hy1' : (y1 : ℤ) < T := by dsimp [T]; exact_mod_cast hy1
  have hy3' : (y3 : ℤ) < T := by dsimp [T]; exact_mod_cast hy3
  have hys0 : 0 ≤ ys := by dsimp [ys]; positivity
  have hyslt : ys < 2*T := by dsimp [ys]; linarith
  have hklo : P ≤ (k3 : ℤ) := by
    have h := Int.ofNat_le.mpr hg.1
    have hc : ((2^251 : ℕ) : ℤ) = P := by unfold P; norm_num
    rwa [hc] at h
  have hkhi : (k3 : ℤ) < 15*P := by
    have h := Int.ofNat_lt.mpr hg.2
    have hc : ((15*2^251 : ℕ) : ℤ) = 15*P := by unfold P; push_cast
    rwa [hc] at h
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg _
  have hkqlo : qP ≤ kq := by
    dsimp [kq, qP]; exact mul_le_mul_of_nonneg_left hklo hq0
  have hkqhi : kq < 15*qP := by
    dsimp [kq, qP]; exact mul_lt_mul_of_pos_left hkhi (by exact_mod_cast q_pos)
  have hybeq : yb = 8*qP := by
    dsimp [yb, qP, P]
    unfold y3Bias
    push_cast
  have hE : |E| < B + 2*T + 7*qP := by
    rw [abs_lt]
    constructor
    · have h1 : -B - 2*T - 7*qP < E := by
        dsimp [E]; linarith [ha0, hb, hyslt, hkqhi, hybeq]
      linarith
    · have h2 : E < B + 2*T + 7*qP := by
        dsimp [E]; linarith [ha, hb0, hys0, hkqlo, hybeq]
      linarith
  have hnum : 5 * (2 * (B + 2*T + 7*qP)) < 17 * B := by
    unfold qP; unfold P; unfold B T; decide
  have hL : 17 * B < 5 * (rnsLimitTrunc 30 : ℤ) := by
    unfold B; exact_mod_cast rnsLimitTrunc30_gt_17_5
  have h2E : 2 * |E| < 2 * (B + 2*T + 7*qP) := by linarith
  have hfinal : 2 * |E| < (rnsLimitTrunc 30 : ℤ) := by linarith
  have hconv : E = (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) - ((y1 : ℤ) + (y3 : ℤ)) -
      (q : ℤ) * (k3 : ℤ) + (y3Bias : ℤ) := by
    dsimp [E, a, b, ys, kq, yb]; ring
  rwa [hconv] at hfinal

private theorem k3_range {lam x1 x3 y1 y3 k3 : ℕ}
    (hlam : lam < q) (hx1 : x1 < q) (hx3 : x3 < q) (hy1 : y1 < q) (hy3 : y3 < q)
    (heq : (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) - ((y1 : ℤ) + (y3 : ℤ)) -
      (q : ℤ) * (k3 : ℤ) + (y3Bias : ℤ) = 0) :
    2^251 ≤ k3 ∧ k3 < 15*2^251 := by
  set Q : ℤ := (q : ℤ)
  set P : ℤ := 2^251
  have hQpos : 0 < Q := by unfold Q; exact_mod_cast q_pos
  have hQle : Q ≤ 7*P := by unfold Q P; decide
  have hpow : (2 : ℤ)^254 = 8*P := by unfold P; norm_num
  have hyb : (y3Bias : ℤ) = Q * 2^254 := by unfold y3Bias Q; push_cast
  have hqk : Q * (k3 : ℤ) = (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) + Q * 2^254 - ((y1 : ℤ) + (y3 : ℤ)) := by
    linarith only [heq, hyb]
  have hl : (lam : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hlam
  have hx1' : (x1 : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hx1
  have hx3' : (x3 : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hx3
  have hy1' : (y1 : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hy1
  have hy3' : (y3 : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hy3
  have hl0 : 0 ≤ (lam : ℤ) := Int.natCast_nonneg _
  have hx10 : 0 ≤ (x1 : ℤ) := Int.natCast_nonneg _
  have hx30 : 0 ≤ (x3 : ℤ) := Int.natCast_nonneg _
  have hy10 : 0 ≤ (y1 : ℤ) := Int.natCast_nonneg _
  have hy30 : 0 ≤ (y3 : ℤ) := Int.natCast_nonneg _
  have hlamle : (lam : ℤ) ≤ Q - 1 := by linarith
  have hx1le : (x1 : ℤ) ≤ Q - 1 := by linarith
  have hx3le : (x3 : ℤ) ≤ Q - 1 := by linarith
  have hy1le : (y1 : ℤ) ≤ Q - 1 := by linarith
  have hy3le : (y3 : ℤ) ≤ Q - 1 := by linarith
  have hdlo : -(Q - 1) ≤ (x1 : ℤ) - (x3 : ℤ) := by linarith
  have hdhi : (x1 : ℤ) - (x3 : ℤ) ≤ Q - 1 := by linarith
  have hprodlo : -(Q - 1)^2 ≤ (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) := by nlinarith [hl0, hlamle, hdlo, hdhi]
  have hprodhi : (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) ≤ (Q - 1)^2 := by nlinarith [hl0, hlamle, hdlo, hdhi]
  have hyslo : 0 ≤ (y1 : ℤ) + (y3 : ℤ) := by linarith
  have hyshi : (y1 : ℤ) + (y3 : ℤ) ≤ 2 * (Q - 1) := by linarith
  have hQ0 : 0 ≤ Q := le_of_lt hQpos
  have hQ2 : Q^2 ≤ 7 * P * Q := by nlinarith [hQle, hQ0]
  have hlo : Q * P ≤ Q * (k3 : ℤ) := by
    have h1 : Q * (k3 : ℤ) ≥ -(Q - 1)^2 + Q * 2^254 - 2 * (Q - 1) := by linarith [hqk, hprodlo, hyshi]
    have h2 : -(Q - 1)^2 + Q * 2^254 - 2 * (Q - 1) = Q * 2^254 - Q^2 + 1 := by ring
    have h3 : Q * 2^254 = 8 * P * Q := by linarith [hpow]
    linarith [h1, h2, h3, hQ2]
  have hhi : Q * (k3 : ℤ) < Q * (15 * P) := by
    have h1 : Q * (k3 : ℤ) ≤ (Q - 1)^2 + Q * 2^254 := by linarith [hqk, hprodhi, hyslo]
    have h2 : (Q - 1)^2 + Q * 2^254 = Q^2 - 2*Q + 1 + Q * 2^254 := by ring
    have h3 : Q * 2^254 = 8 * P * Q := by linarith [hpow]
    have h4 : Q^2 - 2*Q + 1 + Q * 2^254 < Q * (15 * P) := by nlinarith [h1, h2, h3, hQ2, hQpos]
    linarith [h1, h4]
  constructor
  · have h := Int.le_of_mul_le_mul_left hlo hQpos
    have hP : P = (2^251 : ℤ) := rfl
    rw [hP] at h
    exact Int.ofNat_le.mp h
  · have h := Int.lt_of_mul_lt_mul_left hhi (le_of_lt hQpos)
    have hP : P = (2^251 : ℤ) := rfl
    rw [hP] at h
    have hR : (15 : ℤ) * (2^251 : ℤ) = ((15*2^251 : ℕ) : ℤ) := by norm_num
    rw [hR] at h
    exact Int.ofNat_lt.mp h

private theorem k3_guard_cond (E : Environment K) (lam x1 x3 y1 y3 : Word 254) (k3 : Word 255)
    (hlam : wordVal E lam < q) (hx1 : wordVal E x1 < q) (hx3 : wordVal E x3 < q)
    (hy1 : wordVal E y1 < q) (hy3 : wordVal E y3 < q)
    (heq : (wordVal E lam : ℤ) * ((wordVal E x1 : ℤ) - (wordVal E x3 : ℤ)) -
      ((wordVal E y1 : ℤ) + (wordVal E y3 : ℤ)) -
      (q : ℤ) * (wordVal E k3 : ℤ) + (y3Bias : ℤ) = 0) :
    ¬ ((k3.get ⟨251, by decide⟩).eval E = (k3.get ⟨252, by decide⟩).eval E ∧
      (k3.get ⟨252, by decide⟩).eval E = (k3.get ⟨253, by decide⟩).eval E ∧
      (k3.get ⟨253, by decide⟩).eval E = (k3.get ⟨254, by decide⟩).eval E) :=
  (DeferredGuard.word_guard255_top_iff E k3).mpr
    (k3_range hlam hx1 hx3 hy1 hy3 heq)

private theorem lin_dblLam {lden u2x3 t2Au kq dbias B B514 L : ℤ}
    (hlden : lden < 2 * B) (hu2x3 : u2x3 < 3 * B) (ht2Au : 2 * t2Au < B)
    (hkq : 8 * kq < 49 * B) (hdbias : dbias < 4 * B) (h514 : B514 = 21 * B)
    (hlden0 : 0 ≤ lden) (hu2x30 : 0 ≤ u2x3) (ht2Au0 : 0 ≤ t2Au)
    (hkq0 : 0 ≤ kq) (hdbias0 : 1 ≤ dbias) (hlcm : B514 < L) (hpos : 0 < B) :
    2 * |lden - (u2x3 + t2Au) - kq + (dbias - 1)| < L := by
  have habs : 2 * |lden - (u2x3 + t2Au) - kq + (dbias - 1)| < 21 * B := by
    rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_lt]
    constructor <;> linarith
  linarith

private theorem dblLam_abs_bound {lam den u klam : ℕ}
    (hlam : lam < 2 ^ 254) (hden : den < 2 * 2 ^ 254) (hu : u < 2 ^ 254) (hklam : klam < 2 ^ 256) :
    2 * |((lam : ℤ) * (den : ℤ)) -
      (3 * ((u : ℤ) * (u : ℤ)) + 2 * (montANat : ℤ) * (u : ℤ)) -
      (q : ℤ) * (klam : ℤ) + ((dblBiasQ : ℤ) - 1)| < (rnsLimit : ℤ) := by
  set B : ℤ := 2 ^ 508
  set lden : ℤ := (lam : ℤ) * (den : ℤ)
  set u2x3 : ℤ := 3 * ((u : ℤ) * (u : ℤ))
  set t2Au : ℤ := 2 * (montANat : ℤ) * (u : ℤ)
  set kq : ℤ := (q : ℤ) * (klam : ℤ)
  set db : ℤ := (dblBiasQ : ℤ)
  set E : ℤ := lden - (u2x3 + t2Au) - kq + (db - 1)
  have hlden : lden < 2 * B := by
    have hlamZ : (lam : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hlam
    have hdenZ : (den : ℤ) < 2 * (2 ^ 254 : ℤ) := by exact_mod_cast hden
    calc lden ≤ (lam : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_le_mul_of_nonneg_left (le_of_lt hdenZ) (Nat.cast_nonneg lam)
      _ < (2 ^ 254 : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_lt_mul_of_pos_right hlamZ (by positivity)
      _ = 2 * B := by dsimp [B]
  have hu2x3 : u2x3 < 3 * B := by have := mul_word254_lt hu hu; dsimp [u2x3, B]; linarith
  have ht2Au : 2 * t2Au < B := by
    have h4A : 4 * montANat < 2 ^ 254 := by decide
    have := mul_word254_lt h4A hu
    dsimp [t2Au, B]; push_cast at this; linarith
  have hkq : 1000 * kq < 3063 * B := by dsimp [kq, B]; exact q_mul_word256_1000_lt hklam
  have hdb_lo : 1715 * B < 1000 * db := by dsimp [db, B]; exact_mod_cast dblBiasQ_gt_1715_1000
  have hdb_hi : 1000 * db < 1716 * B := by dsimp [db, B]; exact_mod_cast dblBiasQ_lt_1716_1000
  have hlden0 : 0 ≤ lden := by dsimp [lden]; positivity
  have hu2x30 : 0 ≤ u2x3 := by dsimp [u2x3]; positivity
  have ht2Au0 : 0 ≤ t2Au := by dsimp [t2Au]; positivity
  have hkq0 : 0 ≤ kq := by dsimp [kq]; positivity
  have hscaled : |2000 * E| < 13000 * B := by
    rw [abs_lt]; constructor
    · linarith
    · linarith
  have hE : 2000 * |E| < 13000 * B := by
    have := hscaled
    rw [abs_mul] at this
    simpa using this
  have h2 : 2 * |E| < 13 * B := by omega
  have hlt : 13 * B < (rnsLimit : ℤ) := by
    dsimp [B]; exact_mod_cast rnsLimit_gt_Z
  exact lt_trans (by simpa [E] using h2) hlt

private theorem lin_addLam {lden num kq dbias B B514 L : ℤ}
    (hlden : |lden| < 2 * B) (hnum0 : -B < num) (hnum1 : num < 2 * B)
    (hkq : 8 * kq < 49 * B) (hdbias : dbias < 4 * B) (h514 : B514 = 21 * B)
    (hkq0 : 0 ≤ kq) (hdbias0 : 0 ≤ dbias) (hlcm : B514 < L) (hpos : 0 < B) :
    2 * |lden - num - kq + dbias| < L := by
  have habs : 2 * |lden - num - kq + dbias| < 21 * B := by
    have hl1 : -(2 * B) < lden := (abs_lt.mp hlden).1
    have hl2 : lden < 2 * B := (abs_lt.mp hlden).2
    rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_lt]
    constructor <;> linarith
  linarith

private theorem addLam_abs_bound {lam klam : ℕ} {denZ numZ : ℤ}
    (hlam : lam < 2 ^ 254) (hklam : klam < 2 ^ 256)
    (hden : |denZ| < 2 * (2 ^ 254 : ℤ))
    (hnum0 : -(2 ^ 508 : ℤ) < numZ) (hnum1 : numZ < 2 * (2 ^ 508 : ℤ)) :
    2 * |((lam : ℤ) * denZ) - numZ - (q : ℤ) * (klam : ℤ) + (dblBiasQ : ℤ)| < (rnsLimit : ℤ) := by
  set B : ℤ := 2 ^ 508
  set lden : ℤ := (lam : ℤ) * denZ
  set kq : ℤ := (q : ℤ) * (klam : ℤ)
  set db : ℤ := (dblBiasQ : ℤ)
  set E : ℤ := lden - numZ - kq + db
  have hlden_abs : |lden| < 2 * B := by simpa [lden, B] using mul_word254_two254_lt hlam hden
  have hlden_lo : -(2 * B) < lden := (abs_lt.mp hlden_abs).1
  have hlden_hi : lden < 2 * B := (abs_lt.mp hlden_abs).2
  have hkq : 1000 * kq < 3063 * B := by dsimp [kq, B]; exact q_mul_word256_1000_lt hklam
  have hdb_lo : 1715 * B < 1000 * db := by dsimp [db, B]; exact_mod_cast dblBiasQ_gt_1715_1000
  have hdb_hi : 1000 * db < 1716 * B := by dsimp [db, B]; exact_mod_cast dblBiasQ_lt_1716_1000
  have hkq0 : 0 ≤ kq := by dsimp [kq]; positivity
  have hnum0' : -(1000 * B) < 1000 * numZ := by linarith
  have hnum1' : 1000 * numZ < 2000 * B := by linarith
  have hscaled : |2000 * E| < 13000 * B := by
    rw [abs_lt]; constructor <;> linarith
  have hE : 2000 * |E| < 13000 * B := by
    have := hscaled; rw [abs_mul] at this; simpa using this
  have h2 : 2 * |E| < 13 * B := by omega
  have hlt : 13 * B < (rnsLimit : ℤ) := by dsimp [B]; exact_mod_cast rnsLimit_gt_Z
  exact lt_trans (by simpa [E] using h2) hlt

/-! ## 1. `MontRnsWire` & `toMontRns` -/

def MontRnsWire := Word 254 × Word 254 × Wire × RnsVal × RnsVal

def AffineMR (m : MontRnsWire) : Prop :=
  GF2Core.AffineW m.1 ∧ GF2Core.AffineW m.2.1 ∧ Affine m.2.2.1 ∧
  RnsAffine m.2.2.2.1 ∧ RnsAffine m.2.2.2.2

def ReadsMR (k : ℕ) (m : MontRnsWire) : Prop :=
  ReadsW k m.1 ∧ ReadsW k m.2.1 ∧ Reads k m.2.2.1 ∧
  RnsReads k m.2.2.2.1 ∧ RnsReads k m.2.2.2.2

theorem readsMR_mono {k k' : ℕ} {m : MontRnsWire} (hm : ReadsMR k m) (h : k ≤ k') :
    ReadsMR k' m :=
  ⟨readsW_mono hm.1 h, readsW_mono hm.2.1 h, hm.2.2.1.mono h,
   rnsReads_mono h hm.2.2.2.1, rnsReads_mono h hm.2.2.2.2⟩

def MontRnsWireValid (env : Environment K) (P : Point) (m : MontRnsWire) : Prop :=
  MontWireValid env P (m.1, m.2.1, m.2.2.1) ∧
  RnsRepresents env m.2.2.2.1 (wordVal env m.1) ∧
  RnsRepresents env m.2.2.2.2 (wordVal env m.2.1)

def MontRnsWireValidNoLtX (env : Environment K) (P : Point) (m : MontRnsWire) : Prop :=
  wordVal env m.2.1 < q ∧
  MontRepValid P (montRepOfEnv env (m.1, m.2.1, m.2.2.1)) ∧
  RnsRepresents env m.2.2.2.1 (wordVal env m.1) ∧
  RnsRepresents env m.2.2.2.2 (wordVal env m.2.1)

theorem montRnsWireValid_to_noLtX {env : Environment K} {P : Point} {m : MontRnsWire}
    (hm : MontRnsWireValid env P m) : MontRnsWireValidNoLtX env P m :=
  ⟨hm.1.2.1, hm.1.2.2, hm.2.1, hm.2.2⟩

def toMontRns (m : MontWire) : Circuit K MontRnsWire := do
  let uR ← toRns m.1
  let vR ← toRns m.2.1
  pure (m.1, m.2.1, m.2.2, uR, vR)

def toMontRnsCost : Count := toRnsCost 254 + toRnsCost 254
def toMontRnsElab : ℕ := toRnsElab 254 + toRnsElab 254

theorem toMontRns_cost (m : MontWire) : CostIs (toMontRns m) toMontRnsCost :=
  costIs_eq
    (CostIs.bind (toRns_cost m.1) fun _ =>
     CostIs.bind (toRns_cost m.2.1) fun _ =>
     CostIs.pure _)
    (by simp only [toMontRnsCost, count_add_zero])

theorem toMontRns_elab (m : MontWire) : ElabSpec (toMontRns m) toMontRnsElab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab m.1) fun _ =>
     ElabSpec.bind (toRns_elab m.2.1) fun _ =>
     ElabSpec.pure _)
    (by simp only [toMontRnsElab, Nat.add_zero])

theorem toMontRns_checked {aff : Prop} (m : MontWire) (hm : aff → AffineM m) :
    Checked aff (toMontRns m) AffineMR :=
  Checked.bind (toRns_checked (fun h => (hm h).1)) fun uR huR =>
  Checked.bind (toRns_checked (fun h => (hm h).2.1)) fun vR hvR =>
  Checked.pure (m.1, m.2.1, m.2.2, uR, vR) fun h =>
    ⟨(hm h).1, (hm h).2.1, (hm h).2.2, huR h, hvR h⟩

theorem toMontRns_safe {k : ℕ} (m : MontWire) (hm : ReadsM k m) :
    Safe k (toMontRns m) ReadsMR :=
  Safe.bind (toRns_safe hm.1) fun _ h1 uR huR =>
  Safe.bind (toRns_safe (readsW_mono hm.2.1 h1)) fun _ h2 vR hvR =>
  Safe.pure (m.1, m.2.1, m.2.2, uR, vR) fun _ hk =>
    ⟨readsW_mono hm.1 (le_trans h1 (le_trans h2 hk)),
     readsW_mono hm.2.1 (le_trans h1 (le_trans h2 hk)),
     hm.2.2.mono (le_trans h1 (le_trans h2 hk)),
     rnsReads_mono (le_trans h2 hk) huR,
     rnsReads_mono hk hvR⟩

theorem toMontRns_sound (env : Environment K) (P : Point) (m : MontWire)
    (hm : MontWireValid env P m) :
    soundJudge env (toMontRns m) (fun r => MontRnsWireValid env P r) :=
  soundJudge.bind (toRns_sound env pow2W_le_254 m.1) fun uR huR =>
  soundJudge.bind (toRns_sound env pow2W_le_254 m.2.1) fun vR hvR =>
  soundJudge.pure _ ⟨hm, huR, hvR⟩

theorem toMontRns_complete (env : ProverEnvironment K) (P : Point) (m : MontWire)
    (hm : MontWireValid env.toEnvironment P m) :
    completeJudge env (toMontRns m) (fun r => MontRnsWireValid env.toEnvironment P r) :=
  completeJudge.bind (toRns_complete env pow2W_le_254 m.1) fun uR huR =>
  completeJudge.bind (toRns_complete env pow2W_le_254 m.2.1) fun vR hvR =>
  completeJudge.pure _ ⟨hm, huR, hvR⟩

/-! ## 2. `witnessPair511` -/

def split511 (w : Word 511) : Word 254 × Word 256 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 256 => w[254 + i.val]'(by omega))

def witnessPair511 (ir : Witgen.WitgenIR K 511) : Circuit K (Word 254 × Word 256) := do
  let w ← allocWord 511 ir
  pure (split511 w)

theorem witnessPair511_cost (ir : Witgen.WitgenIR K 511) :
    CostIs (witnessPair511 ir) ⟨511, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost 511 ir) fun _ => CostIs.pure _) (count_add_zero _)

theorem witnessPair511_elab (ir : Witgen.WitgenIR K 511) :
    ElabSpec (witnessPair511 ir) 511 :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 511 ir) fun _ => ElabSpec.pure _) (by omega)

theorem witnessPair511_checked {aff : Prop} (ir : Witgen.WitgenIR K 511) (hir : IsIR ir) :
    Checked aff (witnessPair511 ir) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 511 ir hir) fun w hw =>
  Checked.pure (split511 w) fun h =>
    ⟨fun i hi => by simp only [split511, Vector.getElem_ofFn]; exact hw h i (by omega),
     fun i hi => by simp only [split511, Vector.getElem_ofFn]; exact hw h (254 + i) (by omega)⟩

theorem witnessPair511_safe {m : ℕ} (ir : Witgen.WitgenIR K 511)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (witnessPair511 ir) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (allocWord_safe ir hir) fun _ _ w hw =>
  Safe.pure (split511 w) fun _ hk =>
    ⟨fun i hi => by simp only [split511, Vector.getElem_ofFn]; exact (hw i (by omega)).mono hk,
     fun i hi => by simp only [split511, Vector.getElem_ofFn]; exact (hw (254 + i) (by omega)).mono hk⟩

theorem witnessPair511_sound (env : Environment K) (ir : Witgen.WitgenIR K 511) :
    soundJudge env (witnessPair511 ir) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 511 ir) fun _ _ => soundJudge.pure _ trivial

theorem witnessPair511_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 511)
    {va vb : ℕ} (hva : va < 2 ^ 254) (hvb : vb < 2 ^ 256)
    (heval : ir.eval env = pairBitsVec511 va vb) :
    completeJudge env (witnessPair511 ir) (fun r =>
      wordVal env.toEnvironment r.1 = va ∧ wordVal env.toEnvironment r.2 = vb) :=
  completeJudge.bind (allocWord_complete env 511 ir) fun w hw =>
  completeJudge.pure (split511 w) (by
    have hbit : ∀ i (hi : i < 511), w[i].eval env.toEnvironment = (pairBitsVec511 va vb)[i] := by
      intro i hi
      have := congrArg (fun v : Vector K 511 => v[i]) (hw.trans heval)
      simpa using this
    exact ⟨wordVal_pairBits511_fst env.toEnvironment hva hbit,
           wordVal_pairBits511_snd256 env.toEnvironment hvb hbit⟩)


/-! ## 2b. `witnessPair510` -/

def split510 (w : Word 510) : Word 254 × Word 256 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 256 => w[254 + i.val]'(by omega))

def witnessPair510 (ir : Witgen.WitgenIR K 510) : Circuit K (Word 254 × Word 256) := do
  let w ← allocWord 510 ir
  pure (split510 w)

theorem witnessPair510_cost (ir : Witgen.WitgenIR K 510) :
    CostIs (witnessPair510 ir) ⟨510, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost 510 ir) fun _ => CostIs.pure _) (count_add_zero _)

theorem witnessPair510_elab (ir : Witgen.WitgenIR K 510) :
    ElabSpec (witnessPair510 ir) 510 :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 510 ir) fun _ => ElabSpec.pure _) (by omega)

theorem witnessPair510_checked {aff : Prop} (ir : Witgen.WitgenIR K 510) (hir : IsIR ir) :
    Checked aff (witnessPair510 ir) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 510 ir hir) fun w hw =>
  Checked.pure (split510 w) fun h =>
    ⟨fun i hi => by simp only [split510, Vector.getElem_ofFn]; exact hw h i (by omega),
     fun i hi => by simp only [split510, Vector.getElem_ofFn]; exact hw h (254 + i) (by omega)⟩

theorem witnessPair510_safe {m : ℕ} (ir : Witgen.WitgenIR K 510)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (witnessPair510 ir) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (allocWord_safe ir hir) fun _ _ w hw =>
  Safe.pure (split510 w) fun _ hk =>
    ⟨fun i hi => by simp only [split510, Vector.getElem_ofFn]; exact (hw i (by omega)).mono hk,
     fun i hi => by simp only [split510, Vector.getElem_ofFn]; exact (hw (254 + i) (by omega)).mono hk⟩

theorem witnessPair510_sound (env : Environment K) (ir : Witgen.WitgenIR K 510) :
    soundJudge env (witnessPair510 ir) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 510 ir) fun _ _ => soundJudge.pure _ trivial

theorem witnessPair510_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 510)
    {va vb : ℕ} (hva : va < 2 ^ 254) (hvb : vb < 2 ^ 256)
    (heval : ir.eval env = pairBitsVec510 va vb) :
    completeJudge env (witnessPair510 ir) (fun r =>
      wordVal env.toEnvironment r.1 = va ∧ wordVal env.toEnvironment r.2 = vb) :=
  completeJudge.bind (allocWord_complete env 510 ir) fun w hw =>
  completeJudge.pure (split510 w) (by
    have hbit : ∀ i (hi : i < 510), w[i].eval env.toEnvironment = (pairBitsVec510 va vb)[i] := by
      intro i hi
      have := congrArg (fun v : Vector K 510 => v[i]) (hw.trans heval)
      simpa using this
    exact ⟨wordVal_pairBits510_fst env.toEnvironment hva hbit,
           wordVal_pairBits510_snd env.toEnvironment hvb hbit⟩)

/-! ## 3. `montX3StepRnsRet` -/

def montX3StepRnsRet (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let (x3, k2) ← witnessPair509 (montX3IR lam x1 x2)
  let x3R ← toRns x3
  let k2R ← toRns k2
  rnsAssertQuadLinZero (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))
  assertLtQ x3
  pure (x3, x3R)

def montX3StepRnsRetCost : Count :=
  ⟨509, 0⟩ + toRnsCost 254 + toRnsCost 255 +
  rnsAssertQuadLinZeroCost .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)) + ⟨253, 254⟩

def montX3StepRnsRetElab : ℕ :=
  509 + toRnsElab 254 + toRnsElab 255 +
  rnsAssertQuadLinZeroElab .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)) + 253

theorem montX3StepRnsRet_cost (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    CostIs (montX3StepRnsRet lam x1 x2 lamR x1R x2R) montX3StepRnsRetCost :=
  costIs_eq
    (CostIs.bind (witnessPair509_cost _) fun p2 =>
     CostIs.bind (toRns_cost p2.1) fun x3R =>
     CostIs.bind (toRns_cost p2.2) fun k2R =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroCost .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)))
       (rnsAssertQuadLinZero_cost (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))) rfl) fun _ =>
     CostIs.bind (assertLtQ_cost p2.1) fun _ =>
     CostIs.pure (p2.1, x3R))
    (by simp only [montX3StepRnsRetCost, count_add_zero, count_add_assoc])

theorem montX3StepRnsRet_elab (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    ElabSpec (montX3StepRnsRet lam x1 x2 lamR x1R x2R) montX3StepRnsRetElab :=
  ElabSpec.eq
    (ElabSpec.bind (witnessPair509_elab _) fun p2 =>
     ElabSpec.bind (toRns_elab p2.1) fun x3R =>
     ElabSpec.bind (toRns_elab p2.2) fun k2R =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroElab .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)))
       (rnsAssertQuadLinZero_elab (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))) rfl) fun _ =>
     ElabSpec.bind (assertLtQ_elab p2.1) fun _ =>
     ElabSpec.pure (p2.1, x3R))
    (by simp only [montX3StepRnsRetElab, Nat.add_zero, Nat.add_assoc])

theorem montX3StepRnsRet_checked {aff : Prop} (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlamR : aff → RnsAffine lamR) (hx1R : aff → RnsAffine x1R) (hx2R : aff → RnsAffine x2R) :
    Checked aff (montX3StepRnsRet lam x1 x2 lamR x1R x2R)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (witnessPair509_checked _ (isIR_montX3IR lam x1 x2)) fun p2 hp2 =>
  Checked.bind (toRns_checked (fun h => (hp2 h).1)) fun x3R hx3R =>
  Checked.bind (toRns_checked (fun h => (hp2 h).2)) fun k2R hk2R =>
  Checked.bind (rnsAssertQuadLinZero_checked (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))
    hlamR (fun _ _ hx => by simp at hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hx1R h
      · exact hx2R h
      · exact hx3R h) hk2R) fun _ _ =>
  Checked.bind (assertLtQ_checked p2.1 (fun h => (hp2 h).1)) fun _ _ =>
  Checked.pure (p2.1, x3R) (fun h => ⟨(hp2 h).1, hx3R h⟩)

theorem montX3StepRnsRet_safe {m : ℕ} (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : ReadsW m lam) (hx1 : ReadsW m x1) (hx2 : ReadsW m x2)
    (hlamR : RnsReads m lamR) (hx1R : RnsReads m x1R) (hx2R : RnsReads m x2R) :
    Safe m (montX3StepRnsRet lam x1 x2 lamR x1R x2R) (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) :=
  Safe.bind (witnessPair509_safe (montX3IR lam x1 x2) (fun k hk _ _ hag =>
    eval_montX3IR_congr lam x1 x2
      (fun i hi => (hlam i hi).mono hk _ _ hag)
      (fun i hi => (hx1 i hi).mono hk _ _ hag)
      (fun i hi => (hx2 i hi).mono hk _ _ hag))) fun _ hm1 p2 hp2 =>
  Safe.bind (toRns_safe hp2.1) fun _ hm2 x3R hx3R =>
  have h12 := le_trans hm1 hm2
  Safe.bind (toRns_safe (readsW_mono hp2.2 hm2)) fun _ hm3 k2R hk2R =>
  have h13 := le_trans h12 hm3
  have h23 := le_trans hm2 hm3
  Safe.bind (rnsAssertQuadLinZero_safe (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))
    (rnsReads_mono h13 hlamR) (fun _ hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact rnsReads_mono h13 hx1R
      · exact rnsReads_mono h13 hx2R
      · exact rnsReads_mono hm3 hx3R) hk2R) fun _ hm4 _ _ =>
  Safe.bind (assertLtQ_safe p2.1 (readsW_mono hp2.1 (le_trans h23 hm4))) fun _ hm5 _ _ =>
  Safe.pure (p2.1, x3R) (fun _ hk =>
    ⟨readsW_mono hp2.1 (le_trans (le_trans h23 hm4) (le_trans hm5 hk)),
     rnsReads_mono (le_trans (le_trans hm3 hm4) (le_trans hm5 hk)) hx3R⟩)

private theorem x3_fq_of_Z {lam x1 x2 x3 k2 : ℕ}
    (h : (lam : ℤ) * (lam : ℤ) - ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) - (q : ℤ) * (k2 : ℤ) +
      (4 * (q : ℤ) - (montANat : ℤ)) = 0) :
    (x3 : Fq) = (lam : Fq) ^ 2 - A_mont - (x1 : Fq) - (x2 : Fq) := by
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_zero, hq0, zero_mul, mul_zero, sub_zero, add_zero] at hc
  rw [montANat_eq] at hc
  linear_combination -hc

private theorem lin_x3' {sq x1 x2 x3 kq qz az B B254 B514 L : ℤ}
    (hsq : sq < B) (hkq : kq < 2 * B) (h254 : B254 < B) (h514 : B514 = 12 * B)
    (hx1 : x1 < B254) (hx2 : x2 < B254) (hx3 : x3 < B254) (hq : qz < B254) (ha : az < B254)
    (hsq0 : 0 ≤ sq) (hkq0 : 0 ≤ kq) (hx10 : 0 ≤ x1) (hx20 : 0 ≤ x2) (hx30 : 0 ≤ x3)
    (hq0 : 0 ≤ qz) (ha0 : 0 ≤ az) (hlcm : B514 < L) (hpos : 0 < B) :
    2 * |sq - (x1 + (x2 + x3)) - kq + (4 * qz - az)| < L := by
  have habs : |sq - (x1 + (x2 + x3)) - kq + (4 * qz - az)| < 6 * B := by
    rw [abs_lt]; constructor <;> linarith
  linarith

private theorem x3_abs_bound' {lam x1 x2 x3 k2 : ℕ}
    (hlam : lam < 2 ^ 254) (hx1 : x1 < 2 ^ 254) (hx2 : x2 < 2 ^ 254)
    (hx3 : x3 < 2 ^ 254) (hk2 : k2 < 2 ^ 255) :
    2 * |(lam : ℤ) * (lam : ℤ) - ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) - (q : ℤ) * (k2 : ℤ) +
      (4 * (q : ℤ) - (montANat : ℤ))| < (rnsLimit : ℤ) := by
  have h514 : (12 * 2 ^ 508 : ℤ) = 12 * (2 ^ 508 : ℤ) := rfl
  have h254 : (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 254 < 508)
  exact lin_x3' (mul_word254_lt hlam hlam) (q_mul_word255_lt hk2) h254 h514
    (by exact_mod_cast hx1) (by exact_mod_cast hx2) (by exact_mod_cast hx3)
    q_lt_2_254_Z (by exact_mod_cast (by decide : montANat < 2 ^ 254))
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) rnsLimit_gt_12_Z (by positivity)

theorem montX3StepRnsRet_sound (env : Environment K) (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hx1R : RnsRepresents env x1R (wordVal env x1))
    (hx2R : RnsRepresents env x2R (wordVal env x2)) :
    soundJudge env (montX3StepRnsRet lam x1 x2 lamR x1R x2R) (fun r =>
      wordVal env r.1 < q ∧
      (wordVal env r.1 : Fq) = (wordVal env lam : Fq) ^ 2 - A_mont - (wordVal env x1 : Fq) - (wordVal env x2 : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold montX3StepRnsRet
  refine soundJudge.bind (witnessPair509_sound env _) fun p2 _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254 p2.1) fun x3R hx3R => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_255 p2.2) fun k2R hk2R => ?_
  have habs : 2 * |((wordVal env lam : ℤ) * (wordVal env lam : ℤ)) + ([] : List ℤ).sum -
      ([(wordVal env x1 : ℤ), (wordVal env x2 : ℤ), (wordVal env p2.1 : ℤ)] : List ℤ).sum -
      (q : ℤ) * (wordVal env p2.2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ))| < (rnsLimit : ℤ) := by
    rw [List.sum_nil, add_zero, list_sum_three]
    exact x3_abs_bound' (wordVal_lt env lam) (wordVal_lt env x1) (wordVal_lt env x2)
      (wordVal_lt env p2.1) (wordVal_lt env p2.2)
  refine soundJudge.bind (rnsAssertQuadLinZero_sound env (.sqr lamR) [] [x1R, x2R, x3R] k2R
    q (4 * (q : ℤ) - (montANat : ℤ))
    ((wordVal env lam : ℤ) * (wordVal env lam : ℤ)) (wordVal env p2.2 : ℤ) []
    [(wordVal env x1 : ℤ), (wordVal env x2 : ℤ), (wordVal env p2.1 : ℤ)]
    ⟨_, hlamR, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hx1R (List.Forall₂.cons hx2R (List.Forall₂.cons hx3R List.Forall₂.nil)))
    hk2R habs) fun _ heq2 => ?_
  refine soundJudge.bind (assertLtQ_sound env p2.1) fun _ hx3lt => ?_
  refine soundJudge.pure (p2.1, x3R) ⟨hx3lt, ?_, hx3R⟩
  rw [List.sum_nil, add_zero, list_sum_three] at heq2
  exact x3_fq_of_Z heq2

theorem montX3StepRnsRet_complete (env : ProverEnvironment K) (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx1R : RnsRepresents env.toEnvironment x1R (wordVal env.toEnvironment x1))
    (hx2R : RnsRepresents env.toEnvironment x2R (wordVal env.toEnvironment x2)) :
    completeJudge env (montX3StepRnsRet lam x1 x2 lamR x1R x2R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) ^ 2 - A_mont - (wordVal env.toEnvironment x1 : Fq) - (wordVal env.toEnvironment x2 : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold montX3StepRnsRet
  have hspec := montX3Raw_spec hlam hx1 hx2
  have heval := eval_montX3IR_raw lam x1 x2 env
  rcases hraw : montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2) with ⟨vx3, vk2⟩
  rw [hraw] at hspec heval
  dsimp only at hspec heval
  refine completeJudge.bind (witnessPair509_complete env _ (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun p2 hp2 => ?_
  have hx3lt : wordVal env.toEnvironment p2.1 < q := by rw [hp2.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q =
      wordVal env.toEnvironment p2.2 * q + wordVal env.toEnvironment p2.1 +
      wordVal env.toEnvironment x1 + wordVal env.toEnvironment x2 + montANat := by
    rw [hp2.1, hp2.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      ((wordVal env.toEnvironment x1 : ℤ) + ((wordVal env.toEnvironment x2 : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ))) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ)) = 0 := by
    have hgen : ∀ a b c d e f g : ℕ, a * a + 4 * f = e * f + d + b + c + g →
        (a : ℤ) * a - (b + (c + d)) - f * e + (4 * f - g) = 0 := by
      intro a b c d e f g h; zify at h; linarith only [h]
    exact hgen _ _ _ _ _ _ _ hnat
  refine completeJudge.bind (toRns_complete env pow2W_le_254 p2.1) fun x3R hx3R => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_255 p2.2) fun k2R hk2R => ?_
  refine completeJudge.bind (rnsAssertQuadLinZero_complete env (.sqr lamR) [] [x1R, x2R, x3R] k2R
    q (4 * (q : ℤ) - (montANat : ℤ))
    ((wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ))
    (wordVal env.toEnvironment p2.2 : ℤ) []
    [(wordVal env.toEnvironment x1 : ℤ), (wordVal env.toEnvironment x2 : ℤ), (wordVal env.toEnvironment p2.1 : ℤ)]
    ⟨_, hlamR, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hx1R (List.Forall₂.cons hx2R (List.Forall₂.cons hx3R List.Forall₂.nil)))
    hk2R (by rw [List.sum_nil, add_zero, list_sum_three]; exact heqZ)) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env p2.1 hx3lt) fun _ _ => ?_
  exact completeJudge.pure (p2.1, x3R) ⟨hx3lt, x3_fq_of_Z heqZ, hx3R⟩

def montX3StepRnsRetNoLt (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let (x3, k2) ← witnessPair509 (montX3IR lam x1 x2)
  let x3R ← toRns x3
  let k2R ← toRns k2
  rnsAssertQuadLinZero (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))
  pure (x3, x3R)

def montX3StepRnsRetNoLtCost : Count :=
  ⟨509, 0⟩ + toRnsCost 254 + toRnsCost 255 +
  rnsAssertQuadLinZeroCost .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ))

def montX3StepRnsRetNoLtElab : ℕ :=
  509 + toRnsElab 254 + toRnsElab 255 +
  rnsAssertQuadLinZeroElab .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ))

theorem montX3StepRnsRetNoLt_cost (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    CostIs (montX3StepRnsRetNoLt lam x1 x2 lamR x1R x2R) montX3StepRnsRetNoLtCost :=
  costIs_eq
    (CostIs.bind (witnessPair509_cost _) fun p2 =>
     CostIs.bind (toRns_cost p2.1) fun x3R =>
     CostIs.bind (toRns_cost p2.2) fun k2R =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroCost .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)))
       (rnsAssertQuadLinZero_cost (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))) rfl) fun _ =>
     CostIs.pure (p2.1, x3R))
    (by simp only [montX3StepRnsRetNoLtCost, count_add_zero, count_add_assoc])

theorem montX3StepRnsRetNoLt_elab (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    ElabSpec (montX3StepRnsRetNoLt lam x1 x2 lamR x1R x2R) montX3StepRnsRetNoLtElab :=
  ElabSpec.eq
    (ElabSpec.bind (witnessPair509_elab _) fun p2 =>
     ElabSpec.bind (toRns_elab p2.1) fun x3R =>
     ElabSpec.bind (toRns_elab p2.2) fun k2R =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroElab .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)))
       (rnsAssertQuadLinZero_elab (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))) rfl) fun _ =>
     ElabSpec.pure (p2.1, x3R))
    (by simp only [montX3StepRnsRetNoLtElab, Nat.add_zero, Nat.add_assoc])

theorem montX3StepRnsRetNoLt_checked {aff : Prop} (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlamR : aff → RnsAffine lamR) (hx1R : aff → RnsAffine x1R) (hx2R : aff → RnsAffine x2R) :
    Checked aff (montX3StepRnsRetNoLt lam x1 x2 lamR x1R x2R)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (witnessPair509_checked _ (isIR_montX3IR lam x1 x2)) fun p2 hp2 =>
  Checked.bind (toRns_checked (fun h => (hp2 h).1)) fun x3R hx3R =>
  Checked.bind (toRns_checked (fun h => (hp2 h).2)) fun k2R hk2R =>
  Checked.bind (rnsAssertQuadLinZero_checked (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))
    hlamR (fun _ _ hx => by simp at hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hx1R h
      · exact hx2R h
      · exact hx3R h) hk2R) fun _ _ =>
  Checked.pure (p2.1, x3R) (fun h => ⟨(hp2 h).1, hx3R h⟩)

theorem montX3StepRnsRetNoLt_safe {m : ℕ} (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : ReadsW m lam) (hx1 : ReadsW m x1) (hx2 : ReadsW m x2)
    (hlamR : RnsReads m lamR) (hx1R : RnsReads m x1R) (hx2R : RnsReads m x2R) :
    Safe m (montX3StepRnsRetNoLt lam x1 x2 lamR x1R x2R) (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) :=
  Safe.bind (witnessPair509_safe (montX3IR lam x1 x2) (fun k hk _ _ hag =>
    eval_montX3IR_congr lam x1 x2
      (fun i hi => (hlam i hi).mono hk _ _ hag)
      (fun i hi => (hx1 i hi).mono hk _ _ hag)
      (fun i hi => (hx2 i hi).mono hk _ _ hag))) fun _ hm1 p2 hp2 =>
  Safe.bind (toRns_safe hp2.1) fun _ hm2 x3R hx3R =>
  have h12 := le_trans hm1 hm2
  Safe.bind (toRns_safe (readsW_mono hp2.2 hm2)) fun _ hm3 k2R hk2R =>
  have h13 := le_trans h12 hm3
  have h23 := le_trans hm2 hm3
  Safe.bind (rnsAssertQuadLinZero_safe (.sqr lamR) [] [x1R, x2R, x3R] k2R q (4 * (q : ℤ) - (montANat : ℤ))
    (rnsReads_mono h13 hlamR) (fun _ hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact rnsReads_mono h13 hx1R
      · exact rnsReads_mono h13 hx2R
      · exact rnsReads_mono hm3 hx3R) hk2R) fun _ hm4 _ _ =>
  Safe.pure (p2.1, x3R) (fun _ hk =>
    ⟨readsW_mono hp2.1 (le_trans (le_trans h23 hm4) hk),
     rnsReads_mono (le_trans (le_trans hm3 hm4) hk) hx3R⟩)

theorem montX3StepRnsRetNoLt_sound (env : Environment K) (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hx1R : RnsRepresents env x1R (wordVal env x1))
    (hx2R : RnsRepresents env x2R (wordVal env x2)) :
    soundJudge env (montX3StepRnsRetNoLt lam x1 x2 lamR x1R x2R) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env lam : Fq) ^ 2 - A_mont - (wordVal env x1 : Fq) - (wordVal env x2 : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold montX3StepRnsRetNoLt
  refine soundJudge.bind (witnessPair509_sound env _) fun p2 _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254 p2.1) fun x3R hx3R => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_255 p2.2) fun k2R hk2R => ?_
  have habs : 2 * |((wordVal env lam : ℤ) * (wordVal env lam : ℤ)) + ([] : List ℤ).sum -
      ([(wordVal env x1 : ℤ), (wordVal env x2 : ℤ), (wordVal env p2.1 : ℤ)] : List ℤ).sum -
      (q : ℤ) * (wordVal env p2.2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ))| < (rnsLimit : ℤ) := by
    rw [List.sum_nil, add_zero, list_sum_three]
    exact x3_abs_bound' (wordVal_lt env lam) (wordVal_lt env x1) (wordVal_lt env x2)
      (wordVal_lt env p2.1) (wordVal_lt env p2.2)
  refine soundJudge.bind (rnsAssertQuadLinZero_sound env (.sqr lamR) [] [x1R, x2R, x3R] k2R
    q (4 * (q : ℤ) - (montANat : ℤ))
    ((wordVal env lam : ℤ) * (wordVal env lam : ℤ)) (wordVal env p2.2 : ℤ) []
    [(wordVal env x1 : ℤ), (wordVal env x2 : ℤ), (wordVal env p2.1 : ℤ)]
    ⟨_, hlamR, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hx1R (List.Forall₂.cons hx2R (List.Forall₂.cons hx3R List.Forall₂.nil)))
    hk2R habs) fun _ heq2 => ?_
  refine soundJudge.pure (p2.1, x3R) ⟨?_, hx3R⟩
  rw [List.sum_nil, add_zero, list_sum_three] at heq2
  exact x3_fq_of_Z heq2

theorem montX3StepRnsRetNoLt_complete (env : ProverEnvironment K) (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx1R : RnsRepresents env.toEnvironment x1R (wordVal env.toEnvironment x1))
    (hx2R : RnsRepresents env.toEnvironment x2R (wordVal env.toEnvironment x2)) :
    completeJudge env (montX3StepRnsRetNoLt lam x1 x2 lamR x1R x2R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) ^ 2 - A_mont - (wordVal env.toEnvironment x1 : Fq) - (wordVal env.toEnvironment x2 : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold montX3StepRnsRetNoLt
  have hspec := montX3Raw_spec hlam hx1 hx2
  have heval := eval_montX3IR_raw lam x1 x2 env
  rcases hraw : montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2) with ⟨vx3, vk2⟩
  rw [hraw] at hspec heval
  dsimp only at hspec heval
  refine completeJudge.bind (witnessPair509_complete env _ (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun p2 hp2 => ?_
  have hx3lt : wordVal env.toEnvironment p2.1 < q := by rw [hp2.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q =
      wordVal env.toEnvironment p2.2 * q + wordVal env.toEnvironment p2.1 +
      wordVal env.toEnvironment x1 + wordVal env.toEnvironment x2 + montANat := by
    rw [hp2.1, hp2.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      ((wordVal env.toEnvironment x1 : ℤ) + ((wordVal env.toEnvironment x2 : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ))) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ)) = 0 := by
    have hgen : ∀ a b c d e f g : ℕ, a * a + 4 * f = e * f + d + b + c + g →
        (a : ℤ) * a - (b + (c + d)) - f * e + (4 * f - g) = 0 := by
      intro a b c d e f g h; zify at h; linarith only [h]
    exact hgen _ _ _ _ _ _ _ hnat
  refine completeJudge.bind (toRns_complete env pow2W_le_254 p2.1) fun x3R hx3R => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_255 p2.2) fun k2R hk2R => ?_
  refine completeJudge.bind (rnsAssertQuadLinZero_complete env (.sqr lamR) [] [x1R, x2R, x3R] k2R
    q (4 * (q : ℤ) - (montANat : ℤ))
    ((wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ))
    (wordVal env.toEnvironment p2.2 : ℤ) []
    [(wordVal env.toEnvironment x1 : ℤ), (wordVal env.toEnvironment x2 : ℤ), (wordVal env.toEnvironment p2.1 : ℤ)]
    ⟨_, hlamR, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hx1R (List.Forall₂.cons hx2R (List.Forall₂.cons hx3R List.Forall₂.nil)))
    hk2R (by rw [List.sum_nil, add_zero, list_sum_three]; exact heqZ)) fun _ _ => ?_
  exact completeJudge.pure (p2.1, x3R) ⟨hx3lt, x3_fq_of_Z heqZ, hx3R⟩

/-! ## 4. `montY3StepRnsSubRet` -/

def montY3StepRnsSubRet (lam x1 x3 y1 : Word 254) (lamR x1R x3R y1R : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let dx3R ← rnsSub x1R x3R
  let (y3, k3) ← witnessPair509 (montY3SubIR lam x1 x3 y1)
  DeferredGuard.guard (k3.get ⟨251, by decide⟩) (k3.get ⟨252, by decide⟩) (k3.get ⟨253, by decide⟩) (k3.get ⟨254, by decide⟩)
  let y3R ← toRns y3
  let k3R ← toRns k3
  rnsAssertQuadLinZeroP2 (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y1R, y3R] k3R q (y3Bias : ℤ)
  assertLtQ y3
  pure (y3, y3R)

def montY3StepRnsSubRetCost : Count :=
  rnsSubCost + ⟨509, 0⟩ + ⟨1, 2⟩ + toRnsCost 254 + toRnsCost 255 +
  rnsAssertQuadLinZeroP2Cost 30 .mul 0 2 q (y3Bias : ℤ) + ⟨253, 254⟩

def montY3StepRnsSubRetElab : ℕ :=
  rnsSubElab + 509 + 1 + toRnsElab 254 + toRnsElab 255 +
  rnsAssertQuadLinZeroP2Elab 30 .mul 0 2 q (y3Bias : ℤ) + 253

theorem montY3StepRnsSubRet_cost (lam x1 x3 y1 : Word 254) (lamR x1R x3R y1R : RnsVal) :
    CostIs (montY3StepRnsSubRet lam x1 x3 y1 lamR x1R x3R y1R) montY3StepRnsSubRetCost :=
  costIs_eq
    (CostIs.bind (rnsSub_cost x1R x3R) fun dx3R =>
     CostIs.bind (witnessPair509_cost _) fun p3 =>
     CostIs.bind (DeferredGuard.guard_cost _ _ _ _) fun _ =>
     CostIs.bind (toRns_cost p3.1) fun y3R =>
     CostIs.bind (toRns_cost p3.2) fun k3R =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 30 .mul 0 2 q (y3Bias : ℤ))
       (rnsAssertQuadLinZeroP2_cost (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y1R, y3R] k3R q (y3Bias : ℤ)) rfl) fun _ =>
     CostIs.bind (assertLtQ_cost p3.1) fun _ =>
     CostIs.pure (p3.1, y3R))
    (by simp only [montY3StepRnsSubRetCost, count_add_zero, count_add_assoc])

theorem montY3StepRnsSubRet_elab (lam x1 x3 y1 : Word 254) (lamR x1R x3R y1R : RnsVal) :
    ElabSpec (montY3StepRnsSubRet lam x1 x3 y1 lamR x1R x3R y1R) montY3StepRnsSubRetElab :=
  ElabSpec.eq
    (ElabSpec.bind (rnsSub_elab x1R x3R) fun dx3R =>
     ElabSpec.bind (witnessPair509_elab _) fun p3 =>
     ElabSpec.bind (DeferredGuard.guard_elab _ _ _ _) fun _ =>
     ElabSpec.bind (toRns_elab p3.1) fun y3R =>
     ElabSpec.bind (toRns_elab p3.2) fun k3R =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 30 .mul 0 2 q (y3Bias : ℤ))
       (rnsAssertQuadLinZeroP2_elab (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y1R, y3R] k3R q (y3Bias : ℤ)) rfl) fun _ =>
     ElabSpec.bind (assertLtQ_elab p3.1) fun _ =>
     ElabSpec.pure (p3.1, y3R))
    (by simp only [montY3StepRnsSubRetElab, Nat.add_zero, Nat.add_assoc])

theorem montY3StepRnsSubRet_checked {aff : Prop} (lam x1 x3 y1 : Word 254)
    (lamR x1R x3R y1R : RnsVal)
    (hlamR : aff → RnsAffine lamR) (hx1R : aff → RnsAffine x1R)
    (hx3R : aff → RnsAffine x3R) (hy1R : aff → RnsAffine y1R) :
    Checked aff (montY3StepRnsSubRet lam x1 x3 y1 lamR x1R x3R y1R)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (rnsSub_checked hx1R hx3R) fun dx3R hdx3R =>
  Checked.bind (witnessPair509_checked _ (isIR_montY3SubIR lam x1 x3 y1)) fun p3 hp3 =>
  Checked.bind (DeferredGuard.guard_checked _ _ _ _
    (fun h => (hp3 h).2 251 (by decide)) (fun h => (hp3 h).2 252 (by decide))
    (fun h => (hp3 h).2 253 (by decide)) (fun h => (hp3 h).2 254 (by decide))) fun _ _ =>
  Checked.bind (toRns_checked (fun h => (hp3 h).1)) fun y3R hy3R =>
  Checked.bind (toRns_checked (fun h => (hp3 h).2)) fun k3R hk3R =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y1R, y3R] k3R q (y3Bias : ℤ)
    (fun h => ⟨hlamR h, hdx3R h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hy1R h
      · exact hy3R h) hk3R) fun _ _ =>
  Checked.bind (assertLtQ_checked p3.1 (fun h => (hp3 h).1)) fun _ _ =>
  Checked.pure (p3.1, y3R) (fun h => ⟨(hp3 h).1, hy3R h⟩)

theorem montY3StepRnsSubRet_safe {m : ℕ} (lam x1 x3 y1 : Word 254)
    (lamR x1R x3R y1R : RnsVal)
    (hlam : ReadsW m lam) (hx1 : ReadsW m x1) (hx3 : ReadsW m x3) (hy1 : ReadsW m y1)
    (hlamR : RnsReads m lamR) (hx1R : RnsReads m x1R)
    (hx3R : RnsReads m x3R) (hy1R : RnsReads m y1R) :
    Safe m (montY3StepRnsSubRet lam x1 x3 y1 lamR x1R x3R y1R)
      (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) :=
  Safe.bind (rnsSub_safe hx1R hx3R) fun _ hm1 dx3R hdx3R =>
  Safe.bind (witnessPair509_safe (montY3SubIR lam x1 x3 y1) (fun k hk _ _ hag =>
    eval_montY3SubIR_congr lam x1 x3 y1
      (fun i hi => (hlam i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hx1 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hx3 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hy1 i hi).mono (le_trans hm1 hk) _ _ hag))) fun _ hm2 p3 hp3 =>
  Safe.bind (DeferredGuard.guard_safe _ _ _ _
    (hp3.2 251 (by decide)) (hp3.2 252 (by decide))
    (hp3.2 253 (by decide)) (hp3.2 254 (by decide))) fun _ hm2g _ _ =>
  have h2g := le_trans hm2 hm2g
  Safe.bind (toRns_safe (readsW_mono hp3.1 hm2g)) fun _ hm3 y3R hy3R =>
  have h23 := le_trans h2g hm3
  have h13 := le_trans hm1 h23
  Safe.bind (toRns_safe (readsW_mono (readsW_mono hp3.2 hm2g) hm3)) fun _ hm4 k3R hk3R =>
  have h24 := le_trans h23 hm4
  have h34 := le_trans hm2g (le_trans hm3 hm4)
  have h14 := le_trans hm1 h24
  Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y1R, y3R] k3R q (y3Bias : ℤ)
    ⟨rnsReads_mono h14 hlamR, rnsReads_mono h24 hdx3R⟩ (fun _ hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact rnsReads_mono h14 hy1R
      · exact rnsReads_mono hm4 hy3R) hk3R) fun _ hm5 _ _ =>
  Safe.bind (assertLtQ_safe p3.1 (readsW_mono hp3.1 (le_trans h34 hm5))) fun _ hm6 _ _ =>
  Safe.pure (p3.1, y3R) (fun _ hk =>
    ⟨readsW_mono hp3.1 (le_trans (le_trans h34 hm5) (le_trans hm6 hk)),
     rnsReads_mono (le_trans (le_trans hm4 hm5) (le_trans hm6 hk)) hy3R⟩)

private theorem y3Sub_fq_of_Z {lam x1 x3 y1 y3 k3 : ℕ}
    (h : (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) - ((y1 : ℤ) + (y3 : ℤ)) -
      (q : ℤ) * (k3 : ℤ) + (y3Bias : ℤ) = 0) :
    (y3 : Fq) = (lam : Fq) * ((x1 : Fq) - (x3 : Fq)) - (y1 : Fq) := by
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have hyb0 : ((y3Bias : ℤ) : Fq) = 0 := by
    unfold y3Bias; rw [Int.natCast_mul, Int.cast_mul, hq0, zero_mul]
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    hyb0, hq0, zero_mul, sub_zero, add_zero] at hc
  linear_combination -hc

theorem montY3StepRnsSubRet_sound (env : Environment K) (lam x1 x3 y1 : Word 254)
    (lamR x1R x3R y1R : RnsVal)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hx1R : RnsRepresents env x1R (wordVal env x1))
    (hx3R : RnsRepresents env x3R (wordVal env x3))
    (hy1R : RnsRepresents env y1R (wordVal env y1)) :
    soundJudge env (montY3StepRnsSubRet lam x1 x3 y1 lamR x1R x3R y1R) (fun r =>
      wordVal env r.1 < q ∧
      (wordVal env r.1 : Fq) =
        (wordVal env lam : Fq) * ((wordVal env x1 : Fq) - (wordVal env x3 : Fq)) - (wordVal env y1 : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold montY3StepRnsSubRet
  refine soundJudge.bind (rnsSub_sound env hx1R hx3R) fun dx3R hdx3R => ?_
  refine soundJudge.bind (witnessPair509_sound env _) fun p3 _ => ?_
  refine soundJudge.bind (DeferredGuard.guard_sound env (p3.2.get ⟨251, by decide⟩) (p3.2.get ⟨252, by decide⟩)
    (p3.2.get ⟨253, by decide⟩) (p3.2.get ⟨254, by decide⟩)) fun _ hg => ?_
  have hg' := (DeferredGuard.word_guard255_top_iff env p3.2).mp hg
  refine soundJudge.bind (toRns_sound env pow2W_le_254 p3.1) fun y3R hy3R => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_255 p3.2) fun k3R hk3R => ?_
  have habs : 2 * |((wordVal env lam : ℤ) * ((wordVal env x1 : ℤ) - (wordVal env x3 : ℤ))) +
      ([] : List ℤ).sum - ([(wordVal env y1 : ℤ), (wordVal env p3.1 : ℤ)] : List ℤ).sum -
      (q : ℤ) * (wordVal env p3.2 : ℤ) + (y3Bias : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
    rw [List.sum_nil, add_zero, list_sum_two]
    exact y3Sub_abs_bound (wordVal_lt env lam) (wordVal_lt env x1) (wordVal_lt env x3)
      (wordVal_lt env y1) (wordVal_lt env p3.1) hg'
  refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y1R, y3R] k3R
    q (y3Bias : ℤ)
    ((wordVal env lam : ℤ) * ((wordVal env x1 : ℤ) - (wordVal env x3 : ℤ)))
    (wordVal env p3.2 : ℤ) [] [(wordVal env y1 : ℤ), (wordVal env p3.1 : ℤ)]
    ⟨_, _, hlamR, hdx3R, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hy1R (List.Forall₂.cons hy3R List.Forall₂.nil))
    hk3R habs) fun _ heq3 => ?_
  refine soundJudge.bind (assertLtQ_sound env p3.1) fun _ hy3lt => ?_
  refine soundJudge.pure (p3.1, y3R) ⟨hy3lt, ?_, hy3R⟩
  rw [List.sum_nil, add_zero, list_sum_two] at heq3
  exact y3Sub_fq_of_Z heq3

theorem montY3StepRnsSubRet_complete (env : ProverEnvironment K) (lam x1 x3 y1 : Word 254)
    (lamR x1R x3R y1R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hx3 : wordVal env.toEnvironment x3 < q)
    (hy1 : wordVal env.toEnvironment y1 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx1R : RnsRepresents env.toEnvironment x1R (wordVal env.toEnvironment x1))
    (hx3R : RnsRepresents env.toEnvironment x3R (wordVal env.toEnvironment x3))
    (hy1R : RnsRepresents env.toEnvironment y1R (wordVal env.toEnvironment y1)) :
    completeJudge env (montY3StepRnsSubRet lam x1 x3 y1 lamR x1R x3R y1R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) *
          ((wordVal env.toEnvironment x1 : Fq) - (wordVal env.toEnvironment x3 : Fq)) -
        (wordVal env.toEnvironment y1 : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold montY3StepRnsSubRet
  refine completeJudge.bind (rnsSub_complete env hx1R hx3R) fun dx3R hdx3R => ?_
  have hspec := montY3SubRaw_spec hlam hx1 hx3 hy1
  have heval := eval_montY3SubIR lam x1 x3 y1 env
  unfold montY3SubValue at heval
  rcases hraw : montY3SubRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1)
    (wordVal env.toEnvironment x3) (wordVal env.toEnvironment y1) with ⟨vy3, vk3⟩
  rw [hraw] at hspec heval
  dsimp only at hspec heval
  refine completeJudge.bind (witnessPair509_complete env _ (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun p3 hp3 => ?_
  have hy3lt : wordVal env.toEnvironment p3.1 < q := by rw [hp3.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment x1 + y3Bias =
      wordVal env.toEnvironment lam * wordVal env.toEnvironment x3 +
      wordVal env.toEnvironment y1 + wordVal env.toEnvironment p3.2 * q +
      wordVal env.toEnvironment p3.1 := by
    rw [hp3.1, hp3.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) *
      ((wordVal env.toEnvironment x1 : ℤ) - (wordVal env.toEnvironment x3 : ℤ)) -
      ((wordVal env.toEnvironment y1 : ℤ) + (wordVal env.toEnvironment p3.1 : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment p3.2 : ℤ) + (y3Bias : ℤ) = 0 := by
    have hgen : ∀ a b c d e f g h : ℕ, a * b + h = a * c + d + f * g + e →
        (a : ℤ) * ((b : ℤ) - c) - (d + e) - g * f + h = 0 := by
      intro a b c d e f g h hyp; zify at hyp; linarith only [hyp]
    exact hgen _ _ _ _ _ _ _ _ hnat
  refine completeJudge.bind (DeferredGuard.guard_complete env (p3.2.get ⟨251, by decide⟩) (p3.2.get ⟨252, by decide⟩)
    (p3.2.get ⟨253, by decide⟩) (p3.2.get ⟨254, by decide⟩)
    (k3_guard_cond env.toEnvironment lam x1 x3 y1 p3.1 p3.2 hlam hx1 hx3 hy1 hy3lt heqZ)) fun _ _ => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_254 p3.1) fun y3R hy3R => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_255 p3.2) fun k3R hk3R => ?_
  refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y1R, y3R] k3R
    q (y3Bias : ℤ)
    ((wordVal env.toEnvironment lam : ℤ) *
      ((wordVal env.toEnvironment x1 : ℤ) - (wordVal env.toEnvironment x3 : ℤ)))
    (wordVal env.toEnvironment p3.2 : ℤ) []
    [(wordVal env.toEnvironment y1 : ℤ), (wordVal env.toEnvironment p3.1 : ℤ)]
    ⟨_, _, hlamR, hdx3R, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hy1R (List.Forall₂.cons hy3R List.Forall₂.nil))
    hk3R (by rw [List.sum_nil, add_zero, list_sum_two]; exact heqZ)) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env p3.1 hy3lt) fun _ _ => ?_
  exact completeJudge.pure (p3.1, y3R) ⟨hy3lt, y3Sub_fq_of_Z heqZ, hy3R⟩

attribute [local irreducible] witnessPair511 montX3StepRnsRet montX3StepRnsRetNoLt montY3StepRnsSubRet

/-! ## 5. `montDblRns` (`158,617` allocs) -/

def montDblRns (m : MontRnsWire) : Circuit K MontRnsWire := do
  let isV0 ← isZeroWord m.2.1
  let outInf ← orGate m.2.2.1 isV0
  let u2R ← rnsSqr m.2.2.2.1
  let twoVR ← rnsMul2 m.2.2.2.2
  let denR ← muxRns outInf (constRns 1) twoVR
  let (lam, klam) ← witnessPair511 (montDblLamIR m.1 m.2.1 outInf)
  let lamR ← toRns lam
  let klamR ← toRns klam
  rnsAssertQuadLinNeg2CZero (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
  let (x3, x3R) ← montX3StepRnsRet lam m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1
  let (y3, y3R) ← montY3StepRnsSubRet lam m.1 x3 m.2.1 lamR m.2.2.2.1 x3R m.2.2.2.2
  pure (x3, y3, outInf, x3R, y3R)

def montDblRnsCost : Count :=
  ⟨254, 254⟩ + ⟨1, 1⟩ +
  rnsSqrCost +
  rnsMul2Cost + ⟨muxRnsWidth, muxRnsWidth⟩ +
  ⟨511, 0⟩ + toRnsCost 254 + toRnsCost 256 +
  rnsAssertQuadLinNeg2CZeroCost .mul q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1) +
  montX3StepRnsRetCost + montY3StepRnsSubRetCost

def montDblRnsElab : ℕ :=
  254 + 1 +
  rnsSqrElab +
  rnsMul2Elab + muxRnsWidth +
  511 + toRnsElab 254 + toRnsElab 256 +
  rnsAssertQuadLinNeg2CZeroElab .mul q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1) +
  montX3StepRnsRetElab + montY3StepRnsSubRetElab

theorem montDblRns_cost (m : MontRnsWire) :
    CostIs (montDblRns m) montDblRnsCost :=
  costIs_eq
    (CostIs.bind (isZeroWord_cost m.2.1) fun isV0 =>
     CostIs.bind (orGate_cost m.2.2.1 isV0) fun outInf =>
     CostIs.bind (rnsSqr_cost m.2.2.2.1) fun u2R =>
     CostIs.bind (rnsMul2_cost m.2.2.2.2) fun twoVR =>
     CostIs.bind (muxRns_cost outInf (constRns 1) twoVR) fun denR =>
     CostIs.bind (witnessPair511_cost _) fun plam =>
     CostIs.bind (toRns_cost plam.1) fun lamR =>
     CostIs.bind (toRns_cost plam.2) fun klamR =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinNeg2CZeroCost .mul q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1))
       (rnsAssertQuadLinNeg2CZero_cost (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)) rfl) fun _ =>
     CostIs.bind (montX3StepRnsRet_cost plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1) fun px3 =>
     CostIs.bind (montY3StepRnsSubRet_cost plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun py3 =>
     CostIs.pure _)
    (by simp only [montDblRnsCost, count_add_zero, count_add_assoc])

theorem montDblRns_elab (m : MontRnsWire) :
    ElabSpec (montDblRns m) montDblRnsElab :=
  ElabSpec.eq
    (ElabSpec.bind (isZeroWord_elab m.2.1) fun isV0 =>
     ElabSpec.bind (orGate_elab m.2.2.1 isV0) fun outInf =>
     ElabSpec.bind (rnsSqr_elab m.2.2.2.1) fun u2R =>
     ElabSpec.bind (rnsMul2_elab m.2.2.2.2) fun twoVR =>
     ElabSpec.bind (muxRns_elab outInf (constRns 1) twoVR) fun denR =>
     ElabSpec.bind (witnessPair511_elab _) fun plam =>
     ElabSpec.bind (toRns_elab plam.1) fun lamR =>
     ElabSpec.bind (toRns_elab plam.2) fun klamR =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinNeg2CZeroElab .mul q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1))
       (rnsAssertQuadLinNeg2CZero_elab (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)) rfl) fun _ =>
     ElabSpec.bind (montX3StepRnsRet_elab plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1) fun px3 =>
     ElabSpec.bind (montY3StepRnsSubRet_elab plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun py3 =>
     ElabSpec.pure _)
    (by simp only [montDblRnsElab, Nat.add_zero, Nat.add_assoc])

theorem montDblRns_checked {aff : Prop} (m : MontRnsWire) (hm : aff → AffineMR m) :
    Checked aff (montDblRns m) AffineMR :=
  Checked.bind (isZeroWord_checked m.2.1 (fun h => (hm h).2.1)) fun isV0 hisV0 =>
  Checked.bind (orGate_checked m.2.2.1 isV0 (fun h => (hm h).2.2.1) hisV0) fun outInf houtInf =>
  Checked.bind (rnsSqr_checked (fun h => (hm h).2.2.2.1)) fun u2R hu2R =>
  Checked.bind (rnsMul2_checked (fun h => (hm h).2.2.2.2)) fun twoVR htwoVR =>
  Checked.bind (muxRns_checked outInf (constRns 1) twoVR houtInf (fun _ => constRns_affine 1) htwoVR) fun denR hdenR =>
  Checked.bind (witnessPair511_checked _ (isIR_montDblLamIR m.1 m.2.1 outInf)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (toRns_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (rnsAssertQuadLinNeg2CZero_checked (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
    (fun h => ⟨hlamR h, hdenR h⟩) hklamR hu2R (fun h => (hm h).2.2.2.1)) fun _ _ =>
  Checked.bind (montX3StepRnsRet_checked plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1
    hlamR (fun h => (hm h).2.2.2.1) (fun h => (hm h).2.2.2.1)) fun px3 hpx3 =>
  Checked.bind (montY3StepRnsSubRet_checked plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hlamR (fun h => (hm h).2.2.2.1) (fun h => (hpx3 h).2) (fun h => (hm h).2.2.2.2)) fun py3 hpy3 =>
  Checked.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun h =>
    ⟨(hpx3 h).1, (hpy3 h).1, houtInf h, (hpx3 h).2, (hpy3 h).2⟩

theorem montDblRns_safe {k : ℕ} (m : MontRnsWire) (hm : ReadsMR k m) :
    Safe k (montDblRns m) ReadsMR := by
  refine Safe.bind (isZeroWord_safe m.2.1 hm.2.1) fun m1 h1 isV0 hisV0 => ?_
  have hm1 := readsMR_mono hm h1
  refine Safe.bind (orGate_safe m.2.2.1 isV0 hm1.2.2.1 hisV0) fun m2 h2 outInf houtInf => ?_
  have hm2 := readsMR_mono hm1 h2
  refine Safe.bind (rnsSqr_safe hm2.2.2.2.1) fun m3 h3 u2R hu2R => ?_
  have hm3 := readsMR_mono hm2 h3; have hout3 := houtInf.mono h3
  refine Safe.bind (rnsMul2_safe hm3.2.2.2.2) fun m6 h6 twoVR htwoVR => ?_
  have hm6 := readsMR_mono hm3 h6; have hout6 := hout3.mono h6
  have hu2_6 := rnsReads_mono h6 hu2R
  refine Safe.bind (muxRns_safe outInf (constRns 1) twoVR hout6 (constRns_reads m6 1) htwoVR) fun m7 h7 denR hdenR => ?_
  have hm7 := readsMR_mono hm6 h7; have hout7 := hout6.mono h7
  have hu2_7 := rnsReads_mono h7 hu2_6
  refine Safe.bind (witnessPair511_safe (montDblLamIR m.1 m.2.1 outInf) (fun k' hk _ _ hag =>
    eval_montDblLamIR_congr m.1 m.2.1 outInf
      (fun i hi => (hm7.1 i hi).mono hk _ _ hag)
      (fun i hi => (hm7.2.1 i hi).mono hk _ _ hag)
      (hout7.mono hk _ _ hag))) fun m8 h8 plam hplam => ?_
  have hm8 := readsMR_mono hm7 h8; have hout8 := hout7.mono h8
  have hu2_8 := rnsReads_mono h8 hu2_7
  have hden8 := rnsReads_mono h8 hdenR
  refine Safe.bind (toRns_safe hplam.1) fun m9 h9 lamR hlamR => ?_
  have hm9 := readsMR_mono hm8 h9; have hout9 := hout8.mono h9
  have hu2_9 := rnsReads_mono h9 hu2_8
  have hden9 := rnsReads_mono h9 hden8; have hplam9 := And.intro (readsW_mono hplam.1 h9) (readsW_mono hplam.2 h9)
  refine Safe.bind (toRns_safe hplam9.2) fun m10 h10 klamR hklamR => ?_
  have hm10 := readsMR_mono hm9 h10; have hout10 := hout9.mono h10
  have hu2_10 := rnsReads_mono h10 hu2_9
  have hden10 := rnsReads_mono h10 hden9; have hlamR10 := rnsReads_mono h10 hlamR
  have hplam10 := readsW_mono hplam9.1 h10
  refine Safe.bind (rnsAssertQuadLinNeg2CZero_safe (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
    ⟨hlamR10, hden10⟩ hklamR hu2_10 hm10.2.2.2.1) fun m11 h11 _ _ => ?_
  have hm12 := readsMR_mono hm10 h11; have hout12 := hout10.mono h11
  have hlamR12 := rnsReads_mono h11 hlamR10; have hplam12 := readsW_mono hplam10 h11
  refine Safe.bind (montX3StepRnsRet_safe plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1
    hplam12 hm12.1 hm12.1 hlamR12 hm12.2.2.2.1 hm12.2.2.2.1) fun m13 h13 px3 hpx3 => ?_
  have hm13 := readsMR_mono hm12 h13; have hout13 := hout12.mono h13
  have hlamR13 := rnsReads_mono h13 hlamR12; have hplam13 := readsW_mono hplam12 h13
  refine Safe.bind (montY3StepRnsSubRet_safe plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hplam13 hm13.1 hpx3.1 hm13.2.1 hlamR13 hm13.2.2.2.1 hpx3.2 hm13.2.2.2.2) fun m14 h14 py3 hpy3 => ?_
  exact Safe.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun _ hk =>
    ⟨readsW_mono hpx3.1 (le_trans h14 hk), readsW_mono hpy3.1 hk,
     hout13.mono (le_trans h14 hk),
     rnsReads_mono (le_trans h14 hk) hpx3.2, rnsReads_mono hk hpy3.2⟩

private theorem dblLam_fq_of_Z {lam den u klam : ℕ}
    (h : (lam : ℤ) * (den : ℤ) - (3 * ((u : ℤ) * (u : ℤ)) + 2 * (montANat : ℤ) * (u : ℤ)) -
      (q : ℤ) * (klam : ℤ) + ((dblBiasQ : ℤ) - 1) = 0) :
    (den : Fq) * (lam : Fq) = 3 * (u : Fq) ^ 2 + 2 * A_mont * (u : Fq) + 1 := by
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have hdb0 : ((dblBiasQ : ℤ) : Fq) = 0 := by exact_mod_cast dblBiasQ_cast_zero
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
    Int.cast_one, hq0, hdb0, zero_mul, sub_zero, zero_sub] at hc
  rw [montANat_eq] at hc
  linear_combination hc

private lemma nat_dbl_lam_to_int {lam den u klam q' db' ma' : ℕ}
    (h : lam * den + db' = klam * q' + (3 * (u * u) + 2 * ma' * u + 1)) :
    (lam : ℤ) * (den : ℤ) - (3 * ((u : ℤ) * (u : ℤ)) + ((2 * ma' : ℕ) : ℤ) * (u : ℤ)) -
      (q' : ℤ) * (klam : ℤ) + ((db' : ℤ) - 1) = 0 := by
  have hz := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hz ⊢
  linarith only [hz]

theorem montDblRns_sound (env : Environment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : MontRnsWireValid env P m) :
    soundJudge env (montDblRns m) (fun r => MontRnsWireValid env (add P P) r) :=
  soundJudge.bind (isZeroWord_sound env m.2.1) fun isV0 hisV0 =>
  soundJudge.bind (orGate_sound env m.2.2.1 isV0) fun outInf houtInf =>
  soundJudge.bind (rnsSqr_sound env hm.2.1) fun u2R hu2R =>
  soundJudge.bind (rnsMul2_sound env hm.2.2) fun twoVR htwoVR =>
  soundJudge.bind (muxRns_sound env outInf (constRns 1) twoVR (constRns_represents env 1) htwoVR) fun denR hdenR =>
  soundJudge.bind (witnessPair511_sound env _) fun plam _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 plam.1) fun lamR hlamR =>
  soundJudge.bind (toRns_sound env pow2W_le_256 plam.2) fun klamR hklamR => by
    have hden_lt : (if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1) < 2 * 2 ^ 254 := by
      split_ifs
      · decide
      · have h1 : wordVal env m.2.1 < q := hm.1.2.1; have h2 := q_lt_2_254; omega
    have hmul_eq : ((wordVal env plam.1 : ℤ) *
        ((if outInf.eval env = 1 then (1 : ℕ) else 2 * wordVal env m.2.1 : ℕ) : ℤ)) =
        (wordVal env plam.1 : ℤ) *
          (if outInf.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)) := by
      split_ifs <;> push_cast <;> rfl
    have habs : 2 * |((wordVal env plam.1 : ℤ) *
        (if outInf.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ))) -
        (q : ℤ) * (wordVal env plam.2 : ℤ) -
        (3 : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) -
        ((2 * montANat : ℕ) : ℤ) * (wordVal env m.1 : ℤ) + ((dblBiasQ : ℤ) - 1)| < (rnsLimit : ℤ) := by
      rw [← hmul_eq]
      have hsub : ((wordVal env plam.1 : ℤ) *
          ((if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1 : ℕ) : ℤ)) -
          (q : ℤ) * (wordVal env plam.2 : ℤ) -
          (3 : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) -
          ((2 * montANat : ℕ) : ℤ) * (wordVal env m.1 : ℤ) + ((dblBiasQ : ℤ) - 1) =
          ((wordVal env plam.1 : ℤ) *
          ((if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1 : ℕ) : ℤ)) -
          (3 * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) +
            2 * (montANat : ℤ) * (wordVal env m.1 : ℤ)) -
          (q : ℤ) * (wordVal env plam.2 : ℤ) + ((dblBiasQ : ℤ) - 1) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hsub]
      exact dblLam_abs_bound (wordVal_lt env plam.1) hden_lt (wordVal_lt env m.1) (wordVal_lt env plam.2)
    refine soundJudge.bind (rnsAssertQuadLinNeg2CZero_sound env (.mul lamR denR) klamR u2R m.2.2.2.1
      q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
      ((wordVal env plam.1 : ℤ) *
        (if outInf.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)))
      (wordVal env plam.2 : ℤ)
      ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ))
      (wordVal env m.1 : ℤ)
      ⟨_, _, hlamR, hdenR, rfl⟩ hklamR hu2R hm.2.1 habs) fun _ heqLam => ?_
    refine soundJudge.bind (montX3StepRnsRet_sound env plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1 hlamR hm.2.1 hm.2.1)
      fun px3 ⟨hx3lt, hx3eq, hx3R⟩ => ?_
    refine soundJudge.bind (montY3StepRnsSubRet_sound env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2 hlamR hm.2.1 hx3R hm.2.2)
      fun py3 ⟨hy3lt, hy3eq, hy3R⟩ => ?_
    refine soundJudge.pure (px3.1, py3.1, outInf, px3.2, py3.2) ⟨⟨hx3lt, hy3lt, ?_⟩, hx3R, hy3R⟩
    set mr := montRepOfEnv env (m.1, m.2.1, m.2.2.1)
    have hout_iff : outInf.eval env = 1 ↔ (mr.isInf = true ∨ mr.v = 0) := by
      rw [houtInf, hisV0]; unfold mr montRepOfEnv
      simp only [decide_eq_true_eq, zmod_eq_zero_iff_nat hm.1.2.1]
    have heqLam' : (wordVal env plam.1 : ℤ) *
        ((if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1 : ℕ) : ℤ) -
        (3 * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) +
          2 * (montANat : ℤ) * (wordVal env m.1 : ℤ)) -
        (q : ℤ) * (wordVal env plam.2 : ℤ) + ((dblBiasQ : ℤ) - 1) = 0 := by
      have hq_val : (q : ℤ) = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
      rw [hmul_eq, hq_val]
      push_cast at heqLam
      linarith only [heqLam]
    have hlam_fq := dblLam_fq_of_Z heqLam'
    have hlam_eq : (if mr.isInf = true ∨ mr.v = 0 then (1 : Fq) else 2 * mr.v) * (wordVal env plam.1 : Fq) =
        3 * mr.u ^ 2 + 2 * A_mont * mr.u + 1 := by
      have hmu : (wordVal env m.1 : Fq) = mr.u := rfl
      have hmv : (wordVal env m.2.1 : Fq) = mr.v := rfl
      rw [hmu] at hlam_fq
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · have he := hout_iff.mpr hi
        rw [if_pos hi]; rw [if_pos he, Nat.cast_one] at hlam_fq; exact hlam_fq
      · have he : outInf.eval env ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [if_neg hi]; rw [if_neg he, Nat.cast_mul, Nat.cast_ofNat, hmv] at hlam_fq; exact hlam_fq
    have hu3_eq : (wordVal env px3.1 : Fq) = (wordVal env plam.1 : Fq) ^ 2 - A_mont - 2 * mr.u := by
      have hmu : (wordVal env m.1 : Fq) = mr.u := rfl
      rw [hx3eq, hmu]; ring
    have hv3_eq : (wordVal env py3.1 : Fq) = (wordVal env plam.1 : Fq) * (mr.u - (wordVal env px3.1 : Fq)) - mr.v := hy3eq
    have hspec := montDblComplete_spec hP hm.1.2.2 hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env ≠ 1 := fun h => hi (hout_iff.mp h)
        simp [hi, hne]
    unfold montRepOfEnv
    rw [hdec]; exact hspec

theorem montDblRns_complete (env : ProverEnvironment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : MontRnsWireValid env.toEnvironment P m) :
    completeJudge env (montDblRns m) (fun r => MontRnsWireValid env.toEnvironment (add P P) r) :=
  completeJudge.bind (isZeroWord_complete env m.2.1) fun isV0 hisV0 =>
  completeJudge.bind (orGate_complete env m.2.2.1 isV0) fun outInf houtInf =>
  completeJudge.bind (rnsSqr_complete env hm.2.1) fun u2R hu2R =>
  completeJudge.bind (rnsMul2_complete env hm.2.2) fun twoVR htwoVR =>
  completeJudge.bind (muxRns_complete env outInf (constRns 1) twoVR
    (constRns_represents env.toEnvironment 1) htwoVR) fun denR hdenR => by
    have hv_ne : (outInf.eval env.toEnvironment).val = 0 → wordVal env.toEnvironment m.2.1 ≠ 0 := by
      intro h0 hv0
      have h1 : outInf.eval env.toEnvironment = 1 := houtInf.mpr (Or.inr (hisV0.mpr hv0))
      rw [h1] at h0; exact (by decide : ZMod.val (1 : K) ≠ 0) h0
    have hspec := montDblLamRaw_spec hm.1.1 hm.1.2.1 hv_ne
    have heval := eval_montDblLamIR m.1 m.2.1 outInf env
    unfold montDblLamValue at heval
    rcases hraw : montDblLamRaw (wordVal env.toEnvironment m.1) (wordVal env.toEnvironment m.2.1)
      (outInf.eval env.toEnvironment).val with ⟨vlam, vklam⟩
    rw [hraw] at hspec heval
    dsimp only at hspec heval
    refine completeJudge.bind (witnessPair511_complete env _
      (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun plam hplam => ?_
    have hlamLt : wordVal env.toEnvironment plam.1 < q := by rw [hplam.1]; exact hspec.1
    refine completeJudge.bind (toRns_complete env pow2W_le_254 plam.1) fun lamR hlamR => ?_
    refine completeJudge.bind (toRns_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
    have hden_eq_Z : (if outInf.eval env.toEnvironment = 1 then (1 : ℤ)
        else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) =
        ((if (outInf.eval env.toEnvironment).val = 0 then 2 * wordVal env.toEnvironment m.2.1 else 1 : ℕ) : ℤ) := by
      rcases f2_cases (outInf.eval env.toEnvironment) with h0 | h1
      · have hne : outInf.eval env.toEnvironment ≠ 1 := by rw [h0]; decide
        have hv0 : (outInf.eval env.toEnvironment).val = 0 := by rw [h0]; decide
        rw [if_neg hne, if_pos hv0]; push_cast; rfl
      · have hv1 : (outInf.eval env.toEnvironment).val ≠ 0 := by rw [h1]; decide
        rw [if_pos h1, if_neg hv1]; rfl
    have heqZ : (wordVal env.toEnvironment plam.1 : ℤ) *
        (if outInf.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) -
        (q : ℤ) * (wordVal env.toEnvironment plam.2 : ℤ) -
        (3 : ℤ) * ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ)) -
        ((2 * montANat : ℕ) : ℤ) * (wordVal env.toEnvironment m.1 : ℤ) + ((dblBiasQ : ℤ) - 1) = 0 := by
      rw [hden_eq_Z]
      have hnat := hspec.2.2
      rw [← hplam.1, ← hplam.2] at hnat
      have h0 := nat_dbl_lam_to_int hnat
      simp only [Nat.cast_mul, Nat.cast_ofNat] at h0 ⊢
      linarith only [h0]
    refine completeJudge.bind (rnsAssertQuadLinNeg2CZero_complete env (.mul lamR denR) klamR u2R m.2.2.2.1
      q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
      ((wordVal env.toEnvironment plam.1 : ℤ) *
        (if outInf.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)))
      (wordVal env.toEnvironment plam.2 : ℤ)
      ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ))
      (wordVal env.toEnvironment m.1 : ℤ)
      ⟨_, _, hlamR, hdenR, rfl⟩ hklamR hu2R hm.2.1 heqZ) fun _ _ => ?_
    refine completeJudge.bind (montX3StepRnsRet_complete env plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1
      hlamLt hm.1.1 hm.1.1 hlamR hm.2.1 hm.2.1) fun px3 ⟨hx3lt, hx3eq, hx3R⟩ => ?_
    refine completeJudge.bind (montY3StepRnsSubRet_complete env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
      hlamLt hm.1.1 hx3lt hm.1.2.1 hlamR hm.2.1 hx3R hm.2.2) fun py3 ⟨hy3lt, hy3eq, hy3R⟩ => ?_
    refine completeJudge.pure (px3.1, py3.1, outInf, px3.2, py3.2) ⟨⟨hx3lt, hy3lt, ?_⟩, hx3R, hy3R⟩
    set mr := montRepOfEnv env.toEnvironment (m.1, m.2.1, m.2.2.1)
    have hout_iff : outInf.eval env.toEnvironment = 1 ↔ (mr.isInf = true ∨ mr.v = 0) := by
      rw [houtInf, hisV0]; unfold mr montRepOfEnv
      simp only [decide_eq_true_eq, zmod_eq_zero_iff_nat hm.1.2.1]

    have hlam_fq := dblLam_fq_of_Z (lam := wordVal env.toEnvironment plam.1)
      (den := if outInf.eval env.toEnvironment = 1 then 1 else 2 * wordVal env.toEnvironment m.2.1)
      (u := wordVal env.toEnvironment m.1) (klam := wordVal env.toEnvironment plam.2)
      (by
        have heqZ' := heqZ
        by_cases h1 : outInf.eval env.toEnvironment = 1
        · rw [if_pos h1] at heqZ' ⊢
          simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at heqZ' ⊢
          linarith only [heqZ']
        · rw [if_neg h1] at heqZ' ⊢
          simp only [Nat.cast_mul, Nat.cast_ofNat] at heqZ' ⊢
          linarith only [heqZ'])
    have hlam_eq : (if mr.isInf = true ∨ mr.v = 0 then (1 : Fq) else 2 * mr.v) *
        (wordVal env.toEnvironment plam.1 : Fq) =
        3 * mr.u ^ 2 + 2 * A_mont * mr.u + 1 := by
      have hmu : (wordVal env.toEnvironment m.1 : Fq) = mr.u := rfl
      have hmv : (wordVal env.toEnvironment m.2.1 : Fq) = mr.v := rfl
      rw [hmu] at hlam_fq
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · have he := hout_iff.mpr hi
        rw [if_pos hi]; rw [if_pos he, Nat.cast_one] at hlam_fq; exact hlam_fq
      · have he : outInf.eval env.toEnvironment ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [if_neg hi]; rw [if_neg he, Nat.cast_mul, Nat.cast_ofNat, hmv] at hlam_fq; exact hlam_fq
    have hu3_eq : (wordVal env.toEnvironment px3.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) ^ 2 - A_mont - 2 * mr.u := by
      have hmu : (wordVal env.toEnvironment m.1 : Fq) = mr.u := rfl
      rw [hx3eq, hmu]; ring
    have hv3_eq : (wordVal env.toEnvironment py3.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) * (mr.u - (wordVal env.toEnvironment px3.1 : Fq)) - mr.v := hy3eq
    have hspec2 := montDblComplete_spec hP hm.1.2.2 hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env.toEnvironment = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env.toEnvironment ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [decide_eq_false hne, decide_eq_false hi]
    unfold montRepOfEnv
    rw [hdec]; exact hspec2


theorem montDblRns_sound_of_noLtX (env : Environment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : MontRnsWireValidNoLtX env P m) :
    soundJudge env (montDblRns m) (fun r => MontRnsWireValid env (add P P) r) :=
  soundJudge.bind (isZeroWord_sound env m.2.1) fun isV0 hisV0 =>
  soundJudge.bind (orGate_sound env m.2.2.1 isV0) fun outInf houtInf =>
  soundJudge.bind (rnsSqr_sound env hm.2.2.1) fun u2R hu2R =>
  soundJudge.bind (rnsMul2_sound env hm.2.2.2) fun twoVR htwoVR =>
  soundJudge.bind (muxRns_sound env outInf (constRns 1) twoVR (constRns_represents env 1) htwoVR) fun denR hdenR =>
  soundJudge.bind (witnessPair511_sound env _) fun plam _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 plam.1) fun lamR hlamR =>
  soundJudge.bind (toRns_sound env pow2W_le_256 plam.2) fun klamR hklamR => by
    have hden_lt : (if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1) < 2 * 2 ^ 254 := by
      split_ifs
      · decide
      · have h1 : wordVal env m.2.1 < q := hm.1; have h2 := q_lt_2_254; omega
    have hmul_eq : ((wordVal env plam.1 : ℤ) *
        ((if outInf.eval env = 1 then (1 : ℕ) else 2 * wordVal env m.2.1 : ℕ) : ℤ)) =
        (wordVal env plam.1 : ℤ) *
          (if outInf.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)) := by
      split_ifs <;> push_cast <;> rfl
    have habs : 2 * |((wordVal env plam.1 : ℤ) *
        (if outInf.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ))) -
        (q : ℤ) * (wordVal env plam.2 : ℤ) -
        (3 : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) -
        ((2 * montANat : ℕ) : ℤ) * (wordVal env m.1 : ℤ) + ((dblBiasQ : ℤ) - 1)| < (rnsLimit : ℤ) := by
      rw [← hmul_eq]
      have hsub : ((wordVal env plam.1 : ℤ) *
          ((if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1 : ℕ) : ℤ)) -
          (q : ℤ) * (wordVal env plam.2 : ℤ) -
          (3 : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) -
          ((2 * montANat : ℕ) : ℤ) * (wordVal env m.1 : ℤ) + ((dblBiasQ : ℤ) - 1) =
          ((wordVal env plam.1 : ℤ) *
          ((if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1 : ℕ) : ℤ)) -
          (3 * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) +
            2 * (montANat : ℤ) * (wordVal env m.1 : ℤ)) -
          (q : ℤ) * (wordVal env plam.2 : ℤ) + ((dblBiasQ : ℤ) - 1) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hsub]
      exact dblLam_abs_bound (wordVal_lt env plam.1) hden_lt (wordVal_lt env m.1) (wordVal_lt env plam.2)
    refine soundJudge.bind (rnsAssertQuadLinNeg2CZero_sound env (.mul lamR denR) klamR u2R m.2.2.2.1
      q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
      ((wordVal env plam.1 : ℤ) *
        (if outInf.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)))
      (wordVal env plam.2 : ℤ)
      ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ))
      (wordVal env m.1 : ℤ)
      ⟨_, _, hlamR, hdenR, rfl⟩ hklamR hu2R hm.2.2.1 habs) fun _ heqLam => ?_
    refine soundJudge.bind (montX3StepRnsRet_sound env plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1 hlamR hm.2.2.1 hm.2.2.1)
      fun px3 ⟨hx3lt, hx3eq, hx3R⟩ => ?_
    refine soundJudge.bind (montY3StepRnsSubRet_sound env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2 hlamR hm.2.2.1 hx3R hm.2.2.2)
      fun py3 ⟨hy3lt, hy3eq, hy3R⟩ => ?_
    refine soundJudge.pure (px3.1, py3.1, outInf, px3.2, py3.2) ⟨⟨hx3lt, hy3lt, ?_⟩, hx3R, hy3R⟩
    set mr := montRepOfEnv env (m.1, m.2.1, m.2.2.1)
    have hout_iff : outInf.eval env = 1 ↔ (mr.isInf = true ∨ mr.v = 0) := by
      rw [houtInf, hisV0]; unfold mr montRepOfEnv
      simp only [decide_eq_true_eq, zmod_eq_zero_iff_nat hm.1]
    have heqLam' : (wordVal env plam.1 : ℤ) *
        ((if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1 : ℕ) : ℤ) -
        (3 * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) +
          2 * (montANat : ℤ) * (wordVal env m.1 : ℤ)) -
        (q : ℤ) * (wordVal env plam.2 : ℤ) + ((dblBiasQ : ℤ) - 1) = 0 := by
      have hq_val : (q : ℤ) = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
      rw [hmul_eq, hq_val]
      push_cast at heqLam
      linarith only [heqLam]
    have hlam_fq := dblLam_fq_of_Z heqLam'
    have hlam_eq : (if mr.isInf = true ∨ mr.v = 0 then (1 : Fq) else 2 * mr.v) * (wordVal env plam.1 : Fq) =
        3 * mr.u ^ 2 + 2 * A_mont * mr.u + 1 := by
      have hmu : (wordVal env m.1 : Fq) = mr.u := rfl
      have hmv : (wordVal env m.2.1 : Fq) = mr.v := rfl
      rw [hmu] at hlam_fq
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · have he := hout_iff.mpr hi
        rw [if_pos hi]; rw [if_pos he, Nat.cast_one] at hlam_fq; exact hlam_fq
      · have he : outInf.eval env ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [if_neg hi]; rw [if_neg he, Nat.cast_mul, Nat.cast_ofNat, hmv] at hlam_fq; exact hlam_fq
    have hu3_eq : (wordVal env px3.1 : Fq) = (wordVal env plam.1 : Fq) ^ 2 - A_mont - 2 * mr.u := by
      have hmu : (wordVal env m.1 : Fq) = mr.u := rfl
      rw [hx3eq, hmu]; ring
    have hv3_eq : (wordVal env py3.1 : Fq) = (wordVal env plam.1 : Fq) * (mr.u - (wordVal env px3.1 : Fq)) - mr.v := hy3eq
    have hspec := montDblComplete_spec hP hm.2.1 hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env ≠ 1 := fun h => hi (hout_iff.mp h)
        simp [hi, hne]
    unfold montRepOfEnv
    rw [hdec]; exact hspec

def montDblRnsNoLtX (m : MontRnsWire) : Circuit K MontRnsWire := do
  let isV0 ← isZeroWord m.2.1
  let outInf ← orGate m.2.2.1 isV0
  let u2R ← rnsSqr m.2.2.2.1
  let twoVR ← rnsMul2 m.2.2.2.2
  let denR ← muxRns outInf (constRns 1) twoVR
  let (lam, klam) ← witnessPair511 (montDblLamIR m.1 m.2.1 outInf)
  let lamR ← toRns lam
  let klamR ← toRns klam
  rnsAssertQuadLinNeg2CZero (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
  let (x3, x3R) ← montX3StepRnsRetNoLt lam m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1
  let (y3, y3R) ← montY3StepRnsSubRet lam m.1 x3 m.2.1 lamR m.2.2.2.1 x3R m.2.2.2.2
  pure (x3, y3, outInf, x3R, y3R)

def montDblRnsNoLtXCost : Count :=
  ⟨254, 254⟩ + ⟨1, 1⟩ +
  rnsSqrCost +
  rnsMul2Cost + ⟨muxRnsWidth, muxRnsWidth⟩ +
  ⟨511, 0⟩ + toRnsCost 254 + toRnsCost 256 +
  rnsAssertQuadLinNeg2CZeroCost .mul q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1) +
  montX3StepRnsRetNoLtCost + montY3StepRnsSubRetCost

def montDblRnsNoLtXElab : ℕ :=
  254 + 1 +
  rnsSqrElab +
  rnsMul2Elab + muxRnsWidth +
  511 + toRnsElab 254 + toRnsElab 256 +
  rnsAssertQuadLinNeg2CZeroElab .mul q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1) +
  montX3StepRnsRetNoLtElab + montY3StepRnsSubRetElab

theorem montDblRnsNoLtX_cost (m : MontRnsWire) :
    CostIs (montDblRnsNoLtX m) montDblRnsNoLtXCost :=
  costIs_eq
    (CostIs.bind (isZeroWord_cost m.2.1) fun isV0 =>
     CostIs.bind (orGate_cost m.2.2.1 isV0) fun outInf =>
     CostIs.bind (rnsSqr_cost m.2.2.2.1) fun u2R =>
     CostIs.bind (rnsMul2_cost m.2.2.2.2) fun twoVR =>
     CostIs.bind (muxRns_cost outInf (constRns 1) twoVR) fun denR =>
     CostIs.bind (witnessPair511_cost _) fun plam =>
     CostIs.bind (toRns_cost plam.1) fun lamR =>
     CostIs.bind (toRns_cost plam.2) fun klamR =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinNeg2CZeroCost .mul q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1))
       (rnsAssertQuadLinNeg2CZero_cost (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)) rfl) fun _ =>
     CostIs.bind (montX3StepRnsRetNoLt_cost plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1) fun px3 =>
     CostIs.bind (montY3StepRnsSubRet_cost plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun py3 =>
     CostIs.pure _)
    (by simp only [montDblRnsNoLtXCost, count_add_zero, count_add_assoc])

theorem montDblRnsNoLtX_elab (m : MontRnsWire) :
    ElabSpec (montDblRnsNoLtX m) montDblRnsNoLtXElab :=
  ElabSpec.eq
    (ElabSpec.bind (isZeroWord_elab m.2.1) fun isV0 =>
     ElabSpec.bind (orGate_elab m.2.2.1 isV0) fun outInf =>
     ElabSpec.bind (rnsSqr_elab m.2.2.2.1) fun u2R =>
     ElabSpec.bind (rnsMul2_elab m.2.2.2.2) fun twoVR =>
     ElabSpec.bind (muxRns_elab outInf (constRns 1) twoVR) fun denR =>
     ElabSpec.bind (witnessPair511_elab _) fun plam =>
     ElabSpec.bind (toRns_elab plam.1) fun lamR =>
     ElabSpec.bind (toRns_elab plam.2) fun klamR =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinNeg2CZeroElab .mul q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1))
       (rnsAssertQuadLinNeg2CZero_elab (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)) rfl) fun _ =>
     ElabSpec.bind (montX3StepRnsRetNoLt_elab plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1) fun px3 =>
     ElabSpec.bind (montY3StepRnsSubRet_elab plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun py3 =>
     ElabSpec.pure _)
    (by simp only [montDblRnsNoLtXElab, Nat.add_zero, Nat.add_assoc])

theorem montDblRnsNoLtX_checked {aff : Prop} (m : MontRnsWire) (hm : aff → AffineMR m) :
    Checked aff (montDblRnsNoLtX m) AffineMR :=
  Checked.bind (isZeroWord_checked m.2.1 (fun h => (hm h).2.1)) fun isV0 hisV0 =>
  Checked.bind (orGate_checked m.2.2.1 isV0 (fun h => (hm h).2.2.1) hisV0) fun outInf houtInf =>
  Checked.bind (rnsSqr_checked (fun h => (hm h).2.2.2.1)) fun u2R hu2R =>
  Checked.bind (rnsMul2_checked (fun h => (hm h).2.2.2.2)) fun twoVR htwoVR =>
  Checked.bind (muxRns_checked outInf (constRns 1) twoVR houtInf (fun _ => constRns_affine 1) htwoVR) fun denR hdenR =>
  Checked.bind (witnessPair511_checked _ (isIR_montDblLamIR m.1 m.2.1 outInf)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (toRns_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (rnsAssertQuadLinNeg2CZero_checked (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
    (fun h => ⟨hlamR h, hdenR h⟩) hklamR hu2R (fun h => (hm h).2.2.2.1)) fun _ _ =>
  Checked.bind (montX3StepRnsRetNoLt_checked plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1
    hlamR (fun h => (hm h).2.2.2.1) (fun h => (hm h).2.2.2.1)) fun px3 hpx3 =>
  Checked.bind (montY3StepRnsSubRet_checked plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hlamR (fun h => (hm h).2.2.2.1) (fun h => (hpx3 h).2) (fun h => (hm h).2.2.2.2)) fun py3 hpy3 =>
  Checked.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun h =>
    ⟨(hpx3 h).1, (hpy3 h).1, houtInf h, (hpx3 h).2, (hpy3 h).2⟩

theorem montDblRnsNoLtX_safe {k : ℕ} (m : MontRnsWire) (hm : ReadsMR k m) :
    Safe k (montDblRnsNoLtX m) ReadsMR := by
  refine Safe.bind (isZeroWord_safe m.2.1 hm.2.1) fun m1 h1 isV0 hisV0 => ?_
  have hm1 := readsMR_mono hm h1
  refine Safe.bind (orGate_safe m.2.2.1 isV0 hm1.2.2.1 hisV0) fun m2 h2 outInf houtInf => ?_
  have hm2 := readsMR_mono hm1 h2
  refine Safe.bind (rnsSqr_safe hm2.2.2.2.1) fun m3 h3 u2R hu2R => ?_
  have hm3 := readsMR_mono hm2 h3; have hout3 := houtInf.mono h3
  refine Safe.bind (rnsMul2_safe hm3.2.2.2.2) fun m6 h6 twoVR htwoVR => ?_
  have hm6 := readsMR_mono hm3 h6; have hout6 := hout3.mono h6
  have hu2_6 := rnsReads_mono h6 hu2R
  refine Safe.bind (muxRns_safe outInf (constRns 1) twoVR hout6 (constRns_reads m6 1) htwoVR) fun m7 h7 denR hdenR => ?_
  have hm7 := readsMR_mono hm6 h7; have hout7 := hout6.mono h7
  have hu2_7 := rnsReads_mono h7 hu2_6
  refine Safe.bind (witnessPair511_safe (montDblLamIR m.1 m.2.1 outInf) (fun k' hk _ _ hag =>
    eval_montDblLamIR_congr m.1 m.2.1 outInf
      (fun i hi => (hm7.1 i hi).mono hk _ _ hag)
      (fun i hi => (hm7.2.1 i hi).mono hk _ _ hag)
      (hout7.mono hk _ _ hag))) fun m8 h8 plam hplam => ?_
  have hm8 := readsMR_mono hm7 h8; have hout8 := hout7.mono h8
  have hu2_8 := rnsReads_mono h8 hu2_7
  have hden8 := rnsReads_mono h8 hdenR
  refine Safe.bind (toRns_safe hplam.1) fun m9 h9 lamR hlamR => ?_
  have hm9 := readsMR_mono hm8 h9; have hout9 := hout8.mono h9
  have hu2_9 := rnsReads_mono h9 hu2_8
  have hden9 := rnsReads_mono h9 hden8; have hplam9 := And.intro (readsW_mono hplam.1 h9) (readsW_mono hplam.2 h9)
  refine Safe.bind (toRns_safe hplam9.2) fun m10 h10 klamR hklamR => ?_
  have hm10 := readsMR_mono hm9 h10; have hout10 := hout9.mono h10
  have hu2_10 := rnsReads_mono h10 hu2_9
  have hden10 := rnsReads_mono h10 hden9; have hlamR10 := rnsReads_mono h10 hlamR
  have hplam10 := readsW_mono hplam9.1 h10
  refine Safe.bind (rnsAssertQuadLinNeg2CZero_safe (.mul lamR denR) klamR u2R m.2.2.2.1 q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
    ⟨hlamR10, hden10⟩ hklamR hu2_10 hm10.2.2.2.1) fun m11 h11 _ _ => ?_
  have hm12 := readsMR_mono hm10 h11; have hout12 := hout10.mono h11
  have hlamR12 := rnsReads_mono h11 hlamR10; have hplam12 := readsW_mono hplam10 h11
  refine Safe.bind (montX3StepRnsRetNoLt_safe plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1
    hplam12 hm12.1 hm12.1 hlamR12 hm12.2.2.2.1 hm12.2.2.2.1) fun m13 h13 px3 hpx3 => ?_
  have hm13 := readsMR_mono hm12 h13; have hout13 := hout12.mono h13
  have hlamR13 := rnsReads_mono h13 hlamR12; have hplam13 := readsW_mono hplam12 h13
  refine Safe.bind (montY3StepRnsSubRet_safe plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hplam13 hm13.1 hpx3.1 hm13.2.1 hlamR13 hm13.2.2.2.1 hpx3.2 hm13.2.2.2.2) fun m14 h14 py3 hpy3 => ?_
  exact Safe.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun _ hk =>
    ⟨readsW_mono hpx3.1 (le_trans h14 hk), readsW_mono hpy3.1 hk,
     hout13.mono (le_trans h14 hk),
     rnsReads_mono (le_trans h14 hk) hpx3.2, rnsReads_mono hk hpy3.2⟩

theorem montDblRnsNoLtX_sound (env : Environment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : MontRnsWireValidNoLtX env P m) :
    soundJudge env (montDblRnsNoLtX m) (fun r => MontRnsWireValidNoLtX env (add P P) r) :=
  soundJudge.bind (isZeroWord_sound env m.2.1) fun isV0 hisV0 =>
  soundJudge.bind (orGate_sound env m.2.2.1 isV0) fun outInf houtInf =>
  soundJudge.bind (rnsSqr_sound env hm.2.2.1) fun u2R hu2R =>
  soundJudge.bind (rnsMul2_sound env hm.2.2.2) fun twoVR htwoVR =>
  soundJudge.bind (muxRns_sound env outInf (constRns 1) twoVR (constRns_represents env 1) htwoVR) fun denR hdenR =>
  soundJudge.bind (witnessPair511_sound env _) fun plam _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 plam.1) fun lamR hlamR =>
  soundJudge.bind (toRns_sound env pow2W_le_256 plam.2) fun klamR hklamR => by
    have hden_lt : (if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1) < 2 * 2 ^ 254 := by
      split_ifs
      · decide
      · have h1 : wordVal env m.2.1 < q := hm.1; have h2 := q_lt_2_254; omega
    have hmul_eq : ((wordVal env plam.1 : ℤ) *
        ((if outInf.eval env = 1 then (1 : ℕ) else 2 * wordVal env m.2.1 : ℕ) : ℤ)) =
        (wordVal env plam.1 : ℤ) *
          (if outInf.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)) := by
      split_ifs <;> push_cast <;> rfl
    have habs : 2 * |((wordVal env plam.1 : ℤ) *
        (if outInf.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ))) -
        (q : ℤ) * (wordVal env plam.2 : ℤ) -
        (3 : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) -
        ((2 * montANat : ℕ) : ℤ) * (wordVal env m.1 : ℤ) + ((dblBiasQ : ℤ) - 1)| < (rnsLimit : ℤ) := by
      rw [← hmul_eq]
      have hsub : ((wordVal env plam.1 : ℤ) *
          ((if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1 : ℕ) : ℤ)) -
          (q : ℤ) * (wordVal env plam.2 : ℤ) -
          (3 : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) -
          ((2 * montANat : ℕ) : ℤ) * (wordVal env m.1 : ℤ) + ((dblBiasQ : ℤ) - 1) =
          ((wordVal env plam.1 : ℤ) *
          ((if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1 : ℕ) : ℤ)) -
          (3 * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) +
            2 * (montANat : ℤ) * (wordVal env m.1 : ℤ)) -
          (q : ℤ) * (wordVal env plam.2 : ℤ) + ((dblBiasQ : ℤ) - 1) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hsub]
      exact dblLam_abs_bound (wordVal_lt env plam.1) hden_lt (wordVal_lt env m.1) (wordVal_lt env plam.2)
    refine soundJudge.bind (rnsAssertQuadLinNeg2CZero_sound env (.mul lamR denR) klamR u2R m.2.2.2.1
      q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
      ((wordVal env plam.1 : ℤ) *
        (if outInf.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)))
      (wordVal env plam.2 : ℤ)
      ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ))
      (wordVal env m.1 : ℤ)
      ⟨_, _, hlamR, hdenR, rfl⟩ hklamR hu2R hm.2.2.1 habs) fun _ heqLam => ?_
    refine soundJudge.bind (montX3StepRnsRetNoLt_sound env plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1 hlamR hm.2.2.1 hm.2.2.1)
      fun px3 ⟨hx3eq, hx3R⟩ => ?_
    refine soundJudge.bind (montY3StepRnsSubRet_sound env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2 hlamR hm.2.2.1 hx3R hm.2.2.2)
      fun py3 ⟨hy3lt, hy3eq, hy3R⟩ => ?_
    refine soundJudge.pure (px3.1, py3.1, outInf, px3.2, py3.2) ⟨hy3lt, ?_, hx3R, hy3R⟩
    set mr := montRepOfEnv env (m.1, m.2.1, m.2.2.1)
    have hout_iff : outInf.eval env = 1 ↔ (mr.isInf = true ∨ mr.v = 0) := by
      rw [houtInf, hisV0]; unfold mr montRepOfEnv
      simp only [decide_eq_true_eq, zmod_eq_zero_iff_nat hm.1]
    have heqLam' : (wordVal env plam.1 : ℤ) *
        ((if outInf.eval env = 1 then 1 else 2 * wordVal env m.2.1 : ℕ) : ℤ) -
        (3 * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) +
          2 * (montANat : ℤ) * (wordVal env m.1 : ℤ)) -
        (q : ℤ) * (wordVal env plam.2 : ℤ) + ((dblBiasQ : ℤ) - 1) = 0 := by
      have hq_val : (q : ℤ) = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
      rw [hmul_eq, hq_val]
      push_cast at heqLam
      linarith only [heqLam]
    have hlam_fq := dblLam_fq_of_Z heqLam'
    have hlam_eq : (if mr.isInf = true ∨ mr.v = 0 then (1 : Fq) else 2 * mr.v) * (wordVal env plam.1 : Fq) =
        3 * mr.u ^ 2 + 2 * A_mont * mr.u + 1 := by
      have hmu : (wordVal env m.1 : Fq) = mr.u := rfl
      have hmv : (wordVal env m.2.1 : Fq) = mr.v := rfl
      rw [hmu] at hlam_fq
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · have he := hout_iff.mpr hi
        rw [if_pos hi]; rw [if_pos he, Nat.cast_one] at hlam_fq; exact hlam_fq
      · have he : outInf.eval env ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [if_neg hi]; rw [if_neg he, Nat.cast_mul, Nat.cast_ofNat, hmv] at hlam_fq; exact hlam_fq
    have hu3_eq : (wordVal env px3.1 : Fq) = (wordVal env plam.1 : Fq) ^ 2 - A_mont - 2 * mr.u := by
      have hmu : (wordVal env m.1 : Fq) = mr.u := rfl
      rw [hx3eq, hmu]; ring
    have hv3_eq : (wordVal env py3.1 : Fq) = (wordVal env plam.1 : Fq) * (mr.u - (wordVal env px3.1 : Fq)) - mr.v := hy3eq
    have hspec := montDblComplete_spec hP hm.2.1 hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env ≠ 1 := fun h => hi (hout_iff.mp h)
        simp [hi, hne]
    unfold montRepOfEnv
    rw [hdec]; exact hspec

theorem montDblRnsNoLtX_complete (env : ProverEnvironment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : MontRnsWireValid env.toEnvironment P m) :
    completeJudge env (montDblRnsNoLtX m) (fun r => MontRnsWireValid env.toEnvironment (add P P) r) :=
  completeJudge.bind (isZeroWord_complete env m.2.1) fun isV0 hisV0 =>
  completeJudge.bind (orGate_complete env m.2.2.1 isV0) fun outInf houtInf =>
  completeJudge.bind (rnsSqr_complete env hm.2.1) fun u2R hu2R =>
  completeJudge.bind (rnsMul2_complete env hm.2.2) fun twoVR htwoVR =>
  completeJudge.bind (muxRns_complete env outInf (constRns 1) twoVR
    (constRns_represents env.toEnvironment 1) htwoVR) fun denR hdenR => by
    have hv_ne : (outInf.eval env.toEnvironment).val = 0 → wordVal env.toEnvironment m.2.1 ≠ 0 := by
      intro h0 hv0
      have h1 : outInf.eval env.toEnvironment = 1 := houtInf.mpr (Or.inr (hisV0.mpr hv0))
      rw [h1] at h0; exact (by decide : ZMod.val (1 : K) ≠ 0) h0
    have hspec := montDblLamRaw_spec hm.1.1 hm.1.2.1 hv_ne
    have heval := eval_montDblLamIR m.1 m.2.1 outInf env
    unfold montDblLamValue at heval
    rcases hraw : montDblLamRaw (wordVal env.toEnvironment m.1) (wordVal env.toEnvironment m.2.1)
      (outInf.eval env.toEnvironment).val with ⟨vlam, vklam⟩
    rw [hraw] at hspec heval
    dsimp only at hspec heval
    refine completeJudge.bind (witnessPair511_complete env _
      (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun plam hplam => ?_
    have hlamLt : wordVal env.toEnvironment plam.1 < q := by rw [hplam.1]; exact hspec.1
    refine completeJudge.bind (toRns_complete env pow2W_le_254 plam.1) fun lamR hlamR => ?_
    refine completeJudge.bind (toRns_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
    have hden_eq_Z : (if outInf.eval env.toEnvironment = 1 then (1 : ℤ)
        else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) =
        ((if (outInf.eval env.toEnvironment).val = 0 then 2 * wordVal env.toEnvironment m.2.1 else 1 : ℕ) : ℤ) := by
      rcases f2_cases (outInf.eval env.toEnvironment) with h0 | h1
      · have hne : outInf.eval env.toEnvironment ≠ 1 := by rw [h0]; decide
        have hv0 : (outInf.eval env.toEnvironment).val = 0 := by rw [h0]; decide
        rw [if_neg hne, if_pos hv0]; push_cast; rfl
      · have hv1 : (outInf.eval env.toEnvironment).val ≠ 0 := by rw [h1]; decide
        rw [if_pos h1, if_neg hv1]; rfl
    have heqZ : (wordVal env.toEnvironment plam.1 : ℤ) *
        (if outInf.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) -
        (q : ℤ) * (wordVal env.toEnvironment plam.2 : ℤ) -
        (3 : ℤ) * ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ)) -
        ((2 * montANat : ℕ) : ℤ) * (wordVal env.toEnvironment m.1 : ℤ) + ((dblBiasQ : ℤ) - 1) = 0 := by
      rw [hden_eq_Z]
      have hnat := hspec.2.2
      rw [← hplam.1, ← hplam.2] at hnat
      have h0 := nat_dbl_lam_to_int hnat
      simp only [Nat.cast_mul, Nat.cast_ofNat] at h0 ⊢
      linarith only [h0]
    refine completeJudge.bind (rnsAssertQuadLinNeg2CZero_complete env (.mul lamR denR) klamR u2R m.2.2.2.1
      q 3 (2 * montANat) ((dblBiasQ : ℤ) - 1)
      ((wordVal env.toEnvironment plam.1 : ℤ) *
        (if outInf.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)))
      (wordVal env.toEnvironment plam.2 : ℤ)
      ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ))
      (wordVal env.toEnvironment m.1 : ℤ)
      ⟨_, _, hlamR, hdenR, rfl⟩ hklamR hu2R hm.2.1 heqZ) fun _ _ => ?_
    refine completeJudge.bind (montX3StepRnsRetNoLt_complete env plam.1 m.1 m.1 lamR m.2.2.2.1 m.2.2.2.1
      hlamLt hm.1.1 hm.1.1 hlamR hm.2.1 hm.2.1) fun px3 ⟨hx3lt, hx3eq, hx3R⟩ => ?_
    refine completeJudge.bind (montY3StepRnsSubRet_complete env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
      hlamLt hm.1.1 hx3lt hm.1.2.1 hlamR hm.2.1 hx3R hm.2.2) fun py3 ⟨hy3lt, hy3eq, hy3R⟩ => ?_
    refine completeJudge.pure (px3.1, py3.1, outInf, px3.2, py3.2) ⟨⟨hx3lt, hy3lt, ?_⟩, hx3R, hy3R⟩
    set mr := montRepOfEnv env.toEnvironment (m.1, m.2.1, m.2.2.1)
    have hout_iff : outInf.eval env.toEnvironment = 1 ↔ (mr.isInf = true ∨ mr.v = 0) := by
      rw [houtInf, hisV0]; unfold mr montRepOfEnv
      simp only [decide_eq_true_eq, zmod_eq_zero_iff_nat hm.1.2.1]
    have hlam_fq := dblLam_fq_of_Z (lam := wordVal env.toEnvironment plam.1)
      (den := if outInf.eval env.toEnvironment = 1 then 1 else 2 * wordVal env.toEnvironment m.2.1)
      (u := wordVal env.toEnvironment m.1) (klam := wordVal env.toEnvironment plam.2)
      (by
        have heqZ' := heqZ
        by_cases h1 : outInf.eval env.toEnvironment = 1
        · rw [if_pos h1] at heqZ' ⊢
          simp only [Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at heqZ' ⊢
          linarith only [heqZ']
        · rw [if_neg h1] at heqZ' ⊢
          simp only [Nat.cast_mul, Nat.cast_ofNat] at heqZ' ⊢
          linarith only [heqZ'])
    have hlam_eq : (if mr.isInf = true ∨ mr.v = 0 then (1 : Fq) else 2 * mr.v) *
        (wordVal env.toEnvironment plam.1 : Fq) =
        3 * mr.u ^ 2 + 2 * A_mont * mr.u + 1 := by
      have hmu : (wordVal env.toEnvironment m.1 : Fq) = mr.u := rfl
      have hmv : (wordVal env.toEnvironment m.2.1 : Fq) = mr.v := rfl
      rw [hmu] at hlam_fq
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · have he := hout_iff.mpr hi
        rw [if_pos hi]; rw [if_pos he, Nat.cast_one] at hlam_fq; exact hlam_fq
      · have he : outInf.eval env.toEnvironment ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [if_neg hi]; rw [if_neg he, Nat.cast_mul, Nat.cast_ofNat, hmv] at hlam_fq; exact hlam_fq
    have hu3_eq : (wordVal env.toEnvironment px3.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) ^ 2 - A_mont - 2 * mr.u := by
      have hmu : (wordVal env.toEnvironment m.1 : Fq) = mr.u := rfl
      rw [hx3eq, hmu]; ring
    have hv3_eq : (wordVal env.toEnvironment py3.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) * (mr.u - (wordVal env.toEnvironment px3.1 : Fq)) - mr.v := hy3eq
    have hspec2 := montDblComplete_spec hP hm.1.2.2 hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env.toEnvironment = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env.toEnvironment ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [decide_eq_false hne, decide_eq_false hi]
    unfold montRepOfEnv
    rw [hdec]; exact hspec2

theorem montDblRnsNoLtXCost_alloc : montDblRnsNoLtXCost.allocations = montDblRnsNoLtXElab := by rfl
theorem montDblRnsCost_alloc : montDblRnsCost.allocations = montDblRnsElab := by rfl
theorem toMontRnsCost_alloc : toMontRnsCost.allocations = toMontRnsElab := by rfl

end Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
