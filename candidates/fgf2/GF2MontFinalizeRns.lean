import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulFixedBaseGF2.FixedRnsReady
import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Left30AssertionDraft
import Solution.BabyJubJubScalarMulFixedBaseGF2.C2uRLow29

/- SOURCE-ONLY CANDIDATE: prospective imports and all modified proof calls are unelaborated. -/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontFinalizeRns

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseGF2.FixedRnsLow30Draft
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2P2Left30AssertionDraft
open Solution.BabyJubJubScalarMulFixedBaseGF2.C2uRLow29

attribute [local irreducible] toRns rnsSub rnsSubConst rnsMulSub rnsAssertQuadLinZero rnsAssertQuadLinZeroP2
  rnsAdd1 rnsMulConst assertLtQ witnessPair509 witnessPair514

private theorem count_add_assoc' (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

private theorem count_add_zero' (c : Count) : c + Count.zero = c := by cases c; rfl

private theorem list_sum_one_fin (a : ℤ) : ([a] : List ℤ).sum = a := by
  rw [List.sum_cons, List.sum_nil, add_zero]

private theorem red_eq_mod_q {Y : ℤ} {v w : ℕ}
    (h : 0 + ([Y] : List ℤ).sum - ([(v : ℤ)] : List ℤ).sum - (q : ℤ) * (w : ℤ) + ((qOff : ℤ) * (q : ℤ)) = 0) :
    (v : Fq) = (Y : Fq) := by
  rw [zero_add, list_sum_one_fin, list_sum_one_fin] at h
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have hc := congrArg (Int.cast : ℤ → Fq) h
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_zero, hq0, zero_mul, mul_zero, sub_zero, add_zero] at hc
  linear_combination -hc

private theorem red_complete_id (v w o qq : ℤ) :
    0 + ([v + (w - o) * qq] : List ℤ).sum - ([v] : List ℤ).sum - qq * w + o * qq = 0 := by
  rw [zero_add, list_sum_one_fin, list_sum_one_fin]
  ring

private theorem rnsLimit_gt_Z' : (6 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ) := by
  exact_mod_cast rnsLimit_gt

private theorem rnsLimitTrunc31_gt_Z' : (6 * 2 ^ 508 : ℤ) < (rnsLimitTrunc 31 : ℤ) := by
  exact_mod_cast rnsLimitTrunc31_gt

private theorem bound30_limA : (26 * 2 ^ 504 + 13 * 2 ^ 250 : ℤ) < (rnsLcmTrunc 30 : ℤ) := by
  simp only [rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

private theorem q_sub_negX4Nat : q - negX4Nat = x4Nat := by
  unfold negX4Nat x4Nat
  norm_num

private theorem bound30_limB : (13 * 2 ^ 505 : ℤ) < (rnsLcmTrunc 30 : ℤ) := by
  simp only [rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

private theorem edX_abs_bound30 {x u k : ℕ} (hx : x < q) (hu : u < 2 ^ 254) (hk : k < 2 ^ 255) :
    2 * |(x : ℤ) * (u : ℤ) - (negX4Nat : ℤ) * (u : ℤ) + (x : ℤ) + (negX4Nat : ℤ) +
      (q : ℤ) * (q : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
  have hq : (q : ℤ) < 194 * 2 ^ 246 := by unfold q; norm_num
  have hN : (negX4Nat : ℤ) < 27 * 2 ^ 246 := by unfold negX4Nat x4Nat; norm_num
  have hxZ : (x : ℤ) < (q : ℤ) := by exact_mod_cast hx
  have huZ : (u : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hu
  have hkZ : (k : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk
  have hxu : (x : ℤ) * (u : ℤ) < 194 * 2 ^ 500 := by
    have h1 : (x : ℤ) * (u : ℤ) ≤ (x : ℤ) * (2 ^ 254 : ℤ) :=
      mul_le_mul_of_nonneg_left (le_of_lt huZ) (by positivity)
    have h2 : (x : ℤ) * (2 ^ 254 : ℤ) < (q : ℤ) * (2 ^ 254 : ℤ) :=
      mul_lt_mul_of_pos_right hxZ (by norm_num)
    have h3 : (q : ℤ) * (2 ^ 254 : ℤ) < (194 * 2 ^ 246 : ℤ) * (2 ^ 254 : ℤ) :=
      mul_lt_mul_of_pos_right hq (by norm_num)
    have h4 : (194 * 2 ^ 246 : ℤ) * (2 ^ 254 : ℤ) = 194 * 2 ^ 500 := by
      rw [mul_assoc, ← pow_add]
    linarith
  have hq2 : (q : ℤ) * (q : ℤ) < 148 * 2 ^ 500 := by
    have h1 : (q : ℤ) * (q : ℤ) < (194 * 2 ^ 246 : ℤ) * (194 * 2 ^ 246 : ℤ) :=
      mul_lt_mul'' hq hq (by positivity) (by positivity)
    have h2 : (194 * 2 ^ 246 : ℤ) * (194 * 2 ^ 246 : ℤ) = 37636 * 2 ^ 492 := by
      have hp : (2 ^ 246 : ℤ) * (2 ^ 246 : ℤ) = 2 ^ 492 := by rw [← pow_add]
      calc (194 * 2 ^ 246 : ℤ) * (194 * 2 ^ 246 : ℤ)
          = 194 * 194 * ((2 ^ 246 : ℤ) * (2 ^ 246 : ℤ)) := by ring
        _ = 37636 * 2 ^ 492 := by rw [hp]; norm_num
    have h3 : (37636 * 2 ^ 492 : ℤ) < 148 * 2 ^ 500 := by norm_num
    linarith
  have hxN : (x : ℤ) + (negX4Nat : ℤ) < 2 ^ 254 := by
    have h1 : (x : ℤ) + (negX4Nat : ℤ) < 194 * 2 ^ 246 + 27 * 2 ^ 246 := by linarith
    have h2 : (194 * 2 ^ 246 + 27 * 2 ^ 246 : ℤ) = 221 * 2 ^ 246 := by ring
    have h3 : (221 * 2 ^ 246 : ℤ) < 2 ^ 254 := by norm_num
    linarith
  have hP0 : (0 : ℤ) ≤ (x : ℤ) * (u : ℤ) + (x : ℤ) + (negX4Nat : ℤ) + (q : ℤ) * (q : ℤ) := by
    positivity
  have hP : (x : ℤ) * (u : ℤ) + (x : ℤ) + (negX4Nat : ℤ) + (q : ℤ) * (q : ℤ) < 343 * 2 ^ 500 := by
    have h2 : (2 ^ 254 : ℤ) < 2 ^ 500 := by norm_num
    linarith
  have hNu : (negX4Nat : ℤ) * (u : ℤ) < 27 * 2 ^ 500 := by
    have h1 : (negX4Nat : ℤ) * (u : ℤ) ≤ (negX4Nat : ℤ) * (2 ^ 254 : ℤ) :=
      mul_le_mul_of_nonneg_left (le_of_lt huZ) (by positivity)
    have h2 : (negX4Nat : ℤ) * (2 ^ 254 : ℤ) < (27 * 2 ^ 246 : ℤ) * (2 ^ 254 : ℤ) :=
      mul_lt_mul_of_pos_right hN (by norm_num)
    have h3 : (27 * 2 ^ 246 : ℤ) * (2 ^ 254 : ℤ) = 27 * 2 ^ 500 := by
      rw [mul_assoc, ← pow_add]
    linarith
  have hqk : (q : ℤ) * (k : ℤ) < 388 * 2 ^ 500 := by
    have h1 : (q : ℤ) * (k : ℤ) ≤ (q : ℤ) * (2 ^ 255 : ℤ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hkZ) (by positivity)
    have h2 : (q : ℤ) * (2 ^ 255 : ℤ) < (194 * 2 ^ 246 : ℤ) * (2 ^ 255 : ℤ) :=
      mul_lt_mul_of_pos_right hq (by norm_num)
    have h3 : (194 * 2 ^ 246 : ℤ) * (2 ^ 255 : ℤ) = 388 * 2 ^ 500 := by
      rw [mul_assoc, ← pow_add]; norm_num
    linarith
  have hQ0 : (0 : ℤ) ≤ (negX4Nat : ℤ) * (u : ℤ) + (q : ℤ) * (k : ℤ) := by positivity
  have hQ : (negX4Nat : ℤ) * (u : ℤ) + (q : ℤ) * (k : ℤ) < 415 * 2 ^ 500 := by linarith
  have hL415 : (415 * 2 ^ 500 : ℤ) < (rnsLcmTrunc 30 : ℤ) := by
    simp only [rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
      List.cons_append, List.nil_append]
    norm_num
  have hL343 : (343 * 2 ^ 500 : ℤ) < (rnsLcmTrunc 30 : ℤ) :=
    lt_trans (by norm_num) hL415
  have hE : (x : ℤ) * (u : ℤ) - (negX4Nat : ℤ) * (u : ℤ) + (x : ℤ) + (negX4Nat : ℤ) +
      (q : ℤ) * (q : ℤ) - (q : ℤ) * (k : ℤ) =
      ((x : ℤ) * (u : ℤ) + (x : ℤ) + (negX4Nat : ℤ) + (q : ℤ) * (q : ℤ)) -
        ((negX4Nat : ℤ) * (u : ℤ) + (q : ℤ) * (k : ℤ)) := by ring
  have habs : |(x : ℤ) * (u : ℤ) - (negX4Nat : ℤ) * (u : ℤ) + (x : ℤ) + (negX4Nat : ℤ) +
      (q : ℤ) * (q : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLcmTrunc 30 : ℤ) := by
    rw [hE, abs_lt]
    constructor <;> linarith
  unfold rnsLimitTrunc
  have hcast : ((2 * rnsLcmTrunc 30 : ℕ) : ℤ) = 2 * (rnsLcmTrunc 30 : ℤ) := by push_cast; rfl
  rw [hcast]
  linarith

private theorem edY_abs_bound30 {y v u k : ℕ} (hy : y < q) (hv : v < 2 ^ 254) (hu : u < 2 ^ 254) (hk : k < 2 ^ 255) :
    2 * |(y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
  have hqZ : (q : ℤ) < (13 * 2 ^ 250 : ℤ) := by unfold q; norm_num
  have hqpos : (0 : ℤ) < q := by unfold q; norm_num
  have hyZ : (y : ℤ) < (q : ℤ) := by exact_mod_cast hy
  have hvZ : (v : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hv
  have huZ : (u : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hu
  have hkZ : (k : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk
  have hqv4Z : ((q - v4Nat : ℕ) : ℤ) < (q : ℤ) := by
    have h1 : q - v4Nat < q := Nat.sub_lt q_pos (by norm_num [v4Nat, Specs.BabyJubJub.q])
    exact_mod_cast h1
  have hq254 : (q : ℤ) * (2 ^ 254 : ℤ) < (13 * 2 ^ 504 : ℤ) := by
    have h := mul_lt_mul_of_pos_right hqZ (by norm_num : (0 : ℤ) < (2 ^ 254 : ℤ))
    have hpow : ((13 * 2 ^ 250 : ℤ) * (2 ^ 254 : ℤ)) = (13 * 2 ^ 504 : ℤ) := by
      have hp : (13 * 2 ^ 250 : ℤ) * (2 ^ 254 : ℤ) = 13 * ((2 ^ 250 : ℤ) * (2 ^ 254 : ℤ)) := by ring
      rw [hp, ← pow_add]
    linarith
  have h1 : (y : ℤ) * (v : ℤ) < (13 * 2 ^ 504 : ℤ) := by
    have hy0 : (0 : ℤ) ≤ y := by positivity
    have hle : (y : ℤ) * (v : ℤ) ≤ (y : ℤ) * (2 ^ 254 : ℤ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hvZ) hy0
    have hlt : (y : ℤ) * (2 ^ 254 : ℤ) < (q : ℤ) * (2 ^ 254 : ℤ) :=
      mul_lt_mul_of_pos_right hyZ (by positivity)
    linarith
  have h2 : ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) < (13 * 2 ^ 504 : ℤ) := by
    have hle : ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) ≤ (q : ℤ) * (u : ℤ) :=
      mul_le_mul_of_nonneg_right (le_of_lt hqv4Z) (by positivity)
    have hlt : (q : ℤ) * (u : ℤ) < (q : ℤ) * (2 ^ 254 : ℤ) :=
      mul_lt_mul_of_pos_left huZ hqpos
    linarith
  have hA : (y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) < (26 * 2 ^ 504 : ℤ) := by linarith
  have hB : (q : ℤ) * (k : ℤ) < (13 * 2 ^ 505 : ℤ) := by
    have h1 : (q : ℤ) * (k : ℤ) < (q : ℤ) * (2 ^ 255 : ℤ) :=
      mul_lt_mul_of_pos_left hkZ hqpos
    have h2 : (q : ℤ) * (2 ^ 255 : ℤ) < (13 * 2 ^ 250 : ℤ) * (2 ^ 255 : ℤ) :=
      mul_lt_mul_of_pos_right hqZ (by positivity)
    have hpow : ((13 * 2 ^ 250 : ℤ) * (2 ^ 255 : ℤ)) = (13 * 2 ^ 505 : ℤ) := by
      rw [mul_assoc, ← pow_add]
    linarith
  have hA0 : (0 : ℤ) ≤ (y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) := by positivity
  have hB0 : (0 : ℤ) ≤ (q : ℤ) * (k : ℤ) := by positivity
  have hlimA2 : (26 * 2 ^ 504 : ℤ) < (rnsLcmTrunc 30 : ℤ) := by linarith [bound30_limA]
  have habs : |(y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLcmTrunc 30 : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith only [hA, hB, hA0, hB0, hlimA2, bound30_limB]
  unfold rnsLimitTrunc
  have hcast : ((2 * rnsLcmTrunc 30 : ℕ) : ℤ) = 2 * (rnsLcmTrunc 30 : ℤ) := by push_cast; rfl
  rw [hcast]
  linarith

private theorem edY_abs_bound29 {y v u k : ℕ}
    (hy : y < q) (hv : v < 13 * 2 ^ 250) (hu : u < 7 * 2 ^ 251)
    (hk : k < 2 ^ 254 + 2 ^ 251) :
    2 * |(y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) - (q : ℤ) * (k : ℤ)| <
      (rnsLimitTrunc 29 : ℤ) := by
  have hq : (q : ℤ) < 194 * 2 ^ 246 := by unfold q; norm_num
  have hc : ((q - v4Nat : ℕ) : ℤ) < 2 ^ 252 := by unfold q v4Nat; norm_num
  have hqpos : (0 : ℤ) < (q : ℤ) := by unfold q; norm_num
  have hyZ : (y : ℤ) < (q : ℤ) := by exact_mod_cast hy
  have hvZ : (v : ℤ) < (13 * 2 ^ 250 : ℤ) := by exact_mod_cast hv
  have huZ : (u : ℤ) < (7 * 2 ^ 251 : ℤ) := by exact_mod_cast hu
  have hkZ : (k : ℤ) < ((2 ^ 254 + 2 ^ 251 : ℕ) : ℤ) := by exact_mod_cast hk
  have hkZ' : (k : ℤ) < (2 ^ 254 : ℤ) + (2 ^ 251 : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hkZ
  have hyv : (y : ℤ) * (v : ℤ) < 2522 * 2 ^ 496 := by
    have h1 : (y : ℤ) * (v : ℤ) < (q : ℤ) * (13 * 2 ^ 250 : ℤ) :=
      mul_lt_mul'' hyZ hvZ (by positivity) (by positivity)
    have h2 : (q : ℤ) * (13 * 2 ^ 250 : ℤ) < (194 * 2 ^ 246 : ℤ) * (13 * 2 ^ 250 : ℤ) :=
      mul_lt_mul_of_pos_right hq (by norm_num)
    have h3 : (194 * 2 ^ 246 : ℤ) * (13 * 2 ^ 250 : ℤ) = 2522 * 2 ^ 496 := by norm_num
    linarith
  have hcu : ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) < 896 * 2 ^ 496 := by
    have h1 : ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) < (2 ^ 252 : ℤ) * (7 * 2 ^ 251 : ℤ) :=
      mul_lt_mul'' hc huZ (by positivity) (by positivity)
    have h2 : (2 ^ 252 : ℤ) * (7 * 2 ^ 251 : ℤ) = 896 * 2 ^ 496 := by norm_num
    linarith
  have hP0 : (0 : ℤ) ≤ (y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) := by positivity
  have hP : (y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) < 3492 * 2 ^ 496 := by
    linarith
  have hqk : (q : ℤ) * (k : ℤ) < 3492 * 2 ^ 496 := by
    have h1 : (q : ℤ) * (k : ℤ) < (q : ℤ) * ((2 ^ 254 : ℤ) + (2 ^ 251 : ℤ)) :=
      mul_lt_mul_of_pos_left hkZ' hqpos
    have h2 : (q : ℤ) * ((2 ^ 254 : ℤ) + (2 ^ 251 : ℤ)) <
        (194 * 2 ^ 246 : ℤ) * ((2 ^ 254 : ℤ) + (2 ^ 251 : ℤ)) :=
      mul_lt_mul_of_pos_right hq (by positivity)
    have h3 : (194 * 2 ^ 246 : ℤ) * ((2 ^ 254 : ℤ) + (2 ^ 251 : ℤ)) = 3492 * 2 ^ 496 := by norm_num
    linarith
  have hQ0 : (0 : ℤ) ≤ (q : ℤ) * (k : ℤ) := by positivity
  have hL : (3492 * 2 ^ 496 : ℤ) < (rnsLcmTrunc 29 : ℤ) := by
    simp only [rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
      List.cons_append, List.nil_append]
    norm_num
  have habs : |(y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) - (q : ℤ) * (k : ℤ)| <
      (rnsLcmTrunc 29 : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith
  unfold rnsLimitTrunc
  have hcast : ((2 * rnsLcmTrunc 29 : ℕ) : ℤ) = 2 * (rnsLcmTrunc 29 : ℤ) := by push_cast; rfl
  rw [hcast]
  linarith

private theorem edX_abs_bound {x u k : ℕ} (hx : x < 2 ^ 254) (hu : u < 2 ^ 254) (hk : k < 2 ^ 255) :
    2 * |(x : ℤ) * ((u : ℤ) + 1) + ((q - negX4Nat : ℕ) : ℤ) * (u : ℤ) -
      (q : ℤ) * (k : ℤ) + (negX4Nat : ℤ)| < (rnsLimitTrunc 31 : ℤ) := by
  have hqZ : (q : ℤ) < (2 ^ 254 : ℤ) := q_lt_2_254_Z
  have hnxZ : (negX4Nat : ℤ) < (2 ^ 254 : ℤ) := lt_trans (by exact_mod_cast negX4Nat_lt_q) hqZ
  have hqnxZ : ((q - negX4Nat : ℕ) : ℤ) < (2 ^ 254 : ℤ) := by
    have h1 : q - negX4Nat < q := Nat.sub_lt (by norm_num [Specs.BabyJubJub.q]) (by norm_num [negX4Nat, x4Nat, Specs.BabyJubJub.q])
    exact lt_trans (by exact_mod_cast h1) hqZ
  have hxZ : (x : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx
  have huZ : (u : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hu
  have hkZ : (k : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk
  have h1 : (x : ℤ) * ((u : ℤ) + 1) ≤ (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) :=
    mul_le_mul (le_of_lt hxZ) (by omega) (by positivity) (by positivity)
  have h2 : ((q - negX4Nat : ℕ) : ℤ) * (u : ℤ) ≤ (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) :=
    mul_le_mul (le_of_lt hqnxZ) (le_of_lt huZ) (Nat.cast_nonneg _) (by positivity)
  have h3 : (q : ℤ) * (k : ℤ) ≤ (2 ^ 254 : ℤ) * (2 ^ 255 : ℤ) :=
    mul_le_mul (le_of_lt hqZ) (le_of_lt hkZ) (Nat.cast_nonneg _) (by positivity)
  have hpos : 0 ≤ (x : ℤ) * ((u : ℤ) + 1) + ((q - negX4Nat : ℕ) : ℤ) * (u : ℤ) + (negX4Nat : ℤ) := by positivity
  have hkq_nonneg : 0 ≤ (q : ℤ) * (k : ℤ) := by positivity
  have habs_le : |(x : ℤ) * ((u : ℤ) + 1) + ((q - negX4Nat : ℕ) : ℤ) * (u : ℤ) -
      (q : ℤ) * (k : ℤ) + (negX4Nat : ℤ)| ≤ (2 ^ 509 + 2 ^ 254 : ℤ) := by
    rw [abs_le]
    have hp1 : (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) = (2 ^ 508 : ℤ) := by norm_num
    have hp2 : (2 ^ 254 : ℤ) * (2 ^ 255 : ℤ) = (2 ^ 509 : ℤ) := by norm_num
    have hp3 : (2 ^ 508 : ℤ) + (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ) ≤ (2 ^ 509 + 2 ^ 254 : ℤ) := by norm_num
    have hp4 : (2 ^ 509 : ℤ) ≤ (2 ^ 509 + 2 ^ 254 : ℤ) := by norm_num
    constructor <;> linarith only [h1, h2, h3, hnxZ, hpos, hkq_nonneg, hp1, hp2, hp3, hp4]
  have h2510 : 2 * (2 ^ 509 + 2 ^ 254 : ℤ) < (6 * 2 ^ 508 : ℤ) := by norm_num
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left habs_le (by norm_num)) (lt_trans h2510 rnsLimitTrunc31_gt_Z')

private theorem edY_abs_bound {y v u k : ℕ} (hy : y < 2 ^ 254) (hv : v < 2 ^ 254)
    (hu : u < 2 ^ 254) (hk : k < 2 ^ 255) :
    2 * |(y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLimitTrunc 31 : ℤ) := by
  have hqZ : (q : ℤ) < (2 ^ 254 : ℤ) := q_lt_2_254_Z
  have hqv4Z : ((q - v4Nat : ℕ) : ℤ) < (2 ^ 254 : ℤ) := by
    have h1 : q - v4Nat < q := Nat.sub_lt (by norm_num [Specs.BabyJubJub.q]) (by norm_num [v4Nat, Specs.BabyJubJub.q])
    exact lt_trans (by exact_mod_cast h1) hqZ
  have hyZ : (y : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hy
  have hvZ : (v : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hv
  have huZ : (u : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hu
  have hkZ : (k : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk
  have h1 : (y : ℤ) * (v : ℤ) ≤ (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) :=
    mul_le_mul (le_of_lt hyZ) (le_of_lt hvZ) (Nat.cast_nonneg _) (by positivity)
  have h2 : ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) ≤ (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) :=
    mul_le_mul (le_of_lt hqv4Z) (le_of_lt huZ) (Nat.cast_nonneg _) (by positivity)
  have h3 : (q : ℤ) * (k : ℤ) ≤ (2 ^ 254 : ℤ) * (2 ^ 255 : ℤ) :=
    mul_le_mul (le_of_lt hqZ) (le_of_lt hkZ) (Nat.cast_nonneg _) (by positivity)
  have hpos : 0 ≤ (y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) := by positivity
  have hkq_nonneg : 0 ≤ (q : ℤ) * (k : ℤ) := by positivity
  have habs_le : |(y : ℤ) * (v : ℤ) + ((q - v4Nat : ℕ) : ℤ) * (u : ℤ) - (q : ℤ) * (k : ℤ)| ≤ (2 ^ 509 + 2 ^ 254 : ℤ) := by
    rw [abs_le]
    have hp1 : (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) = (2 ^ 508 : ℤ) := by norm_num
    have hp2 : (2 ^ 254 : ℤ) * (2 ^ 255 : ℤ) = (2 ^ 509 : ℤ) := by norm_num
    have hp3 : (2 ^ 508 : ℤ) + (2 ^ 508 : ℤ) ≤ (2 ^ 509 + 2 ^ 254 : ℤ) := by norm_num
    have hp4 : (2 ^ 509 : ℤ) ≤ (2 ^ 509 + 2 ^ 254 : ℤ) := by norm_num
    constructor <;> linarith only [h1, h2, h3, hpos, hkq_nonneg, hp1, hp2, hp3, hp4]
  have h2510 : 2 * (2 ^ 509 + 2 ^ 254 : ℤ) < (6 * 2 ^ 508 : ℤ) := by norm_num
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left habs_le (by norm_num)) (lt_trans h2510 rnsLimitTrunc31_gt_Z')

/-! ## 5. `montFinalizeRns`: reduce deferred `Y` then fused Montgomery → Edwards -/

def montReduceYRnsRet (st : MontRnsState) : Circuit K RnsVal := do
  let vRns ← toRns st.yWit
  let qRns ← toRns st.qWit
  rnsAssertQuadLinZero .empty [st.yRns] [vRns] qRns q ((qOff : ℤ) * (q : ℤ))
  assertLtQ st.x
  assertLtQ st.yWit
  return vRns

def montReduceYRnsCost : Count :=
  toRnsCost 254 + toRnsCost 259 +
  rnsAssertQuadLinZeroCost .empty 1 1 q ((qOff : ℤ) * (q : ℤ)) +
  ⟨253, 254⟩ + ⟨253, 254⟩

def montReduceYRnsElab : ℕ :=
  toRnsElab 254 + toRnsElab 259 +
  rnsAssertQuadLinZeroElab .empty 1 1 q ((qOff : ℤ) * (q : ℤ)) +
  253 + 253

theorem montReduceYRnsRet_cost (st : MontRnsState) :
    CostIs (montReduceYRnsRet st) montReduceYRnsCost :=
  costIs_eq
    (CostIs.bind (toRns_cost st.yWit) fun vRns =>
     CostIs.bind (toRns_cost st.qWit) fun qRns =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroCost .empty 1 1 q ((qOff : ℤ) * (q : ℤ)))
       (rnsAssertQuadLinZero_cost .empty [st.yRns] [vRns] qRns q ((qOff : ℤ) * (q : ℤ))) rfl) fun _ =>
     CostIs.bind (assertLtQ_cost st.x) fun _ =>
     CostIs.bind (assertLtQ_cost st.yWit) fun _ =>
     CostIs.pure _)
    (by simp only [montReduceYRnsCost, count_add_zero', count_add_assoc'])

theorem montReduceYRnsRet_elab (st : MontRnsState) :
    ElabSpec (montReduceYRnsRet st) montReduceYRnsElab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab st.yWit) fun vRns =>
     ElabSpec.bind (toRns_elab st.qWit) fun qRns =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroElab .empty 1 1 q ((qOff : ℤ) * (q : ℤ)))
       (rnsAssertQuadLinZero_elab .empty [st.yRns] [vRns] qRns q ((qOff : ℤ) * (q : ℤ))) rfl) fun _ =>
     ElabSpec.bind (assertLtQ_elab st.x) fun _ =>
     ElabSpec.bind (assertLtQ_elab st.yWit) fun _ =>
     ElabSpec.pure _)
    (by simp only [montReduceYRnsElab, Nat.add_zero, Nat.add_assoc])

theorem montReduceYRnsRet_checked {aff : Prop} (st : MontRnsState) (hst : aff → st.Affine) :
    Checked aff (montReduceYRnsRet st) RnsAffine :=
  Checked.bind (toRns_checked (fun h => (hst h).2.2.2.1)) fun vRns hvR =>
  Checked.bind (toRns_checked (fun h => (hst h).2.2.2.2)) fun qRns hqR =>
  Checked.bind (rnsAssertQuadLinZero_checked .empty [st.yRns] [vRns] qRns q ((qOff : ℤ) * (q : ℤ))
    (fun _ => trivial)
    (fun h x hx => by simp at hx; subst hx; exact (hst h).2.2.1)
    (fun h x hx => by simp at hx; subst hx; exact hvR h) hqR) fun _ _ =>
  Checked.bind (assertLtQ_checked st.x (fun h => (hst h).1)) fun _ _ =>
  Checked.bind (assertLtQ_checked st.yWit (fun h => (hst h).2.2.2.1)) fun _ _ =>
  Checked.pure vRns hvR

theorem montReduceYRnsRet_safe {m : ℕ} (st : MontRnsState) (hst : st.Reads m) :
    Safe m (montReduceYRnsRet st) (fun m' vR => RnsReads m' vR) :=
  Safe.bind (toRns_safe hst.2.2.2.1) fun _ hm1 vRns hvR =>
  Safe.bind (toRns_safe (readsW_mono hst.2.2.2.2 hm1)) fun _ hm2 qRns hqR =>
  have h12 := le_trans hm1 hm2
  Safe.bind (rnsAssertQuadLinZero_safe .empty [st.yRns] [vRns] qRns q ((qOff : ℤ) * (q : ℤ))
    trivial
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h12 hst.2.2.1)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono hm2 hvR) hqR) fun _ hm3 _ _ =>
  have h13 := le_trans h12 hm3
  Safe.bind (assertLtQ_safe st.x (readsW_mono hst.1 h13)) fun _ hm4 _ _ =>
  Safe.bind (assertLtQ_safe st.yWit (readsW_mono hst.2.2.2.1 (le_trans h13 hm4))) fun _ hm5 _ _ =>
  Safe.pure vRns fun _ hm6 => rnsReads_mono (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6)))) hvR

theorem montReduceYRnsRet_sound (env : Environment K) (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ)) (st : MontRnsState) (P : MontPoint)
    (hst : st.SoundInv env 11 P) :
    soundJudge env (montReduceYRnsRet st) (fun vR =>
      wordVal env st.x < q ∧ wordVal env st.yWit < q ∧
      (⟨(wordVal env st.x : Fq), (wordVal env st.yWit : Fq)⟩ : MontPoint) = P ∧
      RnsRepresents env vR (wordVal env st.yWit : ℤ)) := by
  rcases hst with ⟨Y, _hxR, hYR, hYabs, hM⟩
  refine soundJudge.bind (toRns_sound env pow2W_le_254 st.yWit) fun vRns hvR => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_259 st.qWit) fun qRns hqR => ?_
  have habs : 2 * |0 + ([Y] : List ℤ).sum - ([(wordVal env st.yWit : ℤ)] : List ℤ).sum -
      (q : ℤ) * (wordVal env st.qWit : ℤ) + ((qOff : ℤ) * (q : ℤ))| < (rnsLimit : ℤ) := by
    rw [zero_add, list_sum_one_fin, list_sum_one_fin]
    exact finalize_reduce_abs_bound hlim (wordVal_lt env st.yWit) (wordVal_lt env st.qWit) hYabs
  refine soundJudge.bind (rnsAssertQuadLinZero_sound env .empty [st.yRns] [vRns] qRns
    q ((qOff : ℤ) * (q : ℤ)) 0 (wordVal env st.qWit : ℤ) [Y] [(wordVal env st.yWit : ℤ)]
    rfl (List.Forall₂.cons hYR List.Forall₂.nil) (List.Forall₂.cons hvR List.Forall₂.nil) hqR habs)
    fun _ hred => ?_
  refine soundJudge.bind (assertLtQ_sound env st.x) fun _ hu => ?_
  refine soundJudge.bind (assertLtQ_sound env st.yWit) fun _ hv => ?_
  have hvEqY : (wordVal env st.yWit : Fq) = (Y : Fq) := red_eq_mod_q hred
  exact soundJudge.pure vRns ⟨hu, hv, by rw [hvEqY]; exact hM, hvR⟩

theorem montReduceYRnsRet_complete (env : ProverEnvironment K) (st : MontRnsState) (P : MontPoint)
    (hst : st.CompleteInv env.toEnvironment 18 P) :
    completeJudge env (montReduceYRnsRet st) (fun vR =>
      RnsRepresents env.toEnvironment vR (wordVal env.toEnvironment st.yWit : ℤ)) := by
  rcases hst with ⟨hu, hv, _, _, hYR, _⟩
  refine completeJudge.bind (toRns_complete env pow2W_le_254 st.yWit) fun vRns hvR => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_259 st.qWit) fun qRns hqR => ?_
  refine completeJudge.bind (rnsAssertQuadLinZero_complete env .empty [st.yRns] [vRns] qRns
    q ((qOff : ℤ) * (q : ℤ)) 0 (wordVal env.toEnvironment st.qWit : ℤ)
    [(wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)]
    [(wordVal env.toEnvironment st.yWit : ℤ)]
    rfl (List.Forall₂.cons hYR List.Forall₂.nil) (List.Forall₂.cons hvR List.Forall₂.nil) hqR
    (red_complete_id _ _ _ _)) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env st.x hu) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env st.yWit hv) fun _ _ => ?_
  exact completeJudge.pure vRns hvR

private def assertQuadZero (a b : Wire) : Circuit K Unit :=
  Circuit.assertZero (a * b + 0)

private theorem assertQuadZero_cost (a b : Wire) : CostIs (assertQuadZero a b) ⟨0, 1⟩ :=
  fun _ => rfl

private theorem assertQuadZero_elab (a b : Wire) : ElabSpec (assertQuadZero a b) 0 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

private theorem assertQuadZero_checked {aff : Prop} (a b : Wire)
    (ha : aff → Affine a) (hb : aff → Affine b) :
    Checked aff (assertQuadZero a b) (fun _ => True) where
  rank h := fun _ => ⟨isR1CSRow_mul_add (ha h) (hb h) (affine_const 0), trivial⟩
  ir _ := trivial
  output _ _ := trivial

private theorem assertQuadZero_safe (n : ℕ) (a b : Wire) :
    Safe n (assertQuadZero a b) (fun _ _ => True) :=
  fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩

private theorem assertQuadZero_sound (env : Environment K) (a b : Wire) :
    soundJudge env (assertQuadZero a b) (fun _ => a.eval env * b.eval env = 0) := by
  intro n hs
  refine ⟨?_, ⟨trivial, trivial⟩⟩
  have h0 : (a * b + 0).eval env = 0 := hs.1
  simpa only [Expression.eval, add_zero] using h0

private theorem assertQuadZero_complete (env : ProverEnvironment K) (a b : Wire)
    (h : a.eval env.toEnvironment * b.eval env.toEnvironment = 0) :
    completeJudge env (assertQuadZero a b) (fun _ => True) := by
  intro n _
  refine ⟨trivial, ?_, trivial⟩
  change (a * b + 0).eval env.toEnvironment = 0
  simpa only [Expression.eval, add_zero] using h

private def guardLt7 (w : Word 254) : Circuit K Unit := do
  let t ← andGate w[253] w[252]
  assertQuadZero t w[251]

private def guardLt13 (w : Word 254) : Circuit K Unit := do
  let t ← andGate w[253] w[252]
  assertQuadZero t w[251]
  assertQuadZero t w[250]

private def guardK (k : Word 255) : Circuit K Unit := do
  assertQuadZero k[254] k[253]
  assertQuadZero k[254] k[252]
  assertQuadZero k[254] k[251]

private theorem guard_arith7 (a b c : K) (n : ℕ) (hn : n < 2 ^ 251) :
    (a * b) * c = 0 ↔ n + 2 ^ 251 * c.val + 2 ^ 252 * b.val + 2 ^ 253 * a.val < 7 * 2 ^ 251 := by
  have ha := f2_val_lt a
  have hb := f2_val_lt b
  have hc := f2_val_lt c
  rw [mul_eq_zero, mul_eq_zero, ← ZMod.val_eq_zero a, ← ZMod.val_eq_zero b, ← ZMod.val_eq_zero c]
  omega

private theorem guard_bound7_iff (env : Environment K) (w : Word 254) :
    (w[253].eval env * w[252].eval env) * w[251].eval env = 0 ↔ wordVal env w < 7 * 2 ^ 251 := by
  rw [wordVal_pop env w, wordVal_pop env w.pop, wordVal_pop env w.pop.pop]
  have h1 : w.pop[252] = w[252] := Vector.getElem_pop (xs := w) (i := 252) (by decide)
  have h2 : w.pop.pop[251] = w[251] :=
    (Vector.getElem_pop (xs := w.pop) (i := 251) (by decide)).trans
      (Vector.getElem_pop (xs := w) (i := 251) (by decide))
  rw [h1, h2]
  set a : K := w[253].eval env
  set b : K := w[252].eval env
  set c : K := w[251].eval env
  change (a * b) * c = 0 ↔ wordVal env w.pop.pop.pop + 2 ^ 251 * c.val + 2 ^ 252 * b.val + 2 ^ 253 * a.val < 7 * 2 ^ 251
  exact guard_arith7 a b c _ (wordVal_lt env w.pop.pop.pop)

private theorem guard_arith13 (a b c d : K) (n : ℕ) (hn : n < 2 ^ 250) :
    ((a * b) * c = 0 ∧ (a * b) * d = 0) ↔
      n + 2 ^ 250 * d.val + 2 ^ 251 * c.val + 2 ^ 252 * b.val + 2 ^ 253 * a.val < 13 * 2 ^ 250 := by
  have ha := f2_val_lt a
  have hb := f2_val_lt b
  have hc := f2_val_lt c
  have hd := f2_val_lt d
  rw [mul_eq_zero, mul_eq_zero, ← ZMod.val_eq_zero a, ← ZMod.val_eq_zero b, ← ZMod.val_eq_zero c,
    mul_eq_zero, mul_eq_zero, ← ZMod.val_eq_zero a, ← ZMod.val_eq_zero b, ← ZMod.val_eq_zero d]
  omega

private theorem guard_bound13_iff (env : Environment K) (w : Word 254) :
    ((w[253].eval env * w[252].eval env) * w[251].eval env = 0 ∧
      (w[253].eval env * w[252].eval env) * w[250].eval env = 0) ↔
      wordVal env w < 13 * 2 ^ 250 := by
  rw [wordVal_pop env w, wordVal_pop env w.pop, wordVal_pop env w.pop.pop,
    wordVal_pop env w.pop.pop.pop]
  have h1 : w.pop[252] = w[252] := Vector.getElem_pop (xs := w) (i := 252) (by decide)
  have h2 : w.pop.pop[251] = w[251] :=
    (Vector.getElem_pop (xs := w.pop) (i := 251) (by decide)).trans
      (Vector.getElem_pop (xs := w) (i := 251) (by decide))
  have h3 : w.pop.pop.pop[250] = w[250] :=
    ((Vector.getElem_pop (xs := w.pop.pop) (i := 250) (by decide)).trans
      (Vector.getElem_pop (xs := w.pop) (i := 250) (by decide))).trans
      (Vector.getElem_pop (xs := w) (i := 250) (by decide))
  rw [h1, h2, h3]
  set a : K := w[253].eval env
  set b : K := w[252].eval env
  set c : K := w[251].eval env
  set d : K := w[250].eval env
  change ((a * b) * c = 0 ∧ (a * b) * d = 0) ↔
    wordVal env w.pop.pop.pop.pop + 2 ^ 250 * d.val + 2 ^ 251 * c.val + 2 ^ 252 * b.val + 2 ^ 253 * a.val < 13 * 2 ^ 250
  exact guard_arith13 a b c d _ (wordVal_lt env w.pop.pop.pop.pop)

private theorem guard_arithK (a b c d : K) (n : ℕ) (hn : n < 2 ^ 251) :
    (a * b = 0 ∧ a * c = 0 ∧ a * d = 0) ↔
      n + 2 ^ 251 * d.val + 2 ^ 252 * c.val + 2 ^ 253 * b.val + 2 ^ 254 * a.val <
        2 ^ 254 + 2 ^ 251 := by
  have ha := f2_val_lt a
  have hb := f2_val_lt b
  have hc := f2_val_lt c
  have hd := f2_val_lt d
  rw [mul_eq_zero, ← ZMod.val_eq_zero a, ← ZMod.val_eq_zero b,
    mul_eq_zero, ← ZMod.val_eq_zero a, ← ZMod.val_eq_zero c,
    mul_eq_zero, ← ZMod.val_eq_zero a, ← ZMod.val_eq_zero d]
  omega

private theorem guard_boundK_iff (env : Environment K) (k : Word 255) :
    (k[254].eval env * k[253].eval env = 0 ∧
      k[254].eval env * k[252].eval env = 0 ∧
      k[254].eval env * k[251].eval env = 0) ↔
      wordVal env k < 2 ^ 254 + 2 ^ 251 := by
  rw [wordVal_pop env k, wordVal_pop env k.pop, wordVal_pop env k.pop.pop,
    wordVal_pop env k.pop.pop.pop]
  have h1 : k.pop[253] = k[253] := Vector.getElem_pop (xs := k) (i := 253) (by decide)
  have h2 : k.pop.pop[252] = k[252] :=
    (Vector.getElem_pop (xs := k.pop) (i := 252) (by decide)).trans
      (Vector.getElem_pop (xs := k) (i := 252) (by decide))
  have h3 : k.pop.pop.pop[251] = k[251] :=
    ((Vector.getElem_pop (xs := k.pop.pop) (i := 251) (by decide)).trans
      (Vector.getElem_pop (xs := k.pop) (i := 251) (by decide))).trans
      (Vector.getElem_pop (xs := k) (i := 251) (by decide))
  rw [h1, h2, h3]
  set a : K := k[254].eval env
  set b : K := k[253].eval env
  set c : K := k[252].eval env
  set d : K := k[251].eval env
  change (a * b = 0 ∧ a * c = 0 ∧ a * d = 0) ↔
    wordVal env k.pop.pop.pop.pop + 2 ^ 251 * d.val + 2 ^ 252 * c.val + 2 ^ 253 * b.val + 2 ^ 254 * a.val < 2 ^ 254 + 2 ^ 251
  exact guard_arithK a b c d _ (wordVal_lt env k.pop.pop.pop.pop)

private theorem guardLt7_cost (w : Word 254) : CostIs (guardLt7 w) ⟨1, 2⟩ :=
  costIs_eq
    (CostIs.bind (andGate_cost w[253] w[252]) fun t =>
     CostIs.bind (assertQuadZero_cost t w[251]) fun _ => CostIs.pure ())
    rfl

private theorem guardLt7_elab (w : Word 254) : ElabSpec (guardLt7 w) 1 :=
  ElabSpec.eq
    (ElabSpec.bind (andGate_elab w[253] w[252]) fun t =>
     ElabSpec.bind (assertQuadZero_elab t w[251]) fun _ => ElabSpec.pure ())
    rfl

private theorem guardLt7_checked {aff : Prop} (w : Word 254) (hw : aff → GF2Core.AffineW w) :
    Checked aff (guardLt7 w) (fun _ => True) :=
  Checked.bind (andGate_checked w[253] w[252] (fun h => hw h 253 (by decide))
    (fun h => hw h 252 (by decide))) fun t ht =>
  Checked.bind (assertQuadZero_checked t w[251] (fun h => ht h) (fun h => hw h 251 (by decide))) fun _ _ =>
  Checked.pure () fun _ => trivial

private theorem guardLt7_safe {m : ℕ} (w : Word 254) (hw : ReadsW m w) :
    Safe m (guardLt7 w) (fun _ _ => True) :=
  Safe.bind (andGate_safe w[253] w[252] (hw 253 (by decide)) (hw 252 (by decide))) fun m' hm t _ =>
  Safe.bind (assertQuadZero_safe m' t w[251]) fun _ _ _ _ =>
  Safe.pure () fun _ _ => trivial

private theorem guardLt7_sound (env : Environment K) (w : Word 254) :
    soundJudge env (guardLt7 w) (fun _ => wordVal env w < 7 * 2 ^ 251) := by
  unfold guardLt7
  refine soundJudge.bind (andGate_sound env w[253] w[252]) fun t ht => ?_
  refine soundJudge.weaken (assertQuadZero_sound env t w[251]) fun _ hz => ?_
  have hz' : (w[253].eval env * w[252].eval env) * w[251].eval env = 0 := by
    rw [← ht]; exact hz
  exact (guard_bound7_iff env w).mp hz'

private theorem guardLt7_complete (env : ProverEnvironment K) (w : Word 254)
    (hw : wordVal env.toEnvironment w < 7 * 2 ^ 251) :
    completeJudge env (guardLt7 w) (fun _ => True) := by
  let e : Environment K := env.toEnvironment
  have hw' : wordVal e w < 7 * 2 ^ 251 := hw
  have hz : ((w.get ⟨253, by decide⟩).eval e * (w.get ⟨252, by decide⟩).eval e) *
      (w.get ⟨251, by decide⟩).eval e = 0 :=
    (guard_bound7_iff e w).mpr hw'
  unfold guardLt7
  refine completeJudge.bind
    (c := andGate (w.get ⟨253, by decide⟩) (w.get ⟨252, by decide⟩))
    (f := fun t => assertQuadZero t (w.get ⟨251, by decide⟩))
    (p := fun c => c.eval e = (w.get ⟨253, by decide⟩).eval e * (w.get ⟨252, by decide⟩).eval e)
    (q := fun _ => True)
    (andGate_complete env (w.get ⟨253, by decide⟩) (w.get ⟨252, by decide⟩)) fun t ht => ?_
  exact assertQuadZero_complete env t (w.get ⟨251, by decide⟩) (by
    change t.eval e * (w.get ⟨251, by decide⟩).eval e = 0
    rw [ht]; exact hz)

private theorem guardLt13_cost (w : Word 254) : CostIs (guardLt13 w) ⟨1, 3⟩ :=
  costIs_eq
    (CostIs.bind (andGate_cost w[253] w[252]) fun t =>
     CostIs.bind (assertQuadZero_cost t w[251]) fun _ =>
     CostIs.bind (assertQuadZero_cost t w[250]) fun _ => CostIs.pure ())
    rfl

private theorem guardLt13_elab (w : Word 254) : ElabSpec (guardLt13 w) 1 :=
  ElabSpec.eq
    (ElabSpec.bind (andGate_elab w[253] w[252]) fun t =>
     ElabSpec.bind (assertQuadZero_elab t w[251]) fun _ =>
     ElabSpec.bind (assertQuadZero_elab t w[250]) fun _ => ElabSpec.pure ())
    rfl

private theorem guardLt13_checked {aff : Prop} (w : Word 254) (hw : aff → GF2Core.AffineW w) :
    Checked aff (guardLt13 w) (fun _ => True) :=
  Checked.bind (andGate_checked w[253] w[252] (fun h => hw h 253 (by decide))
    (fun h => hw h 252 (by decide))) fun t ht =>
  Checked.bind (assertQuadZero_checked t w[251] (fun h => ht h) (fun h => hw h 251 (by decide))) fun _ _ =>
  Checked.bind (assertQuadZero_checked t w[250] (fun h => ht h) (fun h => hw h 250 (by decide))) fun _ _ =>
  Checked.pure () fun _ => trivial

private theorem guardLt13_safe {m : ℕ} (w : Word 254) (hw : ReadsW m w) :
    Safe m (guardLt13 w) (fun _ _ => True) :=
  Safe.bind (andGate_safe w[253] w[252] (hw 253 (by decide)) (hw 252 (by decide))) fun m' hm t _ =>
  Safe.bind (assertQuadZero_safe m' t w[251]) fun m'' hm'' _ _ =>
  Safe.bind (assertQuadZero_safe m'' t w[250]) fun _ _ _ _ =>
  Safe.pure () fun _ _ => trivial

private theorem guardLt13_sound (env : Environment K) (w : Word 254) :
    soundJudge env (guardLt13 w) (fun _ => wordVal env w < 13 * 2 ^ 250) := by
  unfold guardLt13
  refine soundJudge.bind (andGate_sound env w[253] w[252]) fun t ht => ?_
  refine soundJudge.bind (assertQuadZero_sound env t w[251]) fun _ hz1 => ?_
  refine soundJudge.weaken (assertQuadZero_sound env t w[250]) fun _ hz2 => ?_
  have h1 : (w[253].eval env * w[252].eval env) * w[251].eval env = 0 := by rw [← ht]; exact hz1
  have h2 : (w[253].eval env * w[252].eval env) * w[250].eval env = 0 := by rw [← ht]; exact hz2
  exact (guard_bound13_iff env w).mp ⟨h1, h2⟩

private theorem guardLt13_complete (env : ProverEnvironment K) (w : Word 254)
    (hw : wordVal env.toEnvironment w < 13 * 2 ^ 250) :
    completeJudge env (guardLt13 w) (fun _ => True) := by
  let e : Environment K := env.toEnvironment
  have hw' : wordVal e w < 13 * 2 ^ 250 := hw
  have hz := (guard_bound13_iff e w).mpr hw'
  obtain ⟨hz1, hz2⟩ := hz
  unfold guardLt13
  refine completeJudge.bind
    (c := andGate (w.get ⟨253, by decide⟩) (w.get ⟨252, by decide⟩))
    (f := fun t => assertQuadZero t (w.get ⟨251, by decide⟩) >>= fun _ => assertQuadZero t (w.get ⟨250, by decide⟩))
    (p := fun c => c.eval e = (w.get ⟨253, by decide⟩).eval e * (w.get ⟨252, by decide⟩).eval e)
    (q := fun _ => True)
    (andGate_complete env (w.get ⟨253, by decide⟩) (w.get ⟨252, by decide⟩)) fun t ht => ?_
  refine completeJudge.bind
    (c := assertQuadZero t (w.get ⟨251, by decide⟩))
    (f := fun _ => assertQuadZero t (w.get ⟨250, by decide⟩))
    (p := fun _ => True)
    (q := fun _ => True)
    (assertQuadZero_complete env t (w.get ⟨251, by decide⟩) ?_) fun _ _ => ?_
  · change t.eval e * (w.get ⟨251, by decide⟩).eval e = 0
    rw [ht]; exact hz1
  · exact assertQuadZero_complete env t (w.get ⟨250, by decide⟩) (by
      change t.eval e * (w.get ⟨250, by decide⟩).eval e = 0
      rw [ht]; exact hz2)

private theorem guardK_cost (k : Word 255) : CostIs (guardK k) ⟨0, 3⟩ :=
  costIs_eq
    (CostIs.bind (assertQuadZero_cost k[254] k[253]) fun _ =>
     CostIs.bind (assertQuadZero_cost k[254] k[252]) fun _ =>
     CostIs.bind (assertQuadZero_cost k[254] k[251]) fun _ => CostIs.pure ())
    rfl

private theorem guardK_elab (k : Word 255) : ElabSpec (guardK k) 0 :=
  ElabSpec.eq
    (ElabSpec.bind (assertQuadZero_elab k[254] k[253]) fun _ =>
     ElabSpec.bind (assertQuadZero_elab k[254] k[252]) fun _ =>
     ElabSpec.bind (assertQuadZero_elab k[254] k[251]) fun _ => ElabSpec.pure ())
    rfl

private theorem guardK_checked {aff : Prop} (k : Word 255) (hk : aff → GF2Core.AffineW k) :
    Checked aff (guardK k) (fun _ => True) :=
  Checked.bind (assertQuadZero_checked k[254] k[253] (fun h => hk h 254 (by decide)) (fun h => hk h 253 (by decide))) fun _ _ =>
  Checked.bind (assertQuadZero_checked k[254] k[252] (fun h => hk h 254 (by decide)) (fun h => hk h 252 (by decide))) fun _ _ =>
  Checked.bind (assertQuadZero_checked k[254] k[251] (fun h => hk h 254 (by decide)) (fun h => hk h 251 (by decide))) fun _ _ =>
  Checked.pure () fun _ => trivial

private theorem guardK_safe {m : ℕ} (k : Word 255) (hk : ReadsW m k) :
    Safe m (guardK k) (fun _ _ => True) :=
  Safe.bind (assertQuadZero_safe m k[254] k[253]) fun m' hm _ _ =>
  Safe.bind (assertQuadZero_safe m' k[254] k[252]) fun m'' hm'' _ _ =>
  Safe.bind (assertQuadZero_safe m'' k[254] k[251]) fun _ _ _ _ =>
  Safe.pure () fun _ _ => trivial

private theorem guardK_sound (env : Environment K) (k : Word 255) :
    soundJudge env (guardK k) (fun _ => wordVal env k < 2 ^ 254 + 2 ^ 251) := by
  unfold guardK
  refine soundJudge.bind (assertQuadZero_sound env k[254] k[253]) fun _ hz1 => ?_
  refine soundJudge.bind (assertQuadZero_sound env k[254] k[252]) fun _ hz2 => ?_
  refine soundJudge.weaken (assertQuadZero_sound env k[254] k[251]) fun _ hz3 => ?_
  exact (guard_boundK_iff env k).mp ⟨hz1, hz2, hz3⟩

private theorem guardK_complete (env : ProverEnvironment K) (k : Word 255)
    (hk : wordVal env.toEnvironment k < 2 ^ 254 + 2 ^ 251) :
    completeJudge env (guardK k) (fun _ => True) := by
  let e : Environment K := env.toEnvironment
  have hk' : wordVal e k < 2 ^ 254 + 2 ^ 251 := hk
  obtain ⟨hz1, hz2, hz3⟩ := (guard_boundK_iff e k).mpr hk'
  unfold guardK
  refine completeJudge.bind
    (c := assertQuadZero (k.get ⟨254, by decide⟩) (k.get ⟨253, by decide⟩))
    (f := fun _ => assertQuadZero (k.get ⟨254, by decide⟩) (k.get ⟨252, by decide⟩) >>= fun _ => assertQuadZero (k.get ⟨254, by decide⟩) (k.get ⟨251, by decide⟩))
    (p := fun _ => True) (q := fun _ => True)
    (assertQuadZero_complete env (k.get ⟨254, by decide⟩) (k.get ⟨253, by decide⟩) hz1) fun _ _ => ?_
  refine completeJudge.bind
    (c := assertQuadZero (k.get ⟨254, by decide⟩) (k.get ⟨252, by decide⟩))
    (f := fun _ => assertQuadZero (k.get ⟨254, by decide⟩) (k.get ⟨251, by decide⟩))
    (p := fun _ => True) (q := fun _ => True)
    (assertQuadZero_complete env (k.get ⟨254, by decide⟩) (k.get ⟨252, by decide⟩) hz2) fun _ _ => ?_
  exact assertQuadZero_complete env (k.get ⟨254, by decide⟩) (k.get ⟨251, by decide⟩) hz3

private theorem negX4Nat_pair_pos : ∀ w ∈ pairWs, 1 ≤ negX4Nat % (2 ^ w + 1) := by
  intro w hw
  simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold negX4Nat x4Nat q; norm_num)

private theorem negX4Nat_ferm_pos : ∀ w ∈ fermWs, 1 ≤ negX4Nat % (2 ^ w + 1) := by
  intro w hw
  simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold negX4Nat x4Nat q; norm_num)

def montToEdRnsWith (u v : Word 254) (uR vR : RnsVal) : Circuit K (Word 254 × Word 254) := do
  let (xOut, kX) ← witnessPair509 (edXIR u)
  let xR ← toRns xOut
  let kXR ← toRns kX
  let wR ← subtractNegX4Low30 xR
  assertLtQ xOut
  rnsAssertQuadLinZeroP2 (pw := 30) (by decide) (by simp [pow2W]) (.mul wR uR) [xR] [] kXR q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ))
  let c2uR ← rnsMulConstLow29 (q - v4Nat) uR
  let (yOut, kY) ← witnessPair509 (edYIR u v)
  let yR ← toRns yOut
  let kYR ← toRns kY
  assertLtQ yOut
  guardLt7 u
  guardLt13 v
  guardK kY
  rnsAssertQuadLinZeroP2 (pw := 29) (by decide) (by simp [pow2W]) (.mul yR vR) [c2uR] [] kYR q 0
  return (xOut, yOut)

def montToEdRnsCost : Count :=
  ⟨509, 0⟩ + toRnsCost 254 + toRnsCost 255 + subtractNegX4Low30Cost + ⟨253, 254⟩ +
  rnsAssertQuadLinZeroP2Cost 30 .mul 1 0 q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ)) +
  rnsMulConstLow29Cost (q - v4Nat) +
  ⟨509, 0⟩ + toRnsCost 254 + toRnsCost 255 + ⟨253, 254⟩ + ⟨1, 2⟩ + ⟨1, 3⟩ + ⟨0, 3⟩ +
  rnsAssertQuadLinZeroP2Cost 29 .mul 1 0 q 0

def montToEdRnsElab : ℕ :=
  509 + toRnsElab 254 + toRnsElab 255 + subtractNegX4Low30Elab + 253 +
  rnsAssertQuadLinZeroP2Elab 30 .mul 1 0 q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ)) +
  rnsMulConstLow29Elab (q - v4Nat) +
  509 + toRnsElab 254 + toRnsElab 255 + 253 + 1 + 1 + 0 +
  rnsAssertQuadLinZeroP2Elab 29 .mul 1 0 q 0

theorem montToEdRnsWith_cost (u v : Word 254) (uR vR : RnsVal) :
    CostIs (montToEdRnsWith u v uR vR) montToEdRnsCost :=
  costIs_eq
    (CostIs.bind (witnessPair509_cost _) fun xk =>
     CostIs.bind (toRns_cost xk.1) fun xR =>
     CostIs.bind (toRns_cost xk.2) fun kXR =>
     CostIs.bind (subtractNegX4Low30_cost xR) fun wR =>
     CostIs.bind (assertLtQ_cost xk.1) fun _ =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 30 .mul 1 0 q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ)))
       (rnsAssertQuadLinZeroP2_cost (pw := 30) (by decide) (by simp [pow2W]) (.mul wR uR) [xR] [] kXR q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ))) rfl) fun _ =>
     CostIs.bind (rnsMulConstLow29_cost (q - v4Nat) uR) fun c2uR =>
     CostIs.bind (witnessPair509_cost _) fun yk =>
     CostIs.bind (toRns_cost yk.1) fun yR =>
     CostIs.bind (toRns_cost yk.2) fun kYR =>
     CostIs.bind (assertLtQ_cost yk.1) fun _ =>
     CostIs.bind (guardLt7_cost u) fun _ =>
     CostIs.bind (guardLt13_cost v) fun _ =>
     CostIs.bind (guardK_cost yk.2) fun _ =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 29 .mul 1 0 q 0)
       (rnsAssertQuadLinZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) (.mul yR vR) [c2uR] [] kYR q 0) rfl) fun _ =>
     CostIs.pure _)
    (by simp only [montToEdRnsCost, count_add_zero', count_add_assoc'])

theorem montToEdRnsWith_elab (u v : Word 254) (uR vR : RnsVal) :
    ElabSpec (montToEdRnsWith u v uR vR) montToEdRnsElab :=
  ElabSpec.eq
    (ElabSpec.bind (witnessPair509_elab _) fun xk =>
     ElabSpec.bind (toRns_elab xk.1) fun xR =>
     ElabSpec.bind (toRns_elab xk.2) fun kXR =>
     ElabSpec.bind (subtractNegX4Low30_elab xR) fun wR =>
     ElabSpec.bind (assertLtQ_elab xk.1) fun _ =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 30 .mul 1 0 q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ)))
       (rnsAssertQuadLinZeroP2_elab (pw := 30) (by decide) (by simp [pow2W]) (.mul wR uR) [xR] [] kXR q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ))) rfl) fun _ =>
     ElabSpec.bind (rnsMulConstLow29_elab (q - v4Nat) uR) fun c2uR =>
     ElabSpec.bind (witnessPair509_elab _) fun yk =>
     ElabSpec.bind (toRns_elab yk.1) fun yR =>
     ElabSpec.bind (toRns_elab yk.2) fun kYR =>
     ElabSpec.bind (assertLtQ_elab yk.1) fun _ =>
     ElabSpec.bind (guardLt7_elab u) fun _ =>
     ElabSpec.bind (guardLt13_elab v) fun _ =>
     ElabSpec.bind (guardK_elab yk.2) fun _ =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 29 .mul 1 0 q 0)
       (rnsAssertQuadLinZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) (.mul yR vR) [c2uR] [] kYR q 0) rfl) fun _ =>
     ElabSpec.pure _)
    (by simp only [montToEdRnsElab, Nat.add_zero, Nat.add_assoc]; omega)

theorem montToEdRnsWith_checked {aff : Prop} (u v : Word 254) (uR vR : RnsVal)
    (hu : aff → GF2Core.AffineW u) (hv : aff → GF2Core.AffineW v)
    (huR : aff → RnsAffine uR) (hvR : aff → RnsAffine vR) :
    Checked aff (montToEdRnsWith u v uR vR) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (witnessPair509_checked _ (isIR_edXIR u)) fun xk hxk =>
  Checked.bind (toRns_checked (fun h => (hxk h).1)) fun xR hxR =>
  Checked.bind (toRns_checked (fun h => (hxk h).2)) fun kXR hkXR =>
  Checked.bind (FixedRnsReady.subtractNegX4Low30_checked hxR) fun wR hwR =>
  Checked.bind (assertLtQ_checked xk.1 (fun h => (hxk h).1)) fun _ _ =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 30) (by decide) (by simp [pow2W]) (.mul wR uR) [xR] [] kXR q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ))
    (fun h => ⟨hwR h, huR h⟩)
    (fun h x hx => by simp at hx; subst hx; exact hxR h)
    (fun _ _ hx => by simp at hx) hkXR) fun _ _ =>
  Checked.bind (rnsMulConstLow29_checked (q - v4Nat) huR) fun c2uR hc2uR =>
  Checked.bind (witnessPair509_checked _ (isIR_edYIR u v)) fun yk hyk =>
  Checked.bind (toRns_checked (fun h => (hyk h).1)) fun yR hyR =>
  Checked.bind (toRns_checked (fun h => (hyk h).2)) fun kYR hkYR =>
  Checked.bind (assertLtQ_checked yk.1 (fun h => (hyk h).1)) fun _ _ =>
  Checked.bind (guardLt7_checked u hu) fun _ _ =>
  Checked.bind (guardLt13_checked v hv) fun _ _ =>
  Checked.bind (guardK_checked yk.2 (fun h => (hyk h).2)) fun _ _ =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) (.mul yR vR) [c2uR] [] kYR q 0
    (fun h => ⟨hyR h, hvR h⟩)
    (fun h x hx => by simp at hx; subst hx; exact hc2uR h)
    (fun _ _ hx => by simp at hx) hkYR) fun _ _ =>
  Checked.pure (xk.1, yk.1) fun h => ⟨(hxk h).1, (hyk h).1⟩

theorem montToEdRnsWith_safe {m : ℕ} (u v : Word 254) (uR vR : RnsVal)
    (hu : ReadsW m u) (hv : ReadsW m v) (huR : RnsReads m uR) (hvR : RnsReads m vR) :
    Safe m (montToEdRnsWith u v uR vR) (fun m' r => ReadsW m' r.1 ∧ ReadsW m' r.2) :=
  Safe.bind (witnessPair509_safe _ fun k hk _ _ hag =>
    eval_edXIR_congr u (fun i hi => (hu i hi).mono hk _ _ hag)) fun m1 hm1 xk hxk =>
  Safe.bind (toRns_safe hxk.1) fun m2 hm2 xR hxR =>
  Safe.bind (toRns_safe (readsW_mono hxk.2 hm2)) fun m3 hm3 kXR hkXR =>
  Safe.bind (FixedRnsReady.subtractNegX4Low30_safe (rnsReads_mono hm3 hxR)) fun m4 hm4 wR hwR =>
  have h1_4 := le_trans hm2 (le_trans hm3 hm4)
  Safe.bind (assertLtQ_safe xk.1 (readsW_mono hxk.1 h1_4)) fun m5 hm5 _ _ =>
  have h1_5 := le_trans hm1 (le_trans hm2 (le_trans hm3 (le_trans hm4 hm5)))
  have h2_5 := le_trans hm3 (le_trans hm4 hm5)
  have h3_5 := le_trans hm4 hm5
  Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 30) (by decide) (by simp [pow2W]) (.mul wR uR) [xR] [] kXR q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ))
    ⟨rnsReads_mono hm5 hwR, rnsReads_mono h1_5 huR⟩
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h2_5 hxR)
    (fun _ hx => by simp at hx) (rnsReads_mono h3_5 hkXR)) fun m6 hm6 _ _ =>
  have h6 := le_trans h1_5 hm6
  Safe.bind (rnsMulConstLow29_safe (q - v4Nat) (rnsReads_mono h6 huR)) fun m7 hm7 c2uR hc2uR =>
  have h7 := le_trans h6 hm7
  Safe.bind (witnessPair509_safe _ fun k hk _ _ hag =>
    eval_edYIR_congr u v
      (fun i hi => (hu i hi).mono (le_trans h7 hk) _ _ hag)
      (fun i hi => (hv i hi).mono (le_trans h7 hk) _ _ hag)) fun m8 hm8 yk hyk =>
  Safe.bind (toRns_safe hyk.1) fun m9 hm9 yR hyR =>
  Safe.bind (toRns_safe (readsW_mono hyk.2 hm9)) fun m10 hm10 kYR hkYR =>
  have h8_10 := le_trans hm9 hm10
  Safe.bind (assertLtQ_safe yk.1 (readsW_mono hyk.1 h8_10)) fun m11 hm11 _ _ =>
  have h7_11 := le_trans hm8 (le_trans hm9 (le_trans hm10 hm11))
  have h9_11 := le_trans hm10 hm11
  have h11 := le_trans h7 h7_11
  Safe.bind (guardLt7_safe u (hu.mono h11)) fun m12 hm12 _ _ =>
  Safe.bind (guardLt13_safe v (hv.mono (le_trans h11 hm12))) fun m13 hm13 _ _ =>
  Safe.bind (guardK_safe yk.2 (readsW_mono hyk.2 (le_trans hm9 (le_trans hm10 (le_trans hm11 (le_trans hm12 hm13)))))) fun m14 hm14 _ _ =>
  have h11_14 := le_trans h11 (le_trans hm12 (le_trans hm13 hm14))
  have h9_14 := le_trans h9_11 (le_trans hm12 (le_trans hm13 hm14))
  have h7_14 := le_trans h7_11 (le_trans hm12 (le_trans hm13 hm14))
  have h10_14 := le_trans hm11 (le_trans hm12 (le_trans hm13 hm14))
  Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 29) (by decide) (by simp [pow2W]) (.mul yR vR) [c2uR] [] kYR q 0
    ⟨rnsReads_mono h9_14 hyR, rnsReads_mono h11_14 hvR⟩
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h7_14 hc2uR)
    (fun _ hx => by simp at hx) (rnsReads_mono h10_14 hkYR)) fun m15 hm15 _ _ =>
  have h1_15 := le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 (le_trans hm9 (le_trans hm10 (le_trans hm11 (le_trans hm12 (le_trans hm13 (le_trans hm14 hm15))))))))))))
  have h8_15 := le_trans hm9 (le_trans hm10 (le_trans hm11 (le_trans hm12 (le_trans hm13 (le_trans hm14 hm15)))))
  Safe.pure (xk.1, yk.1) fun _ hm16 =>
    ⟨readsW_mono hxk.1 (le_trans h1_15 hm16),
     readsW_mono hyk.1 (le_trans h8_15 hm16)⟩

private theorem cast_q_sub_nat (c : ℕ) (hc : c ≤ q) : ((q - c : ℕ) : Fq) = -(c : Fq) := by
  have h : (q - c) + c = q := Nat.sub_add_cancel hc
  have hcast := congrArg (Nat.cast : ℕ → Fq) h
  rw [Nat.cast_add, ZMod.natCast_self] at hcast
  linear_combination hcast

theorem montToEdRnsWith_sound (env : Environment K) (u v : Word 254) (uR vR : RnsVal) (R : Point)
    (hR : InSubgroupG R)
    (huR : RnsRepresents env uR (wordVal env u : ℤ))
    (hvR : RnsRepresents env vR (wordVal env v : ℤ))
    (hM : (⟨(wordVal env u : Fq), (wordVal env v : Fq)⟩ : MontPoint) = edToMont (Specs.BabyJubJub.add R P4)) :
    soundJudge env (montToEdRnsWith u v uR vR) (fun r =>
      wordVal env r.1 = R.x.val ∧ wordVal env r.2 = R.y.val) :=
  soundJudge.bind (witnessPair509_sound env _) fun xk _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 xk.1) fun xR hxR =>
  soundJudge.bind (toRns_sound env pow2W_le_255 xk.2) fun kXR hkXR =>
  soundJudge.bind (FixedRnsReady.subtractNegX4Low30_sound env (by simp [pow2W]) negX4Nat_pair_pos negX4Nat_ferm_pos hxR (P2Semantic.constantDecomposition_of_source env)) fun wR hwR =>
  soundJudge.bind (assertLtQ_sound env xk.1) fun _ hxLt =>
  have habsX : 2 * |((wordVal env xk.1 : ℤ) - (negX4Nat : ℤ)) * (wordVal env u : ℤ) +
      ([wordVal env xk.1] : List ℤ).sum - ([] : List ℤ).sum -
      (q : ℤ) * (wordVal env xk.2 : ℤ) + ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ))| < (rnsLimitTrunc 30 : ℤ) := by
    rw [List.sum_nil, sub_zero, list_sum_one_fin]
    have h := edX_abs_bound30 hxLt (wordVal_lt env u) (wordVal_lt env xk.2)
    have hrew : ((wordVal env xk.1 : ℤ) - (negX4Nat : ℤ)) * (wordVal env u : ℤ) +
        (wordVal env xk.1 : ℤ) - (q : ℤ) * (wordVal env xk.2 : ℤ) +
        ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ)) =
        (wordVal env xk.1 : ℤ) * (wordVal env u : ℤ) - (negX4Nat : ℤ) * (wordVal env u : ℤ) +
        (wordVal env xk.1 : ℤ) + (negX4Nat : ℤ) + (q : ℤ) * (q : ℤ) - (q : ℤ) * (wordVal env xk.2 : ℤ) := by ring
    rw [hrew]
    exact h
  soundJudge.bind (left30_assert_sound env (by decide) (by simp [pow2W]) wR uR [xR] [] kXR q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ))
    ((wordVal env xk.1 : ℤ) - (negX4Nat : ℤ)) (wordVal env u : ℤ) (wordVal env xk.2 : ℤ)
    [wordVal env xk.1] []
    hwR huR (List.Forall₂.cons hxR List.Forall₂.nil) List.Forall₂.nil hkXR habsX)
    fun _ hxEq =>
  soundJudge.bind (rnsMulConstLow29_sound env (q - v4Nat) huR) fun c2uR hc2uR =>
  soundJudge.bind (witnessPair509_sound env _) fun yk _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 yk.1) fun yR hyR =>
  soundJudge.bind (toRns_sound env pow2W_le_255 yk.2) fun kYR hkYR =>
  soundJudge.bind (assertLtQ_sound env yk.1) fun _ hyLt =>
  soundJudge.bind (guardLt7_sound env u) fun _ hu7 =>
  soundJudge.bind (guardLt13_sound env v) fun _ hv13 =>
  soundJudge.bind (guardK_sound env yk.2) fun _ hkK =>
  have habsY : 2 * |((wordVal env yk.1 : ℤ) * (wordVal env v : ℤ)) +
      ([((q - v4Nat : ℕ) : ℤ) * (wordVal env u : ℤ)] : List ℤ).sum - ([] : List ℤ).sum -
      (q : ℤ) * (wordVal env yk.2 : ℤ) + 0| < (rnsLimitTrunc 29 : ℤ) := by
    rw [List.sum_nil, sub_zero, list_sum_one_fin, add_zero]
    exact edY_abs_bound29 hyLt hv13 hu7 hkK
  soundJudge.bind (assertEdYLow29_sound env yR vR c2uR kYR q
    (wordVal env yk.1 : ℤ) (wordVal env v : ℤ) (((q - v4Nat : ℕ) : ℤ) * (wordVal env u : ℤ)) (wordVal env yk.2 : ℤ)
    hyR hvR hc2uR hkYR (by simpa [List.sum_nil, sub_zero, list_sum_one_fin, add_zero] using habsY))
    fun _ hyEq =>
  soundJudge.pure (xk.1, yk.1) (by
    have hfin := final_ed_coords hR
    dsimp only at hfin
    have hMu : (edToMont (Specs.BabyJubJub.add R P4)).u = (wordVal env u : Fq) :=
      (congrArg MontPoint.u hM).symm
    have hMv : (edToMont (Specs.BabyJubJub.add R P4)).v = (wordVal env v : Fq) :=
      (congrArg MontPoint.v hM).symm
    rw [hMu, hMv] at hfin
    obtain ⟨hu1_ne, hv_ne, hRx, hRy⟩ := hfin
    have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
    have hx_fq : (wordVal env xk.1 : Fq) = R.x := by
      rw [List.sum_nil, sub_zero, list_sum_one_fin] at hxEq
      have hcast := congrArg (Int.cast : ℤ → Fq) hxEq
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_zero, hq0, zero_mul, sub_zero] at hcast
      rw [negX4Nat_cast] at hcast
      simp only [sub_neg_eq_add, zero_add] at hcast
      have hmul : (wordVal env xk.1 : Fq) * ((wordVal env u : Fq) + 1) =
          R.x * ((wordVal env u : Fq) + 1) := by
        rw [hRx]; linear_combination hcast
      exact mul_right_cancel₀ hu1_ne hmul
    have hy_fq : (wordVal env yk.1 : Fq) = R.y := by
      rw [List.sum_nil, sub_zero, list_sum_one_fin, add_zero] at hyEq
      have hcast := congrArg (Int.cast : ℤ → Fq) hyEq
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_zero, hq0, zero_mul, sub_zero] at hcast
      rw [cast_q_sub_nat v4Nat (le_of_lt v4Nat_lt_q)] at hcast
      have hmul : (wordVal env yk.1 : Fq) * (wordVal env v : Fq) =
          R.y * (wordVal env v : Fq) := by
        rw [hRy]; unfold v4; linear_combination hcast
      exact mul_right_cancel₀ hv_ne hmul
    exact ⟨by rw [← hx_fq, ZMod.val_natCast, Nat.mod_eq_of_lt hxLt],
           by rw [← hy_fq, ZMod.val_natCast, Nat.mod_eq_of_lt hyLt]⟩)

private theorem edXRaw_spec_rns {vu : ℕ} (hu : vu < q) (hu1_ne : (vu : Fq) + 1 ≠ 0) :
    (edXRaw vu).1 < q ∧ (edXRaw vu).2 < 2 ^ 255 ∧
      ((edXRaw vu).1 : ℤ) * (vu : ℤ) - (negX4Nat : ℤ) * (vu : ℤ) + (edXRaw vu).1 +
        (negX4Nat : ℤ) + (q : ℤ) * (q : ℤ) = (edXRaw vu).2 * (q : ℤ) := by
  have h := edXRaw_spec hu hu1_ne
  rcases hpair : edXRaw vu with ⟨v1, v2⟩
  rw [hpair] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  have hN : (negX4Nat : ℤ) = (edNegX4Nat : ℤ) := by unfold negX4Nat edNegX4Nat; rfl
  rw [hN]
  exact h3

private theorem edYRaw_spec_rns {vu vv : ℕ} (hu : vu < q) (hv : vv < q) (hv_ne : vv ≠ 0) :
    (edYRaw vu vv).1 < q ∧ (edYRaw vu vv).2 < 2 ^ 255 ∧
      (edYRaw vu vv).1 * vv + (q - v4Nat) * vu = (edYRaw vu vv).2 * q := by
  have h := edYRaw_spec hu hv hv_ne
  rcases hpair : edYRaw vu vv with ⟨v1, v2⟩
  rw [hpair] at h
  exact h

private theorem eval_edXIR_raw (u : Word 254) (env : ProverEnvironment K) :
    (edXIR u).eval env =
      pairBitsVec (edXRaw (wordVal env.toEnvironment u)).1 (edXRaw (wordVal env.toEnvironment u)).2 := by
  rw [eval_edXIR]; simp only [edXValue]

private theorem eval_edYIR_raw (u v : Word 254) (env : ProverEnvironment K) :
    (edYIR u v).eval env =
      pairBitsVec (edYRaw (wordVal env.toEnvironment u) (wordVal env.toEnvironment v)).1
                  (edYRaw (wordVal env.toEnvironment u) (wordVal env.toEnvironment v)).2 := by
  rw [eval_edYIR]; simp only [edYValue]

theorem montToEdRnsWith_complete (env : ProverEnvironment K) (u v : Word 254) (uR vR : RnsVal) (R : Point)
    (hR : InSubgroupG R) (hu : wordVal env.toEnvironment u < q) (hv : wordVal env.toEnvironment v < q)
    (huR : RnsRepresents env.toEnvironment uR (wordVal env.toEnvironment u : ℤ))
    (hvR : RnsRepresents env.toEnvironment vR (wordVal env.toEnvironment v : ℤ))
    (hM : (⟨(wordVal env.toEnvironment u : Fq), (wordVal env.toEnvironment v : Fq)⟩ : MontPoint) =
          edToMont (Specs.BabyJubJub.add R P4)) :
    completeJudge env (montToEdRnsWith u v uR vR) (fun _ => True) := by
  have hfin := final_ed_coords hR
  dsimp only at hfin
  have hMu : (edToMont (Specs.BabyJubJub.add R P4)).u = (wordVal env.toEnvironment u : Fq) :=
    (congrArg MontPoint.u hM).symm
  have hMv : (edToMont (Specs.BabyJubJub.add R P4)).v = (wordVal env.toEnvironment v : Fq) :=
    (congrArg MontPoint.v hM).symm
  rw [hMu, hMv] at hfin
  obtain ⟨hu1_ne, hv_ne, _, _⟩ := hfin
  have hx_spec := edXRaw_spec_rns hu hu1_ne
  refine completeJudge.bind (witnessPair509_complete env (edXIR u)
    (lt_trans hx_spec.1 q_lt_2_254) hx_spec.2.1 (eval_edXIR_raw u env)) fun xk hxk => ?_
  have hx_lt : wordVal env.toEnvironment xk.1 < q := by rw [hxk.1]; exact hx_spec.1
  refine completeJudge.bind (toRns_complete env pow2W_le_254 xk.1) fun xR hxR => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_255 xk.2) fun kXR hkXR => ?_
  refine completeJudge.bind (FixedRnsReady.subtractNegX4Low30_complete env (by simp [pow2W]) negX4Nat_pair_pos negX4Nat_ferm_pos hxR (P2Semantic.constantDecomposition_of_source env.toEnvironment)) fun wR hwR => ?_
  have hxEqZ : ((wordVal env.toEnvironment xk.1 : ℤ) - (negX4Nat : ℤ)) * (wordVal env.toEnvironment u : ℤ) +
      (wordVal env.toEnvironment xk.1 : ℤ) - (q : ℤ) * (wordVal env.toEnvironment xk.2 : ℤ) +
      ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ)) = 0 := by
    have h := hx_spec.2.2
    rw [← hxk.1, ← hxk.2] at h
    linear_combination h
  refine completeJudge.bind (assertLtQ_complete env xk.1 hx_lt) fun _ _ => ?_
  refine completeJudge.bind (left30_assert_complete env (by decide) (by simp [pow2W]) wR uR [xR] [] kXR q ((q : ℤ) * (q : ℤ) + (negX4Nat : ℤ))
    ((wordVal env.toEnvironment xk.1 : ℤ) - (negX4Nat : ℤ)) (wordVal env.toEnvironment u : ℤ)
    (wordVal env.toEnvironment xk.2 : ℤ)
    [wordVal env.toEnvironment xk.1] []
    hwR huR (List.Forall₂.cons hxR List.Forall₂.nil) List.Forall₂.nil hkXR
    (by rw [List.sum_nil, sub_zero, list_sum_one_fin]; exact hxEqZ)) fun _ _ => ?_
  refine completeJudge.bind (rnsMulConstLow29_complete env (q - v4Nat) huR) fun c2uR hc2uR => ?_
  have hv_ne_nat : wordVal env.toEnvironment v ≠ 0 := by intro h0; apply hv_ne; rw [h0]; rfl
  have hy_spec := edYRaw_spec_rns hu hv hv_ne_nat
  refine completeJudge.bind (witnessPair509_complete env (edYIR u v)
    (lt_trans hy_spec.1 q_lt_2_254) hy_spec.2.1 (eval_edYIR_raw u v env)) fun yk hyk => ?_
  have hy_lt : wordVal env.toEnvironment yk.1 < q := by rw [hyk.1]; exact hy_spec.1
  have hkY_lt : wordVal env.toEnvironment yk.2 < 2 ^ 254 + 2 ^ 251 := by
    have hnat : wordVal env.toEnvironment yk.1 * wordVal env.toEnvironment v +
        (q - v4Nat) * wordVal env.toEnvironment u =
        wordVal env.toEnvironment yk.2 * q := by
      rw [hyk.1, hyk.2]; exact hy_spec.2.2
    have hyv : wordVal env.toEnvironment yk.1 * wordVal env.toEnvironment v < q * q :=
      Nat.mul_lt_mul'' hy_lt hv
    have hcu : (q - v4Nat) * wordVal env.toEnvironment u < (q - v4Nat) * q :=
      Nat.mul_lt_mul_of_pos_left hu (by unfold q v4Nat; norm_num)
    have hsum : wordVal env.toEnvironment yk.2 * q < (q + (q - v4Nat)) * q := by
      rw [← hnat, Nat.add_mul]
      exact Nat.add_lt_add hyv hcu
    have hklt : wordVal env.toEnvironment yk.2 < q + (q - v4Nat) := by
      by_contra hnot
      have hge : q + (q - v4Nat) ≤ wordVal env.toEnvironment yk.2 := by omega
      have hm := Nat.mul_le_mul_right q hge
      omega
    have hq_lt : q < 13 * 2 ^ 250 := by unfold q; norm_num
    have hc_lt : q - v4Nat < 2 ^ 252 := by unfold q v4Nat; norm_num
    have hsum_lt : q + (q - v4Nat) < 2 ^ 254 + 2 ^ 251 := by
      have h1 : q + (q - v4Nat) < 13 * 2 ^ 250 + 2 ^ 252 := by omega
      have h2 : (13 * 2 ^ 250 + 2 ^ 252 : ℕ) < 2 ^ 254 + 2 ^ 251 := by norm_num
      exact lt_trans h1 h2
    exact lt_trans hklt hsum_lt
  refine completeJudge.bind (toRns_complete env pow2W_le_254 yk.1) fun yR hyR => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_255 yk.2) fun kYR hkYR => ?_
  have hyEqZ : (wordVal env.toEnvironment yk.1 : ℤ) * (wordVal env.toEnvironment v : ℤ) +
      ((q - v4Nat : ℕ) : ℤ) * (wordVal env.toEnvironment u : ℤ) -
      (q : ℤ) * (wordVal env.toEnvironment yk.2 : ℤ) + 0 = 0 := by
    have hnat : wordVal env.toEnvironment yk.1 * wordVal env.toEnvironment v +
        (q - v4Nat) * wordVal env.toEnvironment u =
        wordVal env.toEnvironment yk.2 * q := by
      rw [hyk.1, hyk.2]; exact hy_spec.2.2
    have hz : (wordVal env.toEnvironment yk.1 : ℤ) * (wordVal env.toEnvironment v : ℤ) +
        ((q - v4Nat : ℕ) : ℤ) * (wordVal env.toEnvironment u : ℤ) =
        (wordVal env.toEnvironment yk.2 : ℤ) * (q : ℤ) := by exact_mod_cast hnat
    linarith only [hz]
  refine completeJudge.bind (assertLtQ_complete env yk.1 hy_lt) fun _ _ => ?_
  refine completeJudge.bind (guardLt7_complete env u ?_) fun _ _ => ?_
  · exact lt_trans hu (by unfold q; norm_num)
  refine completeJudge.bind (guardLt13_complete env v ?_) fun _ _ => ?_
  · exact lt_trans hv (by unfold q; norm_num)
  refine completeJudge.bind (guardK_complete env yk.2 hkY_lt) fun _ _ => ?_
  refine completeJudge.bind (assertEdYLow29_complete env yR vR c2uR kYR q
    (wordVal env.toEnvironment yk.1 : ℤ) (wordVal env.toEnvironment v : ℤ)
    (((q - v4Nat : ℕ) : ℤ) * (wordVal env.toEnvironment u : ℤ)) (wordVal env.toEnvironment yk.2 : ℤ)
    hyR hvR hc2uR hkYR (by simpa [add_zero] using hyEqZ)) fun _ _ => ?_
  exact completeJudge.pure (xk.1, yk.1) trivial

attribute [local irreducible] montReduceYRnsRet montToEdRnsWith

def montFinalizeRns (st : MontRnsState) : Circuit K (Word 254 × Word 254) := do
  let vR ← montReduceYRnsRet st
  montToEdRnsWith st.x st.yWit st.xRns vR

def montFinalizeRnsCost : Count := montReduceYRnsCost + montToEdRnsCost
def montFinalizeRnsElab : ℕ := montReduceYRnsElab + montToEdRnsElab

theorem montFinalizeRns_cost (st : MontRnsState) :
    CostIs (montFinalizeRns st) montFinalizeRnsCost :=
  CostIs.bind (montReduceYRnsRet_cost st) fun vR => montToEdRnsWith_cost st.x st.yWit st.xRns vR

theorem montFinalizeRns_elab (st : MontRnsState) :
    ElabSpec (montFinalizeRns st) montFinalizeRnsElab :=
  ElabSpec.bind (montReduceYRnsRet_elab st) fun vR => montToEdRnsWith_elab st.x st.yWit st.xRns vR

theorem montFinalizeRns_checked {aff : Prop} (st : MontRnsState) (hst : aff → st.Affine) :
    Checked aff (montFinalizeRns st) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (montReduceYRnsRet_checked st hst) fun vR hvR =>
  montToEdRnsWith_checked st.x st.yWit st.xRns vR
    (fun h => (hst h).1) (fun h => (hst h).2.2.2.1)
    (fun h => (hst h).2.1) hvR

theorem montFinalizeRns_safe {m : ℕ} (st : MontRnsState) (hst : st.Reads m) :
    Safe m (montFinalizeRns st) (fun m' r => ReadsW m' r.1 ∧ ReadsW m' r.2) :=
  Safe.bind (montReduceYRnsRet_safe st hst) fun _ hm1 vR hvR =>
  montToEdRnsWith_safe st.x st.yWit st.xRns vR
    (readsW_mono hst.1 hm1) (readsW_mono hst.2.2.2.1 hm1) (rnsReads_mono hm1 hst.2.1) hvR

theorem montFinalizeRns_sound (env : Environment K) (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ)) (st : MontRnsState) (R : Point)
    (hR : InSubgroupG R) (hst : st.SoundInv env 11 (edToMont (Specs.BabyJubJub.add R P4))) :
    soundJudge env (montFinalizeRns st) (fun r =>
      wordVal env r.1 = R.x.val ∧ wordVal env r.2 = R.y.val) := by
  have ⟨_, hxR, _, _, _⟩ := hst
  exact soundJudge.bind (montReduceYRnsRet_sound env hlim st _ hst) fun vR hred =>
    montToEdRnsWith_sound env st.x st.yWit st.xRns vR R hR hxR hred.2.2.2 hred.2.2.1

theorem montFinalizeRns_complete (env : ProverEnvironment K) (st : MontRnsState) (R : Point)
    (hR : InSubgroupG R) (hst : st.CompleteInv env.toEnvironment 18 (edToMont (Specs.BabyJubJub.add R P4))) :
    completeJudge env (montFinalizeRns st) (fun _ => True) := by
  have ⟨hu, hv, _, hxR, _, hM⟩ := hst
  exact completeJudge.bind (montReduceYRnsRet_complete env st _ hst) fun vR hvR =>
    montToEdRnsWith_complete env st.x st.yWit st.xRns vR R hR hu hv hxR hvR hM

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontFinalizeRns
