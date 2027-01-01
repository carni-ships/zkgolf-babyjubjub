import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsQuad2S
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenF
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsPre
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontFinalizeRns

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsF2

set_option maxRecDepth 8192
set_option maxHeartbeats 200000
set_option exponentiation.threshold 260

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsQuad2S
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenF
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsPre
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontFinalizeRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve

attribute [local irreducible] toRns rnsSub rnsAssertQuadLinZero rnsAssertQuadLinZero2S
  rnsAssertQuadLinZeroP2 assertLtQ witnessPair509 witnessPair510 witnessPair514
  montX3IR divModQDeferredSignedIR montY3TableSignedIR

/-! ## Helper lemmas -/

private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change Count.mk ((_ + _) + _) ((_ + _) + _) = Count.mk (_ + (_ + _)) (_ + (_ + _))
  simp only [Nat.add_assoc]

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; change Count.mk (_ + 0) (_ + 0) = Count.mk _ _; simp

private theorem q_cast_fq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
private theorem q_zcast_fq : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
private theorem q1_bounds_f {vq1 step : ℕ} (hstep : step ≤ 17)
    (habs : |(vq1 : ℤ) - (qOff : ℤ)| ≤ (step : ℤ) * (q : ℤ)) :
    2 * q ≤ vq1 ∧ vq1 + 2 * q < 2 ^ 259 := by
  have h259 : 19 * q < qOff := by rw [qOff]; decide
  have h260 : 2 * qOff = 2 ^ 259 := by rw [qOff, ← pow_succ']
  rw [abs_le] at habs
  have hsq : (step : ℤ) * (q : ℤ) ≤ 17 * (q : ℤ) := by
    apply mul_le_mul_of_nonneg_right (by exact_mod_cast hstep) (Int.natCast_nonneg q)
  have h259z : (19 : ℤ) * (q : ℤ) < (qOff : ℤ) := by exact_mod_cast h259
  have h260z : (2 : ℤ) * (qOff : ℤ) = (2 ^ 259 : ℤ) := by exact_mod_cast h260
  constructor
  · exact_mod_cast (by linarith : (2 : ℤ) * (q : ℤ) ≤ (vq1 : ℤ))
  · exact_mod_cast (by linarith : (vq1 : ℤ) + 2 * (q : ℤ) < (2 ^ 259 : ℤ))

private theorem y3_shift_fq {lam x1 x2 x3 y2 : ℕ} {Y : ℤ} {k1Off : ℕ}
    (heq1 : (lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y - (y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) :
    (((lam : ℤ) * ((x2 : ℤ) - (x3 : ℤ)) - (y2 : ℤ) : ℤ) : Fq) =
    (((lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) - Y : ℤ) : Fq) := by
  have hz : (((lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y - (y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) : ℤ) : Fq) = 0 := by
    rw [heq1]; exact Int.cast_zero
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, q_cast_fq,
    zero_mul, mul_zero, sub_zero, add_zero] at hz ⊢
  exact sub_eq_zero.mp (by rw [← hz]; ring)

private theorem red_eq_mod_q_f {Y : ℤ} {v vq : ℕ}
    (heq : Y - (v : ℤ) - (q : ℤ) * (vq : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) :
    (v : Fq) = (Y : Fq) := by
  have hz : ((Y - (v : ℤ) - (q : ℤ) * (vq : ℤ) + (qOff : ℤ) * (q : ℤ) : ℤ) : Fq) = 0 := by
    rw [heq]; exact Int.cast_zero
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, q_cast_fq,
    zero_mul, mul_zero, sub_zero, add_zero] at hz
  exact (sub_eq_zero.mp hz).symm

private theorem red_eq_mod_q_compact {Y : ℤ} {v k : ℕ}
    (heq : Y - (v : ℤ) - (q : ℤ) * (k : ℤ) + (2 ^ 255 : ℤ) * (q : ℤ) = 0) :
    (v : Fq) = (Y : Fq) := by
  have hz : ((Y - (v : ℤ) - (q : ℤ) * (k : ℤ) + (2 ^ 255 : ℤ) * (q : ℤ) : ℤ) : Fq) = 0 := by
    rw [heq]; exact Int.cast_zero
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, q_cast_fq,
    zero_mul, mul_zero, sub_zero, add_zero] at hz
  exact (sub_eq_zero.mp hz).symm

private theorem red_eq_mod_q_compact254 {Y : ℤ} {v k : ℕ}
    (heq : Y - (v : ℤ) - (q : ℤ) * (k : ℤ) + (2 ^ 254 : ℤ) * (q : ℤ) = 0) :
    (v : Fq) = (Y : Fq) := by
  have hz : ((Y - (v : ℤ) - (q : ℤ) * (k : ℤ) + (2 ^ 254 : ℤ) * (q : ℤ) : ℤ) : Fq) = 0 := by
    rw [heq]; exact Int.cast_zero
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, q_cast_fq,
    zero_mul, mul_zero, sub_zero, add_zero] at hz
  exact (sub_eq_zero.mp hz).symm

private theorem prod_range {a b r s : ℕ} (ha : a < r) (hb : b < s) :
    0 ≤ (a : ℤ) * (b : ℤ) ∧ (a : ℤ) * (b : ℤ) < (r : ℤ) * (s : ℤ) := by
  exact ⟨by positivity, by exact_mod_cast Nat.mul_lt_mul_of_lt_of_lt ha hb⟩

set_option exponentiation.threshold 600 in
private theorem compactK_fit_y {pL pX2 pX3 pY2 v qWit : ℕ}
    (hpL : pL < 2 ^ 254) (hpX2 : pX2 < 2 ^ 254) (hpX3 : pX3 < 2 ^ 254) (hpY2 : pY2 < 2 ^ 254) (hv : v < q)
    (heq : (pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ) =
      (v : ℤ) + ((qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) :
    |(qWit : ℤ) - (qOff : ℤ)| < 2 ^ 255 := by
  have hp₂ := prod_range hpL hpX2
  have hp₃ := prod_range hpL hpX3
  rw [mul_sub] at heq
  have hq255 : (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) + (2 ^ 254 : ℤ) < (2 ^ 255 : ℤ) * (q : ℤ) := by
    unfold q; decide
  have hv_lt : (v : ℤ) < 2 ^ 254 := by exact_mod_cast lt_trans hv (by decide : q < 2 ^ 254)
  rw [abs_lt]
  constructor <;> nlinarith

set_option exponentiation.threshold 600 in
private theorem eqY_abs_bound_compact {pL pX2 pX3 pY2 v k : ℕ}
    (hpL : pL < 2 ^ 254) (hpX2 : pX2 < 2 ^ 254) (hpX3 : pX3 < 2 ^ 254)
    (hpY2 : pY2 < 2 ^ 254) (hv : v < 2 ^ 254) (hk : k < 2 ^ 256) :
    2 * |(pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - ((pY2 : ℤ) + (v : ℤ)) -
      (q : ℤ) * (k : ℤ) + (2 ^ 255 : ℤ) * (q : ℤ)| < (rnsLimit : ℤ) := by
  have hgt : (6 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ) := by exact_mod_cast rnsLimit_gt
  have h1 : (pL : ℤ) * (pX2 : ℤ) < 2 ^ 508 := by
    have := prod_range hpL hpX2; simpa [← pow_add] using this.2
  have h2 : (pL : ℤ) * (pX3 : ℤ) < 2 ^ 508 := by
    have := prod_range hpL hpX3; simpa [← pow_add] using this.2
  have hq_le : 5 * (q : ℤ) < 8 * 2 ^ 253 := by unfold q; decide
  have hkd_lo : -(2 ^ 255 : ℤ) < (2 ^ 255 : ℤ) - (k : ℤ) := by omega
  have hkd_hi : (2 ^ 255 : ℤ) - (k : ℤ) ≤ 2 ^ 255 := by omega
  have hpos_m : 0 ≤ (pL : ℤ) * (pX2 : ℤ) := by positivity
  have hpos_m2 : 0 ≤ (pL : ℤ) * (pX3 : ℤ) := by positivity
  have hq_pos : (0 : ℤ) < q := by unfold q; decide
  have h5_lo : -(8 * 2 ^ 508 : ℤ) ≤ 5 * ((q : ℤ) * ((2 ^ 255 : ℤ) - (k : ℤ))) := by
    have hp : (8 * 2 ^ 253 : ℤ) * 2 ^ 255 = 8 * 2 ^ 508 := by
      rw [mul_assoc, ← pow_add]
    nlinarith
  have h5_hi : 5 * ((q : ℤ) * ((2 ^ 255 : ℤ) - (k : ℤ))) ≤ 8 * 2 ^ 508 := by
    have hp : (8 * 2 ^ 253 : ℤ) * 2 ^ 255 = 8 * 2 ^ 508 := by
      rw [mul_assoc, ← pow_add]
    nlinarith
  have h255 : 5 * (2 ^ 255 : ℤ) < 2 * 2 ^ 508 := by decide
  have hre : (pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - ((pY2 : ℤ) + (v : ℤ)) -
      (q : ℤ) * (k : ℤ) + (2 ^ 255 : ℤ) * (q : ℤ) =
      (pL : ℤ) * (pX2 : ℤ) - (pL : ℤ) * (pX3 : ℤ) - (pY2 : ℤ) - (v : ℤ) +
      (q : ℤ) * ((2 ^ 255 : ℤ) - (k : ℤ)) := by ring
  rw [hre]
  have habs : |(pL : ℤ) * (pX2 : ℤ) - (pL : ℤ) * (pX3 : ℤ) - (pY2 : ℤ) - (v : ℤ) +
      (q : ℤ) * ((2 ^ 255 : ℤ) - (k : ℤ))| < 3 * 2 ^ 508 := by
    rw [abs_lt]; constructor <;> linarith
  linarith

set_option exponentiation.threshold 600 in
private theorem eqY_bound30_lim : (27 * 2 ^ 504 + 2 ^ 255 : ℤ) < (rnsLcmTrunc 30 : ℤ) := by
  simp only [rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

set_option exponentiation.threshold 600 in
private theorem eqY_abs_bound_compact30 {pL pX2 pX3 pY2 v kS : ℕ}
    (hpL : pL < 7 * 2 ^ 251) (hpX2 : pX2 < 2 ^ 254) (hpX3 : pX3 < 2 ^ 254)
    (hpY2 : pY2 < 2 ^ 254) (hv : v < 2 ^ 254) (hkS : kS < 2 ^ 255) :
    2 * |(pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - ((pY2 : ℤ) + (v : ℤ)) -
      (q : ℤ) * (kS : ℤ) + (2 ^ 254 : ℤ) * (q : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
  have hqZ : (q : ℤ) < (13 * 2 ^ 250 : ℤ) := by unfold q; norm_num
  have hqpos : (0 : ℤ) < q := by unfold q; norm_num
  have hx2 : (pX2 : ℤ) < 2 ^ 254 := by exact_mod_cast hpX2
  have hx3 : (pX3 : ℤ) < 2 ^ 254 := by exact_mod_cast hpX3
  have hdx : |(pX2 : ℤ) - (pX3 : ℤ)| < 2 ^ 254 := by
    rw [abs_lt]; constructor <;> omega
  have hpl : |(pL : ℤ)| < 7 * 2 ^ 251 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hpL
  have hprod : |(pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ))| < 7 * 2 ^ 505 := by
    rw [abs_mul]
    calc |(pL : ℤ)| * |(pX2 : ℤ) - (pX3 : ℤ)| < (7 * 2 ^ 251) * 2 ^ 254 :=
          mul_lt_mul'' hpl hdx (abs_nonneg _) (abs_nonneg _)
      _ = 7 * 2 ^ 505 := by rw [mul_assoc, ← pow_add]
  have hpY2Z : (pY2 : ℤ) < 2 ^ 254 := by exact_mod_cast hpY2
  have hvZ : (v : ℤ) < 2 ^ 254 := by exact_mod_cast hv
  have hpy : |(pY2 : ℤ) + (v : ℤ)| < 2 ^ 255 := by
    rw [abs_of_nonneg (by positivity)]; omega
  have hkZ : (kS : ℤ) < 2 ^ 255 := by exact_mod_cast hkS
  have hd : |(kS : ℤ) - 2 ^ 254| ≤ 2 ^ 254 := by
    rw [abs_le]; constructor <;> omega
  have hqprod : |(q : ℤ) * ((kS : ℤ) - 2 ^ 254)| < 13 * 2 ^ 504 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
    calc (q : ℤ) * |(kS : ℤ) - 2 ^ 254| ≤ (q : ℤ) * 2 ^ 254 :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ < (13 * 2 ^ 250 : ℤ) * 2 ^ 254 := by
          exact mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 13 * 2 ^ 504 := by rw [mul_assoc, ← pow_add]
  have hre : (pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - ((pY2 : ℤ) + (v : ℤ)) -
      (q : ℤ) * (kS : ℤ) + (2 ^ 254 : ℤ) * (q : ℤ) =
      ((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - ((pY2 : ℤ) + (v : ℤ))) -
      ((q : ℤ) * ((kS : ℤ) - 2 ^ 254)) := by ring
  rw [hre]
  have habs : |((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - ((pY2 : ℤ) + (v : ℤ))) -
      ((q : ℤ) * ((kS : ℤ) - 2 ^ 254))| < 27 * 2 ^ 504 + 2 ^ 255 := by
    have htri := abs_sub ((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - ((pY2 : ℤ) + (v : ℤ)))
      ((q : ℤ) * ((kS : ℤ) - 2 ^ 254))
    have hsplit : |(pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - ((pY2 : ℤ) + (v : ℤ))| ≤
        |(pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ))| + |(pY2 : ℤ) + (v : ℤ)| := abs_sub _ _
    have h1 : |(pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ))| < 7 * 2 ^ 505 := hprod
    have h2 : |(pY2 : ℤ) + (v : ℤ)| < 2 ^ 255 := hpy
    have h3 : |(q : ℤ) * ((kS : ℤ) - 2 ^ 254)| < 13 * 2 ^ 504 := hqprod
    have h7 : (7 * 2 ^ 505 : ℤ) = 14 * 2 ^ 504 := by rw [pow_succ]; ring
    linarith
  have hlim : |((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - ((pY2 : ℤ) + (v : ℤ))) -
      ((q : ℤ) * ((kS : ℤ) - 2 ^ 254))| < (rnsLcmTrunc 30 : ℤ) :=
    lt_trans habs eqY_bound30_lim
  unfold rnsLimitTrunc
  have hcast : ((2 * rnsLcmTrunc 30 : ℕ) : ℤ) = 2 * (rnsLcmTrunc 30 : ℤ) := by push_cast; rfl
  rw [hcast]
  linarith

private theorem montAdd_algebra_Z_f {x1 y1 x2 y2 lam x3 : ℤ} {k1Off k2 : ℕ}
    (hne : (x1 : Fq) ≠ (x2 : Fq))
    (heq1 : lam * (x2 - x1) + y1 - y2 - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0)
    (heq2 : lam * lam - x1 - x2 - x3 - (q : ℤ) * (k2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ)) = 0) :
    (⟨(x3 : Fq), ((lam * (x2 - x3) - y2 : ℤ) : Fq)⟩ : MontPoint) = montAdd ⟨(x1 : Fq), (y1 : Fq)⟩ ⟨(x2 : Fq), (y2 : Fq)⟩ := by
  have hlam : (lam : Fq) * ((x2 : Fq) - (x1 : Fq)) = (y2 : Fq) - (y1 : Fq) := by
    have hz : ((lam * (x2 - x1) + y1 - y2 - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) : ℤ) : Fq) = 0 := by
      rw [heq1]; push_cast; rfl
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      q_cast_fq, zero_mul, mul_zero, sub_zero, add_zero] at hz ⊢
    linear_combination hz
  have hsub : ((x2 : Fq) - (x1 : Fq)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hlam_eq : (lam : Fq) = ((y2 : Fq) - (y1 : Fq)) / ((x2 : Fq) - (x1 : Fq)) :=
    (eq_div_iff hsub).mpr hlam
  have hx3 : (x3 : Fq) = (lam : Fq) ^ 2 - A_mont - (x1 : Fq) - (x2 : Fq) := by
    have hz : ((lam * lam - x1 - x2 - x3 - (q : ℤ) * (k2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ)) : ℤ) : Fq) = 0 := by
      rw [heq2]; push_cast; rfl
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      q_cast_fq, zero_mul, mul_zero, sub_zero, add_zero] at hz
    change _ = (0 : Fq) at hz
    have hmA : ((montANat : ℕ) : Fq) = A_mont := rfl
    rw [hmA] at hz
    linear_combination -hz
  have hy3 : ((lam * (x2 - x3) - y2 : ℤ) : Fq) = (lam : Fq) * ((x1 : Fq) - (x3 : Fq)) - (y1 : Fq) := by
    push_cast
    linear_combination hlam
  unfold montAdd
  dsimp only
  simp only [← hlam_eq]
  exact congrArg₂ MontPoint.mk hx3 (by rw [hx3] at hy3; exact hy3)

open GF2RnsOps

/-- Drop the redundant high square quotient bit and rule out the high three slope bits
    being set together. The guard costs one multiplication and one assertion. -/
private def squareQuotient (lam : Word 254) (k : Word 254) : Circuit K RnsVal := do
  let t ← andGate lam[253] lam[252]
  Circuit.assertZero (t * lam[251] + 0)
  toRns k

private def squareQuotientCost : Count := ⟨1, 1⟩ + (⟨0, 1⟩ + toRnsCost 254)
private def squareQuotientElab : ℕ := 1 + (0 + toRnsElab 254)

private theorem squareQuotient_cost (lam : Word 254) (k : Word 254) :
    CostIs (squareQuotient lam k) squareQuotientCost :=
  CostIs.bind (andGate_cost _ _) fun t =>
  CostIs.bind (assertEqWire_cost (t * lam[251]) 0) fun _ =>
  toRns_cost _

private theorem squareQuotient_elab (lam : Word 254) (k : Word 254) :
    ElabSpec (squareQuotient lam k) squareQuotientElab :=
  ElabSpec.bind (andGate_elab _ _) fun t =>
  ElabSpec.bind (assertEqWire_elab (t * lam[251]) 0) fun _ =>
  toRns_elab _

private theorem squareQuotient_checked {aff : Prop} {lam : Word 254} {k : Word 254}
    (hl : aff → GF2Core.AffineW lam) (hk : aff → GF2Core.AffineW k) :
    Checked aff (squareQuotient lam k) RnsAffine :=
  Checked.bind (andGate_checked _ _ (fun h => hl h 253 (by decide)) (fun h => hl h 252 (by decide))) fun t ht =>
  Checked.bind (show Checked aff (Circuit.assertZero (t * lam[251] + 0)) (fun _ => True) from
    { rank := fun h _ => ⟨isR1CSRow_mul_add (ht h) (hl h 251 (by decide)) (affine_const 0), trivial⟩
      ir := fun _ => trivial
      output := fun _ _ => trivial }) fun _ _ =>
  toRns_checked hk

private theorem squareQuotient_safe {m : ℕ} {lam : Word 254} {k : Word 254}
    (hl : ReadsW m lam) (hk : ReadsW m k) :
    Safe m (squareQuotient lam k) RnsReads :=
  Safe.bind (andGate_safe _ _ (hl 253 (by decide)) (hl 252 (by decide))) fun m' hm t _ =>
  Safe.bind (assertEqWire_safe m' (t * lam[251]) 0) fun _ hm' _ _ =>
  toRns_safe (hk.mono (le_trans hm hm'))

private theorem guard_arith (a b c : K) (n : ℕ) (hn : n < 2 ^ 251) :
    a*b*c = 0 ↔ n + 2 ^ 251 * c.val + 2 ^ 252 * b.val + 2 ^ 253 * a.val < 7 * 2 ^ 251 := by
  have ha := f2_val_lt a
  have hb := f2_val_lt b
  have hc := f2_val_lt c
  rw [mul_eq_zero, mul_eq_zero, ← ZMod.val_eq_zero a, ← ZMod.val_eq_zero b, ← ZMod.val_eq_zero c]
  omega

private theorem guard_bound_iff (env : Environment K) (lam : Word 254) :
    lam[253].eval env * lam[252].eval env * lam[251].eval env = 0 ↔ wordVal env lam < 7 * 2 ^ 251 := by
  rw [wordVal_pop env lam, wordVal_pop env lam.pop, wordVal_pop env lam.pop.pop]
  have hh1 : lam.pop[252] = lam[252] := Vector.getElem_pop (xs := lam) (i := 252) (by decide)
  have hh2 : lam.pop.pop[251] = lam[251] :=
    (Vector.getElem_pop (xs := lam.pop) (i := 251) (by decide)).trans
      (Vector.getElem_pop (xs := lam) (i := 251) (by decide))
  rw [hh1, hh2]
  exact guard_arith _ _ _ _ (wordVal_lt env lam.pop.pop.pop)

private theorem squareQuotient_sound (env : Environment K) (lam : Word 254) (k : Word 254) :
    soundJudge env (squareQuotient lam k) (fun r =>
      wordVal env lam < 7 * 2 ^ 251 ∧ RnsRepresents env r (wordVal env k)) :=
  soundJudge.bind (andGate_sound env _ _) fun t ht =>
  soundJudge.bind (assertEqWire_sound env (t * lam[251]) 0) fun _ hz =>
  soundJudge.weaken (toRns_sound env pow2W_le_254 k) fun _ hr => by
    change t.eval env * lam[251].eval env = 0 at hz
    rw [ht] at hz
    exact ⟨(guard_bound_iff env lam).mp hz, hr⟩

private theorem guard_complete (env : ProverEnvironment K) (a b c : Wire)
    (h : a.eval env.toEnvironment * b.eval env.toEnvironment * c.eval env.toEnvironment = 0)
    (rest : Circuit K RnsVal) (pr : RnsVal → Prop) (hr : completeJudge env rest pr) :
    completeJudge env (do
      let t ← andGate a b
      Circuit.assertZero (t * c + 0)
      rest) pr :=
  completeJudge.bind (andGate_complete env a b) fun t ht =>
  completeJudge.bind (assertEqWire_complete env (t * c) 0 (by
    change t.eval env.toEnvironment * c.eval env.toEnvironment = 0
    rw [ht]; exact h)) fun _ _ => hr

private theorem slice_eq_of_lt {x y : ℕ} (hx : x < 2^254) (hy : y < 2^254)
    (he : (x : ℤ) ≡ (y : ℤ) [ZMOD (2^254 : ℤ)]) : (x : ℤ) = (y : ℤ) := by
  unfold Int.ModEq at he
  omega

private theorem squareQuotient_complete (env : ProverEnvironment K) (lam : Word 254) (k : Word 254)
    (hlam : wordVal env.toEnvironment lam < q) :
    completeJudge env (squareQuotient lam k) (fun r =>
      RnsRepresents env.toEnvironment r (wordVal env.toEnvironment k)) := by
  have hz := (guard_bound_iff env.toEnvironment lam).mpr
    (lt_trans hlam (by unfold q; decide))
  exact guard_complete env _ _ _ hz _ _ (toRns_complete env pow2W_le_254 k)

set_option exponentiation.threshold 600 in
private theorem square_bound {lam x1 x2 x3 k2 : ℕ}
    (hlam : lam < 7 * 2 ^ 251) (hx1 : x1 < 2 ^ 254) (hx2 : x2 < 2 ^ 254) (hx3 : x3 < 2 ^ 254)
    (hk2 : k2 < 2 ^ 254) :
    2 * |(lam : ℤ) * (lam : ℤ) - (x1 : ℤ) - (x2 : ℤ) - (x3 : ℤ) - (q : ℤ) * (k2 : ℤ) +
      (4 * (q : ℤ) - (montANat : ℤ))| < (rnsLimitTrunc 29 : ℤ) := by
  have hs : lam * lam < (7 * 2 ^ 251) * (7 * 2 ^ 251) := Nat.mul_self_lt_mul_self hlam
  have hs' : (lam : ℤ) * (lam : ℤ) < (7 * 2 ^ 251 : ℤ) * (7 * 2 ^ 251 : ℤ) := by exact_mod_cast hs
  have hs0 := mul_self_nonneg (lam : ℤ)
  have hlim : (8 * 2 ^ 508 : ℤ) < 5 * (rnsLimitTrunc 29 : ℤ) := by
    simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
      List.cons_append, List.nil_append]
    norm_num
  unfold q montANat
  rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_lt]
  omega

set_option exponentiation.threshold 600 in
private theorem square_quotient_lt {lam x1 x2 x3 k2 : ℕ}
    (hlam : lam < q)
    (heq : lam * lam + 4 * q = k2 * q + x3 + x1 + x2 + montANat) : k2 < 2 ^ 254 := by
  have hs := Nat.mul_self_lt_mul_self hlam
  unfold q montANat at heq
  unfold q at hs
  omega


private theorem compact_affine_append {m n : ℕ} {a : Word m} {b : Word n}
    (ha : GF2Core.AffineW a) (hb : GF2Core.AffineW b) : GF2Core.AffineW (a ++ b) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_append_left h]; exact ha i h
  · rw [Vector.getElem_append_right hi (by omega)]; exact hb (i - m) (by omega)

private theorem compact_reads_append {k m n : ℕ} {a : Word m} {b : Word n}
    (ha : ReadsW k a) (hb : ReadsW k b) : ReadsW k (a ++ b) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_append_left h]; exact ha i h
  · rw [Vector.getElem_append_right hi (by omega)]; exact hb (i - m) (by omega)

/-- The signed slope quotient lies strictly between -2^255 and 2^255, so
    retaining the low 256 bits and flipping the last bit applies the smaller bias. -/
private def compactK (k : Word 259) : Word 256 :=
  sliceWord 0 255 k ++ notWord (sliceWord 255 1 k)

private theorem compactK_affine {k : Word 259} (h : GF2Core.AffineW k) :
    GF2Core.AffineW (compactK k) :=
  compact_affine_append (affine_sliceWord 0 255 h) (affine_notWord (affine_sliceWord 255 1 h))

private theorem compactK_reads {n : ℕ} {k : Word 259} (h : ReadsW n k) :
    ReadsW n (compactK k) :=
  compact_reads_append (reads_sliceWord 0 255 h) (reads_notWord (reads_sliceWord 255 1 h))

private theorem compactK_arith {x l h h' : ℕ} (hl : l < 2 ^ 255) (hc : h' + h + 1 = 2 ^ 1)
    (hm : ((l + 2^255*h : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (2 ^ 256 : ℤ)])
    (hx : |(x : ℤ) - (qOff : ℤ)| < 2 ^ 255) :
    ((l + 2^255*h' : ℕ) : ℤ) = (x : ℤ) - (qOff : ℤ) + 2 ^ 255 := by
  unfold qOff at *
  unfold Int.ModEq at hm
  rw [abs_lt] at hx
  omega

private theorem compactK_val (env : Environment K) (k : Word 259)
    (hx : |(wordVal env k : ℤ) - (qOff : ℤ)| < 2 ^ 255) :
    (wordVal env (compactK k) : ℤ) = (wordVal env k : ℤ) - (qOff : ℤ) + 2 ^ 255 := by
  have hs : (sliceWord 0 255 k ++ sliceWord 255 1 k : Word 256) = sliceWord 0 256 k := by
    ext i hi
    by_cases h : i < 255
    · rw [Vector.getElem_append_left h]; simp [sliceWord, show i < 259 by omega]
    · rw [Vector.getElem_append_right hi (by omega)]
      have he : i = 255 := by omega
      subst i
      simp [sliceWord]
  have hm := wordVal_sliceWord_zero env 256 k (by decide)
  rw [← hs, wordVal_append] at hm
  unfold compactK
  rw [wordVal_append]
  exact compactK_arith (wordVal_lt env _) (wordVal_notWord env _) hm hx

set_option exponentiation.threshold 600 in
private theorem tight_chord_bound {lam x1 x2 y2 pL pX2 pX3 pY2 k1Off : ℕ}
    (hlam : lam < 2 ^ 254) (hx1 : x1 < 2 ^ 254) (hx2 : x2 < 2 ^ 254) (hy2 : y2 < 2 ^ 254)
    (hpL : pL < 7 * 2 ^ 251) (hpX2 : pX2 < 2 ^ 254) (hpX3 : pX3 < 2 ^ 254) (hpY2 : pY2 < 2 ^ 254)
    (hk1 : k1Off < 2 ^ 256) :
    2 * |(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + (pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) -
      ((pY2 : ℤ) + (y2 : ℤ)) - (q : ℤ) * (k1Off : ℤ) + (2 ^ 255 : ℤ) * (q : ℤ)| <
        (rnsLimitTrunc 31 : ℤ) := by
  have hx₁ := prod_range hlam hx1
  have hx₂ := prod_range hlam hx2
  have hp₂ := prod_range hpL hpX2
  have hp₃ := prod_range hpL hpX3
  have hlim : (68 * 2 ^ 508 : ℤ) < 10 * (rnsLimitTrunc 31 : ℤ) := by
    simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
      List.cons_append, List.nil_append]
    norm_num
  unfold q
  rw [mul_sub, mul_sub, ← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_lt, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
  omega

set_option exponentiation.threshold 600 in
private theorem compactK_fit {lam x1 x2 y1 y2 k1 q1 : ℕ}
    (hlam : lam < q) (hx1 : x1 < q) (hx2 : x2 < q) (hy1 : y1 < q) (hy2 : y2 < q)
    (hq1 : |(q1 : ℤ) - (qOff : ℤ)| ≤ q)
    (heq : (lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) +
      ((y1 : ℤ) + ((q1 : ℤ) - (qOff : ℤ)) * (q : ℤ)) - (y2 : ℤ) -
      (q : ℤ) * (k1 : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) :
    |(k1 : ℤ) - (qOff : ℤ)| < 2 ^ 255 := by
  have hx₁ := prod_range hlam hx1
  have hx₂ := prod_range hlam hx2
  rw [mul_sub] at heq
  rw [abs_le] at hq1
  rw [abs_lt]
  unfold q qOff at *
  omega


/-! ## Fused State `MontRnsStateF` (eliminates `rnsMulSubOpt` on all 17 steps!) -/

structure MontRnsStateLast where
  x       : Word 254
  xRns    : RnsVal
  prevLam : RnsVal
  prevDx2 : RnsVal
  prevY2  : RnsVal
  yWit    : Word 254
  kS      : Word 255

def MontRnsStateLast.Affine (st : MontRnsStateLast) : Prop :=
  GF2Core.AffineW st.x ∧ RnsAffine st.xRns ∧ RnsAffine st.prevLam ∧
  RnsAffine st.prevDx2 ∧ RnsAffine st.prevY2 ∧
  GF2Core.AffineW st.yWit ∧ GF2Core.AffineW st.kS

def MontRnsStateLast.Reads (m : ℕ) (st : MontRnsStateLast) : Prop :=
  ReadsW m st.x ∧ RnsReads m st.xRns ∧ RnsReads m st.prevLam ∧
  RnsReads m st.prevDx2 ∧ RnsReads m st.prevY2 ∧
  ReadsW m st.yWit ∧ ReadsW m st.kS

def MontRnsStateLast.SoundInvF (env : Environment K) (P : MontPoint) (st : MontRnsStateLast) : Prop :=
  ∃ (pL pX2 pX3 pY2 : ℕ),
    pL < 7 * 2 ^ 251 ∧ pX2 < 2 ^ 254 ∧ pX3 < 2 ^ 254 ∧ pY2 < 2 ^ 254 ∧
    RnsRepresents env st.xRns (wordVal env st.x : ℤ) ∧
    RnsRepresents env st.prevLam (pL : ℤ) ∧
    RnsRepresents env st.prevDx2 ((pX2 : ℤ) - (pX3 : ℤ)) ∧
    SignedResidues.Represents env st.prevY2 (pY2 : ℤ) ∧
    (⟨(wordVal env st.x : Fq), (((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ) : ℤ) : Fq)⟩ : MontPoint) = P

def MontRnsStateLast.CompleteInvF (env : Environment K) (_step : ℕ) (P : MontPoint) (st : MontRnsStateLast) : Prop :=
  wordVal env st.x < q ∧
  wordVal env st.yWit < q ∧
  ∃ (pL pX2 pX3 pY2 : ℕ),
    pL < 2 ^ 254 ∧ pX2 < 2 ^ 254 ∧ pX3 < 2 ^ 254 ∧ pY2 < 2 ^ 254 ∧
    RnsRepresents env st.xRns (wordVal env st.x : ℤ) ∧
    RnsRepresents env st.prevLam (pL : ℤ) ∧
    RnsRepresents env st.prevDx2 ((pX2 : ℤ) - (pX3 : ℤ)) ∧
    SignedResidues.Represents env st.prevY2 (pY2 : ℤ) ∧
    (pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ) =
      (wordVal env st.yWit : ℤ) + ((wordVal env st.kS : ℤ) - (2 ^ 254 : ℤ)) * (q : ℤ) ∧
    (⟨(wordVal env st.x : Fq), (wordVal env st.yWit : Fq)⟩ : MontPoint) = P

structure MontRnsStateF where
  x       : Word 254
  xRns    : RnsVal
  prevLam : RnsVal
  prevDx2 : RnsVal
  prevY2  : RnsVal
  history : History

def MontRnsStateF.Affine (st : MontRnsStateF) : Prop :=
  GF2Core.AffineW st.x ∧ RnsAffine st.xRns ∧ RnsAffine st.prevLam ∧
  RnsAffine st.prevDx2 ∧ RnsAffine st.prevY2

def MontRnsStateF.Reads (m : ℕ) (st : MontRnsStateF) : Prop :=
  ReadsW m st.x ∧ RnsReads m st.xRns ∧ RnsReads m st.prevLam ∧
  RnsReads m st.prevDx2 ∧ RnsReads m st.prevY2 ∧
  st.history.Reads m

def MontRnsStateF.SoundInvF (env : Environment K) (P : MontPoint) (st : MontRnsStateF) : Prop :=
  ∃ (pL pX2 pX3 pY2 : ℕ),
    pL < 7 * 2 ^ 251 ∧ pX2 < 2 ^ 254 ∧ pX3 < 2 ^ 254 ∧ pY2 < 2 ^ 254 ∧
    RnsRepresents env st.xRns (wordVal env st.x : ℤ) ∧
    RnsRepresents env st.prevLam (pL : ℤ) ∧
    RnsRepresents env st.prevDx2 ((pX2 : ℤ) - (pX3 : ℤ)) ∧
    SignedResidues.Represents env st.prevY2 (pY2 : ℤ) ∧
    (⟨(wordVal env st.x : Fq), (((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ) : ℤ) : Fq)⟩ : MontPoint) = P

def MontRnsStateF.CompleteInvF (env : Environment K) (step : ℕ) (P : MontPoint) (st : MontRnsStateF) : Prop :=
  wordVal env st.x < q ∧
  (st.history.eval st.x env).1 < q ∧
  |(((st.history.eval st.x env).2 : ℤ) - (qOff : ℤ))| ≤ (step : ℤ) * (q : ℤ) ∧
  ∃ (pL pX2 pX3 pY2 : ℕ),
    pL < 2 ^ 254 ∧ pX2 < 2 ^ 254 ∧ pX3 < 2 ^ 254 ∧ pY2 < 2 ^ 254 ∧
    RnsRepresents env st.xRns (wordVal env st.x : ℤ) ∧
    RnsRepresents env st.prevLam (pL : ℤ) ∧
    RnsRepresents env st.prevDx2 ((pX2 : ℤ) - (pX3 : ℤ)) ∧
    SignedResidues.Represents env st.prevY2 (pY2 : ℤ) ∧
    (pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ) =
      ((st.history.eval st.x env).1 : ℤ) + (((st.history.eval st.x env).2 : ℤ) - (qOff : ℤ)) * (q : ℤ) ∧
    (⟨(wordVal env st.x : Fq), ((st.history.eval st.x env).1 : Fq)⟩ : MontPoint) = P ∧
    wordVal env st.history.lam < q ∧ wordVal env st.history.x2 < q ∧
    wordVal env st.history.v < q ∧ wordVal env st.history.negV < q

/-! ## `montAddStepXYF` (NO `rnsMulSubOpt` — −1,021 A / −1,021 C per step!) -/

def montAddStepXYF (x1 : Word 254) (x1Rns : RnsVal) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) (lam : Word 254) (lamRns : RnsVal) :
    Circuit K MontRnsStateF := do
  let (x3, k2) ← witnessPair508 (montX3IR508 lam x1 x2)
  let x3Rns ← toRns x3
  let k2Rns ← squareQuotient lam k2
  rnsAssertQuadLinZeroP2 (pw := 29) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [x1Rns, x2Rns, x3Rns] k2Rns q (4 * (q : ℤ) - (montANat : ℤ))
  let dx2 ← rnsSub x2Rns x3Rns
  pure ⟨x3, x3Rns, lamRns, dx2, y2Rns, ⟨lam, x2, sign, v, negV⟩⟩

def montAddStepXYFCost : Count :=
  ⟨508, 0⟩ + toRnsCost 254 + squareQuotientCost +
  rnsAssertQuadLinZeroP2Cost 29 .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)) +
  rnsSubCost

def montAddStepXYFElab : ℕ :=
  508 + toRnsElab 254 + squareQuotientElab +
  rnsAssertQuadLinZeroP2Elab 29 .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)) +
  rnsSubElab

theorem montAddStepXYF_cost (x1 : Word 254) (x1Rns : RnsVal) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) (lam : Word 254) (lamRns : RnsVal) :
    CostIs (montAddStepXYF x1 x1Rns x2 sign v negV x2Rns y2Rns lam lamRns) montAddStepXYFCost :=
  costIs_eq
    (CostIs.bind (witnessPair508_cost _) fun xk2 =>
     CostIs.bind (toRns_cost xk2.1) fun x3Rns =>
     CostIs.bind (squareQuotient_cost lam xk2.2) fun k2Rns =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 29 .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)))
       (rnsAssertQuadLinZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [x1Rns, x2Rns, x3Rns] k2Rns q (4 * (q : ℤ) - (montANat : ℤ))) rfl) fun _ =>
     CostIs.bind (rnsSub_cost x2Rns x3Rns) fun _ =>
     CostIs.pure _)
    (by simp only [montAddStepXYFCost, count_add_zero, count_add_assoc])

theorem montAddStepXYF_elab (x1 : Word 254) (x1Rns : RnsVal) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) (lam : Word 254) (lamRns : RnsVal) :
    ElabSpec (montAddStepXYF x1 x1Rns x2 sign v negV x2Rns y2Rns lam lamRns) montAddStepXYFElab :=
  ElabSpec.eq
    (ElabSpec.bind (witnessPair508_elab _) fun xk2 =>
     ElabSpec.bind (toRns_elab xk2.1) fun x3Rns =>
     ElabSpec.bind (squareQuotient_elab lam xk2.2) fun k2Rns =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 29 .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)))
       (rnsAssertQuadLinZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [x1Rns, x2Rns, x3Rns] k2Rns q (4 * (q : ℤ) - (montANat : ℤ))) rfl) fun _ =>
     ElabSpec.bind (rnsSub_elab x2Rns x3Rns) fun _ =>
     ElabSpec.pure _)
    (by simp only [montAddStepXYFElab, Nat.add_zero, Nat.add_assoc])

theorem montAddStepXYF_checked {aff : Prop} (x1 : Word 254) (x1Rns : RnsVal) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) (lam : Word 254) (lamRns : RnsVal)
    (hx1r : aff → RnsAffine x1Rns) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns)
    (hlam : aff → GF2Core.AffineW lam) (hlamr : aff → RnsAffine lamRns) :
    Checked aff (montAddStepXYF x1 x1Rns x2 sign v negV x2Rns y2Rns lam lamRns) MontRnsStateF.Affine :=
  Checked.bind (witnessPair508_checked _ (isIR_montX3IR508 lam x1 x2)) fun xk2 hxk2 =>
  Checked.bind (toRns_checked (fun h => (hxk2 h).1)) fun x3Rns hx3r =>
  Checked.bind (squareQuotient_checked hlam (fun h => (hxk2 h).2)) fun k2Rns hk2r =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [x1Rns, x2Rns, x3Rns] k2Rns q _
    hlamr (fun _ _ hx => nomatch hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hx1r h
      · exact hx2r h
      · exact hx3r h)
    hk2r) fun _ _ =>
  Checked.bind (rnsSub_checked hx2r hx3r) fun dx2 hdx2 =>
  Checked.pure _ fun h => ⟨(hxk2 h).1, hx3r h, hlamr h, hdx2 h, hy2r h⟩

theorem montAddStepXYF_safe {m : ℕ} (x1 : Word 254) (x1Rns : RnsVal) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) (lam : Word 254) (lamRns : RnsVal)
    (hx1 : ReadsW m x1) (hx1r : RnsReads m x1Rns) (hx2 : ReadsW m x2)
    (hs : Reads m sign) (hv : ReadsW m v) (hnegV : ReadsW m negV)
    (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns)
    (hlam : ReadsW m lam) (hlamr : RnsReads m lamRns) :
    Safe m (montAddStepXYF x1 x1Rns x2 sign v negV x2Rns y2Rns lam lamRns) (fun k st' => st'.Reads k) :=
  Safe.bind (witnessPair508_safe _ (fun k hk env env' h =>
    eval_montX3IR508_congr lam x1 x2 (fun i hi => (hlam i hi).mono hk env env' h) (fun i hi => (hx1 i hi).mono hk env env' h) (fun i hi => (hx2 i hi).mono hk env env' h)))
    fun _ hm1 xk2 hxk2 =>
  Safe.bind (toRns_safe hxk2.1) fun _ hm2 x3Rns hx3r =>
  Safe.bind (squareQuotient_safe (hlam.mono (le_trans hm1 hm2)) (hxk2.2.mono hm2)) fun _ hm3 k2Rns hk2r =>
  have h13 := le_trans hm1 (le_trans hm2 hm3)
  Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 29) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [x1Rns, x2Rns, x3Rns] k2Rns q _
    (rnsReads_mono h13 hlamr) (fun _ hx => nomatch hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact rnsReads_mono h13 hx1r
      · exact rnsReads_mono h13 hx2r
      · exact rnsReads_mono hm3 hx3r)
    hk2r) fun _ hm4 _ _ =>
  have h14 := le_trans h13 hm4
  Safe.bind (rnsSub_safe (rnsReads_mono h14 hx2r) (rnsReads_mono (le_trans hm3 hm4) hx3r)) fun _ hm5 dx2 hdx2 =>
  have h15 := le_trans h14 hm5
  Safe.pure _ fun _ hkm =>
    have h := le_trans h15 hkm
    ⟨hxk2.1.mono (le_trans (le_trans hm2 hm3) (le_trans (le_trans hm4 hm5) hkm)),
     rnsReads_mono (le_trans hm3 (le_trans (le_trans hm4 hm5) hkm)) hx3r,
     rnsReads_mono h hlamr, rnsReads_mono hkm hdx2, rnsReads_mono h hy2r,
     hlam.mono h, hx2.mono h, hs.mono h, hv.mono h, hnegV.mono h⟩

set_option maxHeartbeats 600000 in
theorem montAddStepXYF_sound (env : Environment K)
    (P : MontPoint) (x1 : Word 254) (x1Rns : RnsVal) (x2 y2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) (lam : Word 254) (lamRns : RnsVal) (Y : ℤ) (k1Off : ℕ)
    (hx1R : RnsRepresents env x1Rns (wordVal env x1))
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : SignedResidues.Represents env y2Rns (wordVal env y2))
    (hlamr : RnsRepresents env lamRns (wordVal env lam))
    (hP : (⟨(wordVal env x1 : Fq), (Y : Fq)⟩ : MontPoint) = P)
    (hne : P.u ≠ (wordVal env x2 : Fq))
    (heq1 : (wordVal env lam : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env x1 : ℤ)) +
      Y - (wordVal env y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) :
    soundJudge env (montAddStepXYF x1 x1Rns x2 sign v negV x2Rns y2Rns lam lamRns) (fun st' =>
      st'.SoundInvF env (montAdd P ⟨(wordVal env x2 : Fq), (wordVal env y2 : Fq)⟩)) := by
  unfold montAddStepXYF
  refine soundJudge.bind (witnessPair508_sound env _) fun xk2 _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254 xk2.1) fun x3Rns hx3r => ?_
  refine soundJudge.bind (squareQuotient_sound env lam xk2.2) fun k2Rns ⟨hlamBound, hk2r⟩ => ?_
  have habs2 : 2 * |((wordVal env lam : ℤ) * (wordVal env lam : ℤ)) +
      ([] : List ℤ).sum - ([(wordVal env x1 : ℤ), (wordVal env x2 : ℤ), (wordVal env xk2.1 : ℤ)] : List ℤ).sum -
      (q : ℤ) * (wordVal env xk2.2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ))| < (rnsLimitTrunc 29 : ℤ) := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have hre : (wordVal env lam : ℤ) * (wordVal env lam : ℤ) -
        ((wordVal env x1 : ℤ) + ((wordVal env x2 : ℤ) + (wordVal env xk2.1 : ℤ))) -
        (q : ℤ) * (wordVal env xk2.2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ)) =
        (wordVal env lam : ℤ) * (wordVal env lam : ℤ) - (wordVal env x1 : ℤ) -
        (wordVal env x2 : ℤ) - (wordVal env xk2.1 : ℤ) - (q : ℤ) * (wordVal env xk2.2 : ℤ) +
        (4 * (q : ℤ) - (montANat : ℤ)) := by ring
    rw [hre]
    have h0 := square_bound hlamBound (wordVal_lt env x1)
      (wordVal_lt env x2) (wordVal_lt env xk2.1) (wordVal_lt env xk2.2)
    exact h0
  refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 29) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [x1Rns, x2Rns, x3Rns] k2Rns
    q (4 * (q : ℤ) - (montANat : ℤ))
    ((wordVal env lam : ℤ) * (wordVal env lam : ℤ))
    (wordVal env xk2.2 : ℤ) [] [(wordVal env x1 : ℤ), (wordVal env x2 : ℤ), (wordVal env xk2.1 : ℤ)]
    ⟨_, hlamr, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hx1R (List.Forall₂.cons hx2r (List.Forall₂.cons hx3r List.Forall₂.nil)))
    hk2r habs2) fun _ heq2 => ?_
  refine soundJudge.bind (rnsSub_sound env hx2r hx3r) fun dx2 hdx2 => ?_
  refine soundJudge.pure _ ?_
  refine ⟨wordVal env lam, wordVal env x2, wordVal env xk2.1, wordVal env y2,
    hlamBound, wordVal_lt env x2, wordVal_lt env xk2.1, wordVal_lt env y2,
    hx3r, hlamr, hdx2, hy2r, ?_⟩
  rw [← hP] at hne ⊢
  simp only [List.sum_cons, List.sum_nil, add_zero] at heq2
  have heq2' : (wordVal env lam : ℤ) * (wordVal env lam : ℤ) - (wordVal env x1 : ℤ) -
      (wordVal env x2 : ℤ) - (wordVal env xk2.1 : ℤ) - (q : ℤ) * (wordVal env xk2.2 : ℤ) +
      (4 * (q : ℤ) - (montANat : ℤ)) = 0 := by
    rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub] at heq2; exact heq2
  have hM := montAdd_algebra_Z (Y1 := Y)
    (Y2 := (wordVal env lam : ℤ) * ((wordVal env x1 : ℤ) - (wordVal env xk2.1 : ℤ)) - Y)
    hne heq1 heq2' rfl
  have hy_eq : (((wordVal env lam : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env xk2.1 : ℤ)) - (wordVal env y2 : ℤ) : ℤ) : Fq) =
      (((wordVal env lam : ℤ) * ((wordVal env x1 : ℤ) - (wordVal env xk2.1 : ℤ)) - Y : ℤ) : Fq) := by
    have hz : (((wordVal env lam : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env x1 : ℤ)) + Y - (wordVal env y2 : ℤ) -
        (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) : ℤ) : Fq) = 0 := by
      rw [heq1]; exact Int.cast_zero
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, q_cast_fq,
      zero_mul, mul_zero, sub_zero, add_zero] at hz ⊢
    linear_combination hz
  rw [← hM]; congr 1

set_option maxHeartbeats 400000 in
theorem montAddStepXYF_complete (env : ProverEnvironment K)
    (P : MontPoint) (x1 : Word 254) (x1Rns : RnsVal) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) (lam : Word 254) (lamRns : RnsVal) (Y : ℤ) (k1Off : ℕ)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hv : wordVal env.toEnvironment v < q)
    (hnegV : wordVal env.toEnvironment negV < q)
    (hlamLt : wordVal env.toEnvironment lam < q)
    (hx1R : RnsRepresents env.toEnvironment x1Rns (wordVal env.toEnvironment x1))
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : SignedResidues.Represents env.toEnvironment y2Rns
      (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ)))
    (hlamr : RnsRepresents env.toEnvironment lamRns (wordVal env.toEnvironment lam))
    (hP : (⟨(wordVal env.toEnvironment x1 : Fq), (Y : Fq)⟩ : MontPoint) = P)
    (hne : P.u ≠ (wordVal env.toEnvironment x2 : Fq))
    (heq1 : (wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment x1 : ℤ)) +
      Y - (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ)) -
      (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) :
    completeJudge env (montAddStepXYF x1 x1Rns x2 sign v negV x2Rns y2Rns lam lamRns) (fun st' =>
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
      st'.CompleteInvF env.toEnvironment 1 (montAdd P ⟨(wordVal env.toEnvironment x2 : Fq), (vy2 : Fq)⟩)) := by
  set vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
  have hvy2_lt : vy2 < q := by dsimp only [vy2]; split_ifs; exact hnegV; exact hv
  unfold montAddStepXYF
  have hx3_spec := montX3Raw_spec hlamLt hx1 hx2
  have hx3eval : (montX3IR508 lam x1 x2).eval env =
      pairBitsVec508
        (montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).1
        (montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).2 := by
    rw [eval_montX3IR508]; simp only [montX3Value508, montX3Raw]
  rcases hx3raw : montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2) with ⟨vx3, vk2⟩
  rw [hx3raw] at hx3_spec
  simp only [montX3Value508, hx3raw] at hx3eval
  dsimp only at hx3_spec
  have hq254 : q < 2 ^ 254 := by unfold q; norm_num
  have hx3_lt254 : vx3 < 2 ^ 254 := lt_trans hx3_spec.1 hq254
  have hk2_lt254 : vk2 < 2 ^ 254 :=
    square_quotient_lt (x1 := wordVal env.toEnvironment x1) (x2 := wordVal env.toEnvironment x2)
      (x3 := vx3) hlamLt hx3_spec.2.2
  have hx3eval' : (montX3IR508 lam x1 x2).eval env = pairBitsVec508 vx3 vk2 := hx3eval
  refine completeJudge.bind (witnessPair508_complete env (montX3IR508 lam x1 x2) hx3_lt254 hk2_lt254
    hx3eval') fun xk2 ⟨hx3_val, hk2_val⟩ => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_254 xk2.1) fun x3Rns hx3r => ?_
  refine completeJudge.bind (squareQuotient_complete env lam xk2.2 hlamLt) fun k2Rns hk2r => ?_
  refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 29) (by decide) (by simp [pow2W])
    (.sqr lamRns) [] [x1Rns, x2Rns, x3Rns] k2Rns q (4 * (q : ℤ) - (montANat : ℤ))
    ((wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ))
    (wordVal env.toEnvironment xk2.2 : ℤ) []
    [(wordVal env.toEnvironment x1 : ℤ), (wordVal env.toEnvironment x2 : ℤ), (wordVal env.toEnvironment xk2.1 : ℤ)]
    ⟨_, hlamr, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hx1R (List.Forall₂.cons hx2r (List.Forall₂.cons hx3r List.Forall₂.nil)))
    hk2r (by simp only [List.sum_cons, List.sum_nil, add_zero]; rw [hx3_val, hk2_val]; ring_nf at hx3_spec ⊢; linarith [hx3_spec.2.2])) fun _ _ => ?_
  refine completeJudge.bind (rnsSub_complete env hx2r hx3r) fun dx2 hdx2 => ?_
  have hqOff_lo : 2 * q ≤ qOff := by unfold qOff q; norm_num
  have hqOff_hi : qOff + 2 * q < 2 ^ 259 := by unfold qOff q; norm_num
  have hy3_spec := montY3DeferredRaw_spec hlamLt hx2 hx3_spec.1 hvy2_lt hqOff_lo hqOff_hi
  rcases hy3raw : montY3DeferredRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x2) vx3 vy2 qOff with ⟨vy3, vqn⟩
  rw [hy3raw] at hy3_spec
  dsimp only at hy3_spec
  let hist : History := ⟨lam, x2, sign, v, negV⟩
  have heval : hist.eval xk2.1 env.toEnvironment = (vy3, vqn) := by
    simp only [hist, History.eval]; rw [hx3_val]; exact hy3raw
  have hvy3_eq := congrArg Prod.fst heval
  have hqn_eq := congrArg Prod.snd heval
  dsimp only at hvy3_eq hqn_eq
  refine completeJudge.pure _ ?_
  change MontRnsStateF.CompleteInvF _ _ _
    ⟨xk2.1, x3Rns, lamRns, dx2, y2Rns, hist⟩
  simp only [MontRnsStateF.CompleteInvF]
  have hvy2_int : (vy2 : ℤ) = if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ) := by
    dsimp only [vy2]; split_ifs <;> rfl
  refine ⟨by rw [hx3_val]; exact hx3_spec.1, by rw [hvy3_eq]; exact hy3_spec.1, ?_,
    wordVal env.toEnvironment lam, wordVal env.toEnvironment x2, wordVal env.toEnvironment xk2.1, vy2,
    lt_trans hlamLt hq254, lt_trans hx2 hq254, by rw [hx3_val]; exact hx3_lt254, lt_trans hvy2_lt hq254,
    hx3r, hlamr, hdx2, by rw [hvy2_int]; exact hy2r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hqn_eq]
    have h := hy3_spec.2.2.2
    simp only [sub_self, abs_zero, zero_add, Nat.cast_one, one_mul] at h ⊢
    exact h
  · rw [hvy3_eq, hqn_eq, hx3_val]
    have h := hy3_spec.2.2.1
    simp only [sub_self, zero_mul, add_zero] at h
    exact h.symm
  · have heq1' : (wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment x1 : ℤ)) +
        Y - (vy2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0 := by
      rw [hvy2_int]; exact heq1
    have hneX : (wordVal env.toEnvironment x1 : Fq) ≠ (wordVal env.toEnvironment x2 : Fq) := by
      cases hP; exact hne
    have h2z : ((wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q : ℕ) : ℤ) =
        ((vk2 * q + vx3 + wordVal env.toEnvironment x1 + wordVal env.toEnvironment x2 + montANat : ℕ) : ℤ) :=
      congrArg Nat.cast hx3_spec.2.2
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h2z
    have h2' : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
        (wordVal env.toEnvironment x1 : ℤ) - (wordVal env.toEnvironment x2 : ℤ) -
        (wordVal env.toEnvironment xk2.1 : ℤ) - (q : ℤ) * (wordVal env.toEnvironment xk2.2 : ℤ) +
        (4 * (q : ℤ) - (montANat : ℤ)) = 0 := by
      rw [hx3_val, hk2_val]; simp only [q, Nat.cast_ofNat]; linarith [h2z]
    have hM := montAdd_algebra_Z (x1 := wordVal env.toEnvironment x1)
      (x2 := wordVal env.toEnvironment x2) (x3 := wordVal env.toEnvironment xk2.1)
      (lam := wordVal env.toEnvironment lam) (y2 := vy2)
      (k1Off := k1Off) (k2 := wordVal env.toEnvironment xk2.2)
      (Y1 := Y)
      (Y2 := (wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x1 : ℤ) - (wordVal env.toEnvironment xk2.1 : ℤ)) - Y)
      hneX heq1' h2' rfl
    have hyeq_old := y3_shift_fq (x3 := wordVal env.toEnvironment xk2.1) heq1'
    have hyeq : (((wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment xk2.1 : ℤ)) - (vy2 : ℤ) : ℤ) : Fq) =
        ((hist.eval xk2.1 env.toEnvironment).1 : Fq) := by
      have hz := hy3_spec.2.2.1
      simp only [sub_self, zero_mul, add_zero] at hz
      rw [← hvy3_eq, ← hqn_eq, ← hx3_val] at hz
      have hcast := congrArg (Int.cast (R := Fq)) hz
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, q_cast_fq, mul_zero, add_zero] at hcast
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      exact hcast.symm
    rw [hP] at hM
    have hYeq' : ((hist.eval xk2.1 env.toEnvironment).1 : Fq) =
        (((wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x1 : ℤ) - (wordVal env.toEnvironment xk2.1 : ℤ)) - Y : ℤ) : Fq) :=
      hyeq.symm.trans hyeq_old
    have hpt : (⟨(wordVal env.toEnvironment xk2.1 : Fq), ((hist.eval xk2.1 env.toEnvironment).1 : Fq)⟩ : MontPoint) =
        ⟨(wordVal env.toEnvironment xk2.1 : Fq), (((wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x1 : ℤ) - (wordVal env.toEnvironment xk2.1 : ℤ)) - Y : ℤ) : Fq)⟩ :=
      congrArg (MontPoint.mk (wordVal env.toEnvironment xk2.1 : Fq)) hYeq'
    exact hpt.trans hM
  · exact hlamLt
  · exact hx2
  · exact hv
  · exact hnegV

/-! ## `montAddStepLamSignedPreF` (uses `rnsAssertQuadLinZero2S`!) -/


private theorem cancelBoth (a b c d e : ℤ) :
    a - ((b + (SignedResidues.B : ℤ)) + (c + (SignedResidues.B : ℤ))) - d +
      (e + 2 * (SignedResidues.B : ℤ)) = a - (b + c) - d + e := by ring

private theorem cancelLast (a b c d e : ℤ) :
    a - (b + (SignedResidues.B : ℤ) + c) - d +
      (e + (SignedResidues.B : ℤ)) = a - (b + c) - d + e := by ring

def montAddStepLamSignedPreF (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) : Circuit K (Word 254 × RnsVal) := do
  let dx1 ← rnsSub x2Rns st.xRns
  let (lam, k1Comp) ← witnessPair510 (historySlopeIR st.x st.history x2 sign v negV)
  let lamRns ← toRns lam
  let k1Rns ← toRns k1Comp
  rnsAssertQuadLinZero2S lamRns dx1 st.prevLam st.prevDx2 st.prevY2 y2Rns k1Rns q ((2 ^ 255 : ℤ) * (q : ℤ) + 2 * SignedResidues.B)
  pure (lam, lamRns)

def montAddStepLamPreFCost : Count :=
  rnsSubCost + ⟨510, 0⟩ + toRnsCost 254 + toRnsCost 256 +
  rnsAssertQuadLinZero2SCost q ((2 ^ 255 : ℤ) * (q : ℤ) + 2 * SignedResidues.B)

def montAddStepLamPreFElab : ℕ :=
  rnsSubElab + 510 + toRnsElab 254 + toRnsElab 256 +
  rnsAssertQuadLinZero2SElab q ((2 ^ 255 : ℤ) * (q : ℤ) + 2 * SignedResidues.B)

theorem montAddStepLamSignedPreF_cost (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    CostIs (montAddStepLamSignedPreF st x2 sign v negV x2Rns y2Rns) montAddStepLamPreFCost :=
  costIs_eq
    (CostIs.bind (rnsSub_cost x2Rns st.xRns) fun _ =>
     CostIs.bind (witnessPair510_cost _) fun lk1 =>
     CostIs.bind (toRns_cost lk1.1) fun _ =>
     CostIs.bind (toRns_cost lk1.2) fun _ =>
     CostIs.bind (rnsAssertQuadLinZero2S_cost _ _ _ _ _ _ _ q ((2 ^ 255 : ℤ) * (q : ℤ) + 2 * SignedResidues.B)) fun _ =>
     CostIs.pure _)
    (by simp only [montAddStepLamPreFCost, count_add_zero, count_add_assoc])

theorem montAddStepLamSignedPreF_elab (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    ElabSpec (montAddStepLamSignedPreF st x2 sign v negV x2Rns y2Rns) montAddStepLamPreFElab :=
  ElabSpec.eq
    (ElabSpec.bind (rnsSub_elab x2Rns st.xRns) fun _ =>
     ElabSpec.bind (witnessPair510_elab _) fun lk1 =>
     ElabSpec.bind (toRns_elab lk1.1) fun _ =>
     ElabSpec.bind (toRns_elab lk1.2) fun _ =>
     ElabSpec.bind (rnsAssertQuadLinZero2S_elab _ _ _ _ _ _ _ q ((2 ^ 255 : ℤ) * (q : ℤ) + 2 * SignedResidues.B)) fun _ =>
     ElabSpec.pure _)
    (by simp only [montAddStepLamPreFElab, Nat.add_zero, Nat.add_assoc])

theorem montAddStepLamSignedPreF_checked {aff : Prop} (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepLamSignedPreF st x2 sign v negV x2Rns y2Rns)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (rnsSub_checked hx2r (fun h => (hst h).2.1)) fun dx1 hdx1 =>
  Checked.bind (witnessPair510_checked _ (isIR_historySlopeIR st.x st.history x2 sign v negV)) fun lk1 hlk1 =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).1)) fun lamRns hlamr =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).2)) fun k1Rns hk1r =>
  Checked.bind (rnsAssertQuadLinZero2S_checked lamRns dx1 st.prevLam st.prevDx2 st.prevY2 y2Rns k1Rns q _
    hlamr hdx1 (fun h => (hst h).2.2.1) (fun h => (hst h).2.2.2.1) (fun h => (hst h).2.2.2.2) hy2r hk1r) fun _ _ =>
  Checked.pure _ fun h => ⟨(hlk1 h).1, hlamr h⟩

theorem montAddStepLamSignedPreF_safe {m : ℕ} (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hs : Reads m sign) (hv : ReadsW m v) (hnegV : ReadsW m negV)
    (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns) :
    Safe m (montAddStepLamSignedPreF st x2 sign v negV x2Rns y2Rns)
      (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) :=
  Safe.bind (rnsSub_safe hx2r hst.2.1) fun _ hm1 dx1 hdx1 =>
  Safe.bind (witnessPair510_safe _ (fun k hk env env' h => eval_historySlopeIR_congr st.x st.history x2 sign v negV
      (fun i hi => (hst.1 i hi).mono (le_trans hm1 hk) env env' h)
      (st.history.eval_congr st.x (hst.2.2.2.2.2.mono (le_trans hm1 hk))
        (hst.1.mono (le_trans hm1 hk)) env env' h)
      (fun i hi => (hx2 i hi).mono (le_trans hm1 hk) env env' h)
      (hs.mono (le_trans hm1 hk) env env' h)
      (fun i hi => (hv i hi).mono (le_trans hm1 hk) env env' h)
      (fun i hi => (hnegV i hi).mono (le_trans hm1 hk) env env' h))) fun _ hm2 lk1 hlk1 =>
  Safe.bind (toRns_safe hlk1.1) fun _ hm3 lamRns hlamr =>
  Safe.bind (toRns_safe (hlk1.2.mono hm3)) fun _ hm4 k1Rns hk1r =>
  have h14 := le_trans hm1 (le_trans hm2 (le_trans hm3 hm4))
  Safe.bind (rnsAssertQuadLinZero2S_safe lamRns dx1 st.prevLam st.prevDx2 st.prevY2 y2Rns k1Rns q _
    (rnsReads_mono hm4 hlamr) (rnsReads_mono (le_trans hm2 (le_trans hm3 hm4)) hdx1)
    (rnsReads_mono h14 hst.2.2.1) (rnsReads_mono h14 hst.2.2.2.1)
    (rnsReads_mono h14 hst.2.2.2.2.1) (rnsReads_mono h14 hy2r) hk1r) fun _ hm5 _ _ =>
  Safe.pure _ fun _ hkm =>
    ⟨hlk1.1.mono (le_trans (le_trans hm3 (le_trans hm4 hm5)) hkm),
     rnsReads_mono (le_trans (le_trans hm4 hm5) hkm) hlamr⟩

theorem montAddStepLamSignedPreF_sound (env : Environment K)
    (st : MontRnsStateF) (x2 y2 : Word 254) (sign : Wire) (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (pL pX2 pX3 pY2 : ℕ)
    (hpL : pL < 7 * 2 ^ 251) (hpX2 : pX2 < 2 ^ 254) (hpX3 : pX3 < 2 ^ 254) (hpY2 : pY2 < 2 ^ 254)
    (hx1R : RnsRepresents env st.xRns (wordVal env st.x))
    (hplR : RnsRepresents env st.prevLam (pL : ℤ))
    (hpdxR : RnsRepresents env st.prevDx2 ((pX2 : ℤ) - (pX3 : ℤ)))
    (hpyR : SignedResidues.Represents env st.prevY2 (pY2 : ℤ))
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : SignedResidues.Represents env y2Rns (wordVal env y2)) :
    soundJudge env (montAddStepLamSignedPreF st x2 sign v negV x2Rns y2Rns) (fun r =>
      RnsRepresents env r.2 (wordVal env r.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env r.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ)) +
        ((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ)) - (wordVal env y2 : ℤ) -
        (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  unfold montAddStepLamSignedPreF
  refine soundJudge.bind (rnsSub_sound env hx2r hx1R) fun dx1 hdx1 => ?_
  refine soundJudge.bind (witnessPair510_sound env _) fun lk1 _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254 lk1.1) fun lamRns hlamr => ?_
  refine soundJudge.bind (toRns_sound env (by decide : pow2W ≤ 256) lk1.2) fun k1Rns hk1r => ?_
  have habs := tight_chord_bound (wordVal_lt env lk1.1) (wordVal_lt env st.x) (wordVal_lt env x2)
    (wordVal_lt env y2) hpL hpX2 hpX3 hpY2 (wordVal_lt env lk1.2)
  refine soundJudge.bind (rnsAssertQuadLinZero2S_sound env lamRns dx1 st.prevLam st.prevDx2 st.prevY2 y2Rns k1Rns
    q ((2 ^ 255 : ℤ) * (q : ℤ) + 2 * SignedResidues.B)
    (wordVal env lk1.1 : ℤ) ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ))
    (pL : ℤ) ((pX2 : ℤ) - (pX3 : ℤ)) ((pY2 : ℤ) + SignedResidues.B) ((wordVal env y2 : ℤ) + SignedResidues.B) (wordVal env lk1.2 : ℤ)
    hlamr hdx1 hplR hpdxR hpyR hy2r hk1r (by rw [cancelBoth]; exact habs)) fun _ heq => ?_
  rw [cancelBoth] at heq
  refine soundJudge.pure _ ⟨hlamr, wordVal env lk1.2 + (qOff - 2 ^ 255), ?_⟩
  rw [Nat.cast_add, Nat.cast_sub (show 2 ^ 255 ≤ qOff by unfold qOff; decide), Nat.cast_pow]
  simp only [Nat.cast_ofNat] at heq ⊢
  linarith

theorem montAddStepLamSignedPreF_complete (env : ProverEnvironment K)
    (st : MontRnsStateF) (x2 : Word 254) (sign : Wire) (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (pL pX2 pX3 pY2 : ℕ)
    (hx1 : wordVal env.toEnvironment st.x < q)
    (hy1 : (st.history.eval st.x env.toEnvironment).1 < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hv : wordVal env.toEnvironment v < q)
    (hnegV : wordVal env.toEnvironment negV < q)
    (hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq))
    (hq1_cut : |((st.history.eval st.x env.toEnvironment).2 : ℤ) - (qOff : ℤ)| ≤ q)
    (hq1_lo : 2 * q ≤ (st.history.eval st.x env.toEnvironment).2)
    (hq1_hi : (st.history.eval st.x env.toEnvironment).2 + 2 * q < 2 ^ 259)
    (hx1R : RnsRepresents env.toEnvironment st.xRns (wordVal env.toEnvironment st.x))
    (hplR : RnsRepresents env.toEnvironment st.prevLam (pL : ℤ))
    (hpdxR : RnsRepresents env.toEnvironment st.prevDx2 ((pX2 : ℤ) - (pX3 : ℤ)))
    (hpyR : SignedResidues.Represents env.toEnvironment st.prevY2 (pY2 : ℤ))
    (hYeq : (pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ) =
      ((st.history.eval st.x env.toEnvironment).1 : ℤ) + (((st.history.eval st.x env.toEnvironment).2 : ℤ) - (qOff : ℤ)) * (q : ℤ))
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : SignedResidues.Represents env.toEnvironment y2Rns
      (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ))) :
    completeJudge env (montAddStepLamSignedPreF st x2 sign v negV x2Rns y2Rns) (fun r =>
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
      wordVal env.toEnvironment r.1 < q ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env.toEnvironment r.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
        ((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ)) - (vy2 : ℤ) -
        (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  set vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
  have hvy2_lt : vy2 < q := by dsimp only [vy2]; split_ifs; exact hnegV; exact hv
  have hvy2_int : (vy2 : ℤ) = if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ) := by
    dsimp only [vy2]; split_ifs <;> rfl
  unfold montAddStepLamSignedPreF
  refine completeJudge.bind (rnsSub_complete env hx2r hx1R) fun dx1 hdx1 => ?_
  have hspec := divModQDeferredCompRaw_spec hx1 hy1 hx2 hvy2_lt hneX hq1_cut
  rcases hcompEq : divModQDeferredCompRaw (wordVal env.toEnvironment st.x) ((st.history.eval st.x env.toEnvironment).1)
      ((st.history.eval st.x env.toEnvironment).2) (wordVal env.toEnvironment x2) vy2 with ⟨vlam, vkcomp⟩
  rw [hcompEq] at hspec
  dsimp only at hspec
  have hq254 : q < 2 ^ 254 := by unfold q; norm_num
  have hlam_lt254 : vlam < 2 ^ 254 := lt_trans hspec.1 hq254
  have hk1_lt256 : vkcomp < 2 ^ 256 := hspec.2.1
  have hleval : (historySlopeIR st.x st.history x2 sign v negV).eval env =
      pairBitsVec510 vlam vkcomp := by
    rw [eval_historySlopeIR]
    change pairBitsVec510
      (divModQDeferredCompRaw (wordVal env.toEnvironment st.x) ((st.history.eval st.x env.toEnvironment).1)
        ((st.history.eval st.x env.toEnvironment).2) (wordVal env.toEnvironment x2) vy2).1
      (divModQDeferredCompRaw (wordVal env.toEnvironment st.x) ((st.history.eval st.x env.toEnvironment).1)
        ((st.history.eval st.x env.toEnvironment).2) (wordVal env.toEnvironment x2) vy2).2 =
      pairBitsVec510 vlam vkcomp
    rw [hcompEq]
  refine completeJudge.bind (witnessPair510_complete (va := vlam) (vb := vkcomp) env
    (historySlopeIR st.x st.history x2 sign v negV) hlam_lt254 hk1_lt256 hleval)
    fun lk1 ⟨hlam_val, hk1_val⟩ => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_254 lk1.1) fun lamRns hlamr => ?_
  refine completeJudge.bind (toRns_complete env (by decide : pow2W ≤ 256) lk1.2) fun k1Rns hk1r => ?_
  have hsp : (wordVal env.toEnvironment lk1.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
      ((st.history.eval st.x env.toEnvironment).1 : ℤ) - (vy2 : ℤ) +
      (q : ℤ) * (((st.history.eval st.x env.toEnvironment).2 : ℤ) - (qOff : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment lk1.2 : ℤ) + (2 ^ 255 : ℤ) * (q : ℤ) = 0 := by
    have h := hspec.2.2
    rw [← hlam_val, ← hk1_val] at h
    exact h
  have hzero : (wordVal env.toEnvironment lk1.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
      ((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ)) - (vy2 : ℤ) -
      (q : ℤ) * (wordVal env.toEnvironment lk1.2 : ℤ) + (2 ^ 255 : ℤ) * (q : ℤ) = 0 := by
    linarith [hYeq, hsp]
  refine completeJudge.bind (rnsAssertQuadLinZero2S_complete env lamRns dx1 st.prevLam st.prevDx2 st.prevY2 y2Rns k1Rns
    q ((2 ^ 255 : ℤ) * (q : ℤ) + 2 * SignedResidues.B)
    (wordVal env.toEnvironment lk1.1 : ℤ) ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ))
    (pL : ℤ) ((pX2 : ℤ) - (pX3 : ℤ)) ((pY2 : ℤ) + SignedResidues.B) ((vy2 : ℤ) + SignedResidues.B) (wordVal env.toEnvironment lk1.2 : ℤ)
    hlamr hdx1 hplR hpdxR hpyR (by rw [hvy2_int]; exact hy2r) hk1r (by rw [cancelBoth]; linarith [hzero])) fun _ _ => ?_
  refine completeJudge.pure _ ⟨by rw [hlam_val]; exact hspec.1, hlamr,
    wordVal env.toEnvironment lk1.2 + (qOff - 2 ^ 255), ?_⟩
  have hqoff_ge : 2 ^ 255 ≤ qOff := by unfold qOff; decide
  rw [Nat.cast_add, Nat.cast_sub hqoff_ge]
  have hcast : ((2 ^ 255 : ℕ) : ℤ) = (2 ^ 255 : ℤ) := by norm_num
  rw [hcast]
  linear_combination hzero

attribute [local irreducible] montAddStepXYF montAddStepLamSignedPreF

/-! ## Composed Step Functions (`montAddStepRnsSignedPre0F` & `montAddStepRnsSignedPreF`) -/

def montAddStepRnsSignedPre0F (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) : Circuit K MontRnsStateF := do
  let (lam, lamRns) ← montAddStepLamSignedPreP30 st x2 sign v negV x2Rns y2Rns
  montAddStepXYF st.x st.xRns x2 sign v negV x2Rns y2Rns lam lamRns

def montAddStepRnsPre0FCost : Count := montAddStepLamPreP30Cost + montAddStepXYFCost
def montAddStepRnsPre0FElab : ℕ := montAddStepLamPreP30Elab + montAddStepXYFElab

theorem montAddStepRnsSignedPre0F_cost (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    CostIs (montAddStepRnsSignedPre0F st x2 sign v negV x2Rns y2Rns) montAddStepRnsPre0FCost :=
  CostIs.bind (montAddStepLamSignedPreP30_cost st x2 sign v negV x2Rns y2Rns) fun r =>
    montAddStepXYF_cost st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2

theorem montAddStepRnsSignedPre0F_elab (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    ElabSpec (montAddStepRnsSignedPre0F st x2 sign v negV x2Rns y2Rns) montAddStepRnsPre0FElab :=
  ElabSpec.bind (montAddStepLamSignedPreP30_elab st x2 sign v negV x2Rns y2Rns) fun r =>
    montAddStepXYF_elab st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2

theorem montAddStepRnsSignedPre0F_checked {aff : Prop} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepRnsSignedPre0F st x2 sign v negV x2Rns y2Rns) MontRnsStateF.Affine :=
  Checked.bind (montAddStepLamSignedPreP30_checked st x2 sign v negV x2Rns y2Rns hst hx2r hy2r) fun r hr =>
    montAddStepXYF_checked st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2
      (fun h => (hst h).2.1) hx2r hy2r (fun h => (hr h).1) (fun h => (hr h).2)

theorem montAddStepRnsSignedPre0F_safe {m : ℕ} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hs : Reads m sign) (hv : ReadsW m v) (hnegV : ReadsW m negV)
    (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns) :
    Safe m (montAddStepRnsSignedPre0F st x2 sign v negV x2Rns y2Rns) (fun k st' => st'.Reads k) :=
  Safe.bind (montAddStepLamSignedPreP30_safe st x2 sign v negV x2Rns y2Rns hst hx2 hs hv hnegV hx2r hy2r) fun _ hm1 r hr =>
    (montAddStepXYF_safe st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2
      (hst.1.mono hm1) (rnsReads_mono hm1 hst.2.1) (hx2.mono hm1) (hs.mono hm1)
      (hv.mono hm1) (hnegV.mono hm1) (rnsReads_mono hm1 hx2r) (rnsReads_mono hm1 hy2r) hr.1 hr.2).weaken
      fun _ st' hst' => hst'

theorem montAddStepRnsSignedPre0F_sound (env : Environment K) (step : ℕ) (hstep : step = 0)
    (P : MontPoint) (st : MontRnsState) (x2 y2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.SoundInv env step P)
    (hx1Q : wordVal env st.x < q) (hx2Q : wordVal env x2 < q)
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : SignedResidues.Represents env y2Rns (wordVal env y2))
    (hne : P.u ≠ (wordVal env x2 : Fq)) :
    soundJudge env (montAddStepRnsSignedPre0F st x2 sign v negV x2Rns y2Rns) (fun st' =>
      st'.SoundInvF env (montAdd P ⟨(wordVal env x2 : Fq), (wordVal env y2 : Fq)⟩)) := by
  rcases hst with ⟨Y, hx1R, hYR, hYabs, hP⟩
  unfold montAddStepRnsSignedPre0F
  have h1 := montAddStepLamSignedPreP30_sound env step hstep st x2 y2 sign v negV x2Rns y2Rns Y
    hx1Q hx2Q hx1R hYR hx2r hy2r hYabs
  refine soundJudge.bind h1 fun r hr => ?_
  rcases hr with ⟨hlamr, k1Off, heq1⟩
  have hxy := montAddStepXYF_sound env P st.x st.xRns x2 y2 sign v negV x2Rns y2Rns r.1 r.2 Y k1Off
    hx1R hx2r hy2r hlamr hP hne heq1
  exact hxy

theorem montAddStepRnsSignedPre0F_complete (env : ProverEnvironment K) (step : ℕ) (hstep : step = 0)
    (P : MontPoint) (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.CompleteInv env.toEnvironment step P)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hv : wordVal env.toEnvironment v < q)
    (hnegV : wordVal env.toEnvironment negV < q)
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : SignedResidues.Represents env.toEnvironment y2Rns
      (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ)))
    (hne : P.u ≠ (wordVal env.toEnvironment x2 : Fq)) :
    completeJudge env (montAddStepRnsSignedPre0F st x2 sign v negV x2Rns y2Rns) (fun st' =>
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
      st'.CompleteInvF env.toEnvironment 1 (montAdd P ⟨(wordVal env.toEnvironment x2 : Fq), (vy2 : Fq)⟩)) := by
  rcases hst with ⟨hx1, hy1, hq1abs, hx1R, hYR, hP⟩
  have hq1_eq : (wordVal env.toEnvironment st.qWit : ℤ) = (qOff : ℤ) := by
    subst hstep; simp only [Nat.cast_zero, zero_mul] at hq1abs; rw [abs_le] at hq1abs; omega
  have ⟨hq1_lo, hq1_hi⟩ := q1_bounds_f (by omega : step ≤ 17) hq1abs
  have hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq) := by
    cases hP; exact hne
  unfold montAddStepRnsSignedPre0F
  refine completeJudge.bind (montAddStepLamSignedPreP30_complete env st x2 sign v negV x2Rns y2Rns
    hx1 hy1 hx2 hv hnegV hneX hq1_eq hq1_lo hq1_hi hx1R hYR hx2r hy2r) fun r hr => ?_
  rcases hr with ⟨hlamLt, hlamr, k1Off, heq1⟩
  have hyeqP : ((((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) : ℤ) : Fq) =
      (wordVal env.toEnvironment st.yWit : Fq) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, q_cast_fq, mul_zero, add_zero]
  have hP' : (⟨(wordVal env.toEnvironment st.x : Fq),
      ((((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) : ℤ) : Fq)⟩ : MontPoint) = P := by
    rw [hyeqP]; exact hP
  exact montAddStepXYF_complete env P st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2
    ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) k1Off
    hx1 hx2 hv hnegV hlamLt hx1R hx2r hy2r hlamr hP' hne
    (by
      have hv_eq : (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ)) =
          ((if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v : ℕ) : ℤ) := by
        split_ifs <;> rfl
      rw [hv_eq]
      exact heq1)

def montAddStepRnsSignedPreF (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) : Circuit K MontRnsStateF := do
  let (lam, lamRns) ← montAddStepLamSignedPreF st x2 sign v negV x2Rns y2Rns
  montAddStepXYF st.x st.xRns x2 sign v negV x2Rns y2Rns lam lamRns

def montAddStepRnsPreFCost : Count := montAddStepLamPreFCost + montAddStepXYFCost
def montAddStepRnsPreFElab : ℕ := montAddStepLamPreFElab + montAddStepXYFElab

theorem montAddStepRnsSignedPreF_cost (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    CostIs (montAddStepRnsSignedPreF st x2 sign v negV x2Rns y2Rns) montAddStepRnsPreFCost :=
  CostIs.bind (montAddStepLamSignedPreF_cost st x2 sign v negV x2Rns y2Rns) fun r =>
    montAddStepXYF_cost st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2

theorem montAddStepRnsSignedPreF_elab (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    ElabSpec (montAddStepRnsSignedPreF st x2 sign v negV x2Rns y2Rns) montAddStepRnsPreFElab :=
  ElabSpec.bind (montAddStepLamSignedPreF_elab st x2 sign v negV x2Rns y2Rns) fun r =>
    montAddStepXYF_elab st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2

theorem montAddStepRnsSignedPreF_checked {aff : Prop} (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepRnsSignedPreF st x2 sign v negV x2Rns y2Rns) MontRnsStateF.Affine :=
  Checked.bind (montAddStepLamSignedPreF_checked st x2 sign v negV x2Rns y2Rns hst hx2r hy2r) fun r hr =>
    montAddStepXYF_checked st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2
      (fun h => (hst h).2.1) hx2r hy2r (fun h => (hr h).1) (fun h => (hr h).2)

theorem montAddStepRnsSignedPreF_safe {m : ℕ} (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hs : Reads m sign) (hv : ReadsW m v) (hnegV : ReadsW m negV)
    (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns) :
    Safe m (montAddStepRnsSignedPreF st x2 sign v negV x2Rns y2Rns) (fun k st' => st'.Reads k) :=
  Safe.bind (montAddStepLamSignedPreF_safe st x2 sign v negV x2Rns y2Rns hst hx2 hs hv hnegV hx2r hy2r) fun _ hm1 r hr =>
    (montAddStepXYF_safe st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2
      (hst.1.mono hm1) (rnsReads_mono hm1 hst.2.1) (hx2.mono hm1) (hs.mono hm1)
      (hv.mono hm1) (hnegV.mono hm1) (rnsReads_mono hm1 hx2r) (rnsReads_mono hm1 hy2r) hr.1 hr.2)

theorem montAddStepRnsSignedPreF_sound (env : Environment K)
    (P : MontPoint) (st : MontRnsStateF) (x2 y2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.SoundInvF env P)
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : SignedResidues.Represents env y2Rns (wordVal env y2))
    (hne : P.u ≠ (wordVal env x2 : Fq)) :
    soundJudge env (montAddStepRnsSignedPreF st x2 sign v negV x2Rns y2Rns) (fun st' =>
      st'.SoundInvF env (montAdd P ⟨(wordVal env x2 : Fq), (wordVal env y2 : Fq)⟩)) := by
  rcases hst with ⟨pL, pX2, pX3, pY2, hpL, hpX2, hpX3, hpY2, hx1R, hplR, hpdxR, hpyR, hP⟩
  unfold montAddStepRnsSignedPreF
  refine soundJudge.bind (montAddStepLamSignedPreF_sound env st x2 y2 sign v negV x2Rns y2Rns
    pL pX2 pX3 pY2 hpL hpX2 hpX3 hpY2 hx1R hplR hpdxR hpyR hx2r hy2r) fun r hr => ?_
  rcases hr with ⟨hlamr, k1Off, heq1⟩
  exact montAddStepXYF_sound env P st.x st.xRns x2 y2 sign v negV x2Rns y2Rns r.1 r.2
    ((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ)) k1Off hx1R hx2r hy2r hlamr hP hne heq1

theorem montAddStepRnsSignedPreF_complete (env : ProverEnvironment K) (step : ℕ) (hstep : step ≤ 1)
    (P : MontPoint) (st : MontRnsStateF) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.CompleteInvF env.toEnvironment step P)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hv : wordVal env.toEnvironment v < q)
    (hnegV : wordVal env.toEnvironment negV < q)
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : SignedResidues.Represents env.toEnvironment y2Rns
      (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ)))
    (hne : P.u ≠ (wordVal env.toEnvironment x2 : Fq)) :
    completeJudge env (montAddStepRnsSignedPreF st x2 sign v negV x2Rns y2Rns) (fun st' =>
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
      st'.CompleteInvF env.toEnvironment 1 (montAdd P ⟨(wordVal env.toEnvironment x2 : Fq), (vy2 : Fq)⟩)) := by
  rcases hst with ⟨hx1, hy1, hq1abs, pL, pX2, pX3, pY2, hpL, hpX2, hpX3, hpY2, hx1R, hplR, hpdxR, hpyR, hYeq, hP, _, _, _, _⟩
  have ⟨hq1_lo, hq1_hi⟩ := q1_bounds_f (by omega) hq1abs
  have hq1_cut : |((st.history.eval st.x env.toEnvironment).2 : ℤ) - (qOff : ℤ)| ≤ q := by
    unfold q at hq1abs ⊢
    omega
  have hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq) := by
    cases hP; exact hne
  have hyeqP : (((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ) : ℤ) : Fq) = ((st.history.eval st.x env.toEnvironment).1 : Fq) := by
    rw [hYeq]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, q_cast_fq, mul_zero, add_zero]
  have hP' : (⟨(wordVal env.toEnvironment st.x : Fq),
      (((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ) : ℤ) : Fq)⟩ : MontPoint) = P := by
    rw [hyeqP]; exact hP
  unfold montAddStepRnsSignedPreF
  have h1 := montAddStepLamSignedPreF_complete env st x2 sign v negV x2Rns y2Rns
    pL pX2 pX3 pY2 hx1 hy1 hx2 hv hnegV hneX hq1_cut hq1_lo hq1_hi hx1R hplR hpdxR hpyR hYeq hx2r hy2r
  refine completeJudge.bind h1 fun r hr => ?_
  rcases hr with ⟨hlamLt, hlamr, k1Off, heq1⟩
  have hxy := montAddStepXYF_complete env P st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2
    ((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ)) k1Off
    hx1 hx2 hv hnegV hlamLt hx1R hx2r hy2r hlamr hP' hne
    (by
      have hv_eq : (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ)) =
          ((if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v : ℕ) : ℤ) := by
        split_ifs <;> rfl
      rw [hv_eq]
      exact heq1)
  exact hxy

/-! ## `montReduceYRnsRetF` & `montFinalizeRnsLast` -/

def montReduceYRnsRetF (st : MontRnsStateLast) : Circuit K RnsVal := do
  let vRns ← toRns st.yWit
  let qRns ← toRns st.kS
  rnsAssertQuadLinZeroP2 (pw := 30) (by decide) (by simp [pow2W]) (.mul st.prevLam st.prevDx2) [] [st.prevY2, vRns] qRns q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)
  pure vRns

def montReduceYRnsFCost : Count :=
  toRnsCost 254 + toRnsCost 255 +
  rnsAssertQuadLinZeroP2Cost 30 .mul 0 2 q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)

def montReduceYRnsFElab : ℕ :=
  toRnsElab 254 + toRnsElab 255 +
  rnsAssertQuadLinZeroP2Elab 30 .mul 0 2 q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)

theorem montReduceYRnsRetF_cost (st : MontRnsStateLast) :
    CostIs (montReduceYRnsRetF st) montReduceYRnsFCost :=
  costIs_eq
    (CostIs.bind (toRns_cost st.yWit) fun _ =>
     CostIs.bind (toRns_cost st.kS) fun _ =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 30 .mul 0 2 q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B))
       (rnsAssertQuadLinZeroP2_cost (pw := 30) (by decide) (by simp [pow2W]) (.mul st.prevLam st.prevDx2) [] [st.prevY2, _] _ q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)) rfl) fun _ =>
     CostIs.pure _)
    (by simp only [montReduceYRnsFCost, count_add_zero, count_add_assoc])

theorem montReduceYRnsRetF_elab (st : MontRnsStateLast) :
    ElabSpec (montReduceYRnsRetF st) montReduceYRnsFElab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab st.yWit) fun _ =>
     ElabSpec.bind (toRns_elab st.kS) fun _ =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 30 .mul 0 2 q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B))
       (rnsAssertQuadLinZeroP2_elab (pw := 30) (by decide) (by simp [pow2W]) (.mul st.prevLam st.prevDx2) [] [st.prevY2, _] _ q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)) rfl) fun _ =>
     ElabSpec.pure _)
    (by simp only [montReduceYRnsFElab, Nat.add_zero, Nat.add_assoc])

theorem montReduceYRnsRetF_checked {aff : Prop} (st : MontRnsStateLast) (hst : aff → st.Affine) :
    Checked aff (montReduceYRnsRetF st) RnsAffine :=
  Checked.bind (toRns_checked (fun h => (hst h).2.2.2.2.2.1)) fun vRns hvR =>
  Checked.bind (toRns_checked (fun h => (hst h).2.2.2.2.2.2)) fun qRns hqR =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 30) (by decide) (by simp [pow2W]) (.mul st.prevLam st.prevDx2) [] [st.prevY2, vRns] qRns q _
    (fun h => ⟨(hst h).2.2.1, (hst h).2.2.2.1⟩) (fun _ _ hx => nomatch hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (hst h).2.2.2.2.1
      · exact hvR h)
    hqR) fun _ _ =>
  Checked.pure _ hvR

theorem montReduceYRnsRetF_safe {m : ℕ} (st : MontRnsStateLast) (hst : st.Reads m) :
    Safe m (montReduceYRnsRetF st) (fun k vR => RnsReads k vR) :=
  Safe.bind (toRns_safe hst.2.2.2.2.2.1) fun _ hm1 vRns hvR =>
  Safe.bind (toRns_safe (hst.2.2.2.2.2.2.mono hm1)) fun _ hm2 qRns hqR =>
  have h12 := le_trans hm1 hm2
  Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 30) (by decide) (by simp [pow2W]) (.mul st.prevLam st.prevDx2) [] [st.prevY2, vRns] qRns q _
    ⟨rnsReads_mono h12 hst.2.2.1, rnsReads_mono h12 hst.2.2.2.1⟩ (fun _ hx => nomatch hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact rnsReads_mono h12 hst.2.2.2.2.1
      · exact rnsReads_mono hm2 hvR)
    hqR) fun _ hm3 _ _ =>
  Safe.pure _ fun _ hkm => rnsReads_mono (le_trans (le_trans hm2 hm3) hkm) hvR

set_option maxHeartbeats 400000 in
theorem montReduceYRnsRetF_sound (env : Environment K) (st : MontRnsStateLast) (P : MontPoint)
    (hst : st.SoundInvF env P) :
    soundJudge env (montReduceYRnsRetF st) (fun vR =>
      RnsRepresents env vR (wordVal env st.yWit : ℤ) ∧
      (⟨(wordVal env st.x : Fq), (wordVal env st.yWit : Fq)⟩ : MontPoint) = P) := by
  rcases hst with ⟨pL, pX2, pX3, pY2, hpL, hpX2, hpX3, hpY2, _, hplR, hpdxR, hpyR, hP⟩
  unfold montReduceYRnsRetF
  refine soundJudge.bind (toRns_sound env pow2W_le_254 st.yWit) fun vRns hvR => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_255 st.kS) fun qRns hqR => ?_
  have h0 := eqY_abs_bound_compact30 hpL hpX2 hpX3 hpY2 (wordVal_lt env st.yWit) (wordVal_lt env st.kS)
  refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 30) (by decide) (by simp [pow2W]) (.mul st.prevLam st.prevDx2) [] [st.prevY2, vRns] qRns
    q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)
    ((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ))) (wordVal env st.kS : ℤ) [] [(pY2 : ℤ) + SignedResidues.B, (wordVal env st.yWit : ℤ)]
    ⟨_, _, hplR, hpdxR, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hpyR (List.Forall₂.cons hvR List.Forall₂.nil))
    hqR (by
      simp only [List.sum_cons, List.sum_nil, add_zero, cancelLast]
      exact h0)) fun _ heq => ?_
  simp only [List.sum_cons, List.sum_nil, add_zero, cancelLast] at heq
  have hyeq : (wordVal env st.yWit : Fq) = (((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ)) - (pY2 : ℤ) : ℤ) : Fq) :=
    red_eq_mod_q_compact254 (by rw [← sub_sub] at heq; exact heq)
  exact soundJudge.pure vRns ⟨hvR, by rw [hyeq]; exact hP⟩

theorem montReduceYRnsRetF_complete (env : ProverEnvironment K) (st : MontRnsStateLast) (P : MontPoint)
    (hst : st.CompleteInvF env.toEnvironment 1 P) :
    completeJudge env (montReduceYRnsRetF st) (fun vR =>
      RnsRepresents env.toEnvironment vR (wordVal env.toEnvironment st.yWit : ℤ)) := by
  rcases hst with ⟨_, _, pL, pX2, pX3, pY2, hpL, hpX2, hpX3, hpY2, _, hplR, hpdxR, hpyR, hYeq, _⟩
  unfold montReduceYRnsRetF
  refine completeJudge.bind (toRns_complete env pow2W_le_254 st.yWit) fun vRns hvR => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_255 st.kS) fun qRns hqR => ?_
  refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 30) (by decide) (by simp [pow2W]) (.mul st.prevLam st.prevDx2) [] [st.prevY2, vRns] qRns
    q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)
    ((pL : ℤ) * ((pX2 : ℤ) - (pX3 : ℤ))) (wordVal env.toEnvironment st.kS : ℤ) []
    [(pY2 : ℤ) + SignedResidues.B, (wordVal env.toEnvironment st.yWit : ℤ)]
    ⟨_, _, hplR, hpdxR, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hpyR (List.Forall₂.cons hvR List.Forall₂.nil))
    hqR (by simp only [List.sum_cons, List.sum_nil, add_zero, cancelLast]; linear_combination hYeq)) fun _ _ =>
  completeJudge.pure _ hvR

def montFinalizeRnsLast (st : MontRnsStateLast) : Circuit K (Word 254 × Word 254) := do
  let vR ← montReduceYRnsRetF st
  montToEdRnsWith st.x st.yWit st.xRns vR

def montFinalizeRnsLastCost : Count := montReduceYRnsFCost + montToEdRnsCost
def montFinalizeRnsLastElab : ℕ := montReduceYRnsFElab + montToEdRnsElab

theorem montFinalizeRnsLast_cost (st : MontRnsStateLast) :
    CostIs (montFinalizeRnsLast st) montFinalizeRnsLastCost :=
  CostIs.bind (montReduceYRnsRetF_cost st) fun vR =>
    montToEdRnsWith_cost st.x st.yWit st.xRns vR

theorem montFinalizeRnsLast_elab (st : MontRnsStateLast) :
    ElabSpec (montFinalizeRnsLast st) montFinalizeRnsLastElab :=
  ElabSpec.bind (montReduceYRnsRetF_elab st) fun vR =>
    montToEdRnsWith_elab st.x st.yWit st.xRns vR

theorem montFinalizeRnsLast_checked {aff : Prop} (st : MontRnsStateLast) (hst : aff → st.Affine) :
    Checked aff (montFinalizeRnsLast st) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (montReduceYRnsRetF_checked st hst) fun vR hvR =>
    montToEdRnsWith_checked st.x st.yWit st.xRns vR
      (fun h => (hst h).1) (fun h => (hst h).2.2.2.2.2.1)
      (fun h => (hst h).2.1) hvR

theorem montFinalizeRnsLast_safe {m : ℕ} (st : MontRnsStateLast) (hst : st.Reads m) :
    Safe m (montFinalizeRnsLast st) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (montReduceYRnsRetF_safe st hst) fun _ hm1 vR hvR =>
    (montToEdRnsWith_safe st.x st.yWit st.xRns vR
      (hst.1.mono hm1) (hst.2.2.2.2.2.1.mono hm1) (rnsReads_mono hm1 hst.2.1) hvR).weaken
      fun _ _ hr => hr

theorem montFinalizeRnsLast_sound (env : Environment K) (st : MontRnsStateLast) (R : Point)
    (hR : InSubgroupG R) (hst : st.SoundInvF env (edToMont (Specs.BabyJubJub.add R P4))) :
    soundJudge env (montFinalizeRnsLast st) (fun r =>
      wordVal env r.1 = R.x.val ∧ wordVal env r.2 = R.y.val) := by
  rcases hst with ⟨pL, pX2, pX3, pY2, hpL, hpX2, hpX3, hpY2, hxR, hplR, hpdxR, hpyR, hP⟩
  exact soundJudge.bind (montReduceYRnsRetF_sound env st _
      ⟨pL, pX2, pX3, pY2, hpL, hpX2, hpX3, hpY2, hxR, hplR, hpdxR, hpyR, hP⟩) fun vR ⟨hvR, hM⟩ =>
    montToEdRnsWith_sound env st.x st.yWit st.xRns vR R hR hxR hvR hM

theorem montFinalizeRnsLast_complete (env : ProverEnvironment K) (st : MontRnsStateLast) (R : Point)
    (hR : InSubgroupG R) (hst : st.CompleteInvF env.toEnvironment 1 (edToMont (Specs.BabyJubJub.add R P4))) :
    completeJudge env (montFinalizeRnsLast st) (fun _ => True) := by
  have ⟨hu, hv, pL, pX2, pX3, pY2, hpL, hpX2, hpX3, hpY2, hxR, _, _, _, _, hM⟩ := hst
  exact completeJudge.bind (montReduceYRnsRetF_complete env st _ hst) fun vR hvR =>
    montToEdRnsWith_complete env st.x st.yWit st.xRns vR R hR hu hv hxR hvR hM

/-- Materialize the last ordinate for RNS reduction and conversion to Edwards. -/
def MontRnsStateF.last (st : MontRnsStateF) (yk : Word 254 × Word 255) : MontRnsStateLast :=
  ⟨st.x, st.xRns, st.prevLam, st.prevDx2, st.prevY2, yk.1, yk.2⟩

def montFinalizeRnsF (st : MontRnsStateF) : Circuit K (Word 254 × Word 254) := do
  let yk ← witnessPair509 (montY3TableSignedIR st.history.lam st.history.x2 st.x
    st.history.sign st.history.v st.history.negV)
  montFinalizeRnsLast (st.last yk)

def montFinalizeRnsFCost : Count := ⟨509, 0⟩ + montFinalizeRnsLastCost
def montFinalizeRnsFElab : ℕ := 509 + montFinalizeRnsLastElab

theorem montFinalizeRnsF_cost (st : MontRnsStateF) :
    CostIs (montFinalizeRnsF st) montFinalizeRnsFCost :=
  CostIs.bind (witnessPair509_cost _) fun yk => montFinalizeRnsLast_cost (st.last yk)

theorem montFinalizeRnsF_elab (st : MontRnsStateF) :
    ElabSpec (montFinalizeRnsF st) montFinalizeRnsFElab :=
  ElabSpec.bind (witnessPair509_elab _) fun yk => montFinalizeRnsLast_elab (st.last yk)

theorem montFinalizeRnsF_checked {aff : Prop} (st : MontRnsStateF) (hst : aff → st.Affine) :
    Checked aff (montFinalizeRnsF st) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (witnessPair509_checked _ (isIR_montY3TableSignedIR st.history.lam st.history.x2 st.x
    st.history.sign st.history.v st.history.negV)) fun yk hyk =>
  montFinalizeRnsLast_checked (st.last yk) (fun h =>
    ⟨(hst h).1, (hst h).2.1, (hst h).2.2.1, (hst h).2.2.2.1, (hst h).2.2.2.2, hyk h⟩)

theorem montFinalizeRnsF_safe {m : ℕ} (st : MontRnsStateF) (hst : st.Reads m) :
    Safe m (montFinalizeRnsF st) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  have hp := hst.2.2.2.2.2
  Safe.bind (witnessPair509_safe _ (fun k hk env env' h =>
    eval_montY3TableSignedIR_congr st.history.lam st.history.x2 st.x
      st.history.sign st.history.v st.history.negV
      (fun i hi => (hp.1 i hi).mono hk env env' h)
      (fun i hi => (hp.2.1 i hi).mono hk env env' h)
      (fun i hi => (hst.1 i hi).mono hk env env' h)
      (hp.2.2.1.mono hk env env' h)
      (fun i hi => (hp.2.2.2.1 i hi).mono hk env env' h)
      (fun i hi => (hp.2.2.2.2 i hi).mono hk env env' h)))
    fun _ hm yk ykval =>
  montFinalizeRnsLast_safe (st.last yk)
    ⟨hst.1.mono hm, rnsReads_mono hm hst.2.1, rnsReads_mono hm hst.2.2.1,
     rnsReads_mono hm hst.2.2.2.1, rnsReads_mono hm hst.2.2.2.2.1, ykval⟩

theorem montFinalizeRnsF_sound (env : Environment K) (st : MontRnsStateF) (R : Point)
    (hR : InSubgroupG R) (hst : st.SoundInvF env (edToMont (Specs.BabyJubJub.add R P4))) :
    soundJudge env (montFinalizeRnsF st) (fun r =>
      wordVal env r.1 = R.x.val ∧ wordVal env r.2 = R.y.val) :=
  soundJudge.bind (witnessPair509_sound env _) fun yk _ =>
    montFinalizeRnsLast_sound env (st.last yk) R hR hst

theorem montFinalizeRnsF_complete (env : ProverEnvironment K) (st : MontRnsStateF) (R : Point)
    (hR : InSubgroupG R) (hst : st.CompleteInvF env.toEnvironment 1 (edToMont (Specs.BabyJubJub.add R P4))) :
    completeJudge env (montFinalizeRnsF st) (fun _ => True) := by
  rcases hst with ⟨hx_lt, hY_lt, hqabs, pL, pX2, pX3, pY2, hpL, hpX2, hpX3, hpY2, hxR, hplR, hpdxR, hpyR, hYeq, hM, hlam_lt, hx2_lt, hv_lt, hnegV_lt⟩
  set vy2 := if (st.history.sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment st.history.negV
             else wordVal env.toEnvironment st.history.v
  have hvy2_lt : vy2 < q := by
    dsimp only [vy2]; split_ifs
    · exact hnegV_lt
    · exact hv_lt
  let hl := wordVal env.toEnvironment st.history.lam
  let h2 := wordVal env.toEnvironment st.history.x2
  let h3 := wordVal env.toEnvironment st.x
  have hnew := montY3TableSignedRaw_spec (vlam := hl) (vx2 := h2) (vx3 := h3) (vy2 := vy2)
    hlam_lt hx2_lt hx_lt hvy2_lt
  have hqlo : 2 * q ≤ qOff := by unfold qOff q; decide
  have hqhi : qOff + 2 * q < 2 ^ 259 := by unfold qOff q; decide
  have hold := montY3DeferredRaw_spec (vq1 := qOff) (vlam := hl) (vx1 := h2) (vx3 := h3) (vy1 := vy2)
    hlam_lt hx2_lt hx_lt hvy2_lt hqlo hqhi
  rcases hrawEq : montY3TableSignedRaw hl h2 h3 vy2 with ⟨ay, as⟩
  rw [hrawEq] at hnew
  dsimp only at hnew
  have hhistEval : st.history.eval st.x env.toEnvironment = montY3DeferredRaw hl h2 h3 vy2 qOff := rfl
  rcases holdEq : montY3DeferredRaw hl h2 h3 vy2 qOff with ⟨vhy, vhq⟩
  rw [holdEq] at hold
  dsimp only at hold
  -- relate ay,as to vhy,vhq by uniqueness of remainder and quotient
  have hsameR : (ay : ℤ) + ((as : ℤ) - (baseOff : ℤ)) * (q : ℤ) =
      (vhy : ℤ) + ((vhq : ℤ) - (qOff : ℤ)) * (q : ℤ) := by
    have h1 := hnew.2.2
    have h2' := hold.2.2.1
    linarith
  have hD : ((as : ℤ) - (baseOff : ℤ)) - ((vhq : ℤ) - (qOff : ℤ)) = 0 := by
    have hdiff : (vhy : ℤ) - (ay : ℤ) =
        (((as : ℤ) - (baseOff : ℤ)) - ((vhq : ℤ) - (qOff : ℤ))) * (q : ℤ) := by
      linarith
    have hay_lt : (ay : ℤ) < (q : ℤ) := by exact_mod_cast hnew.1
    have hvy_lt : (vhy : ℤ) < (q : ℤ) := by exact_mod_cast hold.1
    have hay0 : 0 ≤ (ay : ℤ) := by positivity
    have hvy0 : 0 ≤ (vhy : ℤ) := by positivity
    have hqpos : (0 : ℤ) < (q : ℤ) := by
      have := q_pos; exact_mod_cast this
    set D : ℤ := ((as : ℤ) - (baseOff : ℤ)) - ((vhq : ℤ) - (qOff : ℤ)) with hDdef
    have hdiffD : (vhy : ℤ) - (ay : ℤ) = D * (q : ℤ) := hdiff
    have hltq : |(vhy : ℤ) - (ay : ℤ)| < (q : ℤ) := by
      rw [abs_lt]; constructor <;> linarith
    have hDabs : |D| < 1 := by
      have hmul : |D * (q : ℤ)| < (q : ℤ) := by rw [← hdiffD]; exact hltq
      rw [abs_mul, abs_of_pos hqpos] at hmul
      by_contra hge
      have hge1 : (1 : ℤ) ≤ |D| := by omega
      nlinarith [hqpos, hmul, abs_nonneg D]
    have hDzero : |D| = 0 := by
      have hnonneg : (0 : ℤ) ≤ |D| := abs_nonneg D
      omega
    have : D = 0 := abs_eq_zero.mp hDzero
    simpa [hDdef] using this
  have hay_eq : ay = vhy := by
    have hA : ((as : ℤ) - (baseOff : ℤ)) = ((vhq : ℤ) - (qOff : ℤ)) := by linarith [hD]
    have hdiff : (vhy : ℤ) - (ay : ℤ) = 0 := by
      have := hsameR
      rw [hA] at this
      linarith
    have : (vhy : ℤ) = (ay : ℤ) := by linarith
    exact (Nat.cast_inj.mp this).symm
  have hqv_eq : (vhq : ℤ) = (as : ℤ) + (qOff : ℤ) - (baseOff : ℤ) := by
    have h := hD
    linarith
  let ir := montY3TableSignedIR st.history.lam st.history.x2 st.x
    st.history.sign st.history.v st.history.negV
  have he : ir.eval env = pairBitsVec ay as := by
    rw [show ir = montY3TableSignedIR st.history.lam st.history.x2 st.x
      st.history.sign st.history.v st.history.negV from rfl]
    rw [eval_montY3TableSignedIR]
    simp only [montY3TableSignedValue]
    rw [hrawEq]
  have hay_lt254 : ay < 2 ^ 254 := lt_trans hnew.1 (by unfold q; norm_num)
  refine completeJudge.bind (witnessPair509_complete (va := ay) (vb := as) env ir hay_lt254 hnew.2.1 he)
    fun yk ⟨hyv, hqv⟩ => ?_
  apply montFinalizeRnsLast_complete env (st.last yk) R hR
  simp only [MontRnsStateLast.CompleteInvF, MontRnsStateF.last]
  have hhist1_eq : (st.history.eval st.x env.toEnvironment).1 = wordVal env.toEnvironment yk.1 := by
    rw [hhistEval, holdEq]
    change vhy = wordVal env.toEnvironment yk.1
    rw [hyv, hay_eq]
  have hM' : (⟨wordVal env.toEnvironment (st.last yk).x,
      wordVal env.toEnvironment (st.last yk).yWit⟩ : MontPoint) =
      edToMont (Specs.BabyJubJub.add R P4) := by
    simp only [MontRnsStateF.last]
    rw [← hhist1_eq]
    exact hM
  refine ⟨hx_lt, ?_, ?_⟩
  · rw [hyv]; exact hnew.1
  · refine ⟨pL, pX2, pX3, pY2, hpL, hpX2, hpX3, hpY2, hxR, hplR, hpdxR, hpyR, ?_, hM'⟩
    rw [hyv, hqv]
    have hhist1 : ((st.history.eval st.x env.toEnvironment).1 : ℤ) = (ay : ℤ) := by
      rw [hhistEval, holdEq]; dsimp only; exact_mod_cast hay_eq.symm
    have hhist2 : ((st.history.eval st.x env.toEnvironment).2 : ℤ) =
        (as : ℤ) + (qOff : ℤ) - (baseOff : ℤ) := by
      rw [hhistEval, holdEq]; dsimp only; exact hqv_eq
    rw [hhist1, hhist2] at hYeq
    have hbase : ((baseOff : ℕ) : ℤ) = (2 ^ 254 : ℤ) := by unfold baseOff; norm_num
    rw [hbase] at hYeq
    linarith

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsF2
