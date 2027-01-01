import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont

/-!
# Deferred-Y 27-Modulus RNS Montgomery Curve Arithmetic (`GF2MontRns`)

Replaces Karatsuba254 + `constMulQ` in `montAddStep` and `montFinalize` with our
27-modulus paired-reduction 519-bit LCM-RNS engine (`GF2RnsVec`) and deferred-`Y`
accumulator (`GF2WitgenRns`):
- `MontRnsState`: carries `(x, xRns, yRns, yWit, qWit)` where `yRns` holds an unreduced
  signed integer `Y ≡ y (mod q)` with `|Y| ≤ step * 2^508 + 2^254`, while `(yWit, qWit)`
  are zero-constraint prover hints used solely by `WitgenIR`.
- `montRnsInit`: initializes `MontRnsState` from window-0 `(x0, y0)`.
- `montAddStepRns`: performs one affine Montgomery addition in ~124.9K allocs (down from ~217K).
- `montFinalizeRns`: reduces deferred `Y` to `v` and converts `(u, v)` to Edwards `(xOut, yOut)`.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve

/-! ## 0. Small Helpers & Bounds -/

theorem count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl

theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; rfl

theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change Count.mk _ _ = Count.mk _ _
  simp [Nat.add_assoc]

private theorem reads_constWord (k n v : ℕ) : ReadsW k (constWord n v) := fun i hi => by
  simp only [constWord, Vector.getElem_ofFn, constBit]
  split_ifs
  · exact Reads.const k 1
  · exact Reads.const k 0

theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') :
    ReadsW m' w := fun i hi => (hw i hi).mono h

theorem pow2W_le_254 : pow2W ≤ 254 := by simp [pow2W]
theorem pow2W_le_255 : pow2W ≤ 255 := by simp [pow2W]
theorem pow2W_le_259 : pow2W ≤ 259 := by simp [pow2W]

private theorem rnsLimit_gt_Z : (6 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ) := by
  exact_mod_cast rnsLimit_gt

set_option exponentiation.threshold 600 in
theorem rnsLimitTrunc32_gt : 10 * 2 ^ 508 < rnsLimitTrunc 32 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

private theorem rnsLimitTrunc32_gt_Z : (10 * 2 ^ 508 : ℤ) < (rnsLimitTrunc 32 : ℤ) := by
  exact_mod_cast rnsLimitTrunc32_gt

set_option exponentiation.threshold 600 in
theorem rnsLimitTrunc31_gt : 6 * 2 ^ 508 < rnsLimitTrunc 31 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

private theorem rnsLimitTrunc31_gt_Z : (6 * 2 ^ 508 : ℤ) < (rnsLimitTrunc 31 : ℤ) := by
  exact_mod_cast rnsLimitTrunc31_gt

theorem q_lt_2_254_Z : (q : ℤ) < (2 ^ 254 : ℤ) := by
  exact_mod_cast q_lt_2_254

private theorem qOff_mul_q_lt : (qOff : ℤ) * (q : ℤ) < 13 * (2 ^ 508 : ℤ) := by
  have hq : (q : ℤ) < 13 * (2 ^ 250 : ℤ) := by norm_num [Specs.BabyJubJub.q]
  calc (qOff : ℤ) * (q : ℤ)
      = (2 ^ 258 : ℤ) * (q : ℤ) := by simp [qOff]
    _ < (2 ^ 258 : ℤ) * (13 * (2 ^ 250 : ℤ)) := mul_lt_mul_of_pos_left hq (by positivity)
    _ = 13 * ((2 ^ 258 : ℤ) * (2 ^ 250 : ℤ)) := by ring
    _ = 13 * (2 ^ 508 : ℤ) := by rw [← pow_add]

private theorem abs_diff_word254_lt {a b : ℕ} (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) :
    |(a : ℤ) - (b : ℤ)| < (2 ^ 254 : ℤ) := by
  rw [abs_lt]; constructor <;> omega

theorem abs_mul_word254_diff_lt {l a b : ℕ}
    (hl : l < 2 ^ 254) (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) :
    |(l : ℤ) * ((a : ℤ) - (b : ℤ))| < (2 ^ 508 : ℤ) := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
  have hd : |(a : ℤ) - (b : ℤ)| < (2 ^ 254 : ℤ) := abs_diff_word254_lt ha hb
  have hlZ : (l : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hl
  calc (l : ℤ) * |(a : ℤ) - (b : ℤ)|
      ≤ (l : ℤ) * (2 ^ 254 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hd) (Nat.cast_nonneg l)
    _ < (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) := mul_lt_mul_of_pos_right hlZ (by positivity)
    _ = (2 ^ (254 + 254) : ℤ) := (pow_add (2 : ℤ) 254 254).symm


private theorem lin_eq1 {a b c d e B B254 B513 B515 L : ℤ}
    (htri : e ≤ a + b + c + d) (h1 : a < B) (h2 : b ≤ 10 * B + B254)
    (h3 : c < B254) (h4 : d ≤ B513) (h6 : B254 < B) (h513 : B513 = 13 * B)
    (h515 : B515 = 54 * B) (hlcm : B515 < L) (hpos : 0 < B) :
    2 * e < L := by linarith

private theorem lin_eq2 {sq x1 x2 x3 kq qz az B B254 B515 L : ℤ}
    (hsq : sq < B) (hkq : kq < 2 * B) (h254 : 8 * B254 < B) (h515 : B515 = 6 * B)
    (hx1 : x1 < B254) (hx2 : x2 < B254) (hx3 : x3 < B254) (hq : qz < B254) (ha : az < B254)
    (hsq0 : 0 ≤ sq) (hkq0 : 0 ≤ kq) (hx10 : 0 ≤ x1) (hx20 : 0 ≤ x2) (hx30 : 0 ≤ x3)
    (hq0 : 0 ≤ qz) (ha0 : 0 ≤ az) (hlcm : B515 < L) (hpos : 0 < B) :
    2 * |sq - x1 - x2 - x3 - kq + (4 * qz - az)| < L := by
  have habs : |sq - x1 - x2 - x3 - kq + (4 * qz - az)| < 3 * B := by
    rw [abs_lt]; constructor <;> linarith
  linarith

private theorem lin_fin {a b c e B B254 B513 B515 L : ℤ}
    (htri : e ≤ a + b + c) (h1 : a ≤ 11 * B + B254) (h2 : b < B254)
    (h3 : c ≤ B513) (h6 : B254 < B) (h513 : B513 = 13 * B)
    (h515 : B515 = 54 * B) (hlcm : B515 < L) (hpos : 0 < B) :
    2 * e < L := by linarith

private theorem lin_mul {ab c kq B B254 B515 L : ℤ}
    (hab : ab < B) (hkq : kq < 2 * B) (h254 : B254 < B) (h515 : B515 = 6 * B)
    (hc : c < B254) (hab0 : 0 ≤ ab) (hkq0 : 0 ≤ kq) (hc0 : 0 ≤ c)
    (hlcm : B515 < L) (hpos : 0 < B) :
    2 * |ab - c - kq| < L := by
  have habs : |ab - c - kq| < 3 * B := by
    rw [abs_lt]; constructor <;> linarith
  linarith

theorem eq1_abs_bound {lam x1 x2 y2 k1Off : ℕ} {Y : ℤ} {step : ℕ}
    (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ))
    (hstep : step ≤ 10)
    (hlam : lam < 2 ^ 254) (hx1 : x1 < 2 ^ 254) (hx2 : x2 < 2 ^ 254) (hy2 : y2 < 2 ^ 254)
    (hk1 : k1Off < 2 ^ 259) (hY : |Y| ≤ (step : ℤ) * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ)) :
    2 * |(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y - (y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) +
      (qOff : ℤ) * (q : ℤ)| < (rnsLimit : ℤ) := by
  have h1 : |(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ))| < (2 ^ 508 : ℤ) :=
    abs_mul_word254_diff_lt hlam hx2 hx1
  have h2 : |Y| ≤ 10 * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ) := by
    have hs : (step : ℤ) ≤ 10 := by exact_mod_cast hstep
    have hp : (0 : ℤ) ≤ (2 ^ 508 : ℤ) := by positivity
    have hm : (step : ℤ) * (2 ^ 508 : ℤ) ≤ 10 * (2 ^ 508 : ℤ) := mul_le_mul_of_nonneg_right hs hp
    exact le_trans hY (Int.add_le_add_right hm _)
  have h3 : |(y2 : ℤ)| < (2 ^ 254 : ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hy2
  have h4 : |-(q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ)| ≤ (qOff : ℤ) * (q : ℤ) := by
    have hk1Z : (k1Off : ℤ) < 2 * (qOff : ℤ) := by
      have : 2 * qOff = 2 ^ 259 := by rw [qOff, ← pow_succ']
      rw [← this] at hk1; exact_mod_cast hk1
    have hqpos : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have hre : -(q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) =
        ((qOff : ℤ) - (k1Off : ℤ)) * (q : ℤ) := by ring
    rw [hre, abs_mul, abs_of_nonneg hqpos]
    have hab : |(qOff : ℤ) - (k1Off : ℤ)| ≤ (qOff : ℤ) := by
      rw [abs_le]; constructor <;> omega
    exact mul_le_mul_of_nonneg_right hab hqpos
  have h5 : (qOff : ℤ) * (q : ℤ) < 13 * (2 ^ 508 : ℤ) := qOff_mul_q_lt
  have h6 : (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 254 < 508))
  have htri : |(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y - (y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) +
      (qOff : ℤ) * (q : ℤ)| ≤
      |(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ))| + |Y| + |(y2 : ℤ)| +
      |-(q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ)| := by
    have heq : (lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y - (y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) +
        (qOff : ℤ) * (q : ℤ) =
        (((lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y) + -(y2 : ℤ)) +
        (-(q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ)) := by ring
    rw [heq]
    calc _ ≤ |((lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y) + -(y2 : ℤ)| +
              |-(q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ)| := abs_add_le _ _
      _ ≤ (|(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y| + |-(y2 : ℤ)|) +
              |-(q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ)| := by linarith [abs_add_le ((lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y) (-(y2 : ℤ))]
      _ ≤ (|(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ))| + |Y| + |(y2 : ℤ)|) +
              |-(q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ)| := by
            rw [abs_neg]; linarith [abs_add_le ((lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ))) Y]
  have h513 : (13 * 2 ^ 508 : ℤ) = 13 * (2 ^ 508 : ℤ) := rfl
  have h515 : (54 * 2 ^ 508 : ℤ) = 54 * (2 ^ 508 : ℤ) := rfl
  exact lin_eq1 htri h1 h2 h3 (le_trans h4 (le_of_lt h5)) h6 h513 h515 hlim (by positivity)

theorem eq2_abs_bound {lam x1 x2 x3 k2 : ℕ}
    (hlam : lam < 2 ^ 254) (hx1 : x1 < 2 ^ 254) (hx2 : x2 < 2 ^ 254) (hx3 : x3 < 2 ^ 254)
    (hk2 : k2 < 2 ^ 255) :
    2 * |(lam : ℤ) * (lam : ℤ) - (x1 : ℤ) - (x2 : ℤ) - (x3 : ℤ) - (q : ℤ) * (k2 : ℤ) +
      (4 * (q : ℤ) - (montANat : ℤ))| < (rnsLimit : ℤ) := by
  have hsq : (lam : ℤ) * (lam : ℤ) < (2 ^ 508 : ℤ) := by
    have hlamZ : (lam : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hlam
    calc (lam : ℤ) * (lam : ℤ)
        ≤ (lam : ℤ) * (2 ^ 254 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hlamZ) (Nat.cast_nonneg _)
      _ < (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) := mul_lt_mul_of_pos_right hlamZ (by positivity)
      _ = (2 ^ (254 + 254) : ℤ) := (pow_add (2 : ℤ) 254 254).symm
  have hkq : (q : ℤ) * (k2 : ℤ) < 2 * (2 ^ 508 : ℤ) := by
    have hk2Z : (k2 : ℤ) < 2 * (2 ^ 254 : ℤ) := by
      have : 2 * 2 ^ 254 = 2 ^ 255 := by rw [← pow_succ']
      rw [← this] at hk2; exact_mod_cast hk2
    have hqZ : (q : ℤ) < (2 ^ 254 : ℤ) := q_lt_2_254_Z
    calc (q : ℤ) * (k2 : ℤ)
        ≤ (q : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_le_mul_of_nonneg_left (le_of_lt hk2Z) (Nat.cast_nonneg _)
      _ < (2 ^ 254 : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 2 * ((2 ^ 254 : ℤ) * (2 ^ 254 : ℤ)) := by ring
      _ = 2 * (2 ^ (254 + 254) : ℤ) := by rw [← pow_add]
  have h254 : 8 * (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
    have : 8 * 2 ^ 254 < 2 ^ 508 := by
      calc 8 * 2 ^ 254 = 2 ^ 3 * 2 ^ 254 := by norm_num
        _ = 2 ^ (3 + 254) := (pow_add 2 3 254).symm
        _ < 2 ^ 508 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast this
  have h515 : (6 * 2 ^ 508 : ℤ) = 6 * (2 ^ 508 : ℤ) := rfl
  have hx1Z : (x1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx1
  have hx2Z : (x2 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx2
  have hx3Z : (x3 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx3
  have hqZ : (q : ℤ) < (2 ^ 254 : ℤ) := q_lt_2_254_Z
  have hAZ : (montANat : ℤ) < (2 ^ 254 : ℤ) := by norm_num [montANat]
  exact lin_eq2 hsq hkq h254 h515 hx1Z hx2Z hx3Z hqZ hAZ (mul_self_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rnsLimit_gt_Z (by positivity)

theorem eq2_abs_bound_28 {lam x1 x2 x3 k2 : ℕ}
    (hlam : lam < 2 ^ 254) (hx1 : x1 < 2 ^ 254) (hx2 : x2 < 2 ^ 254) (hx3 : x3 < 2 ^ 254)
    (hk2 : k2 < 2 ^ 255) :
    2 * |(lam : ℤ) * (lam : ℤ) - (x1 : ℤ) - (x2 : ℤ) - (x3 : ℤ) - (q : ℤ) * (k2 : ℤ) +
      (4 * (q : ℤ) - (montANat : ℤ))| < (rnsLimitTrunc 31 : ℤ) := by
  have hsq : (lam : ℤ) * (lam : ℤ) < (2 ^ 508 : ℤ) := by
    have hlamZ : (lam : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hlam
    calc (lam : ℤ) * (lam : ℤ)
        ≤ (lam : ℤ) * (2 ^ 254 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hlamZ) (Nat.cast_nonneg _)
      _ < (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) := mul_lt_mul_of_pos_right hlamZ (by positivity)
      _ = (2 ^ (254 + 254) : ℤ) := (pow_add (2 : ℤ) 254 254).symm
  have hkq : (q : ℤ) * (k2 : ℤ) < 2 * (2 ^ 508 : ℤ) := by
    have hk2Z : (k2 : ℤ) < 2 * (2 ^ 254 : ℤ) := by
      have : 2 * 2 ^ 254 = 2 ^ 255 := by rw [← pow_succ']
      rw [← this] at hk2; exact_mod_cast hk2
    have hqZ : (q : ℤ) < (2 ^ 254 : ℤ) := q_lt_2_254_Z
    calc (q : ℤ) * (k2 : ℤ)
        ≤ (q : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_le_mul_of_nonneg_left (le_of_lt hk2Z) (Nat.cast_nonneg _)
      _ < (2 ^ 254 : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 2 * ((2 ^ 254 : ℤ) * (2 ^ 254 : ℤ)) := by ring
      _ = 2 * (2 ^ (254 + 254) : ℤ) := by rw [← pow_add]
  have h254 : (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 254 < 508))
  have hx1Z : (x1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx1
  have hx2Z : (x2 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx2
  have hx3Z : (x3 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hx3
  have hqZ : (q : ℤ) < (2 ^ 254 : ℤ) := q_lt_2_254_Z
  have hAZ : (montANat : ℤ) < (2 ^ 254 : ℤ) := by norm_num [montANat]
  have hsq0 : (0 : ℤ) ≤ (lam : ℤ) * (lam : ℤ) := mul_self_nonneg _
  have hkq0 : (0 : ℤ) ≤ (q : ℤ) * (k2 : ℤ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h4 : 8 * (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
    have : 8 * 2 ^ 254 < 2 ^ 508 := by
      calc 8 * 2 ^ 254 = 2 ^ 3 * 2 ^ 254 := by norm_num
        _ = 2 ^ (3 + 254) := (pow_add 2 3 254).symm
        _ < 2 ^ 508 := Nat.pow_lt_pow_right (by decide) (by decide)
    exact_mod_cast this
  have h515 : (6 * 2 ^ 508 : ℤ) = 6 * (2 ^ 508 : ℤ) := rfl
  exact lin_eq2 hsq hkq h4 h515 hx1Z hx2Z hx3Z hqZ hAZ hsq0 hkq0
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast rnsLimitTrunc31_gt) (by positivity)

theorem finalize_reduce_abs_bound {v qWit : ℕ} {Y : ℤ}
    (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ))
    (hv : v < 2 ^ 254) (hqw : qWit < 2 ^ 259)
    (hY : |Y| ≤ 11 * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ)) :
    2 * |Y - (v : ℤ) - (q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ)| < (rnsLimit : ℤ) := by
  have hvZ : |(v : ℤ)| < (2 ^ 254 : ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hv
  have h4 : |-(q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ)| ≤ (qOff : ℤ) * (q : ℤ) := by
    have hqwZ : (qWit : ℤ) < 2 * (qOff : ℤ) := by
      have : 2 * qOff = 2 ^ 259 := by rw [qOff, ← pow_succ']
      rw [← this] at hqw; exact_mod_cast hqw
    have hqpos : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have hre : -(q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ) =
        ((qOff : ℤ) - (qWit : ℤ)) * (q : ℤ) := by ring
    rw [hre, abs_mul, abs_of_nonneg hqpos]
    have hab : |(qOff : ℤ) - (qWit : ℤ)| ≤ (qOff : ℤ) := by
      rw [abs_le]; constructor <;> omega
    exact mul_le_mul_of_nonneg_right hab hqpos
  have h5 : (qOff : ℤ) * (q : ℤ) < 13 * (2 ^ 508 : ℤ) := qOff_mul_q_lt
  have h6 : (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 254 < 508))
  have htri : |Y - (v : ℤ) - (q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ)| ≤
      |Y| + |(v : ℤ)| + |-(q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ)| := by
    have heq : Y - (v : ℤ) - (q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ) =
        (Y + -(v : ℤ)) + (-(q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ)) := by ring
    rw [heq]
    calc _ ≤ |Y + -(v : ℤ)| + |-(q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ)| := abs_add_le _ _
      _ ≤ (|Y| + |-(v : ℤ)|) + |-(q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ)| := by
            linarith [abs_add_le Y (-(v : ℤ))]
      _ = |Y| + |(v : ℤ)| + |-(q : ℤ) * (qWit : ℤ) + (qOff : ℤ) * (q : ℤ)| := by rw [abs_neg]
  have h513 : (13 * 2 ^ 508 : ℤ) = 13 * (2 ^ 508 : ℤ) := rfl
  have h515 : (54 * 2 ^ 508 : ℤ) = 54 * (2 ^ 508 : ℤ) := rfl
  exact lin_fin htri hY hvZ (le_trans h4 (le_of_lt h5)) h6 h513 h515 hlim (by positivity)

theorem mulModEq_abs_bound {a b c k : ℕ}
    (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) (hc : c < 2 ^ 254) (hk : k < 2 ^ 255) :
    2 * |(a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLimit : ℤ) := by
  have hab : (a : ℤ) * (b : ℤ) < (2 ^ 508 : ℤ) := by
    have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
    have hbZ : (b : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hb
    calc (a : ℤ) * (b : ℤ)
        ≤ (a : ℤ) * (2 ^ 254 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hbZ) (Nat.cast_nonneg _)
      _ < (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) := mul_lt_mul_of_pos_right haZ (by positivity)
      _ = (2 ^ (254 + 254) : ℤ) := (pow_add (2 : ℤ) 254 254).symm
  have hkq : (q : ℤ) * (k : ℤ) < 2 * (2 ^ 508 : ℤ) := by
    have hkZ : (k : ℤ) < 2 * (2 ^ 254 : ℤ) := by
      have : 2 * 2 ^ 254 = 2 ^ 255 := by rw [← pow_succ']
      rw [← this] at hk; exact_mod_cast hk
    have hqZ : (q : ℤ) < (2 ^ 254 : ℤ) := q_lt_2_254_Z
    calc (q : ℤ) * (k : ℤ)
        ≤ (q : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_le_mul_of_nonneg_left (le_of_lt hkZ) (Nat.cast_nonneg _)
      _ < (2 ^ 254 : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 2 * ((2 ^ 254 : ℤ) * (2 ^ 254 : ℤ)) := by ring
      _ = 2 * (2 ^ (254 + 254) : ℤ) := by rw [← pow_add]
  have h254 : (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 254 < 508))
  have h515 : (6 * 2 ^ 508 : ℤ) = 6 * (2 ^ 508 : ℤ) := rfl
  have hcZ : (c : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hc
  exact lin_mul hab hkq h254 h515 hcZ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _) rnsLimit_gt_Z (by positivity)

/-! ## 1. `witnessPair514`: nondeterministic `(Word 254 × Word 259)` allocator -/

def split514 (w : Word 513) : Word 254 × Word 259 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 259 => w[254 + i.val]'(by omega))

def witnessPair514 (ir : Witgen.WitgenIR K 513) : Circuit K (Word 254 × Word 259) := do
  let w ← allocWord 513 ir
  pure (split514 w)

theorem witnessPair514_cost (ir : Witgen.WitgenIR K 513) :
    CostIs (witnessPair514 ir) ⟨513, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost 513 ir) fun _ => CostIs.pure _) (count_add_zero _)

theorem witnessPair514_elab (ir : Witgen.WitgenIR K 513) :
    ElabSpec (witnessPair514 ir) 513 :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 513 ir) fun _ => ElabSpec.pure _) (by omega)

theorem witnessPair514_checked {aff : Prop} (ir : Witgen.WitgenIR K 513) (hir : IsIR ir) :
    Checked aff (witnessPair514 ir) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 513 ir hir) fun w hw =>
  Checked.pure (split514 w) fun h =>
    ⟨fun i hi => by
       show Affine ((split514 w).1[i])
       simp only [split514, Vector.getElem_ofFn]
       exact hw h i (by omega),
     fun i hi => by
       show Affine ((split514 w).2[i])
       simp only [split514, Vector.getElem_ofFn]
       exact hw h (254 + i) (by omega)⟩

theorem witnessPair514_safe {m : ℕ} (ir : Witgen.WitgenIR K 513)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (witnessPair514 ir) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (allocWord_safe ir hir) fun _ _ w hw =>
  Safe.pure (split514 w) fun _ hk =>
    ⟨fun i hi => by simp only [split514, Vector.getElem_ofFn]; exact (hw i (by omega)).mono hk,
     fun i hi => by simp only [split514, Vector.getElem_ofFn]; exact (hw (254 + i) (by omega)).mono hk⟩

theorem witnessPair514_sound (env : Environment K) (ir : Witgen.WitgenIR K 513) :
    soundJudge env (witnessPair514 ir) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 513 ir) fun _ _ => soundJudge.pure _ trivial

theorem witnessPair514_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 513)
    {va vb : ℕ} (hva : va < 2 ^ 254) (hvb : vb < 2 ^ 259)
    (heval : ir.eval env = pairBits514Vec va vb) :
    completeJudge env (witnessPair514 ir) (fun r =>
      wordVal env.toEnvironment r.1 = va ∧ wordVal env.toEnvironment r.2 = vb) :=
  completeJudge.bind (allocWord_complete env 513 ir) fun w hw =>
  completeJudge.pure (split514 w) (by
    have hbit : ∀ i (hi : i < 513), w[i].eval env.toEnvironment = (pairBits514Vec va vb)[i] := by
      intro i hi
      have := congrArg (fun v : Vector K 513 => v[i]) (hw.trans heval)
      simpa using this
    exact ⟨wordVal_pairBits514_fst env.toEnvironment hva hbit,
           wordVal_pairBits514_snd env.toEnvironment hvb hbit⟩)

/-! ## 2. `MontRnsState` & `montRnsInit` -/

attribute [local irreducible] toRns rnsSub rnsMulSub rnsAssertQuadLinZero rnsAssertQuadLinZeroP2
  assertLtQ modSubQ witnessPair509 witnessPair514

structure MontRnsState where
  x    : Word 254
  xRns : RnsVal
  yRns : RnsVal
  yWit : Word 254
  qWit : Word 259

def MontRnsState.Affine (st : MontRnsState) : Prop :=
  GF2Core.AffineW st.x ∧ RnsAffine st.xRns ∧ RnsAffine st.yRns ∧
  GF2Core.AffineW st.yWit ∧ GF2Core.AffineW st.qWit

def MontRnsState.Reads (m : ℕ) (st : MontRnsState) : Prop :=
  ReadsW m st.x ∧ RnsReads m st.xRns ∧ RnsReads m st.yRns ∧
  ReadsW m st.yWit ∧ ReadsW m st.qWit

theorem MontRnsState.Reads.mono {m m' : ℕ} {st : MontRnsState}
    (h : st.Reads m) (hle : m ≤ m') : st.Reads m' :=
  ⟨readsW_mono h.1 hle, rnsReads_mono hle h.2.1, rnsReads_mono hle h.2.2.1,
   readsW_mono h.2.2.2.1 hle, readsW_mono h.2.2.2.2 hle⟩

def MontRnsState.SoundInv (env : Environment K) (step : ℕ) (P : MontPoint) (st : MontRnsState) : Prop :=
  ∃ Y : ℤ,
    RnsRepresents env st.xRns (wordVal env st.x : ℤ) ∧
    RnsRepresents env st.yRns Y ∧
    |Y| ≤ (step : ℤ) * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ) ∧
    (⟨(wordVal env st.x : Fq), (Y : Fq)⟩ : MontPoint) = P

def MontRnsState.CompleteInv (env : Environment K) (step : ℕ) (P : MontPoint) (st : MontRnsState) : Prop :=
  wordVal env st.x < q ∧
  wordVal env st.yWit < q ∧
  |((wordVal env st.qWit : ℤ) - (qOff : ℤ))| ≤ (step : ℤ) * (q : ℤ) ∧
  RnsRepresents env st.xRns (wordVal env st.x : ℤ) ∧
  RnsRepresents env st.yRns ((wordVal env st.yWit : ℤ) + ((wordVal env st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) ∧
  (⟨(wordVal env st.x : Fq), (wordVal env st.yWit : Fq)⟩ : MontPoint) = P

def montRnsInit (x0 y0 : Word 254) : Circuit K MontRnsState := do
  let x0Rns ← toRns x0
  let y0Rns ← toRns y0
  pure ⟨x0, x0Rns, y0Rns, y0, constWord 259 qOff⟩

def montRnsInitCost : Count := toRnsCost 254 + toRnsCost 254
def montRnsInitElab : ℕ := toRnsElab 254 + toRnsElab 254

theorem montRnsInit_cost (x0 y0 : Word 254) :
    CostIs (montRnsInit x0 y0) montRnsInitCost :=
  costIs_eq
    (CostIs.bind (toRns_cost x0) fun _ =>
     CostIs.bind (toRns_cost y0) fun _ =>
     CostIs.pure _)
    (by simp [montRnsInitCost, count_add_zero])

theorem montRnsInit_elab (x0 y0 : Word 254) :
    ElabSpec (montRnsInit x0 y0) montRnsInitElab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab x0) fun _ =>
     ElabSpec.bind (toRns_elab y0) fun _ =>
     ElabSpec.pure _)
    (by simp [montRnsInitElab])

theorem montRnsInit_checked {aff : Prop} (x0 y0 : Word 254)
    (hx0 : aff → GF2Core.AffineW x0) (hy0 : aff → GF2Core.AffineW y0) :
    Checked aff (montRnsInit x0 y0) MontRnsState.Affine :=
  Checked.bind (toRns_checked hx0) fun x0Rns hx0r =>
  Checked.bind (toRns_checked hy0) fun y0Rns hy0r =>
  Checked.pure _ fun h => ⟨hx0 h, hx0r h, hy0r h, hy0 h, affine_constWord 259 qOff⟩

theorem montRnsInit_safe {m : ℕ} (x0 y0 : Word 254)
    (hx0 : ReadsW m x0) (hy0 : ReadsW m y0) :
    Safe m (montRnsInit x0 y0) (fun m' st => st.Reads m') :=
  Safe.bind (toRns_safe hx0) fun _ hm1 x0Rns hx0r =>
  Safe.bind (toRns_safe (readsW_mono hy0 hm1)) fun m2 hm2 y0Rns hy0r =>
  Safe.pure _ fun _ hm3 =>
    ⟨readsW_mono hx0 (le_trans hm1 (le_trans hm2 hm3)),
     rnsReads_mono (le_trans hm2 hm3) hx0r,
     rnsReads_mono hm3 hy0r,
     readsW_mono hy0 (le_trans hm1 (le_trans hm2 hm3)),
     reads_constWord _ 259 qOff⟩

theorem montRnsInit_sound (env : Environment K) (x0 y0 : Word 254) (P : MontPoint)
    (hP : (⟨(wordVal env x0 : Fq), (wordVal env y0 : Fq)⟩ : MontPoint) = P) :
    soundJudge env (montRnsInit x0 y0) (fun st => st.SoundInv env 0 P) :=
  soundJudge.bind (toRns_sound env pow2W_le_254 x0) fun x0Rns hx0r =>
  soundJudge.bind (toRns_sound env pow2W_le_254 y0) fun y0Rns hy0r =>
  soundJudge.pure _ ⟨(wordVal env y0 : ℤ), hx0r, hy0r, by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hlt : (wordVal env y0 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env y0
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact le_of_lt hlt, by simpa only [Int.cast_natCast] using hP⟩

theorem montRnsInit_complete (env : ProverEnvironment K) (x0 y0 : Word 254) (P : MontPoint)
    (hx0 : wordVal env.toEnvironment x0 < q) (hy0 : wordVal env.toEnvironment y0 < q)
    (hP : (⟨(wordVal env.toEnvironment x0 : Fq), (wordVal env.toEnvironment y0 : Fq)⟩ : MontPoint) = P) :
    completeJudge env (montRnsInit x0 y0) (fun st => st.CompleteInv env.toEnvironment 0 P) :=
  completeJudge.bind (toRns_complete env pow2W_le_254 x0) fun x0Rns hx0r =>
  completeJudge.bind (toRns_complete env pow2W_le_254 y0) fun y0Rns hy0r =>
  completeJudge.pure _ (by
    have hqOff_lt : qOff < 2 ^ 259 := by rw [qOff]; decide
    have hqw : wordVal env.toEnvironment (constWord 259 qOff) = qOff := by
      rw [wordVal_constWord, Nat.mod_eq_of_lt hqOff_lt]
    refine ⟨hx0, hy0, ?_, hx0r, ?_, hP⟩
    · rw [hqw]; simp only [sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
    · rw [hqw]; simpa only [sub_self, zero_mul, add_zero] using hy0r)

/-! ## 3. `montAddStepRns`: Deferred-`Y` RNS Montgomery Addition (Split 2-Phase) -/

def montAddStepLam (st : MontRnsState) (x2 y2 : Word 254) : Circuit K (RnsVal × Word 254 × RnsVal) := do
  let x2Rns ← toRns x2
  let y2Rns ← toRns y2
  let dx1 ← rnsSub x2Rns st.xRns
  let (lam, k1Off) ← witnessPair514 (divModQDeferredIR st.x st.yWit st.qWit x2 y2)
  let lamRns ← toRns lam
  let k1Rns ← toRns k1Off
  rnsAssertQuadLinZero (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))
  pure (x2Rns, lam, lamRns)

def montAddStepLamCost : Count :=
  toRnsCost 254 + toRnsCost 254 + rnsSubCost + ⟨513, 0⟩ +
  toRnsCost 254 + toRnsCost 259 +
  rnsAssertQuadLinZeroCost .mul 1 1 q ((qOff : ℤ) * (q : ℤ))

def montAddStepLamElab : ℕ :=
  toRnsElab 254 + toRnsElab 254 + rnsSubElab + 513 +
  toRnsElab 254 + toRnsElab 259 +
  rnsAssertQuadLinZeroElab .mul 1 1 q ((qOff : ℤ) * (q : ℤ))

theorem montAddStepLam_cost (st : MontRnsState) (x2 y2 : Word 254) :
    CostIs (montAddStepLam st x2 y2) montAddStepLamCost :=
  costIs_eq
    (CostIs.bind (toRns_cost x2) fun x2Rns =>
     CostIs.bind (toRns_cost y2) fun y2Rns =>
     CostIs.bind (rnsSub_cost x2Rns st.xRns) fun dx1 =>
     CostIs.bind (witnessPair514_cost _) fun lk1 =>
     CostIs.bind (toRns_cost lk1.1) fun lamRns =>
     CostIs.bind (toRns_cost lk1.2) fun k1Rns =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroCost .mul 1 1 q ((qOff : ℤ) * (q : ℤ)))
       (rnsAssertQuadLinZero_cost (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))) rfl) fun _ =>
     CostIs.pure _)
    (by simp only [montAddStepLamCost, count_add_zero, count_add_assoc])

theorem montAddStepLam_elab (st : MontRnsState) (x2 y2 : Word 254) :
    ElabSpec (montAddStepLam st x2 y2) montAddStepLamElab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab x2) fun x2Rns =>
     ElabSpec.bind (toRns_elab y2) fun y2Rns =>
     ElabSpec.bind (rnsSub_elab x2Rns st.xRns) fun dx1 =>
     ElabSpec.bind (witnessPair514_elab _) fun lk1 =>
     ElabSpec.bind (toRns_elab lk1.1) fun lamRns =>
     ElabSpec.bind (toRns_elab lk1.2) fun k1Rns =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroElab .mul 1 1 q ((qOff : ℤ) * (q : ℤ)))
       (rnsAssertQuadLinZero_elab (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))) rfl) fun _ =>
     ElabSpec.pure _)
    (by simp only [montAddStepLamElab, Nat.add_zero, Nat.add_assoc])

theorem montAddStepLam_checked {aff : Prop} (st : MontRnsState) (x2 y2 : Word 254)
    (hst : aff → st.Affine) (hx2 : aff → GF2Core.AffineW x2) (hy2 : aff → GF2Core.AffineW y2) :
    Checked aff (montAddStepLam st x2 y2) (fun r => RnsAffine r.1 ∧ GF2Core.AffineW r.2.1 ∧ RnsAffine r.2.2) :=
  Checked.bind (toRns_checked hx2) fun x2Rns hx2r =>
  Checked.bind (toRns_checked hy2) fun y2Rns hy2r =>
  Checked.bind (rnsSub_checked hx2r (fun h => (hst h).2.1)) fun dx1 hdx1 =>
  Checked.bind (witnessPair514_checked _ (isIR_divModQDeferredIR st.x st.yWit st.qWit x2 y2)) fun lk1 hlk1 =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).1)) fun lamRns hlamr =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).2)) fun k1Rns hk1r =>
  Checked.bind (rnsAssertQuadLinZero_checked (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))
    (fun h => ⟨hlamr h, hdx1 h⟩)
    (fun h x hx => by simp at hx; subst hx; exact (hst h).2.2.1)
    (fun h x hx => by simp at hx; subst hx; exact hy2r h) hk1r) fun _ _ =>
  Checked.pure _ fun h => ⟨hx2r h, (hlk1 h).1, hlamr h⟩

theorem montAddStepLam_safe {m : ℕ} (st : MontRnsState) (x2 y2 : Word 254)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hy2 : ReadsW m y2) :
    Safe m (montAddStepLam st x2 y2) (fun m' r => RnsReads m' r.1 ∧ ReadsW m' r.2.1 ∧ RnsReads m' r.2.2) :=
  Safe.bind (toRns_safe hx2) fun _ hm1 x2Rns hx2r =>
  Safe.bind (toRns_safe (readsW_mono hy2 hm1)) fun _ hm2 y2Rns hy2r =>
  have h12 := le_trans hm1 hm2
  Safe.bind (rnsSub_safe (rnsReads_mono hm2 hx2r) (rnsReads_mono h12 hst.2.1)) fun _ hm3 dx1 hdx1 =>
  have h13 := le_trans h12 hm3
  Safe.bind (witnessPair514_safe _ fun k hk _ _ hag =>
    eval_divModQDeferredIR_congr st.x st.yWit st.qWit x2 y2
      (fun i hi => (hst.1 i hi).mono (le_trans h13 hk) _ _ hag)
      (fun i hi => (hst.2.2.2.1 i hi).mono (le_trans h13 hk) _ _ hag)
      (fun i hi => (hst.2.2.2.2 i hi).mono (le_trans h13 hk) _ _ hag)
      (fun i hi => (hx2 i hi).mono (le_trans h13 hk) _ _ hag)
      (fun i hi => (hy2 i hi).mono (le_trans h13 hk) _ _ hag)) fun _ hm4 lk1 hlk1 =>
  have h14 := le_trans h13 hm4
  Safe.bind (toRns_safe hlk1.1) fun _ hm5 lamRns hlamr =>
  Safe.bind (toRns_safe (readsW_mono hlk1.2 hm5)) fun _ hm6 k1Rns hk1r =>
  have h46 := le_trans hm5 hm6
  have h16 := le_trans h14 h46
  Safe.bind (rnsAssertQuadLinZero_safe (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))
    ⟨rnsReads_mono hm6 hlamr, rnsReads_mono (le_trans hm4 h46) hdx1⟩
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h16 hst.2.2.1)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono (le_trans (le_trans hm3 hm4) h46) hy2r)
    hk1r) fun _ hm7 _ _ =>
  Safe.pure _ fun _ hm8 =>
    have h48 := le_trans (le_trans h46 hm7) hm8
    ⟨rnsReads_mono (le_trans (le_trans hm2 (le_trans hm3 hm4)) h48) hx2r,
     readsW_mono hlk1.1 h48,
     rnsReads_mono (le_trans (le_trans hm6 hm7) hm8) hlamr⟩

def montAddStepXY (st : MontRnsState) (x2 : Word 254) (x2Rns : RnsVal)
    (lam : Word 254) (lamRns : RnsVal) : Circuit K MontRnsState := do
  let (x3, k2) ← witnessPair509 (montX3IR lam st.x x2)
  let x3Rns ← toRns x3
  let k2Rns ← toRns k2
  rnsAssertQuadLinZeroP2 (pw := 31) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [st.xRns, x2Rns, x3Rns] k2Rns q (4 * (q : ℤ) - (montANat : ℤ))
  let dx2 ← rnsSub st.xRns x3Rns
  let yNewRns ← rnsMulSub lamRns dx2 st.yRns
  let (y3Wit, qNext) ← witnessPair514 (montY3DeferredIR lam st.x x3 st.yWit st.qWit)
  pure ⟨x3, x3Rns, yNewRns, y3Wit, qNext⟩

def montAddStepXYCost : Count :=
  ⟨509, 0⟩ + toRnsCost 254 + toRnsCost 255 +
  rnsAssertQuadLinZeroP2Cost 31 .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)) +
  rnsSubCost + rnsMulSubCost + ⟨513, 0⟩

def montAddStepXYElab : ℕ :=
  509 + toRnsElab 254 + toRnsElab 255 +
  rnsAssertQuadLinZeroP2Elab 31 .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)) +
  rnsSubElab + rnsMulSubElab + 513

theorem montAddStepXY_cost (st : MontRnsState) (x2 : Word 254) (x2Rns : RnsVal)
    (lam : Word 254) (lamRns : RnsVal) :
    CostIs (montAddStepXY st x2 x2Rns lam lamRns) montAddStepXYCost :=
  costIs_eq
    (CostIs.bind (witnessPair509_cost _) fun xk2 =>
     CostIs.bind (toRns_cost xk2.1) fun x3Rns =>
     CostIs.bind (toRns_cost xk2.2) fun k2Rns =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 31 .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)))
       (rnsAssertQuadLinZeroP2_cost (pw := 31) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [st.xRns, x2Rns, x3Rns] k2Rns q (4 * (q : ℤ) - (montANat : ℤ))) rfl) fun _ =>
     CostIs.bind (rnsSub_cost st.xRns x3Rns) fun dx2 =>
     CostIs.bind (rnsMulSub_cost lamRns dx2 st.yRns) fun _ =>
     CostIs.bind (witnessPair514_cost _) fun _ =>
     CostIs.pure _)
    (by simp only [montAddStepXYCost, count_add_zero, count_add_assoc])

theorem montAddStepXY_elab (st : MontRnsState) (x2 : Word 254) (x2Rns : RnsVal)
    (lam : Word 254) (lamRns : RnsVal) :
    ElabSpec (montAddStepXY st x2 x2Rns lam lamRns) montAddStepXYElab :=
  ElabSpec.eq
    (ElabSpec.bind (witnessPair509_elab _) fun xk2 =>
     ElabSpec.bind (toRns_elab xk2.1) fun x3Rns =>
     ElabSpec.bind (toRns_elab xk2.2) fun k2Rns =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 31 .sqr 0 3 q (4 * (q : ℤ) - (montANat : ℤ)))
       (rnsAssertQuadLinZeroP2_elab (pw := 31) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [st.xRns, x2Rns, x3Rns] k2Rns q (4 * (q : ℤ) - (montANat : ℤ))) rfl) fun _ =>
     ElabSpec.bind (rnsSub_elab st.xRns x3Rns) fun dx2 =>
     ElabSpec.bind (rnsMulSub_elab lamRns dx2 st.yRns) fun _ =>
     ElabSpec.bind (witnessPair514_elab _) fun _ =>
     ElabSpec.pure _)
    (by simp only [montAddStepXYElab, Nat.add_zero, Nat.add_assoc])

theorem montAddStepXY_checked {aff : Prop} (st : MontRnsState) (x2 : Word 254) (x2Rns : RnsVal)
    (lam : Word 254) (lamRns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hlamr : aff → RnsAffine lamRns) :
    Checked aff (montAddStepXY st x2 x2Rns lam lamRns) MontRnsState.Affine :=
  Checked.bind (witnessPair509_checked _ (isIR_montX3IR lam st.x x2)) fun xk2 hxk2 =>
  Checked.bind (toRns_checked (fun h => (hxk2 h).1)) fun x3Rns hx3r =>
  Checked.bind (toRns_checked (fun h => (hxk2 h).2)) fun k2Rns hk2r =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 31) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [st.xRns, x2Rns, x3Rns] k2Rns q (4 * (q : ℤ) - (montANat : ℤ))
    hlamr (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact (hst h).2.1
                      · exact hx2r h
                      · exact hx3r h) hk2r) fun _ _ =>
  Checked.bind (rnsSub_checked (fun h => (hst h).2.1) hx3r) fun dx2 hdx2 =>
  Checked.bind (rnsMulSub_checked hlamr hdx2 (fun h => (hst h).2.2.1)) fun yNewRns hyNew =>
  Checked.bind (witnessPair514_checked _ (isIR_montY3DeferredIR lam st.x xk2.1 st.yWit st.qWit)) fun yq hyq =>
  Checked.pure _ fun h => ⟨(hxk2 h).1, hx3r h, hyNew h, (hyq h).1, (hyq h).2⟩

theorem montAddStepXY_safe {m : ℕ} (st : MontRnsState) (x2 : Word 254) (x2Rns : RnsVal)
    (lam : Word 254) (lamRns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hx2r : RnsReads m x2Rns)
    (hlam : ReadsW m lam) (hlamr : RnsReads m lamRns) :
    Safe m (montAddStepXY st x2 x2Rns lam lamRns) (fun m' st' => st'.Reads m') :=
  Safe.bind (witnessPair509_safe _ fun k hk _ _ hag =>
    eval_montX3IR_congr lam st.x x2
      (fun i hi => (hlam i hi).mono hk _ _ hag)
      (fun i hi => (hst.1 i hi).mono hk _ _ hag)
      (fun i hi => (hx2 i hi).mono hk _ _ hag)) fun _ hm1 xk2 hxk2 =>
  Safe.bind (toRns_safe hxk2.1) fun _ hm2 x3Rns hx3r =>
  Safe.bind (toRns_safe (readsW_mono hxk2.2 hm2)) fun _ hm3 k2Rns hk2r =>
  have h13 := le_trans hm1 (le_trans hm2 hm3)
  Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 31) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [st.xRns, x2Rns, x3Rns] k2Rns q (4 * (q : ℤ) - (montANat : ℤ))
    (rnsReads_mono h13 hlamr) (fun _ hx => by simp at hx)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl
                    · exact rnsReads_mono h13 hst.2.1
                    · exact rnsReads_mono h13 hx2r
                    · exact rnsReads_mono hm3 hx3r)
    hk2r) fun _ hm4 _ _ =>
  have h14 := le_trans h13 hm4
  Safe.bind (rnsSub_safe (rnsReads_mono h14 hst.2.1) (rnsReads_mono (le_trans hm3 hm4) hx3r)) fun _ hm5 dx2 hdx2 =>
  have h15 := le_trans h14 hm5
  Safe.bind (rnsMulSub_safe (rnsReads_mono h15 hlamr) hdx2 (rnsReads_mono h15 hst.2.2.1)) fun _ hm6 yNewRns hyNew =>
  have h16 := le_trans h15 hm6
  have h26 := le_trans (le_trans (le_trans hm2 hm3) hm4) (le_trans hm5 hm6)
  Safe.bind (witnessPair514_safe _ fun k hk _ _ hag =>
    eval_montY3DeferredIR_congr lam st.x xk2.1 st.yWit st.qWit
      (fun i hi => (hlam i hi).mono (le_trans h16 hk) _ _ hag)
      (fun i hi => (hst.1 i hi).mono (le_trans h16 hk) _ _ hag)
      (fun i hi => (hxk2.1 i hi).mono (le_trans h26 hk) _ _ hag)
      (fun i hi => (hst.2.2.2.1 i hi).mono (le_trans h16 hk) _ _ hag)
      (fun i hi => (hst.2.2.2.2 i hi).mono (le_trans h16 hk) _ _ hag)) fun _ hm7 yq hyq =>
  Safe.pure _ fun _ hm8 =>
    ⟨readsW_mono hxk2.1 (le_trans h26 (le_trans hm7 hm8)),
     rnsReads_mono (le_trans (le_trans (le_trans hm3 hm4) (le_trans hm5 hm6)) (le_trans hm7 hm8)) hx3r,
     rnsReads_mono (le_trans hm7 hm8) hyNew,
     readsW_mono hyq.1 hm8,
     readsW_mono hyq.2 hm8⟩

attribute [local irreducible] montAddStepLam montAddStepXY

def montAddStepRns (st : MontRnsState) (x2 y2 : Word 254) : Circuit K MontRnsState := do
  let r ← montAddStepLam st x2 y2
  montAddStepXY st x2 r.1 r.2.1 r.2.2

def montAddStepRnsCost : Count := montAddStepLamCost + montAddStepXYCost

def montAddStepRnsElab : ℕ := montAddStepLamElab + montAddStepXYElab

theorem montAddStepRns_cost (st : MontRnsState) (x2 y2 : Word 254) :
    CostIs (montAddStepRns st x2 y2) montAddStepRnsCost :=
  CostIs.bind (montAddStepLam_cost st x2 y2) fun r =>
  montAddStepXY_cost st x2 r.1 r.2.1 r.2.2

theorem montAddStepRns_elab (st : MontRnsState) (x2 y2 : Word 254) :
    ElabSpec (montAddStepRns st x2 y2) montAddStepRnsElab :=
  ElabSpec.bind (montAddStepLam_elab st x2 y2) fun r =>
  montAddStepXY_elab st x2 r.1 r.2.1 r.2.2

theorem montAddStepRns_checked {aff : Prop} (st : MontRnsState) (x2 y2 : Word 254)
    (hst : aff → st.Affine) (hx2 : aff → GF2Core.AffineW x2) (hy2 : aff → GF2Core.AffineW y2) :
    Checked aff (montAddStepRns st x2 y2) MontRnsState.Affine :=
  Checked.bind (montAddStepLam_checked st x2 y2 hst hx2 hy2) fun r hr =>
  montAddStepXY_checked st x2 r.1 r.2.1 r.2.2 hst (fun h => (hr h).1) (fun h => (hr h).2.2)

theorem montAddStepRns_safe {m : ℕ} (st : MontRnsState) (x2 y2 : Word 254)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hy2 : ReadsW m y2) :
    Safe m (montAddStepRns st x2 y2) (fun m' st' => st'.Reads m') :=
  Safe.bind (montAddStepLam_safe st x2 y2 hst hx2 hy2) fun _ hm1 r hr =>
  montAddStepXY_safe st x2 r.1 r.2.1 r.2.2
    ⟨readsW_mono hst.1 hm1, rnsReads_mono hm1 hst.2.1, rnsReads_mono hm1 hst.2.2.1,
     readsW_mono hst.2.2.2.1 hm1, readsW_mono hst.2.2.2.2 hm1⟩
    (readsW_mono hx2 hm1) hr.1 hr.2.1 hr.2.2

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns
