import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.FiniteRectangle
import Solution.BabyJubJubScalarMulGF2.LowLinear33
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.Rectangle33Actual
import Solution.BabyJubJubScalarMulGF2.SharpTail33

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

private theorem bitBound (env : Environment K) (a : Wire) :
    0 ≤ ((a.eval env).val : ℤ) ∧ ((a.eval env).val : ℤ) ≤ 1 := by
  constructor
  · positivity
  · have h : (a.eval env).val ≤ 1 := by
      rcases f2_cases (a.eval env) with h | h <;> rw [h] <;> decide
    exact_mod_cast h

/-- Full 33 by 33 high rectangle, including the extra slope carry bit. -/
theorem actualRectangle33_interval (env : Environment K) (a b : List Wire)
    (ha : a.length = 33) (hb : b.length = 33) :
    let A := ∑ i ∈ Finset.range 33, (2:ℤ)^i * (((a.getD i 0).eval env).val : ℤ)
    let B := ∑ j ∈ Finset.range 33, (2:ℤ)^j * (((b.getD j 0).eval env).val : ℤ)
    let F := A + B - (bucketValue env (rectangleBuckets a b 33 0 42) : ℤ)
    0 ≤ (2:ℤ)^33*F - 2*A*B ∧ (2:ℤ)^33*F - 2*A*B ≤ 33*(2:ℤ)^33 := by
  dsimp only
  have hr := actualRectangle33 env a b ha hb
  have ht := lowTail33_double_le_linear env a b
  have hu := antiDiagonal33_le_low env a b
  have hc := antiDiagonal33_popcount_bound env a b
  have hl := lowLinear33 (fun i => (((a.getD i 0).eval env).val : ℤ))
    (fun j => (((b.getD j 0).eval env).val : ℤ))
  have hp := weighted_rectangle_split 33 33 33
    (fun i => (((a.getD i 0).eval env).val : ℤ))
    (fun j => (((b.getD j 0).eval env).val : ℤ))
  have hh : (∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
      if 33 ≤ i+j then (2:ℤ)^(i+j) * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) else 0) =
      (2:ℤ)^33 * (∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
      if 33 ≤ i+j then (2:ℤ)^(i+j-33) * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : 33 ≤ i+j
    · simp only [h, if_true]
      have he : 33 + (i+j-33) = i+j := by omega
      conv_lhs => rw [← he, pow_add]
      ring
    · simp [h]
  rw [hh] at hp
  have hA : (0:ℤ) ≤ ∑ i ∈ Finset.range 33, (2:ℤ)^i * (((a.getD i 0).eval env).val : ℤ) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (pow_nonneg (by norm_num) _) (Int.natCast_nonneg _)
  have hB : (0:ℤ) ≤ ∑ j ∈ Finset.range 33, (2:ℤ)^j * (((b.getD j 0).eval env).val : ℤ) := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (pow_nonneg (by norm_num) _) (Int.natCast_nonneg _)
  norm_num only [show (2:ℤ)^33 = 8589934592 by norm_num,
    show (2:ℤ)^32 = 4294967296 by norm_num] at *
  constructor <;> nlinarith
end GF2BatchTileTree.HighWindow
