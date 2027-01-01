import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleColumnSemantics
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

/-- Each input pair appears in at most one output column. -/
theorem diagonal_sum (n h total v : ℕ) :
    (∑ k ∈ Finset.range n, if total = h+k then 2^k*v else 0) =
      if h ≤ total ∧ total < h+n then 2^(total-h)*v else 0 := by
  by_cases hp : h ≤ total ∧ total < h+n
  · have hk : total-h ∈ Finset.range n := by simp; omega
    rw [if_pos hp, Finset.sum_eq_single_of_mem (total-h) hk]
    · have heq : total = h+(total-h) := by omega
      rw [if_pos heq]
    · intro j hj hne
      have heq : total ≠ h+j := by omega
      rw [if_neg heq]
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    have heq : total ≠ h+j := by omega
    simp [heq]
theorem rectangleBuckets_diagonal (env : Environment K) (a b : List Wire) (h skip width : ℕ) :
    bucketValue env (rectangleBuckets a b h skip width) =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
        if h+skip ≤ i+j ∧ i+j < h+width then
          2^(i+j-h) * ((a.getD i 0 + b.getD j 0).eval env).val else 0 := by
  rw [rectangleBuckets_value]
  simp_rw [rectangleColumn_value, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : h+skip ≤ i+j
  · simp only [hp, and_true, mul_ite, mul_zero]
    rw [diagonal_sum]
    have hh : h ≤ i+j := by omega
    simp [hp, hh]
  · simp [hp]

theorem triangleBuckets_diagonal (env : Environment K) (a : List Wire) (h width : ℕ) :
    bucketValue env (triangleBuckets a h width) =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range a.length,
        if i < j ∧ h ≤ i+j ∧ i+j < h+width then
          2^(i+j-h) * ((a.getD i 0 + a.getD j 0).eval env).val else 0 := by
  rw [triangleBuckets_value]
  simp_rw [triangleColumn_value, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : i < j
  · simp only [hp, true_and, mul_ite, mul_zero]
    rw [diagonal_sum]
  · simp [hp]

/-- Affine XOR cells implement the integer polarization identity. -/
theorem xor_wire_val (env : Environment K) (a b : Wire) :
    ((a+b).eval env).val + 2 * (a.eval env).val * (b.eval env).val =
      (a.eval env).val + (b.eval env).val := by
  have h := f2_halfAdder_val (a.eval env) (b.eval env)
  rw [f2_and_val] at h
  simpa only [Expression.eval, Nat.mul_assoc] using h.symm

/-- Integer identity for the exact retained rectangle, including the skip. -/
theorem rectangleBuckets_polarization (env : Environment K) (a b : List Wire) (h skip width : ℕ) :
    bucketValue env (rectangleBuckets a b h skip width) +
      2 * (∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
        if h+skip ≤ i+j ∧ i+j < h+width then
          2^(i+j-h) * ((a.getD i 0).eval env).val * ((b.getD j 0).eval env).val else 0) =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
        if h+skip ≤ i+j ∧ i+j < h+width then
          2^(i+j-h) * (((a.getD i 0).eval env).val + ((b.getD j 0).eval env).val) else 0 := by
  rw [rectangleBuckets_diagonal]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : h+skip ≤ i+j ∧ i+j < h+width
  · simp only [hp, and_self, if_true]
    have hx := xor_wire_val env (a.getD i 0) (b.getD j 0)
    have hxw := congrArg (fun z : ℕ => 2^(i+j-h) * z) hx
    nlinarith
  · simp [hp]

/-- Integer identity for the exact retained square triangle. -/
theorem triangleBuckets_polarization (env : Environment K) (a : List Wire) (h width : ℕ) :
    bucketValue env (triangleBuckets a h width) +
      2 * (∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range a.length,
        if i < j ∧ h ≤ i+j ∧ i+j < h+width then
          2^(i+j-h) * ((a.getD i 0).eval env).val * ((a.getD j 0).eval env).val else 0) =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range a.length,
        if i < j ∧ h ≤ i+j ∧ i+j < h+width then
          2^(i+j-h) * (((a.getD i 0).eval env).val + ((a.getD j 0).eval env).val) else 0 := by
  rw [triangleBuckets_diagonal]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : i < j ∧ h ≤ i+j ∧ i+j < h+width
  · simp only [hp, and_self, if_true]
    have hx := xor_wire_val env (a.getD i 0) (a.getD j 0)
    have hxw := congrArg (fun z : ℕ => 2^(i+j-h) * z) hx
    nlinarith
  · simp [hp]

end GF2BatchTileTree.HighWindow
