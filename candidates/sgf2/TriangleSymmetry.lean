import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.DiagonalSemantics
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

theorem symmetric_sum_triangle (n : ℕ) (f : ℕ → ℕ → ℕ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j) =
      2 * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then f i j else 0) := by
  have hcomm : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j < i then f i j else 0) =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j i]
  have hsplit : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j) =
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if i < j then f i j else 0) +
      (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j < i then f i j else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rcases lt_trichotomy i j with h | h | h
    · simp [h, Nat.not_lt.mpr (Nat.le_of_lt h)]
    · subst j; simp [hdiag]
    · simp [h, Nat.not_lt.mpr (Nat.le_of_lt h)]
  omega

theorem rectangle_self_is_double_triangle (env : Environment K) (a : List Wire) (h width : ℕ) :
    bucketValue env (rectangleBuckets a a h 0 width) = 2*bucketValue env (triangleBuckets a h width) := by
  rw [rectangleBuckets_diagonal, triangleBuckets_diagonal]
  let f : ℕ → ℕ → ℕ := fun i j => if h ≤ i+j ∧ i+j < h+width then
    2^(i+j-h) * ((a.getD i 0 + a.getD j 0).eval env).val else 0
  have hsym : ∀ i j, f i j = f j i := by
    intro i j
    simp only [f, Expression.eval, Nat.add_comm i j, add_comm ((a.getD i 0).eval env) ((a.getD j 0).eval env)]
  have hdiag : ∀ i, f i i = 0 := by
    intro i
    have hz : (a.getD i 0).eval env + (a.getD i 0).eval env = 0 := by
      rcases f2_cases ((a.getD i 0).eval env) with hz | hz <;> rw [hz] <;> decide
    simp only [f, Expression.eval, hz, ZMod.val_zero, mul_zero, ite_self]
  have ht := symmetric_sum_triangle a.length f hsym hdiag
  simp only [f, Nat.add_zero] at ht ⊢
  have heq : (∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range a.length,
      if i < j then (if h ≤ i+j ∧ i+j < h+width then
        2^(i+j-h) * ((a.getD i 0 + a.getD j 0).eval env).val else 0) else 0) =
      (∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range a.length,
      if i < j ∧ h ≤ i+j ∧ i+j < h+width then
        2^(i+j-h) * ((a.getD i 0 + a.getD j 0).eval env).val else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i < j <;> simp [hij]
  rw [heq] at ht
  exact ht
end GF2BatchTileTree.HighWindow
