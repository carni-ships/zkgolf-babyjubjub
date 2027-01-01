import Mathlib.Tactic

open scoped BigOperators

namespace GF2BatchTileTree.HighWindow

/-- Expand a product of two finite binary-weighted sums into its complete
    rectangle. The entries can be arbitrary integers. -/
theorem weighted_rectangle_product (n m : ℕ) (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, (2:ℤ)^i * a i) *
      (∑ j ∈ Finset.range m, (2:ℤ)^j * b j) =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
      (2:ℤ)^(i+j) * a i * b j := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring

/-- Partition the full rectangle into its retained half and its low tail. -/
theorem weighted_rectangle_split (n m h : ℕ) (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, (2:ℤ)^i * a i) *
      (∑ j ∈ Finset.range m, (2:ℤ)^j * b j) =
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
      if h ≤ i+j then (2:ℤ)^(i+j) * a i * b j else 0) +
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
      if i+j < h then (2:ℤ)^(i+j) * a i * b j else 0) := by
  rw [weighted_rectangle_product, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : h ≤ i+j <;> simp [hp, Nat.not_lt.mpr, Nat.not_le.mp]

end GF2BatchTileTree.HighWindow
