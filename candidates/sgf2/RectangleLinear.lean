import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleColumnSemantics
import Solution.BabyJubJubScalarMulGF2.RectangleGeometry


section



namespace GF2BatchTileTree.HighWindow
open scoped BigOperators

/-- The linear shadow of a rectangle separates by input wire. -/
theorem highLinear_separate (n m h : ℕ) (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
      if h ≤ i+j then (2:ℤ)^(i+j-h) * (a i+b j) else 0) =
    (∑ i ∈ Finset.range n, (highCoeffA h m i : ℤ) * a i) +
    (∑ j ∈ Finset.range m, (highCoeffB h n j : ℤ) * b j) := by
  have hs : ∀ i j : ℕ, (if h ≤ i+j then (2:ℤ)^(i+j-h) * (a i+b j) else 0) =
      (if h ≤ i+j then (2:ℤ)^(i+j-h) * a i else 0) +
      (if h ≤ i+j then (2:ℤ)^(i+j-h) * b j else 0) := by
    intro i j; split_ifs <;> simp [mul_add]
  simp_rw [hs, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp_rw [show ∀ j : ℕ, (if h ≤ i+j then (2:ℤ)^(i+j-h) * a i else 0) =
        (if h ≤ i+j then (2:ℤ)^(i+j-h) else 0) * a i by
      intro j; split_ifs <;> simp]
    rw [← Finset.sum_mul]
    congr 1
    simp [highCoeffA, listRangeSum]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw [show ∀ i : ℕ, (if h ≤ i+j then (2:ℤ)^(i+j-h) * b j else 0) =
        (if h ≤ i+j then (2:ℤ)^(i+j-h) else 0) * b j by
      intro i; split_ifs <;> simp]
    rw [← Finset.sum_mul]
    congr 1
    simp [highCoeffB, listRangeSum]

attribute [local irreducible] highCoeffA highCoeffB

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Concrete shared-rectangle linear geometry, certified per input bit. -/
theorem highLinear34 (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 35,
      if 34 ≤ i+j then (2:ℤ)^(i+j-34) * (a i+b j) else 0) +
      (∑ i ∈ Finset.range 34, a i) + (∑ j ∈ Finset.range 35, b j) =
    2 * (∑ i ∈ Finset.range 34, (2:ℤ)^i * a i) +
      (∑ j ∈ Finset.range 35, (2:ℤ)^j * b j) := by
  rw [highLinear_separate]
  calc
    _ = (∑ i ∈ Finset.range 34, ((highCoeffA 34 35 i : ℤ)+1)*a i) +
        (∑ j ∈ Finset.range 35, ((highCoeffB 34 34 j : ℤ)+1)*b j) := by
          simp only [add_mul, one_mul, Finset.sum_add_distrib]; abel
    _ = _ := by
      rw [Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hc : (highCoeffA 34 35 i : ℤ)+1 = (2:ℤ)^(i+1) := by
          exact_mod_cast highCoeffA34 i hi
        rw [hc, pow_succ]
        ring
      · apply Finset.sum_congr rfl
        intro j hj
        have hc : (highCoeffB 34 34 j : ℤ)+1 = (2:ℤ)^j := by
          exact_mod_cast highCoeffB34 j hj
        rw [hc]

end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem highCoeffA33 : ∀ i ∈ Finset.range 33,
    highCoeffA 33 33 i + 1 = 2^(i) := by decide

theorem highCoeffB33 : ∀ j ∈ Finset.range 33,
    highCoeffB 33 33 j + 1 = 2^(j) := by decide

attribute [local irreducible] highCoeffA highCoeffB

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Concrete shared-rectangle linear geometry, certified per input bit. -/
theorem highLinear33 (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
      if 33 ≤ i+j then (2:ℤ)^(i+j-33) * (a i+b j) else 0) +
      (∑ i ∈ Finset.range 33, a i) + (∑ j ∈ Finset.range 33, b j) =
    (∑ i ∈ Finset.range 33, (2:ℤ)^i * a i) +
      (∑ j ∈ Finset.range 33, (2:ℤ)^j * b j) := by
  rw [highLinear_separate]
  calc
    _ = (∑ i ∈ Finset.range 33, ((highCoeffA 33 33 i : ℤ)+1)*a i) +
        (∑ j ∈ Finset.range 33, ((highCoeffB 33 33 j : ℤ)+1)*b j) := by
          simp only [add_mul, one_mul, Finset.sum_add_distrib]; abel
    _ = _ := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hc : (highCoeffA 33 33 i : ℤ)+1 = (2:ℤ)^i := by
          exact_mod_cast highCoeffA33 i hi
        rw [hc]
      · apply Finset.sum_congr rfl
        intro j hj
        have hc : (highCoeffB 33 33 j : ℤ)+1 = (2:ℤ)^j := by
          exact_mod_cast highCoeffB33 j hj
        rw [hc]

end GF2BatchTileTree.HighWindow

end
