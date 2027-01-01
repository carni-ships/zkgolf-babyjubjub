import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleColumnSemantics


section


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

/-- Each omitted low rectangle product is bounded by either of its
    Boolean factors, retaining correlations with both input popcounts. -/
theorem lowTail_double_le_linear (env : Environment K) (a b : List Wire) :
    2 * (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 35,
      if i+j < 34 then (2:ℤ)^(i+j) * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) else 0) ≤
    ∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 35,
      if i+j < 34 then (2:ℤ)^(i+j) *
        ((((a.getD i 0).eval env).val : ℤ) + (((b.getD j 0).eval env).val : ℤ)) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : i+j < 34
  · simp only [h, if_true]
    have ha := bitBound env (a.getD i 0)
    have hb := bitBound env (b.getD j 0)
    have hp : 2 * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) ≤
        (((a.getD i 0).eval env).val : ℤ) + (((b.getD j 0).eval env).val : ℤ) := by
      nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.2), mul_nonneg hb.1 (sub_nonneg.mpr ha.2)]
    have hw : (0:ℤ) ≤ 2^(i+j) := by positivity
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hp)]
  · simp [h]
end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open scoped BigOperators

def lowCoeffA (h m i : ℕ) : ℕ :=
  ((List.range m).map fun j => if i+j < h then 2^(i+j) else 0).sum

def lowCoeffB (h n j : ℕ) : ℕ :=
  ((List.range n).map fun i => if i+j < h then 2^(i+j) else 0).sum

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem lowCoeffA34 : ∀ i ∈ Finset.range 34,
    lowCoeffA 34 35 i + 2^i = 2^34 := by decide

theorem lowCoeffB34 : ∀ j ∈ Finset.range 35,
    lowCoeffB 34 34 j + 2^j = 2^34 := by decide

theorem lowLinear_separate (n m h : ℕ) (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
      if i+j < h then (2:ℤ)^(i+j) * (a i+b j) else 0) =
    (∑ i ∈ Finset.range n, (lowCoeffA h m i : ℤ) * a i) +
    (∑ j ∈ Finset.range m, (lowCoeffB h n j : ℤ) * b j) := by
  have hs : ∀ i j : ℕ, (if i+j < h then (2:ℤ)^(i+j) * (a i+b j) else 0) =
      (if i+j < h then (2:ℤ)^(i+j) * a i else 0) +
      (if i+j < h then (2:ℤ)^(i+j) * b j else 0) := by
    intro i j; split_ifs <;> simp [mul_add]
  simp_rw [hs, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp_rw [show ∀ j : ℕ, (if i+j < h then (2:ℤ)^(i+j) * a i else 0) =
        (if i+j < h then (2:ℤ)^(i+j) else 0) * a i by
      intro j; split_ifs <;> simp]
    rw [← Finset.sum_mul]
    congr 1
    simp [lowCoeffA, listRangeSum]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw [show ∀ i : ℕ, (if i+j < h then (2:ℤ)^(i+j) * b j else 0) =
        (if i+j < h then (2:ℤ)^(i+j) else 0) * b j by
      intro i; split_ifs <;> simp]
    rw [← Finset.sum_mul]
    congr 1
    simp [lowCoeffB, listRangeSum]

attribute [local irreducible] lowCoeffA lowCoeffB

theorem lowLinear34 (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 35,
      if i+j < 34 then (2:ℤ)^(i+j) * (a i+b j) else 0) +
      (∑ i ∈ Finset.range 34, (2:ℤ)^i * a i) +
      (∑ j ∈ Finset.range 35, (2:ℤ)^j * b j) =
    (2:ℤ)^34 * ((∑ i ∈ Finset.range 34, a i) + (∑ j ∈ Finset.range 35, b j)) := by
  rw [lowLinear_separate, mul_add]
  calc
    _ = (∑ i ∈ Finset.range 34, ((lowCoeffA 34 35 i : ℤ)+(2:ℤ)^i)*a i) +
        (∑ j ∈ Finset.range 35, ((lowCoeffB 34 34 j : ℤ)+(2:ℤ)^j)*b j) := by
          simp only [add_mul, Finset.sum_add_distrib]; abel
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hc : (lowCoeffA 34 35 i : ℤ)+(2:ℤ)^i = (2:ℤ)^34 := by
          exact_mod_cast lowCoeffA34 i hi
        rw [hc]
      · apply Finset.sum_congr rfl
        intro j hj
        have hc : (lowCoeffB 34 34 j : ℤ)+(2:ℤ)^j = (2:ℤ)^34 := by
          exact_mod_cast lowCoeffB34 j hj
        rw [hc]
end GF2BatchTileTree.HighWindow

end
