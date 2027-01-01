import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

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
theorem lowTail33_double_le_linear (env : Environment K) (a b : List Wire) :
    2 * (∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
      if i+j < 33 then (2:ℤ)^(i+j) * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) else 0) ≤
    ∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
      if i+j < 33 then (2:ℤ)^(i+j) *
        ((((a.getD i 0).eval env).val : ℤ) + (((b.getD j 0).eval env).val : ℤ)) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : i+j < 33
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
