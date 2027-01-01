import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.SharpTail


section


namespace GF2BatchTileTree.HighWindow
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem lowCoeffA33 : ∀ i ∈ Finset.range 33,
    lowCoeffA 33 33 i + 2^i = 2^33 := by decide

theorem lowCoeffB33 : ∀ j ∈ Finset.range 33,
    lowCoeffB 33 33 j + 2^j = 2^33 := by decide

attribute [local irreducible] lowCoeffA lowCoeffB

theorem lowLinear33 (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
      if i+j < 33 then (2:ℤ)^(i+j) * (a i+b j) else 0) +
      (∑ i ∈ Finset.range 33, (2:ℤ)^i * a i) +
      (∑ j ∈ Finset.range 33, (2:ℤ)^j * b j) =
    (2:ℤ)^33 * ((∑ i ∈ Finset.range 33, a i) + (∑ j ∈ Finset.range 33, b j)) := by
  rw [lowLinear_separate, mul_add]
  calc
    _ = (∑ i ∈ Finset.range 33, ((lowCoeffA 33 33 i : ℤ)+(2:ℤ)^i)*a i) +
        (∑ j ∈ Finset.range 33, ((lowCoeffB 33 33 j : ℤ)+(2:ℤ)^j)*b j) := by
          simp only [add_mul, Finset.sum_add_distrib]; abel
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hc : (lowCoeffA 33 33 i : ℤ)+(2:ℤ)^i = (2:ℤ)^33 := by
          exact_mod_cast lowCoeffA33 i hi
        rw [hc]
      · apply Finset.sum_congr rfl
        intro j hj
        have hc : (lowCoeffB 33 33 j : ℤ)+(2:ℤ)^j = (2:ℤ)^33 := by
          exact_mod_cast lowCoeffB33 j hj
        rw [hc]
end GF2BatchTileTree.HighWindow

end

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

/-- The last omitted diagonal contributes at least its exact weighted value. -/
theorem antiDiagonal33_le_low (env : Environment K) (a b : List Wire) :
    (2:ℤ )^32 * (∑ i ∈ Finset.range 33,
      (((a.getD i 0).eval env).val : ℤ) * (((b.getD (32-i) 0).eval env).val : ℤ)) ≤
    ∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
      if i+j < 33 then (2:ℤ)^(i+j) * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i < 33 := Finset.mem_range.mp hi
  have hj : 32-i ∈ Finset.range 33 := Finset.mem_range.mpr (by omega)
  have hh : i + (32-i) = 32 := by omega
  have hsingle := Finset.single_le_sum (s := Finset.range 33)
    (f := fun j => if i+j < 33 then (2:ℤ)^(i+j) *
      (((a.getD i 0).eval env).val : ℤ) * (((b.getD j 0).eval env).val : ℤ) else 0)
    (fun j _ => by split <;> positivity) hj
  simpa [hh, mul_assoc] using hsingle

/-- The paired Boolean entries cover at most 33 positions, plus the final bit. -/
theorem antiDiagonal33_popcount_bound (env : Environment K) (a b : List Wire) :
    (∑ i ∈ Finset.range 33, (((a.getD i 0).eval env).val : ℤ)) +
    (∑ j ∈ Finset.range 33, (((b.getD j 0).eval env).val : ℤ)) -
    (∑ i ∈ Finset.range 33,
      (((a.getD i 0).eval env).val : ℤ) * (((b.getD (32-i) 0).eval env).val : ℤ)) ≤ 33 := by
  have href : (∑ i ∈ Finset.range 33, (((b.getD (32-i) 0).eval env).val : ℤ)) =
      ∑ j ∈ Finset.range 33, (((b.getD j 0).eval env).val : ℤ) := by
    simpa using Finset.sum_range_reflect (fun j => (((b.getD j 0).eval env).val : ℤ)) 33
  have hpair : (∑ i ∈ Finset.range 33,
      ((((a.getD i 0).eval env).val : ℤ) + (((b.getD (32-i) 0).eval env).val : ℤ) -
       (((a.getD i 0).eval env).val : ℤ) * (((b.getD (32-i) 0).eval env).val : ℤ))) ≤ 33 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range 33, (1:ℤ) := by
        apply Finset.sum_le_sum
        intro i hi
        have ha := bitBound env (a.getD i 0)
        have hb := bitBound env (b.getD (32-i) 0)
        nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]
      _ = 33 := by simp
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, href] at hpair
  exact hpair
end GF2BatchTileTree.HighWindow

end
