import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.DiagonalSemantics
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.WordRows

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

/-- The actual copied quotient wires in a column have exactly the values
    prescribed by the public signed-digit table. -/
theorem quotientColumn_value (env : Environment K) (bits : List Wire)
    (h d k : ℕ) (positive : Bool) :
    wireSum env (quotientColumn bits h d k positive) =
      ∑ i ∈ Finset.range bits.length,
        ((certDigits h d).map fun (j,s) =>
          if i+j = h+k ∧ ((s > 0) == positive) then
            ((bits.getD i 0).eval env).val else 0).sum := by
  simp only [quotientColumn, wireSum_flatMap, wireSum_filterMap, listRangeSum]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply List.map_congr_left
  intro js hjs
  rcases js with ⟨j,s⟩
  split_ifs <;> simp_all

theorem list_sum_mul (c : ℕ) (xs : List ℕ) :
    c * xs.sum = (xs.map (fun x => c*x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add, ih]

theorem finset_sum_list (n : ℕ) {α : Type} (xs : List α) (f : ℕ → α → ℕ) :
    (∑ k ∈ Finset.range n, (xs.map (f k)).sum) =
      (xs.map fun x => ∑ k ∈ Finset.range n, f k x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Finset.sum_add_distrib, ih]

/-- Exact weighted digit sum of the emitted quotient buckets. -/
theorem quotientBuckets_diagonal (env : Environment K) (bits : List Wire)
    (h d width : ℕ) (positive : Bool) :
    bucketValue env (quotientBuckets bits h d width positive) =
      ∑ i ∈ Finset.range bits.length,
        ((certDigits h d).map fun (j,s) =>
          if h ≤ i+j ∧ i+j < h+width ∧ ((s > 0) == positive) then
            2^(i+j-h) * ((bits.getD i 0).eval env).val else 0).sum := by
  rw [quotientBuckets_value]
  simp_rw [quotientColumn_value, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp_rw [list_sum_mul, List.map_map]
  rw [finset_sum_list]
  congr 1
  apply List.map_congr_left
  intro js hjs
  rcases js with ⟨j,s⟩
  dsimp only [Function.comp_apply, Prod.fst, Prod.snd]
  by_cases hp : ((s > 0) == positive)
  · simp only [hp, and_true, mul_ite, mul_zero]
    rw [diagonal_sum]
  · simp [hp]

end GF2BatchTileTree.HighWindow
