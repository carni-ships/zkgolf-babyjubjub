import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.DeferredWindow
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

theorem wireSum_flatMap {α : Type} (env : Environment K) (xs : List α) (f : α → List Wire) :
    wireSum env (xs.flatMap f) = (xs.map fun x => wireSum env (f x)).sum := by
  induction xs with
  | nil => simp [wireSum]
  | cons x xs ih => simp [List.flatMap_cons, wireSum_append, ih]

theorem wireSum_filterMap {α : Type} (env : Environment K) (xs : List α) (f : α → Option Wire) :
    wireSum env (xs.filterMap f) =
      (xs.map fun x => match f x with | none => 0 | some w => (w.eval env).val).sum := by
  induction xs with
  | nil => simp [wireSum]
  | cons x xs ih =>
    unfold wireSum at ih ⊢
    cases h : f x <;> simp [h, ih]

theorem listRangeSum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem rectangleColumn_value (env : Environment K) (a b : List Wire) (h skip k : ℕ) :
    wireSum env (rectangleColumn a b h skip k) =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range b.length,
        if i+j = h+k ∧ i+j ≥ h+skip then
          (((a.getD i 0 + b.getD j 0).eval env).val) else 0 := by
  simp only [rectangleColumn, wireSum_flatMap, wireSum_filterMap]
  simp only [listRangeSum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : i+j = h+k ∧ i+j ≥ h+skip <;> simp only [hp, if_true, if_false] <;> split_ifs <;> simp_all
theorem triangleColumn_value (env : Environment K) (a : List Wire) (h k : ℕ) :
    wireSum env (triangleColumn a h k) =
      ∑ i ∈ Finset.range a.length, ∑ j ∈ Finset.range a.length,
        if i < j ∧ i+j = h+k then
          (((a.getD i 0 + a.getD j 0).eval env).val) else 0 := by
  simp only [triangleColumn, wireSum_flatMap, wireSum_filterMap, listRangeSum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hp : i < j ∧ i+j = h+k <;> simp [hp]

end GF2BatchTileTree.HighWindow
