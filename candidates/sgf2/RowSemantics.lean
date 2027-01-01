import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleRows
import Solution.BabyJubJubScalarMulGF2.SignedBuckets

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

theorem bucketValue_append (env : Environment K) (xs ys : List (List Wire)) :
    bucketValue env (xs ++ ys) = bucketValue env xs + 2^xs.length * bucketValue env ys := by
  induction xs with
  | nil => simp [bucketValue]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, bucketValue, ih, Nat.pow_succ]
    ring

theorem bucketValue_range (env : Environment K) (f : ℕ → List Wire) (n : ℕ) :
    bucketValue env ((List.range n).map f) = ∑ i ∈ Finset.range n, 2^i * wireSum env (f i) := by
  induction n with
  | zero => simp [bucketValue]
  | succ n ih =>
    rw [List.range_succ, List.map_append, bucketValue_append]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range,
      bucketValue, List.length_nil, Nat.pow_zero, Nat.mul_zero, Nat.add_zero,
      Finset.sum_range_succ, ih]

/-- The concrete rectangle builder is precisely the weighted sum of its
    affine XOR columns.  No multiplication circuit is inserted. -/
theorem rectangleBuckets_value (env : Environment K) (a b : List Wire) (h skip width : ℕ) :
    bucketValue env (rectangleBuckets a b h skip width) =
      ∑ i ∈ Finset.range width, 2^i * wireSum env (rectangleColumn a b h skip i) := by
  exact bucketValue_range env _ _

theorem triangleBuckets_value (env : Environment K) (a : List Wire) (h width : ℕ) :
    bucketValue env (triangleBuckets a h width) =
      ∑ i ∈ Finset.range width, 2^i * wireSum env (triangleColumn a h i) := by
  exact bucketValue_range env _ _
end GF2BatchTileTree.HighWindow
