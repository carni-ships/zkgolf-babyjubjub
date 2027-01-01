import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.SquareConcrete
import Solution.BabyJubJubScalarMulGF2.SquareShapeTriangle
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem square_word_shape :
    (wordBuckets (List.replicate 33 (0 : Wire)) 0 42).map List.length =
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0] := by decide

theorem square_bias_shape :
    (wordBuckets squarePublicBias.toList 0 42).map List.length = List.replicate 42 1 := by decide

theorem square_shapes_fixed (x : Word 33) (k : Word 35) :
    (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) (wordBuckets squarePublicBias.toList 0 42)).map List.length =
    [31,30,29,28,28,26,26,24,24,22,22,21,20,19,18,17,17,15,15,13,13,12,12,10,10,9,8,7,6,5,5,4,4,2,2,1,1,1,1,1,1,1] := by
  rw [square_shape_parts]
  rw [wordBuckets_shape x.toList (List.replicate 33 (0 : Wire)) (by simp),
      quotientBuckets_shape k.toList (List.replicate 35 (0 : Wire)) (by simp),
      triangleBuckets_shape x.toList (List.replicate 33 (0 : Wire)) (by simp),
      quotientBuckets_shape k.toList (List.replicate 35 (0 : Wire)) (by simp),
      square_word_shape, quotient_shape_false, triangle_shape_fixed, quotient_shape_true, square_bias_shape]
  decide

private theorem count_ext (a b : Count) (ha : a.allocations = b.allocations)
    (hc : a.constraints = b.constraints) : a = b := by
  cases a; cases b; simp_all

theorem square_cost_fixed (x : Word 33) (k : Word 35) :
    squareWindowCost x k = ⟨519, 556⟩ := by
  unfold squareWindowCost
  simp only [List.map_take, List.map_drop, square_shapes_fixed]
  simp [emittedBucketCount, checkedBucketCount, emittedFinalCarry, columnCount,
    columnRemainder, emittedCarryCount, checkedCarryCount, checkConstraintCount]
  apply count_ext <;> simp
theorem square_biasNZ_shape :
    squareBiasNZBuckets.map List.length =
    [1,0,1,0,1,1,1,1,0,0,1,0,0,0,1,0,1,1,0,1,0,0,1,1,0,0,1,0,0,0,1,0,1,1,1,0,1,1,1,1,1,1] := by decide

theorem square_shape_parts_NZ (x : Word 33) (k : Word 35) :
    (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length =
    shapeMerge (shapeMerge
      (shapeMerge ((wordBuckets x.toList 0 42).map List.length)
        ((quotientBuckets k.toList 33 1 42 false).map List.length))
      (shapeMerge ((triangleBuckets x.toList 33 42).map List.length)
        ((quotientBuckets k.toList 33 1 42 true).map List.length)))
      (squareBiasNZBuckets.map List.length) := by
  simp only [signedWindowBuckets, squareWindowPositive, squareWindowNegative,
    merge_lengths, complementBuckets_shapes]

theorem square_shapes_NZ_fixed (x : Word 33) (k : Word 35) :
    (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length =
    [31,29,29,27,28,26,26,24,23,21,22,20,19,18,18,16,17,15,14,13,12,11,12,10,9,8,8,6,5,4,5,3,4,2,2,0,1,1,1,1,1,1] := by
  rw [square_shape_parts_NZ]
  rw [wordBuckets_shape x.toList (List.replicate 33 (0 : Wire)) (by simp),
      quotientBuckets_shape k.toList (List.replicate 35 (0 : Wire)) (by simp),
      triangleBuckets_shape x.toList (List.replicate 33 (0 : Wire)) (by simp),
      quotientBuckets_shape k.toList (List.replicate 35 (0 : Wire)) (by simp),
      square_word_shape, quotient_shape_false, triangle_shape_fixed, quotient_shape_true,
      square_biasNZ_shape]
  decide

theorem squareWindowNZCost_fixed (x : Word 33) (k : Word 35) :
    squareWindowNZCost x k = ⟨503, 540⟩ := by
  unfold squareWindowNZCost
  simp only [List.map_take, List.map_drop, square_shapes_NZ_fixed]
  simp [emittedBucketCount, checkedBucketCount, emittedFinalCarry, columnCount,
    columnRemainder, emittedCarryCount, checkedCarryCount, checkConstraintCount]
  apply count_ext <;> simp

end GF2BatchTileTree.HighWindow
