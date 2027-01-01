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
import Solution.BabyJubJubScalarMulGF2.SquareCost
import Solution.BabyJubJubScalarMulGF2.SquareShape


section



namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem merge_shape {a b c d : List (List Wire)}
    (ha : a.map List.length = c.map List.length)
    (hb : b.map List.length = d.map List.length) :
    (mergeBuckets a b).map List.length = (mergeBuckets c d).map List.length := by
  induction a generalizing b c d with
  | nil =>
    cases c with
    | nil => simpa [mergeBuckets] using hb
    | cons x xs => simp at ha
  | cons x xs ih =>
    cases c with
    | nil => simp at ha
    | cons z zs =>
      simp only [List.map_cons, List.cons.injEq] at ha
      cases b with
      | nil =>
        cases d with
        | nil => simpa [mergeBuckets, ha.1] using ha.2
        | cons w ws => simp at hb
      | cons y ys =>
        cases d with
        | nil => simp at hb
        | cons w ws =>
          simp only [List.map_cons, List.cons.injEq] at hb
          simp only [mergeBuckets, List.map_cons, List.length_append, ha.1, hb.1,
            ih ha.2 hb.2]

theorem wordBuckets_shape (a b : List Wire) (h : a.length = b.length) (s w : ℕ) :
    (wordBuckets a s w).map List.length = (wordBuckets b s w).map List.length := by
  simp only [wordBuckets, List.map_map]
  apply List.map_congr_left
  intro i hi
  change (wordColumn a s i).length = (wordColumn b s i).length
  unfold wordColumn
  rw [h]
  split <;> simp

theorem square_shapes (x y : Word 33) (k l : Word 35) :
    (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) (wordBuckets squarePublicBias.toList 0 42)).map List.length =
    (signedWindowBuckets (squareWindowPositive y.toList l.toList 33 42)
      (squareWindowNegative y.toList l.toList 33 42) (wordBuckets squarePublicBias.toList 0 42)).map List.length := by
  unfold signedWindowBuckets squareWindowPositive squareWindowNegative
  apply merge_shape
  · apply merge_shape
    · apply merge_shape
      · exact wordBuckets_shape _ _ (by simp) _ _
      · exact quotientBuckets_shape _ _ (by simp) _ _ _ _
    · simpa only [complementBuckets_shapes] using
        (merge_shape (triangleBuckets_shape x.toList y.toList (by simp) 33 42)
          (quotientBuckets_shape k.toList l.toList (by simp) 33 1 42 true))
  · rfl
theorem squareWindowCost_congr (x y : Word 33) (k l : Word 35) :
    squareWindowCost x k = squareWindowCost y l := by
  unfold squareWindowCost
  have h := square_shapes x y k l
  simp only [List.map_take, List.map_drop] at *
  rw [h]

end GF2BatchTileTree.HighWindow

end

section

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def shapeMerge : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::shapeMerge xs ys

theorem merge_lengths (xs ys : List (List Wire)) :
    (mergeBuckets xs ys).map List.length = shapeMerge (xs.map List.length) (ys.map List.length) := by
  induction xs generalizing ys with
  | nil => simp [mergeBuckets, shapeMerge]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mergeBuckets, shapeMerge]
    | cons y ys => simp [mergeBuckets, shapeMerge, ih]

theorem square_shape_parts (x : Word 33) (k : Word 35) :
    (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) (wordBuckets squarePublicBias.toList 0 42)).map List.length =
    shapeMerge (shapeMerge
      (shapeMerge ((wordBuckets x.toList 0 42).map List.length)
        ((quotientBuckets k.toList 33 1 42 false).map List.length))
      (shapeMerge ((triangleBuckets x.toList 33 42).map List.length)
        ((quotientBuckets k.toList 33 1 42 true).map List.length)))
      ((wordBuckets squarePublicBias.toList 0 42).map List.length) := by
  simp only [signedWindowBuckets, squareWindowPositive, squareWindowNegative,
    merge_lengths, complementBuckets_shapes]
end GF2BatchTileTree.HighWindow

end
