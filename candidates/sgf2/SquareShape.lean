import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.SquareCircuitBridge


section


set_option maxHeartbeats 1000000
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

theorem mergeBuckets_length (xs ys : List (List Wire)) :
    (mergeBuckets xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeBuckets]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mergeBuckets]
    | cons y ys => simp [mergeBuckets, ih, Nat.succ_max_succ]

theorem square_bucket_length (x k bias : List Wire) :
    (signedWindowBuckets (squareWindowPositive x k 33 42)
      (squareWindowNegative x k 33 42) (wordBuckets bias 0 42)).length = 42 := by
  simp [signedWindowBuckets, squareWindowPositive, squareWindowNegative,
    mergeBuckets_length, complementBuckets]

theorem filterMap_ite_length {α β γ : Type} (xs : List α) (p : α → Prop)
    [DecidablePred p] (f : α → β) (g : α → γ) :
    (xs.filterMap (fun i => if p i then some (f i) else none)).length =
    (xs.filterMap (fun i => if p i then some (g i) else none)).length := by
  induction xs with
  | nil => rfl
  | cons a as ih => by_cases h : p a <;> simp [h, ih]

theorem flatMap_shape {α β γ : Type} (xs : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ i ∈ xs, (f i).length = (g i).length) :
    (xs.flatMap f).length = (xs.flatMap g).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [h a (by simp), ih (by intro i hi; exact h i (by simp [hi]))]

theorem triangleColumn_shape (a b : List Wire) (hl : a.length = b.length) (h k : ℕ) :
    (triangleColumn a h k).length = (triangleColumn b h k).length := by
  unfold triangleColumn
  rw [hl]
  apply flatMap_shape
  intro i hi
  exact filterMap_ite_length _ _ _ _

theorem quotientColumn_shape (a b : List Wire) (hl : a.length = b.length)
    (h d k : ℕ) (positive : Bool) :
    (quotientColumn a h d k positive).length = (quotientColumn b h d k positive).length := by
  unfold quotientColumn
  rw [hl]
  apply flatMap_shape
  intro i hi
  exact filterMap_ite_length _ _ _ _

theorem bucketWeight_merge (xs ys : List (List Wire)) :
    bucketWeight (mergeBuckets xs ys) = bucketWeight xs + bucketWeight ys := by
  induction xs generalizing ys with
  | nil => simp [mergeBuckets, bucketWeight]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mergeBuckets, bucketWeight]
    | cons y ys =>
      simp only [mergeBuckets, bucketWeight, List.length_append, ih]
      omega

theorem bucketWeight_shapes (xs ys : List (List Wire))
    (h : xs.map List.length = ys.map List.length) : bucketWeight xs = bucketWeight ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [bucketWeight]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [bucketWeight, h.1, ih ys h.2]

theorem triangleBuckets_shape (a b : List Wire) (hl : a.length = b.length) (h w : ℕ) :
    (triangleBuckets a h w).map List.length = (triangleBuckets b h w).map List.length := by
  simp only [triangleBuckets, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact triangleColumn_shape a b hl h i

theorem quotientBuckets_shape (a b : List Wire) (hl : a.length = b.length)
    (h d w : ℕ) (positive : Bool) :
    (quotientBuckets a h d w positive).map List.length =
      (quotientBuckets b h d w positive).map List.length := by
  simp only [quotientBuckets, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact quotientColumn_shape a b hl h d i positive

theorem square_negative_weight (x : Word 33) (k : Word 35) :
    bucketWeight (squareWindowNegative x.toList k.toList 33 42) = 37500533523 := by
  unfold squareWindowNegative
  rw [bucketWeight_merge]
  have hx : bucketWeight (triangleBuckets x.toList 33 42) =
      bucketWeight (triangleBuckets (List.replicate 33 (0 : Wire)) 33 42) := by
    apply bucketWeight_shapes
    apply triangleBuckets_shape
    simp
  have hk : bucketWeight (quotientBuckets k.toList 33 1 42 true) =
      bucketWeight (quotientBuckets (List.replicate 35 (0 : Wire)) 33 1 42 true) := by
    apply bucketWeight_shapes
    apply quotientBuckets_shape
    simp
  rw [hx, hk]
  decide

end GF2BatchTileTree.HighWindow

end

section

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators
theorem wordBuckets_highValue (env : Environment K) (xs : List Wire) (width : ℕ)
    (hw : xs.length ≤ width) :
    (bucketValue env (wordBuckets xs 0 width) : ℤ) = highValue env xs xs.length := by
  rw [wordBuckets_value]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  unfold highValue
  rw [← Finset.sum_subset (Finset.range_mono hw)]
  · apply Finset.sum_congr rfl
    intro i hi
    have h : i < xs.length := Finset.mem_range.mp hi
    simp [wordColumn, h, wireSum]
  · intro i hi hnot
    have h : xs.length ≤ i := Nat.le_of_not_gt (fun h => hnot (Finset.mem_range.mpr h))
    simp [wordColumn, Nat.not_lt_of_ge h, wireSum]

end GF2BatchTileTree.HighWindow

end
