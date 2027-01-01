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
import Solution.BabyJubJubScalarMulGF2.TangentWindowBridge

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

/-! ## Shape propagation for the concrete tangent window -/

private theorem merge_shape_cc {a b c d : List (List Wire)}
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

private theorem filterMap_ite_length_cc {α β γ : Type} (xs : List α) (p : α → Prop)
    [DecidablePred p] (f : α → β) (g : α → γ) :
    (xs.filterMap (fun i => if p i then some (f i) else none)).length =
    (xs.filterMap (fun i => if p i then some (g i) else none)).length := by
  induction xs with
  | nil => rfl
  | cons a as ih => by_cases h : p a <;> simp [h, ih]

private theorem flatMap_shape_cc {α β γ : Type} (xs : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ i ∈ xs, (f i).length = (g i).length) :
    (xs.flatMap f).length = (xs.flatMap g).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [h a (by simp), ih (by intro i hi; exact h i (by simp [hi]))]

private theorem rectangleColumn_shape_cc (a b c d : List Wire)
    (ha : a.length = c.length) (hb : b.length = d.length) (h skip k : ℕ) :
    (rectangleColumn a b h skip k).length = (rectangleColumn c d h skip k).length := by
  unfold rectangleColumn
  rw [ha, hb]
  apply flatMap_shape_cc
  intro i hi
  exact filterMap_ite_length_cc _ _ _ _

private theorem rectangleBuckets_shape_cc (a b c d : List Wire)
    (ha : a.length = c.length) (hb : b.length = d.length) (h skip width : ℕ) :
    (rectangleBuckets a b h skip width).map List.length =
      (rectangleBuckets c d h skip width).map List.length := by
  unfold rectangleBuckets
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact rectangleColumn_shape_cc a b c d ha hb h skip i

private theorem wordBuckets_shape_cc (a b : List Wire) (h : a.length = b.length) (s w : ℕ) :
    (wordBuckets a s w).map List.length = (wordBuckets b s w).map List.length := by
  simp only [wordBuckets, List.map_map]
  apply List.map_congr_left
  intro i hi
  change (wordColumn a s i).length = (wordColumn b s i).length
  unfold wordColumn
  rw [h]
  split <;> simp

private theorem quotientBuckets_shape_cc (a b : List Wire) (hl : a.length = b.length)
    (h d w : ℕ) (positive : Bool) :
    (quotientBuckets a h d w positive).map List.length =
      (quotientBuckets b h d w positive).map List.length := by
  simp only [quotientBuckets, List.map_map]
  apply List.map_congr_left
  intro i hi
  unfold quotientColumn
  rw [hl]
  apply flatMap_shape_cc
  intro j hj
  exact filterMap_ite_length_cc _ _ _ _

private theorem triangleBuckets_shape_cc (a b : List Wire) (hl : a.length = b.length)
    (h w : ℕ) :
    (triangleBuckets a h w).map List.length = (triangleBuckets b h w).map List.length := by
  simp only [triangleBuckets, List.map_map]
  apply List.map_congr_left
  intro i hi
  unfold triangleColumn
  rw [hl]
  apply flatMap_shape_cc
  intro j hj
  exact filterMap_ite_length_cc _ _ _ _

private theorem shiftedBuckets_shape_cc (a b : List (List Wire))
    (h : a.map List.length = b.map List.length) (shift width : ℕ) :
    (shiftedBuckets a shift width).map List.length =
      (shiftedBuckets b shift width).map List.length := by
  unfold shiftedBuckets
  simp only [List.map_take, List.map_append, List.map_replicate, h]

private theorem complementBuckets_shape_cc (a : List (List Wire)) :
    (complementBuckets a).map List.length = a.map List.length := by
  simp [complementBuckets, List.map_map]

def tangentColShape : List ℕ :=
  [66, 82, 80, 77, 75, 73, 70, 68, 65, 63, 60, 58, 56, 53, 51, 48,
   46, 44, 41, 39, 36, 34, 32, 30, 27, 25, 23, 20, 18, 15, 13, 11,
   9, 7, 3, 2, 1, 1, 1, 1, 1, 1]

theorem tangent_shape_cc (a b x k bias : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) (hbias : bias.length = 42) :
    (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets bias 0 42)).map List.length =
      tangentColShape := by
  let z34 : List Wire := List.replicate 34 0
  let z36 : List Wire := List.replicate 36 0
  let z42 : List Wire := List.replicate 42 0
  have hz34 : z34.length = 34 := by simp [z34]
  have hz36 : z36.length = 36 := by simp [z36]
  have hz42 : z42.length = 42 := by simp [z42]
  have hpos : (tangentPositive a b x k 34 42).map List.length =
      (tangentPositive z34 z34 z34 z36 34 42).map List.length := by
    unfold tangentPositive
    apply merge_shape_cc
    · apply merge_shape_cc
      · apply merge_shape_cc
        · exact wordBuckets_shape_cc a z34 (by simpa [z34] using ha) 0 42
        · exact wordBuckets_shape_cc b z34 (by simpa [z34] using hb) 0 42
      · apply merge_shape_cc
        · exact triangleBuckets_shape_cc x z34 (by simpa [z34] using hx) 34 42
        · exact shiftedBuckets_shape_cc _ _ (triangleBuckets_shape_cc x z34
            (by simpa [z34] using hx) 34 42) 1 42
    · exact quotientBuckets_shape_cc k z36 (by simpa [z36] using hk) 34 1 42 false
  have hneg : (tangentNegative a b x k 34 42).map List.length =
      (tangentNegative z34 z34 z34 z36 34 42).map List.length := by
    unfold tangentNegative
    apply merge_shape_cc
    · apply merge_shape_cc
      · apply merge_shape_cc
        · exact rectangleBuckets_shape_cc a b z34 z34 (by simpa [z34] using ha)
            (by simpa [z34] using hb) 34 0 42
        · exact wordBuckets_shape_cc x z34 (by simpa [z34] using hx) 0 42
      · exact wordBuckets_shape_cc x z34 (by simpa [z34] using hx) 1 42
    · exact quotientBuckets_shape_cc k z36 (by simpa [z36] using hk) 34 1 42 true
  have hbiasw : (wordBuckets bias 0 42).map List.length =
      (wordBuckets z42 0 42).map List.length :=
    wordBuckets_shape_cc bias z42 (by simpa [z42] using hbias) 0 42
  have hsign : (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets bias 0 42)).map List.length =
      (signedWindowBuckets (tangentPositive z34 z34 z34 z36 34 42)
        (tangentNegative z34 z34 z34 z36 34 42) (wordBuckets z42 0 42)).map List.length := by
    unfold signedWindowBuckets
    apply merge_shape_cc
    · apply merge_shape_cc
      · exact hpos
      · simp only [complementBuckets_shape_cc, hneg]
    · exact hbiasw
  rw [hsign]
  -- Now evaluate the concrete shape.
  decide

/-! ## Carry length of the checked columns -/

theorem checkBuckets_carry_length (cols : List (List Wire)) (carry : List Wire) (n : ℕ) :
    ((checkBuckets cols carry).output n).length =
      emittedFinalCarry (cols.map List.length) carry.length := by
  induction cols generalizing carry n with
  | nil => simp [checkBuckets, emittedFinalCarry, Circuit.pure_output_eq]
  | cons col cols ih =>
    simp only [checkBuckets, Circuit.bind_output_eq]
    rw [ih]
    simp only [List.map_cons, emittedFinalCarry, List.length_append,
      compressColumn_carry_length, compressColumn_remainder_length,
      checkColumn_carry_length, checkedCarryCount, emittedCarryCount]

theorem windowCheck_carry_length (cols : List (List Wire)) (free n : ℕ) :
    ((windowCheck cols free).output n).2.length =
      emittedFinalCarry ((cols.drop free).map List.length)
        (emittedFinalCarry ((cols.take free).map List.length) 0) := by
  unfold windowCheck windowCompress
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]
  rw [checkBuckets_carry_length]
  simp only [emitBuckets_carry_length, List.length_nil]

theorem columnCount_closed (n : ℕ) : columnCount n = (n - 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [columnCount]
    | 1 => simp [columnCount]
    | 2 => simp [columnCount]
    | m + 3 =>
      rw [columnCount.eq_1]
      rw [ih (m + 1) (by omega)]
      omega

theorem columnRemainder_closed (n : ℕ) :
    columnRemainder n = if n = 0 then 0 else if n % 2 = 0 then 2 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [columnRemainder]
    | 1 => simp [columnRemainder]
    | 2 => simp [columnRemainder]
    | m + 3 =>
      rw [columnRemainder.eq_1]
      rw [ih (m + 1) (by omega)]
      have : (m + 3) % 2 = (m + 1) % 2 := by omega
      simp only [Nat.add_eq_zero, OfNat.ofNat_ne_zero, false_and, if_false]
      rw [this]
      split_ifs <;> omega

def carryFold (l : List ℕ) (c : ℕ) : ℕ := l.foldl (fun c n => (n + c) / 2) c

theorem emittedFinalCarry_eq_carryFold (l : List ℕ) (c : ℕ) :
    emittedFinalCarry l c = carryFold l c := by
  induction l generalizing c with
  | nil => rfl
  | cons n ns ih =>
    unfold emittedFinalCarry carryFold
    simp only [List.foldl_cons]
    rw [ih]
    unfold carryFold
    have hstep : columnCount (n + c) + emittedCarryCount (columnRemainder (n + c)) = (n + c) / 2 := by
      rw [columnCount_closed, columnRemainder_closed]
      unfold emittedCarryCount
      split_ifs <;> omega
    rw [hstep]

theorem tangent_window_carry_length (a b x k bias : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) (hbias : bias.length = 42) (n : ℕ) :
    ((tangentWindow a b x k bias 34 42 7).output n).2.length = 1 := by
  unfold tangentWindow signedWindow
  rw [windowCheck_carry_length]
  have hshape := tangent_shape_cc a b x k bias ha hb hx hk hbias
  have htake : ((signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets bias 0 42)).take 7).map List.length =
      tangentColShape.take 7 := by
    rw [← hshape, List.map_take]
  have hdrop : ((signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets bias 0 42)).drop 7).map List.length =
      tangentColShape.drop 7 := by
    rw [← hshape, List.map_drop]
  rw [htake, hdrop]
  rw [emittedFinalCarry_eq_carryFold, emittedFinalCarry_eq_carryFold]
  decide


end GF2BatchTileTree.HighWindow
