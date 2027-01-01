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
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.DeferredWindow
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.QuotientCertificates
import Solution.BabyJubJubScalarMulGF2.RectangleRows
import Solution.BabyJubJubScalarMulGF2.SignedBuckets
import Solution.BabyJubJubScalarMulGF2.TangentWindow
import Solution.BabyJubJubScalarMulGF2.WordRows

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

def winZ (n : ℕ) : List Wire := List.replicate n 0

private theorem affineList_getD {xs : List Wire} (h : AffineList xs) (i : ℕ) :
    Affine (xs.getD i 0) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact affine_const 0

private theorem readsList_getD {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (i : ℕ) :
    Reads n (xs.getD i 0) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Reads.const n 0

private theorem affineList_nil : AffineList ([] : List Wire) := by simp [AffineList]

private theorem affineList_singleton {x : Wire} (hx : Affine x) : AffineList [x] := by
  intro y hy; simp at hy; subst y; exact hx

private theorem readsList_singleton {n : ℕ} {x : Wire} (hx : Reads n x) : ReadsList n [x] := by
  intro y hy; simp at hy; subst y; exact hx

private theorem affineList_wordColumn {xs : List Wire} (h : AffineList xs) (shift k : ℕ) :
    AffineList (wordColumn xs shift k) := by
  unfold wordColumn
  split_ifs
  · exact affineList_singleton (affineList_getD h _)
  · exact affineList_nil

private theorem readsList_wordColumn {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (shift k : ℕ) :
    ReadsList n (wordColumn xs shift k) := by
  unfold wordColumn
  split_ifs
  · exact readsList_singleton (readsList_getD h _)
  · exact by simp [ReadsList]

private theorem affineList_quotientColumn {bits : List Wire} (h : AffineList bits)
    (h0 d k : ℕ) (pos : Bool) : AffineList (quotientColumn bits h0 d k pos) := by
  intro x hx
  simp only [quotientColumn, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hx
  rcases hx with ⟨i, hi, ⟨j, s⟩, hp, hx⟩
  by_cases hc : (i + j = h0 + k ∧ decide (0 < s) = pos)
  · simp [hc] at hx; subst hx; exact affineList_getD h i
  · simp [hc] at hx

private theorem readsList_quotientColumn {n : ℕ} {bits : List Wire} (h : ReadsList n bits)
    (h0 d k : ℕ) (pos : Bool) : ReadsList n (quotientColumn bits h0 d k pos) := by
  intro x hx
  simp only [quotientColumn, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hx
  rcases hx with ⟨i, hi, ⟨j, s⟩, hp, hx⟩
  by_cases hc : (i + j = h0 + k ∧ decide (0 < s) = pos)
  · simp [hc] at hx; subst hx; exact readsList_getD h i
  · simp [hc] at hx

private theorem affineList_rectangleColumn {a b : List Wire} (ha : AffineList a) (hb : AffineList b)
    (h skip k : ℕ) : AffineList (rectangleColumn a b h skip k) := by
  intro x hx
  simp only [rectangleColumn, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hx
  rcases hx with ⟨i, hi, j, hj, hx⟩
  by_cases hc : (i + j = h + k ∧ i + j ≥ h + skip)
  · simp [hc] at hx; rw [← hx.2]; exact affine_add (affineList_getD ha i) (affineList_getD hb j)
  · simp [hc] at hx

private theorem readsList_rectangleColumn {n : ℕ} {a b : List Wire}
    (ha : ReadsList n a) (hb : ReadsList n b) (h skip k : ℕ) :
    ReadsList n (rectangleColumn a b h skip k) := by
  intro x hx
  simp only [rectangleColumn, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hx
  rcases hx with ⟨i, hi, j, hj, hx⟩
  by_cases hc : (i + j = h + k ∧ i + j ≥ h + skip)
  · simp [hc] at hx; rw [← hx.2]; exact Reads.add (readsList_getD ha i) (readsList_getD hb j)
  · simp [hc] at hx

private theorem affineList_triangleColumn {a : List Wire} (ha : AffineList a) (h k : ℕ) :
    AffineList (triangleColumn a h k) := by
  intro x hx
  simp only [triangleColumn, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hx
  rcases hx with ⟨i, hi, j, hj, hx⟩
  by_cases hc : (i < j ∧ i + j = h + k)
  · simp [hc] at hx; rw [← hx]; exact affine_add (affineList_getD ha i) (affineList_getD ha j)
  · simp [hc] at hx

private theorem readsList_triangleColumn {n : ℕ} {a : List Wire} (ha : ReadsList n a) (h k : ℕ) :
    ReadsList n (triangleColumn a h k) := by
  intro x hx
  simp only [triangleColumn, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hx
  rcases hx with ⟨i, hi, j, hj, hx⟩
  by_cases hc : (i < j ∧ i + j = h + k)
  · simp [hc] at hx; rw [← hx]; exact Reads.add (readsList_getD ha i) (readsList_getD ha j)
  · simp [hc] at hx

private theorem affineBuckets_map {α : Type} {f : α → List Wire} {xs : List α}
    (hf : ∀ x ∈ xs, AffineList (f x)) : AffineBuckets (xs.map f) := by
  intro col hcol
  rw [List.mem_map] at hcol
  rcases hcol with ⟨x, hx, rfl⟩
  exact hf x hx

private theorem readsBuckets_map {n : ℕ} {α : Type} {f : α → List Wire} {xs : List α}
    (hf : ∀ x ∈ xs, ReadsList n (f x)) : ReadsBuckets n (xs.map f) := by
  intro col hcol
  rw [List.mem_map] at hcol
  rcases hcol with ⟨x, hx, rfl⟩
  exact hf x hx

theorem affineBuckets_wordBuckets {xs : List Wire} (h : AffineList xs) (shift width : ℕ) :
    AffineBuckets (wordBuckets xs shift width) := by
  unfold wordBuckets
  apply affineBuckets_map (xs := List.range width)
  intro k hk
  exact affineList_wordColumn h shift k

theorem readsBuckets_wordBuckets {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (shift width : ℕ) :
    ReadsBuckets n (wordBuckets xs shift width) := by
  unfold wordBuckets
  apply readsBuckets_map (xs := List.range width)
  intro k hk
  exact readsList_wordColumn h shift k

theorem affineBuckets_quotientBuckets {bits : List Wire} (h : AffineList bits)
    (h0 d width : ℕ) (pos : Bool) : AffineBuckets (quotientBuckets bits h0 d width pos) := by
  unfold quotientBuckets
  apply affineBuckets_map (xs := List.range width)
  intro k hk
  exact affineList_quotientColumn h h0 d k pos

theorem readsBuckets_quotientBuckets {n : ℕ} {bits : List Wire} (h : ReadsList n bits)
    (h0 d width : ℕ) (pos : Bool) : ReadsBuckets n (quotientBuckets bits h0 d width pos) := by
  unfold quotientBuckets
  apply readsBuckets_map (xs := List.range width)
  intro k hk
  exact readsList_quotientColumn h h0 d k pos

theorem affineBuckets_rectangleBuckets {a b : List Wire} (ha : AffineList a) (hb : AffineList b)
    (h skip width : ℕ) : AffineBuckets (rectangleBuckets a b h skip width) := by
  unfold rectangleBuckets
  apply affineBuckets_map (xs := List.range width)
  intro k hk
  exact affineList_rectangleColumn ha hb h skip k

theorem readsBuckets_rectangleBuckets {n : ℕ} {a b : List Wire}
    (ha : ReadsList n a) (hb : ReadsList n b) (h skip width : ℕ) :
    ReadsBuckets n (rectangleBuckets a b h skip width) := by
  unfold rectangleBuckets
  apply readsBuckets_map (xs := List.range width)
  intro k hk
  exact readsList_rectangleColumn ha hb h skip k

theorem affineBuckets_triangleBuckets {a : List Wire} (ha : AffineList a) (h width : ℕ) :
    AffineBuckets (triangleBuckets a h width) := by
  unfold triangleBuckets
  apply affineBuckets_map (xs := List.range width)
  intro k hk
  exact affineList_triangleColumn ha h k

theorem readsBuckets_triangleBuckets {n : ℕ} {a : List Wire} (ha : ReadsList n a) (h width : ℕ) :
    ReadsBuckets n (triangleBuckets a h width) := by
  unfold triangleBuckets
  apply readsBuckets_map (xs := List.range width)
  intro k hk
  exact readsList_triangleColumn ha h k

theorem affineBuckets_complementBuckets {xs : List (List Wire)} (h : AffineBuckets xs) :
    AffineBuckets (complementBuckets xs) := by
  unfold complementBuckets
  apply affineBuckets_map (xs := xs)
  intro col hcol x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  exact affine_add (affine_const 1) (h col hcol y hy)

theorem readsBuckets_complementBuckets {n : ℕ} {xs : List (List Wire)} (h : ReadsBuckets n xs) :
    ReadsBuckets n (complementBuckets xs) := by
  unfold complementBuckets
  apply readsBuckets_map (xs := xs)
  intro col hcol x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  exact Reads.add (Reads.const n 1) (h col hcol y hy)

theorem affineBuckets_mergeBuckets {xs ys : List (List Wire)}
    (hx : AffineBuckets xs) (hy : AffineBuckets ys) : AffineBuckets (mergeBuckets xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [mergeBuckets] using hy
  | cons x xs ih =>
    cases ys with
    | nil => simpa [mergeBuckets] using hx
    | cons y ys =>
      intro col hcol
      simp only [mergeBuckets, List.mem_cons] at hcol
      rcases hcol with rfl | hcol
      · exact affineList_append (hx x (by simp)) (hy y (by simp))
      · exact ih (fun c hc => hx c (by simp [hc])) (fun c hc => hy c (by simp [hc])) col hcol

theorem readsBuckets_mergeBuckets {n : ℕ} {xs ys : List (List Wire)}
    (hx : ReadsBuckets n xs) (hy : ReadsBuckets n ys) : ReadsBuckets n (mergeBuckets xs ys) := by
  induction xs generalizing ys with
  | nil => simpa [mergeBuckets] using hy
  | cons x xs ih =>
    cases ys with
    | nil => simpa [mergeBuckets] using hx
    | cons y ys =>
      intro col hcol
      simp only [mergeBuckets, List.mem_cons] at hcol
      rcases hcol with rfl | hcol
      · exact readsList_append (hx x (by simp)) (hy y (by simp))
      · exact ih (fun c hc => hx c (by simp [hc])) (fun c hc => hy c (by simp [hc])) col hcol

theorem affineBuckets_shiftedBuckets {xs : List (List Wire)} (h : AffineBuckets xs)
    (shift width : ℕ) : AffineBuckets (shiftedBuckets xs shift width) := by
  unfold shiftedBuckets
  intro col hcol
  have hmem : col ∈ (List.replicate shift [] ++ xs).take width := hcol
  have hmem' : col ∈ List.replicate shift [] ++ xs := List.mem_of_mem_take hmem
  rcases List.mem_append.mp hmem' with hrep | hxs
  · have hc := List.eq_of_mem_replicate hrep
    subst col; exact affineList_nil
  · exact h col hxs

theorem readsBuckets_shiftedBuckets {n : ℕ} {xs : List (List Wire)} (h : ReadsBuckets n xs)
    (shift width : ℕ) : ReadsBuckets n (shiftedBuckets xs shift width) := by
  unfold shiftedBuckets
  intro col hcol
  have hmem : col ∈ (List.replicate shift [] ++ xs).take width := hcol
  have hmem' : col ∈ List.replicate shift [] ++ xs := List.mem_of_mem_take hmem
  rcases List.mem_append.mp hmem' with hrep | hxs
  · have hc := List.eq_of_mem_replicate hrep
    subst col; exact by simp [ReadsList]
  · exact h col hxs

private theorem affineList_of_affineW {n : ℕ} {w : Word n} (h : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW w) :
    AffineList w.toList := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact h i (by simpa using hi)

private theorem readsList_of_readsW {n m : ℕ} {w : Word m} (h : ReadsW n w) :
    ReadsList n w.toList := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact h i (by simpa using hi)

private theorem affineBuckets_signedWindowBuckets {pos neg bias : List (List Wire)}
    (hp : AffineBuckets pos) (hn : AffineBuckets neg) (hb : AffineBuckets bias) :
    AffineBuckets (signedWindowBuckets pos neg bias) := by
  unfold signedWindowBuckets
  exact affineBuckets_mergeBuckets (affineBuckets_mergeBuckets hp (affineBuckets_complementBuckets hn)) hb

private theorem readsBuckets_signedWindowBuckets {n : ℕ} {pos neg bias : List (List Wire)}
    (hp : ReadsBuckets n pos) (hn : ReadsBuckets n neg) (hb : ReadsBuckets n bias) :
    ReadsBuckets n (signedWindowBuckets pos neg bias) := by
  unfold signedWindowBuckets
  exact readsBuckets_mergeBuckets (readsBuckets_mergeBuckets hp (readsBuckets_complementBuckets hn)) hb

theorem affineBuckets_tangentPositive (a b x k : List Wire) (h width : ℕ)
    (ha : AffineList a) (hb : AffineList b) (hx : AffineList x) (hk : AffineList k) :
    AffineBuckets (tangentPositive a b x k h width) := by
  unfold tangentPositive
  refine affineBuckets_mergeBuckets (affineBuckets_mergeBuckets (affineBuckets_mergeBuckets
    (affineBuckets_wordBuckets ha 0 width) (affineBuckets_wordBuckets hb 0 width))
    (affineBuckets_mergeBuckets (affineBuckets_triangleBuckets hx h width)
      (affineBuckets_shiftedBuckets (affineBuckets_triangleBuckets hx h width) 1 width)))
    (affineBuckets_quotientBuckets hk h 1 width false)

theorem readsBuckets_tangentPositive {n : ℕ} (a b x k : List Wire) (h width : ℕ)
    (ha : ReadsList n a) (hb : ReadsList n b) (hx : ReadsList n x) (hk : ReadsList n k) :
    ReadsBuckets n (tangentPositive a b x k h width) := by
  unfold tangentPositive
  refine readsBuckets_mergeBuckets (readsBuckets_mergeBuckets (readsBuckets_mergeBuckets
    (readsBuckets_wordBuckets ha 0 width) (readsBuckets_wordBuckets hb 0 width))
    (readsBuckets_mergeBuckets (readsBuckets_triangleBuckets hx h width)
      (readsBuckets_shiftedBuckets (readsBuckets_triangleBuckets hx h width) 1 width)))
    (readsBuckets_quotientBuckets hk h 1 width false)

theorem affineBuckets_tangentNegative (a b x k : List Wire) (h width : ℕ)
    (ha : AffineList a) (hb : AffineList b) (hx : AffineList x) (hk : AffineList k) :
    AffineBuckets (tangentNegative a b x k h width) := by
  unfold tangentNegative
  refine affineBuckets_mergeBuckets (affineBuckets_mergeBuckets (affineBuckets_mergeBuckets
    (affineBuckets_rectangleBuckets ha hb h 0 width)
    (affineBuckets_wordBuckets hx 0 width)) (affineBuckets_wordBuckets hx 1 width))
    (affineBuckets_quotientBuckets hk h 1 width true)

theorem readsBuckets_tangentNegative {n : ℕ} (a b x k : List Wire) (h width : ℕ)
    (ha : ReadsList n a) (hb : ReadsList n b) (hx : ReadsList n x) (hk : ReadsList n k) :
    ReadsBuckets n (tangentNegative a b x k h width) := by
  unfold tangentNegative
  refine readsBuckets_mergeBuckets (readsBuckets_mergeBuckets (readsBuckets_mergeBuckets
    (readsBuckets_rectangleBuckets ha hb h 0 width)
    (readsBuckets_wordBuckets hx 0 width)) (readsBuckets_wordBuckets hx 1 width))
    (readsBuckets_quotientBuckets hk h 1 width true)













def tangentWindowCheckedCostConst : Count :=
  ⟨1485, 1521⟩



def tangentWindowCheckedElabConst : ℕ := tangentWindowCheckedCostConst.allocations



end GF2BatchTileTree.HighWindow
