import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.ColumnCompress
import Mathlib.Tactic.LinearCombination


section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

def AffineList (xs : List Wire) : Prop := ∀ x ∈ xs, Affine x
def ReadsList (n : ℕ) (xs : List Wire) : Prop := ∀ x ∈ xs, Reads n x

theorem readsList_mono {n m : ℕ} {xs : List Wire} (h : ReadsList n xs) (hnm : n ≤ m) : ReadsList m xs :=
  fun x hx => (h x hx).mono hnm

theorem compressColumn_elab (xs : List Wire) :
    ElabSpec (compressColumn xs) (columnCount xs.length) := by
  induction xs using compressColumn.induct with
  | case1 a b c xs ih =>
    rw [compressColumn]
    have ih' (sc : Wire × Wire) : ElabSpec (compressColumn (sc.1 :: xs)) (columnCount (xs.length + 1)) := by
      simpa using ih sc
    apply ElabSpec.eq (ElabSpec.bind (fullAdder_elab a b c) fun sc =>
      ElabSpec.bind (ih' sc) fun _ => ElabSpec.pure _)
    simp only [List.length_cons, Nat.add_comm 1, ← Nat.add_assoc]
    rw [columnCount.eq_1]
    omega
  | case2 xs h =>
    rw [compressColumn.eq_2 xs h]
    cases xs with
    | nil => simpa [columnCount] using ElabSpec.pure ([], [])
    | cons a xs =>
      cases xs with
      | nil => simpa [columnCount] using ElabSpec.pure ([a], [])
      | cons b xs =>
        cases xs with
        | nil => simpa [columnCount] using ElabSpec.pure ([a,b], [])
        | cons c xs => exact (h a b c xs rfl).elim

theorem compressColumn_checked {aff : Prop} (xs : List Wire) (ha : aff → AffineList xs) :
    Checked aff (compressColumn xs) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  induction xs using compressColumn.induct with
  | case1 a b c xs ih =>
    rw [compressColumn]
    have ha' (h : aff) : Affine a ∧ Affine b ∧ Affine c ∧ AffineList xs := by
      simpa [AffineList] using ha h
    refine Checked.bind (fullAdder_checked a b c (fun h => (ha' h).1)
      (fun h => (ha' h).2.1) (fun h => (ha' h).2.2.1)) fun sc hsc => ?_
    refine Checked.bind (ih sc (fun h => ?_)) fun out hout => ?_
    · simpa [AffineList] using And.intro (hsc h).1 (ha' h).2.2.2
    · apply Checked.pure
      intro h
      exact ⟨(hout h).1, by simpa [AffineList] using And.intro (hsc h).2 (hout h).2⟩
  | case2 xs h =>
    rw [compressColumn.eq_2 xs h]
    exact Checked.pure (xs, []) (fun h => ⟨ha h, by simp [AffineList]⟩)

theorem compressColumn_safe {n : ℕ} (xs : List Wire) (ha : ReadsList n xs) :
    Safe n (compressColumn xs) (fun k out => ReadsList k out.1 ∧ ReadsList k out.2) := by
  induction xs using compressColumn.induct generalizing n with
  | case1 a b c xs ih =>
    rw [compressColumn]
    have ha' : Reads n a ∧ Reads n b ∧ Reads n c ∧ ReadsList n xs := by
      simpa [ReadsList] using ha
    refine Safe.bind (fullAdder_safe a b c ha'.1 ha'.2.1 ha'.2.2.1) fun k hk sc hsc => ?_
    refine Safe.bind (ih sc (by simpa [ReadsList] using And.intro hsc.1 (readsList_mono ha'.2.2.2 hk))) fun k' hk' out hout => ?_
    apply Safe.pure
    intro k'' hk''
    exact ⟨readsList_mono hout.1 hk'', by
      simpa [ReadsList] using And.intro (hsc.2.mono (le_trans hk' hk'')) (readsList_mono hout.2 hk'')⟩
  | case2 xs h =>
    rw [compressColumn.eq_2 xs h]
    exact Safe.pure (xs, []) (fun _ hk => ⟨readsList_mono ha hk, by simp [ReadsList]⟩)

end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

def AffineBuckets (xs : List (List Wire)) : Prop := ∀ x ∈ xs, AffineList x
def ReadsBuckets (n : ℕ) (xs : List (List Wire)) : Prop := ∀ x ∈ xs, ReadsList n x

theorem readsBuckets_mono {n m : ℕ} {xs : List (List Wire)} (h : ReadsBuckets n xs) (hnm : n ≤ m) : ReadsBuckets m xs :=
  fun x hx => readsList_mono (h x hx) hnm

theorem affineList_append {xs ys : List Wire} (hx : AffineList xs) (hy : AffineList ys) : AffineList (xs ++ ys) := by
  intro x h
  rcases List.mem_append.mp h with h | h
  · exact hx x h
  · exact hy x h

theorem readsList_append {n : ℕ} {xs ys : List Wire} (hx : ReadsList n xs) (hy : ReadsList n ys) : ReadsList n (xs ++ ys) := by
  intro x h
  rcases List.mem_append.mp h with h | h
  · exact hx x h
  · exact hy x h

theorem compressBuckets_elab (cols : List (List Wire)) (carry : List Wire) :
    ElabSpec (compressBuckets cols carry) (bucketCount (cols.map List.length) carry.length) := by
  induction cols generalizing carry with
  | nil => simpa [compressBuckets, bucketCount] using ElabSpec.pure ([], carry)
  | cons col cols ih =>
    rw [compressBuckets]
    -- The second circuit's cost depends only on the first circuit's carry length.
    refine ⟨?_, ?_⟩
    · intro n
      rw [Circuit.bind_localLength_eq, (compressColumn_elab _).length_eq]
      rw [Circuit.bind_localLength_eq, (ih _).length_eq]
      simp only [Circuit.pure_localLength_eq, Nat.add_zero, List.map_cons, bucketCount]
      rw [compressColumn_carry_length, List.length_append]
    · intro n
      rw [Circuit.bind_operations_eq, plainOps_append]
      constructor
      · exact (compressColumn_elab _).plain n
      · rw [Circuit.bind_operations_eq, plainOps_append]
        exact ⟨(ih _).plain _, trivial⟩

theorem compressBuckets_checked {aff : Prop} (cols : List (List Wire)) (carry : List Wire)
    (hc : aff → AffineBuckets cols) (hr : aff → AffineList carry) :
    Checked aff (compressBuckets cols carry) (fun out => AffineBuckets out.1 ∧ AffineList out.2) := by
  induction cols generalizing carry with
  | nil =>
    rw [compressBuckets]
    exact Checked.pure ([], carry) (fun h => ⟨by simp [AffineBuckets], hr h⟩)
  | cons col cols ih =>
    rw [compressBuckets]
    have hc' (h : aff) : AffineList col ∧ AffineBuckets cols := by simpa [AffineBuckets] using hc h
    refine Checked.bind (compressColumn_checked _ (fun h => affineList_append (hc' h).1 (hr h))) fun one hone => ?_
    refine Checked.bind (ih one.2 (fun h => (hc' h).2) (fun h => (hone h).2)) fun rest hrest => ?_
    apply Checked.pure
    intro h
    exact ⟨by simpa [AffineBuckets] using And.intro (hone h).1 (hrest h).1, (hrest h).2⟩

theorem compressBuckets_safe {n : ℕ} (cols : List (List Wire)) (carry : List Wire)
    (hc : ReadsBuckets n cols) (hr : ReadsList n carry) :
    Safe n (compressBuckets cols carry) (fun k out => ReadsBuckets k out.1 ∧ ReadsList k out.2) := by
  induction cols generalizing n carry with
  | nil =>
    rw [compressBuckets]
    exact Safe.pure ([], carry) (fun _ hk => ⟨by simp [ReadsBuckets], readsList_mono hr hk⟩)
  | cons col cols ih =>
    rw [compressBuckets]
    have hc' : ReadsList n col ∧ ReadsBuckets n cols := by simpa [ReadsBuckets] using hc
    refine Safe.bind (compressColumn_safe _ (readsList_append hc'.1 hr)) fun k hk one hone => ?_
    refine Safe.bind (ih one.2 (readsBuckets_mono hc'.2 hk) hone.2) fun k' hk' rest hrest => ?_
    apply Safe.pure
    intro k'' hk''
    exact ⟨by simpa [ReadsBuckets] using And.intro (readsList_mono hone.1 (le_trans hk' hk'')) (readsBuckets_mono hrest.1 hk''), readsList_mono hrest.2 hk''⟩

end GF2BatchTileTree.HighWindow

end
