import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.EmitColumn
import Mathlib.Tactic.LinearCombination


section



namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

theorem checkColumn_elab (xs : List Wire) : ElabSpec (checkColumn xs) 0 := by
  cases xs with
  | nil => exact ElabSpec.pure _
  | cons a xs =>
    cases xs with
    | nil => exact ElabSpec.bind (assertEqWire_elab a 0) (fun _ => ElabSpec.pure _)
    | cons b xs => exact ElabSpec.bind (assertEqWire_elab a b) (fun _ => ElabSpec.pure _)

theorem checkColumn_checked {aff : Prop} (xs : List Wire) (ha : aff → AffineList xs) :
    Checked aff (checkColumn xs) AffineList := by
  cases xs with
  | nil => exact Checked.pure _ (fun _ => by simp [AffineList])
  | cons a xs =>
    cases xs with
    | nil =>
      exact Checked.bind (assertEqWire_checked a 0 (fun h => ha h a (by simp)) (fun _ => affine_const 0)) fun _ _ =>
        Checked.pure _ (fun _ => by simp [AffineList])
    | cons b xs =>
      exact Checked.bind (assertEqWire_checked a b (fun h => ha h a (by simp)) (fun h => ha h b (by simp))) fun _ _ =>
        Checked.pure _ (fun h => by simpa [AffineList] using ha h a (by simp))

theorem checkColumn_safe {n : ℕ} (xs : List Wire) (ha : ReadsList n xs) :
    Safe n (checkColumn xs) ReadsList := by
  cases xs with
  | nil => exact Safe.pure _ (fun _ _ => by simp [ReadsList])
  | cons a xs =>
    cases xs with
    | nil =>
      exact Safe.bind (assertEqWire_safe n a 0) fun _ _ _ _ =>
        Safe.pure _ (fun _ _ => by simp [ReadsList])
    | cons b xs =>
      exact Safe.bind (assertEqWire_safe n a b) fun k hk _ _ =>
        Safe.pure _ (fun k' hk' => by simpa [ReadsList] using (ha a (by simp)).mono (le_trans hk hk'))

theorem emitColumn_elab (xs : List Wire) : ElabSpec (emitColumn xs) (emittedCarryCount xs.length) := by
  cases xs with
  | nil => simpa [emitColumn, emittedCarryCount] using ElabSpec.pure (0, [])
  | cons a xs =>
    cases xs with
    | nil => simpa [emitColumn, emittedCarryCount] using ElabSpec.pure (a, [])
    | cons b xs =>
      simpa [emitColumn, emittedCarryCount] using ElabSpec.bind (fullAdder_elab a b 0) (fun r => ElabSpec.pure (r.1, [r.2]))

theorem emitColumn_checked {aff : Prop} (xs : List Wire) (ha : aff → AffineList xs) :
    Checked aff (emitColumn xs) (fun out => Affine out.1 ∧ AffineList out.2) := by
  cases xs with
  | nil => exact Checked.pure _ (fun _ => ⟨affine_const 0, by simp [AffineList]⟩)
  | cons a xs =>
    cases xs with
    | nil => exact Checked.pure _ (fun h => ⟨ha h a (by simp), by simp [AffineList]⟩)
    | cons b xs =>
      refine Checked.bind (fullAdder_checked a b 0 (fun h => ha h a (by simp)) (fun h => ha h b (by simp)) (fun _ => affine_const 0)) fun r hr => ?_
      exact Checked.pure _ (fun h => ⟨(hr h).1, by simpa [AffineList] using (hr h).2⟩)

theorem emitColumn_safe {n : ℕ} (xs : List Wire) (ha : ReadsList n xs) :
    Safe n (emitColumn xs) (fun k out => Reads k out.1 ∧ ReadsList k out.2) := by
  cases xs with
  | nil => exact Safe.pure _ (fun k _ => ⟨Reads.const k 0, by simp [ReadsList]⟩)
  | cons a xs =>
    cases xs with
    | nil => exact Safe.pure _ (fun _ hk => ⟨(ha a (by simp)).mono hk, by simp [ReadsList]⟩)
    | cons b xs =>
      refine Safe.bind (fullAdder_safe a b 0 (ha a (by simp)) (ha b (by simp)) (Reads.const n 0)) fun k hk r hr => ?_
      exact Safe.pure _ (fun _ hk' => ⟨hr.1.mono hk', by simpa [ReadsList] using hr.2.mono hk'⟩)

end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

theorem checkBuckets_elab (cols : List (List Wire)) (carry : List Wire) :
    ElabSpec (checkBuckets cols carry) (checkedBucketCount (cols.map List.length) carry.length).allocations := by
  induction cols generalizing carry with
  | nil => simpa [checkBuckets, checkedBucketCount] using ElabSpec.pure carry
  | cons col cols ih =>
    rw [checkBuckets]
    refine ⟨?_, ?_⟩
    · intro n
      rw [Circuit.bind_localLength_eq, (compressColumn_elab _).length_eq]
      rw [Circuit.bind_localLength_eq, (checkColumn_elab _).length_eq, (ih _).length_eq]
      simp only [List.map_cons, checkedBucketCount, List.length_append, compressColumn_carry_length,
        compressColumn_remainder_length, checkColumn_carry_length]
      simp [Count.add, Nat.add_assoc]
    · intro n
      rw [Circuit.bind_operations_eq, plainOps_append]
      constructor
      · exact (compressColumn_elab _).plain n
      · rw [Circuit.bind_operations_eq, plainOps_append]
        exact ⟨(checkColumn_elab _).plain _, (ih _).plain _⟩

theorem checkBuckets_checked {aff : Prop} (cols : List (List Wire)) (carry : List Wire)
    (hc : aff → AffineBuckets cols) (hr : aff → AffineList carry) :
    Checked aff (checkBuckets cols carry) AffineList := by
  induction cols generalizing carry with
  | nil => exact Checked.pure _ hr
  | cons col cols ih =>
    rw [checkBuckets]
    have hc' (h : aff) : AffineList col ∧ AffineBuckets cols := by simpa [AffineBuckets] using hc h
    refine Checked.bind (compressColumn_checked _ (fun h => affineList_append (hc' h).1 (hr h))) fun one hone => ?_
    refine Checked.bind (checkColumn_checked _ (fun h => (hone h).1)) fun out hout => ?_
    exact ih (one.2 ++ out) (fun h => (hc' h).2) (fun h => affineList_append (hone h).2 (hout h))

theorem checkBuckets_safe {n : ℕ} (cols : List (List Wire)) (carry : List Wire)
    (hc : ReadsBuckets n cols) (hr : ReadsList n carry) : Safe n (checkBuckets cols carry) ReadsList := by
  induction cols generalizing n carry with
  | nil => exact Safe.pure _ (fun _ hk => readsList_mono hr hk)
  | cons col cols ih =>
    rw [checkBuckets]
    have hc' : ReadsList n col ∧ ReadsBuckets n cols := by simpa [ReadsBuckets] using hc
    refine Safe.bind (compressColumn_safe _ (readsList_append hc'.1 hr)) fun k hk one hone => ?_
    refine Safe.bind (checkColumn_safe _ hone.1) fun k' hk' out hout => ?_
    exact ih (one.2 ++ out) (readsBuckets_mono hc'.2 (le_trans hk hk')) (readsList_append (readsList_mono hone.2 hk') hout)

theorem emitBuckets_elab (cols : List (List Wire)) (carry : List Wire) :
    ElabSpec (emitBuckets cols carry) (emittedBucketCount (cols.map List.length) carry.length).allocations := by
  induction cols generalizing carry with
  | nil => simpa [emitBuckets, emittedBucketCount] using ElabSpec.pure ([], carry)
  | cons col cols ih =>
    rw [emitBuckets]
    refine ⟨?_, ?_⟩
    · intro n
      rw [Circuit.bind_localLength_eq, (compressColumn_elab _).length_eq]
      rw [Circuit.bind_localLength_eq, (emitColumn_elab _).length_eq]
      rw [Circuit.bind_localLength_eq, (ih _).length_eq]
      simp only [Circuit.pure_localLength_eq, Nat.add_zero, List.map_cons, emittedBucketCount,
        List.length_append, compressColumn_carry_length, compressColumn_remainder_length, emitColumn_carry_length]
      simp [Count.add, Nat.add_assoc]
    · intro n
      rw [Circuit.bind_operations_eq, plainOps_append]
      constructor
      · exact (compressColumn_elab _).plain n
      · rw [Circuit.bind_operations_eq, plainOps_append]
        constructor
        · exact (emitColumn_elab _).plain _
        · rw [Circuit.bind_operations_eq, plainOps_append]
          exact ⟨(ih _).plain _, trivial⟩

theorem emitBuckets_checked {aff : Prop} (cols : List (List Wire)) (carry : List Wire)
    (hc : aff → AffineBuckets cols) (hr : aff → AffineList carry) :
    Checked aff (emitBuckets cols carry) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  induction cols generalizing carry with
  | nil => exact Checked.pure _ (fun h => ⟨by simp [AffineList], hr h⟩)
  | cons col cols ih =>
    rw [emitBuckets]
    have hc' (h : aff) : AffineList col ∧ AffineBuckets cols := by simpa [AffineBuckets] using hc h
    refine Checked.bind (compressColumn_checked _ (fun h => affineList_append (hc' h).1 (hr h))) fun one hone => ?_
    refine Checked.bind (emitColumn_checked _ (fun h => (hone h).1)) fun bit hbit => ?_
    refine Checked.bind (ih (one.2 ++ bit.2) (fun h => (hc' h).2) (fun h => affineList_append (hone h).2 (hbit h).2)) fun out hout => ?_
    exact Checked.pure _ (fun h => ⟨by simpa [AffineList] using And.intro (hbit h).1 (hout h).1, (hout h).2⟩)

theorem emitBuckets_safe {n : ℕ} (cols : List (List Wire)) (carry : List Wire)
    (hc : ReadsBuckets n cols) (hr : ReadsList n carry) :
    Safe n (emitBuckets cols carry) (fun k out => ReadsList k out.1 ∧ ReadsList k out.2) := by
  induction cols generalizing n carry with
  | nil => exact Safe.pure _ (fun _ hk => ⟨by simp [ReadsList], readsList_mono hr hk⟩)
  | cons col cols ih =>
    rw [emitBuckets]
    have hc' : ReadsList n col ∧ ReadsBuckets n cols := by simpa [ReadsBuckets] using hc
    refine Safe.bind (compressColumn_safe _ (readsList_append hc'.1 hr)) fun k hk one hone => ?_
    refine Safe.bind (emitColumn_safe _ hone.1) fun k' hk' bit hbit => ?_
    refine Safe.bind (ih (one.2 ++ bit.2) (readsBuckets_mono hc'.2 (le_trans hk hk')) (readsList_append (readsList_mono hone.2 hk') hbit.2)) fun k'' hk'' out hout => ?_
    apply Safe.pure
    intro k''' hk'''
    exact ⟨by simpa [ReadsList] using And.intro (hbit.1.mono (le_trans hk'' hk''')) (readsList_mono hout.1 hk'''), readsList_mono hout.2 hk'''⟩

end GF2BatchTileTree.HighWindow

end
