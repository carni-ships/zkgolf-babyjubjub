import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.LastRequestCorrectionSchedule
import Solution.BabyJubJubScalarMulGF2.LastRequestGrid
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
import Solution.BabyJubJubScalarMulGF2.SparseGrid

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
attribute [local irreducible] lastRequestGrid lastRequestTableCorrection lastRequestRequestCorrection

def lastRequestFullGrid (xs : Vector SparsePair 275) (us : Vector SparsePair 16) := do
  let ss ← indexedCorrections lastRequestTableCorrection xs
  let rs ← indexedCorrections lastRequestRequestCorrection us
  lastRequestGrid xs ss us rs

theorem lastRequestFullGrid_cost (xs : Vector SparsePair 275) (us : Vector SparsePair 16) :
    CostIs (lastRequestFullGrid xs us) ⟨216889,216889⟩ := by
  unfold lastRequestFullGrid
  apply costIs_eq (CostIs.bind (indexedCorrections_cost _ tableCorrCount lastRequestTableCorrection_cost xs) fun ss =>
    CostIs.bind (indexedCorrections_cost _ reqCorrCount lastRequestRequestCorrection_cost us) fun rs =>
      lastRequestGrid_cost xs ss us rs)
  decide +kernel

theorem lastRequestFullGrid_sound (e : Environment K) (xs : Vector SparsePair 275) (us : Vector SparsePair 16)
    (hzs : ∀ j (hj : j < 275), sparseTabZeros e xs[j])
    (hz : ∀ j (hj : j < 16), sparseReqZeros e us[j])
    (hA : ∀ i (hi : i < 16), 12 ≤ i → us[15].1[i].eval e = 0)
    (hB : ∀ i (hi : i < 16), 12 ≤ i → us[15].2[i].eval e = 0)
    (h137 : ∀ i (hi : i < 16), i % 4 = 1 →
      xs[137].1[i].eval e = 0 ∧ xs[137].2[i].eval e = 0)
    (h274 : ∀ i (hi : i < 16), i % 4 = 3 →
      xs[274].1[i].eval e = 0 ∧ xs[274].2[i].eval e = 0) :
    soundJudge e (lastRequestFullGrid xs us) (sparseGridResult e xs us) := by
  unfold lastRequestFullGrid
  refine soundJudge.bind (indexedCorrections_sound e lastRequestTableCorrection
    (fun i x s => sparseTabRelExcl e x s (tableCorrExcl i)) xs ?_) fun ss hs => ?_
  · intro i hi
    unfold lastRequestTableCorrection
    by_cases h137i : i = 137
    · subst i; simp only [↓reduceIte]
      have h := scheduledTable137_sound e xs[137].1 xs[137].2
        (fun k hk => (h137 k.val k.isLt hk).1)
        (fun k hk => (h137 k.val k.isLt hk).2)
        (fun k hk => hzs 137 (by decide) k.val k.isLt hk)
      simpa [sparseTabRelExcl, tableCorrExcl] using h
    · by_cases h274i : i = 274
      · subst i; simp only [h137i, ↓reduceIte]
        have h := scheduledTable274_sound e xs[274].1 xs[274].2
          (fun k hk => (h274 k.val k.isLt hk).1)
          (fun k hk => (h274 k.val k.isLt hk).2)
          (fun k hk => hzs 274 (by decide) k.val k.isLt hk)
        simpa [sparseTabRelExcl, tableCorrExcl] using h
      · have h283i : i ≠ 283 := by omega
        simp only [h137i, h274i, h283i, ↓reduceIte]
        have hnil : tableCorrExcl i = [] := by simp [tableCorrExcl, h137i, h274i]
        rw [hnil]
        exact soundJudge_mono (innerTableCorrection_sound e xs[i].1 xs[i].2)
          (fun out hout => sparseTabRel_excl_nil hout)
  · refine soundJudge.bind (indexedCorrections_sound e lastRequestRequestCorrection
      (fun i x r => sparseReqRelExcl e x r (reqCorrExcl i)) us ?_) fun rs hr => ?_
    · intro i hi
      unfold lastRequestRequestCorrection
      by_cases h15 : i = 15
      · subst i; simp only [↓reduceIte]
        have h := scheduledRequestCorrection29_sound e us[15].1 us[15].2
          (fun k hk => hA k.val k.isLt hk)
          (fun k hk => hB k.val k.isLt hk)
          (fun k hk => hz 15 (by decide) k.val k.isLt hk)
        simpa [sparseReqRelExcl, reqCorrExcl, req15Excl] using h
      · simp only [h15, ↓reduceIte]
        have hnil : reqCorrExcl i = [] := by simp [reqCorrExcl, h15]
        rw [hnil]
        exact soundJudge_mono (innerRequestCorrection_sound e us[i].1 us[i].2)
          (fun out hout => sparseReqRel_excl_nil hout)
    · exact lastRequestGrid_sound e xs ss us rs hs hzs hr hz hA hB
        (fun k hk h => (h137 k hk h).1) (fun k hk h => (h137 k hk h).2)
        (fun k hk h => (h274 k hk h).1) (fun k hk h => (h274 k hk h).2)

theorem lastRequestFullGrid_complete (e : ProverEnvironment K) (xs : Vector SparsePair 275) (us : Vector SparsePair 16)
    (hzs : ∀ j (hj : j < 275), sparseTabZeros e.toEnvironment xs[j])
    (hz : ∀ j (hj : j < 16), sparseReqZeros e.toEnvironment us[j])
    (hA : ∀ i (hi : i < 16), 12 ≤ i → us[15].1[i].eval e.toEnvironment = 0)
    (hB : ∀ i (hi : i < 16), 12 ≤ i → us[15].2[i].eval e.toEnvironment = 0)
    (h137 : ∀ i (hi : i < 16), i % 4 = 1 →
      xs[137].1[i].eval e.toEnvironment = 0 ∧ xs[137].2[i].eval e.toEnvironment = 0)
    (h274 : ∀ i (hi : i < 16), i % 4 = 3 →
      xs[274].1[i].eval e.toEnvironment = 0 ∧ xs[274].2[i].eval e.toEnvironment = 0) :
    completeJudge e (lastRequestFullGrid xs us) (sparseGridResult e.toEnvironment xs us) := by
  unfold lastRequestFullGrid
  refine completeJudge.bind (indexedCorrections_complete e lastRequestTableCorrection
    (fun i x s => sparseTabRelExcl e.toEnvironment x s (tableCorrExcl i)) xs ?_) fun ss hs => ?_
  · intro i hi
    unfold lastRequestTableCorrection
    by_cases h137i : i = 137
    · subst i; simp only [↓reduceIte]
      have h := scheduledTable137_complete e xs[137].1 xs[137].2
        (fun k hk => (h137 k.val k.isLt hk).1)
        (fun k hk => (h137 k.val k.isLt hk).2)
        (fun k hk => hzs 137 (by decide) k.val k.isLt hk)
      simpa [sparseTabRelExcl, tableCorrExcl] using h
    · by_cases h274i : i = 274
      · subst i; simp only [h137i, ↓reduceIte]
        have h := scheduledTable274_complete e xs[274].1 xs[274].2
          (fun k hk => (h274 k.val k.isLt hk).1)
          (fun k hk => (h274 k.val k.isLt hk).2)
          (fun k hk => hzs 274 (by decide) k.val k.isLt hk)
        simpa [sparseTabRelExcl, tableCorrExcl] using h
      · have h283i : i ≠ 283 := by omega
        simp only [h137i, h274i, h283i, ↓reduceIte]
        have hnil : tableCorrExcl i = [] := by simp [tableCorrExcl, h137i, h274i]
        rw [hnil]
        exact completeJudge_mono (innerTableCorrection_complete e xs[i].1 xs[i].2)
          (fun out hout => sparseTabRel_excl_nil hout)
  · refine completeJudge.bind (indexedCorrections_complete e lastRequestRequestCorrection
      (fun i x r => sparseReqRelExcl e.toEnvironment x r (reqCorrExcl i)) us ?_) fun rs hr => ?_
    · intro i hi
      unfold lastRequestRequestCorrection
      by_cases h15 : i = 15
      · subst i; simp only [↓reduceIte]
        have h := scheduledRequestCorrection29_complete e us[15].1 us[15].2
          (fun k hk => hA k.val k.isLt hk)
          (fun k hk => hB k.val k.isLt hk)
          (fun k hk => hz 15 (by decide) k.val k.isLt hk)
        simpa [sparseReqRelExcl, reqCorrExcl, req15Excl] using h
      · simp only [h15, ↓reduceIte]
        have hnil : reqCorrExcl i = [] := by simp [reqCorrExcl, h15]
        rw [hnil]
        exact completeJudge_mono (innerRequestCorrection_complete e us[i].1 us[i].2)
          (fun out hout => sparseReqRel_excl_nil hout)
    · exact lastRequestGrid_complete e xs ss us rs hs hzs hr hz hA hB
        (fun k hk h => (h137 k hk h).1) (fun k hk h => (h137 k hk h).2)
        (fun k hk h => (h274 k hk h).1) (fun k hk h => (h274 k hk h).2)

theorem lastRequestFullGrid_checked {aff : Prop} (xs : Vector SparsePair 275) (us : Vector SparsePair 16)
    (hx : aff → SparsePairsAffine xs) (hu : aff → SparsePairsAffine us) :
    Checked aff (lastRequestFullGrid xs us) SparseGridAffine := by
  unfold lastRequestFullGrid
  refine Checked.bind (indexedCorrections_checked lastRequestTableCorrection
    (fun i x hx1 hx2 => lastRequestTableCorrection_checked (aff := aff) i x hx1 hx2) xs hx) fun ss hs => ?_
  refine Checked.bind (indexedCorrections_checked lastRequestRequestCorrection
    (fun i x hx1 hx2 => lastRequestRequestCorrection_checked (aff := aff) i x hx1 hx2) us hu) fun rs hr => ?_
  exact lastRequestGrid_checked xs ss us rs hx hs hu hr

theorem lastRequestFullGrid_safe {k : Nat} (xs : Vector SparsePair 275) (us : Vector SparsePair 16)
    (hx : SparsePairsReads k xs) (hu : SparsePairsReads k us) :
    Safe k (lastRequestFullGrid xs us) SparseGridReads := by
  unfold lastRequestFullGrid
  refine Safe.bind (indexedCorrections_safe lastRequestTableCorrection
    (fun k i x hx1 hx2 => lastRequestTableCorrection_safe k i x hx1 hx2) xs hx) fun p hp ss hs => ?_
  have hup : SparsePairsReads p us := fun i hi =>
    ⟨readsW_mono (hu i hi).1 hp, readsW_mono (hu i hi).2 hp⟩
  refine Safe.bind (indexedCorrections_safe lastRequestRequestCorrection
    (fun k i x hx1 hx2 => lastRequestRequestCorrection_safe k i x hx1 hx2) us hup) fun q hq rs hr => ?_
  exact lastRequestGrid_safe xs ss us rs
    (fun i hi => ⟨readsW_mono (hx i hi).1 (by omega), readsW_mono (hx i hi).2 (by omega)⟩)
    (fun i hi => readsW_mono (hs i hi) hq)
    (fun i hi => ⟨readsW_mono (hu i hi).1 (by omega), readsW_mono (hu i hi).2 (by omega)⟩) hr

theorem lastRequestFullGrid_elab (xs : Vector SparsePair 275) (us : Vector SparsePair 16) :
    ElabSpec (lastRequestFullGrid xs us) 216889 := by
  unfold lastRequestFullGrid
  exact (ElabSpec.bind (indexedCorrections_elab _ tableCorrNat lastRequestTableCorrection_elab xs) fun ss =>
    ElabSpec.bind (indexedCorrections_elab _ reqCorrNat lastRequestRequestCorrection_elab us) fun rs =>
      lastRequestGrid_elab xs ss us rs).eq (by decide +kernel)

theorem lastRequestFullGrid_275_cost (xs : Vector SparsePair 275) (us : Vector SparsePair 16) :
    CostIs (lastRequestFullGrid xs us) ⟨216889,216889⟩ :=
  lastRequestFullGrid_cost xs us
end GF2BatchTileTree
