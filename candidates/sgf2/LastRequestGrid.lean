import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.LastRequestRowSchedule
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
import Solution.BabyJubJubScalarMulGF2.SparseGridMetadata
import Solution.BabyJubJubScalarMulGF2.SparseRowProof
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def scheduledNonFinalGrid (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275) : {m : Nat} →
    Vector SparsePair m → Vector (Word 39) m → Circuit K (Vector (Vector (Word 16) 275) m)
  | 0, _, _ => pure #v[]
  | m+1, us, rs => do
    let lo ← scheduledNonFinalGrid xs ss us.pop rs.pop
    let hi ← indexedRow (tableTile false) us[m] rs[m] xs ss
    pure (lo.push hi)

theorem nonFinalRowCost_eq : sumCount (tableTileCount false) 275 = (⟨12917,12917⟩ : Count) := by
  decide +kernel

theorem finalRowCost_eq : sumCount (tableTileCount true) 275 = (⟨11815,11815⟩ : Count) := by
  decide +kernel

theorem nonFinalRowCost_15 : sumCount (fun _ => (⟨12917,12917⟩ : Count)) 15 = (⟨193755,193755⟩ : Count) := by
  decide +kernel

theorem nonFinalRow_elab_eq : sumNat (tableTileNat false) 275 = 12917 := by
  decide +kernel

theorem finalRow_elab_eq : sumNat (tableTileNat true) 275 = 11815 := by
  decide +kernel

theorem nonFinalRow_elab_15 : sumNat (fun _ => 12917) 15 = 193755 := by
  decide +kernel

theorem nonFinalRow_cost (u : SparsePair) (r : Word 39)
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275) :
    CostIs (indexedRow (tableTile false) u r xs ss) (⟨12917,12917⟩ : Count) := by
  have h := indexedRow_cost (tableTile false) (tableTileCount false)
    (fun i u x r s => tableTile_cost false i u x r s) u r xs ss
  simpa only [nonFinalRowCost_eq] using h

theorem finalRow_cost (u : SparsePair) (r : Word 39)
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275) :
    CostIs (indexedRow (tableTile true) u r xs ss) (⟨11815,11815⟩ : Count) := by
  have h := indexedRow_cost (tableTile true) (tableTileCount true)
    (fun i u x r s => tableTile_cost true i u x r s) u r xs ss
  simpa only [finalRowCost_eq] using h

theorem nonFinalRow_elab (u : SparsePair) (r : Word 39)
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275) :
    ElabSpec (indexedRow (tableTile false) u r xs ss) 12917 := by
  have h := indexedRow_elab (tableTile false) (tableTileNat false)
    (fun i u x r s => tableTile_elab false i u x r s) u r xs ss
  simpa only [nonFinalRow_elab_eq] using h

theorem finalRow_elab (u : SparsePair) (r : Word 39)
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275) :
    ElabSpec (indexedRow (tableTile true) u r xs ss) 11815 := by
  have h := indexedRow_elab (tableTile true) (tableTileNat true)
    (fun i u x r s => tableTile_elab true i u x r s) u r xs ss
  simpa only [finalRow_elab_eq] using h

theorem scheduledNonFinalGrid_cost (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275) :
    ∀ {m : Nat} (us : Vector SparsePair m) (rs : Vector (Word 39) m),
    CostIs (scheduledNonFinalGrid xs ss us rs)
      (sumCount (fun _ => (⟨12917,12917⟩ : Count)) m)
  | 0, _, _ => CostIs.pure _
  | m+1, us, rs => by
    unfold scheduledNonFinalGrid
    exact costIs_eq (CostIs.bind (scheduledNonFinalGrid_cost xs ss us.pop rs.pop) fun _ =>
      CostIs.bind (nonFinalRow_cost us[m] rs[m] xs ss) fun _ => CostIs.pure _) (by
        simp only [sumCount, count_add_mk, Count.add_zero]; rfl)

theorem scheduledNonFinalGrid_elab (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275) :
    ∀ {m : Nat} (us : Vector SparsePair m) (rs : Vector (Word 39) m),
    ElabSpec (scheduledNonFinalGrid xs ss us rs) (sumNat (fun _ => 12917) m)
  | 0, _, _ => ElabSpec.pure _
  | m+1, us, rs => by
    unfold scheduledNonFinalGrid
    exact (ElabSpec.bind (scheduledNonFinalGrid_elab xs ss us.pop rs.pop) fun _ =>
      ElabSpec.bind (nonFinalRow_elab us[m] rs[m] xs ss) fun _ => ElabSpec.pure _).eq (by
        simp [sumNat, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm])

def lastRequestGrid (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (us : Vector SparsePair 16) (rs : Vector (Word 39) 16) := do
  let lo ← scheduledNonFinalGrid xs ss us.pop rs.pop
  let hi ← indexedRow (tableTile true) us[15] rs[15] xs ss
  pure (lo.push hi)

theorem lastRequestGrid_cost (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (us : Vector SparsePair 16) (rs : Vector (Word 39) 16) :
    CostIs (lastRequestGrid xs ss us rs) (⟨205570,205570⟩ : Count) := by
  unfold lastRequestGrid
  exact costIs_eq (CostIs.bind (scheduledNonFinalGrid_cost xs ss us.pop rs.pop) fun _ =>
    CostIs.bind (finalRow_cost us[15] rs[15] xs ss) fun _ => CostIs.pure _) (by
      rw [nonFinalRowCost_15]; rfl)

theorem lastRequestGrid_elab (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (us : Vector SparsePair 16) (rs : Vector (Word 39) 16) :
    ElabSpec (lastRequestGrid xs ss us rs) 205570 := by
  unfold lastRequestGrid
  exact (ElabSpec.bind (scheduledNonFinalGrid_elab xs ss us.pop rs.pop) fun _ =>
    ElabSpec.bind (finalRow_elab us[15] rs[15] xs ss) fun _ => ElabSpec.pure _).eq (by
      rw [nonFinalRow_elab_15])

theorem scheduledNonFinalGrid_sound (e : Environment K)
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (hs : ∀ j (hj : j < 275), sparseTabRelExcl e xs[j] ss[j] (tableCorrExcl j))
    (hzs : ∀ j (hj : j < 275), sparseTabZeros e xs[j])
    (h137x : ∀ k (hk : k < 16), k % 4 = 1 → xs[137].1[k].eval e = 0)
    (h137y : ∀ k (hk : k < 16), k % 4 = 1 → xs[137].2[k].eval e = 0)
    (h274x : ∀ k (hk : k < 16), k % 4 = 3 → xs[274].1[k].eval e = 0)
    (h274y : ∀ k (hk : k < 16), k % 4 = 3 → xs[274].2[k].eval e = 0) :
    ∀ {m : Nat} (us : Vector SparsePair m) (rs : Vector (Word 39) m),
    (∀ j (hj : j < m), sparseReqRel e us[j] rs[j]) →
    (∀ j (hj : j < m), sparseReqZeros e us[j]) →
    soundJudge e (scheduledNonFinalGrid xs ss us rs) (sparseGridResult e xs us)
  | 0, _, _, _, _ => soundJudge.pure #v[] (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | m+1, us, rs, hr, hz => by
    have hr' : ∀ j (hj : j < m), sparseReqRel e us.pop[j] rs.pop[j] := by
      intro j hj; simpa only [Vector.getElem_pop] using hr j (by omega)
    have hz' : ∀ j (hj : j < m), sparseReqZeros e us.pop[j] := by
      intro j hj; simpa only [Vector.getElem_pop] using hz j (by omega)
    unfold scheduledNonFinalGrid
    apply soundJudge.bind (scheduledNonFinalGrid_sound e xs ss hs hzs
      h137x h137y h274x h274y us.pop rs.pop hr' hz')
    intro lo hlo
    refine soundJudge.bind (indexedRow_sound e (tableTile false) us[m] rs[m]
      (fun i x out => tileResult e us[m].1 us[m].2 x.1 x.2 out) xs ss ?_) ?_
    · intro i hi
      exact tableTile_sound_nonfinal e i us[m] xs[i] rs[m] ss[i]
        (hr m (Nat.lt_succ_self m)) (hs i hi)
        (hz m (Nat.lt_succ_self m)) (hzs i hi)
        (fun h => by subst i; exact h137x)
        (fun h => by subst i; exact h137y)
        (fun h => by subst i; exact h274x)
        (fun h => by subst i; exact h274y)
        (fun h => absurd h (by omega))
        (fun h => absurd h (by omega))
    · intro top htop
      apply soundJudge.pure
      intro i hi j hj
      by_cases h : i < m
      · rw [Vector.getElem_push_lt h]; simpa only [Vector.getElem_pop] using hlo i h j hj
      · have : i = m := by omega
        subst i
        simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop j hj

theorem lastRequestGrid_sound (e : Environment K)
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (us : Vector SparsePair 16) (rs : Vector (Word 39) 16)
    (hs : ∀ j (hj : j < 275), sparseTabRelExcl e xs[j] ss[j] (tableCorrExcl j))
    (hzs : ∀ j (hj : j < 275), sparseTabZeros e xs[j])
    (hr : ∀ j (hj : j < 16), sparseReqRelExcl e us[j] rs[j] (reqCorrExcl j))
    (hz : ∀ j (hj : j < 16), sparseReqZeros e us[j])
    (hA : ∀ i (hi : i < 16), 12 ≤ i → us[15].1[i].eval e = 0)
    (hB : ∀ i (hi : i < 16), 12 ≤ i → us[15].2[i].eval e = 0)
    (h137x : ∀ k (hk : k < 16), k % 4 = 1 → xs[137].1[k].eval e = 0)
    (h137y : ∀ k (hk : k < 16), k % 4 = 1 → xs[137].2[k].eval e = 0)
    (h274x : ∀ k (hk : k < 16), k % 4 = 3 → xs[274].1[k].eval e = 0)
    (h274y : ∀ k (hk : k < 16), k % 4 = 3 → xs[274].2[k].eval e = 0) :
    soundJudge e (lastRequestGrid xs ss us rs) (sparseGridResult e xs us) := by
  have hr' : ∀ j (hj : j < 15), sparseReqRel e us.pop[j] rs.pop[j] := by
    intro j hj
    have hrel : sparseReqRelExcl e us[j] rs[j] (reqCorrExcl j) := hr j (by omega)
    have hnil : reqCorrExcl j = [] := by simp [reqCorrExcl, show j ≠ 15 by omega]
    have hfull : sparseReqRel e us[j] rs[j] := by
      rw [hnil] at hrel
      exact sparseReqRel_excl_nil_inv hrel
    simpa only [Vector.getElem_pop] using hfull
  have hz' : ∀ j (hj : j < 15), sparseReqZeros e us.pop[j] := by
    intro j hj; simpa only [Vector.getElem_pop] using hz j (by omega)
  unfold lastRequestGrid
  apply soundJudge.bind (scheduledNonFinalGrid_sound e xs ss hs hzs
    h137x h137y h274x h274y us.pop rs.pop hr' hz')
  intro lo hlo
  refine soundJudge.bind (indexedRow_sound e (tableTile true) us[15] rs[15]
    (fun i x out => tileResult e us[15].1 us[15].2 x.1 x.2 out) xs ss ?_) ?_
  · intro i hi
    exact tableTile_sound_final e i us[15] xs[i] rs[15] ss[i]
      (hr 15 (by decide)) (hs i hi) (hz 15 (by decide)) (hzs i hi) hA hB
      (fun h => by subst i; exact h137x)
      (fun h => by subst i; exact h137y)
      (fun h => by subst i; exact h274x)
      (fun h => by subst i; exact h274y)
      (fun h => absurd h (by omega))
      (fun h => absurd h (by omega))
  · intro top htop
    apply soundJudge.pure
    intro i hi j hj
    by_cases h : i < 15
    · rw [Vector.getElem_push_lt h]; simpa only [Vector.getElem_pop] using hlo i h j hj
    · have : i = 15 := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop j hj

theorem scheduledNonFinalGrid_complete (e : ProverEnvironment K)
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (hs : ∀ j (hj : j < 275), sparseTabRelExcl e.toEnvironment xs[j] ss[j] (tableCorrExcl j))
    (hzs : ∀ j (hj : j < 275), sparseTabZeros e.toEnvironment xs[j])
    (h137x : ∀ k (hk : k < 16), k % 4 = 1 → xs[137].1[k].eval e.toEnvironment = 0)
    (h137y : ∀ k (hk : k < 16), k % 4 = 1 → xs[137].2[k].eval e.toEnvironment = 0)
    (h274x : ∀ k (hk : k < 16), k % 4 = 3 → xs[274].1[k].eval e.toEnvironment = 0)
    (h274y : ∀ k (hk : k < 16), k % 4 = 3 → xs[274].2[k].eval e.toEnvironment = 0) :
    ∀ {m : Nat} (us : Vector SparsePair m) (rs : Vector (Word 39) m),
    (∀ j (hj : j < m), sparseReqRel e.toEnvironment us[j] rs[j]) →
    (∀ j (hj : j < m), sparseReqZeros e.toEnvironment us[j]) →
    completeJudge e (scheduledNonFinalGrid xs ss us rs) (sparseGridResult e.toEnvironment xs us)
  | 0, _, _, _, _ => completeJudge.pure #v[] (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | m+1, us, rs, hr, hz => by
    have hr' : ∀ j (hj : j < m), sparseReqRel e.toEnvironment us.pop[j] rs.pop[j] := by
      intro j hj; simpa only [Vector.getElem_pop] using hr j (by omega)
    have hz' : ∀ j (hj : j < m), sparseReqZeros e.toEnvironment us.pop[j] := by
      intro j hj; simpa only [Vector.getElem_pop] using hz j (by omega)
    unfold scheduledNonFinalGrid
    apply completeJudge.bind (scheduledNonFinalGrid_complete e xs ss hs hzs
      h137x h137y h274x h274y us.pop rs.pop hr' hz')
    intro lo hlo
    refine completeJudge.bind (indexedRow_complete e (tableTile false) us[m] rs[m]
      (fun i x out => tileResult e.toEnvironment us[m].1 us[m].2 x.1 x.2 out) xs ss ?_) ?_
    · intro i hi
      exact tableTile_complete_nonfinal e i us[m] xs[i] rs[m] ss[i]
        (hr m (Nat.lt_succ_self m)) (hs i hi)
        (hz m (Nat.lt_succ_self m)) (hzs i hi)
        (fun h => by subst i; exact h137x)
        (fun h => by subst i; exact h137y)
        (fun h => by subst i; exact h274x)
        (fun h => by subst i; exact h274y)
        (fun h => absurd h (by omega))
        (fun h => absurd h (by omega))
    · intro top htop
      apply completeJudge.pure
      intro i hi j hj
      by_cases h : i < m
      · rw [Vector.getElem_push_lt h]; simpa only [Vector.getElem_pop] using hlo i h j hj
      · have : i = m := by omega
        subst i
        simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop j hj

theorem lastRequestGrid_complete (e : ProverEnvironment K)
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (us : Vector SparsePair 16) (rs : Vector (Word 39) 16)
    (hs : ∀ j (hj : j < 275), sparseTabRelExcl e.toEnvironment xs[j] ss[j] (tableCorrExcl j))
    (hzs : ∀ j (hj : j < 275), sparseTabZeros e.toEnvironment xs[j])
    (hr : ∀ j (hj : j < 16), sparseReqRelExcl e.toEnvironment us[j] rs[j] (reqCorrExcl j))
    (hz : ∀ j (hj : j < 16), sparseReqZeros e.toEnvironment us[j])
    (hA : ∀ i (hi : i < 16), 12 ≤ i → us[15].1[i].eval e.toEnvironment = 0)
    (hB : ∀ i (hi : i < 16), 12 ≤ i → us[15].2[i].eval e.toEnvironment = 0)
    (h137x : ∀ k (hk : k < 16), k % 4 = 1 → xs[137].1[k].eval e.toEnvironment = 0)
    (h137y : ∀ k (hk : k < 16), k % 4 = 1 → xs[137].2[k].eval e.toEnvironment = 0)
    (h274x : ∀ k (hk : k < 16), k % 4 = 3 → xs[274].1[k].eval e.toEnvironment = 0)
    (h274y : ∀ k (hk : k < 16), k % 4 = 3 → xs[274].2[k].eval e.toEnvironment = 0) :
    completeJudge e (lastRequestGrid xs ss us rs) (sparseGridResult e.toEnvironment xs us) := by
  have hr' : ∀ j (hj : j < 15), sparseReqRel e.toEnvironment us.pop[j] rs.pop[j] := by
    intro j hj
    have hrel : sparseReqRelExcl e.toEnvironment us[j] rs[j] (reqCorrExcl j) := hr j (by omega)
    have hnil : reqCorrExcl j = [] := by simp [reqCorrExcl, show j ≠ 15 by omega]
    have hfull : sparseReqRel e.toEnvironment us[j] rs[j] := by
      rw [hnil] at hrel
      exact sparseReqRel_excl_nil_inv hrel
    simpa only [Vector.getElem_pop] using hfull
  have hz' : ∀ j (hj : j < 15), sparseReqZeros e.toEnvironment us.pop[j] := by
    intro j hj; simpa only [Vector.getElem_pop] using hz j (by omega)
  unfold lastRequestGrid
  apply completeJudge.bind (scheduledNonFinalGrid_complete e xs ss hs hzs
    h137x h137y h274x h274y us.pop rs.pop hr' hz')
  intro lo hlo
  refine completeJudge.bind (indexedRow_complete e (tableTile true) us[15] rs[15]
    (fun i x out => tileResult e.toEnvironment us[15].1 us[15].2 x.1 x.2 out) xs ss ?_) ?_
  · intro i hi
    exact tableTile_complete_final e i us[15] xs[i] rs[15] ss[i]
      (hr 15 (by decide)) (hs i hi) (hz 15 (by decide)) (hzs i hi) hA hB
      (fun h => by subst i; exact h137x)
      (fun h => by subst i; exact h137y)
      (fun h => by subst i; exact h274x)
      (fun h => by subst i; exact h274y)
      (fun h => absurd h (by omega))
      (fun h => absurd h (by omega))
  · intro top htop
    apply completeJudge.pure
    intro i hi j hj
    by_cases h : i < 15
    · rw [Vector.getElem_push_lt h]; simpa only [Vector.getElem_pop] using hlo i h j hj
    · have : i = 15 := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop j hj

theorem scheduledNonFinalGrid_checked {aff : Prop}
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (hx : aff → SparsePairsAffine xs) (hs : aff → SparseWordsAffine ss) :
    ∀ {m : Nat} (us : Vector SparsePair m) (rs : Vector (Word 39) m),
    (aff → SparsePairsAffine us) → (aff → SparseWordsAffine rs) →
    Checked aff (scheduledNonFinalGrid xs ss us rs) SparseGridAffine
  | 0, _, _, _, _ => Checked.pure _ (by intro _ i hi; omega)
  | m+1, us, rs, hu, hr => by
    have hup : aff → SparsePairsAffine us.pop := by
      intro h i hi; simpa only [Vector.getElem_pop] using hu h i (by omega)
    have hrp : aff → SparseWordsAffine rs.pop := by
      intro h i hi; simpa only [Vector.getElem_pop] using hr h i (by omega)
    unfold scheduledNonFinalGrid
    refine Checked.bind (scheduledNonFinalGrid_checked xs ss hx hs us.pop rs.pop hup hrp) fun lo hlo => ?_
    refine Checked.bind (indexedRow_checked (tableTile false) us[m] rs[m]
      (fun h => (hu h m (by omega)).1) (fun h => (hu h m (by omega)).2)
      (fun h => hr h m (by omega))
      (fun i x s hx1 hx2 hs1 => tableTile_checked false i us[m] x rs[m] s
        (fun h => (hu h m (by omega)).1) (fun h => (hu h m (by omega)).2)
        hx1 hx2 (fun h => hr h m (by omega)) hs1) xs ss hx hs) fun hi hhi => ?_
    apply Checked.pure
    intro h i hbound
    by_cases hlt : i < m
    · rw [Vector.getElem_push_lt hlt]; exact hlo h i hlt
    · have : i = m := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hhi h

theorem lastRequestGrid_checked {aff : Prop}
    (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (us : Vector SparsePair 16) (rs : Vector (Word 39) 16)
    (hx : aff → SparsePairsAffine xs) (hs : aff → SparseWordsAffine ss)
    (hu : aff → SparsePairsAffine us) (hr : aff → SparseWordsAffine rs) :
    Checked aff (lastRequestGrid xs ss us rs) SparseGridAffine := by
  have hup : aff → SparsePairsAffine us.pop := by
    intro h i hi; simpa only [Vector.getElem_pop] using hu h i (by omega)
  have hrp : aff → SparseWordsAffine rs.pop := by
    intro h i hi; simpa only [Vector.getElem_pop] using hr h i (by omega)
  unfold lastRequestGrid
  refine Checked.bind (scheduledNonFinalGrid_checked xs ss hx hs us.pop rs.pop hup hrp) fun lo hlo => ?_
  refine Checked.bind (indexedRow_checked (tableTile true) us[15] rs[15]
    (fun h => (hu h 15 (by omega)).1) (fun h => (hu h 15 (by omega)).2)
    (fun h => hr h 15 (by omega))
    (fun i x s hx1 hx2 hs1 => tableTile_checked true i us[15] x rs[15] s
      (fun h => (hu h 15 (by omega)).1) (fun h => (hu h 15 (by omega)).2)
      hx1 hx2 (fun h => hr h 15 (by omega)) hs1) xs ss hx hs) fun hi hhi => ?_
  apply Checked.pure
  intro h i hbound
  by_cases hlt : i < 15
  · rw [Vector.getElem_push_lt hlt]; exact hlo h i hlt
  · have : i = 15 := by omega
    subst i
    simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hhi h

theorem scheduledNonFinalGrid_safe (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275) :
    ∀ {m : Nat} (us : Vector SparsePair m) (rs : Vector (Word 39) m) {k : Nat},
    SparsePairsReads k xs → SparseWordsReads k ss →
    SparsePairsReads k us → SparseWordsReads k rs →
    Safe k (scheduledNonFinalGrid xs ss us rs) SparseGridReads
  | 0, _, _, _, _, _, _, _ => Safe.pure _ (by intro _ _ i hi; omega)
  | m+1, us, rs, k, hx, hs, hu, hr => by
    have hup : SparsePairsReads k us.pop := by
      intro i hi; simpa only [Vector.getElem_pop] using hu i (by omega)
    have hrp : SparseWordsReads k rs.pop := by
      intro i hi; simpa only [Vector.getElem_pop] using hr i (by omega)
    unfold scheduledNonFinalGrid
    refine Safe.bind (scheduledNonFinalGrid_safe xs ss us.pop rs.pop hx hs hup hrp) fun p hp lo hlo => ?_
    refine Safe.bind (indexedRow_safe (tableTile false) us[m] rs[m] xs ss
      (readsW_mono (hu m (by omega)).1 hp) (readsW_mono (hu m (by omega)).2 hp)
      (readsW_mono (hr m (by omega)) hp)
      (fun i hi => ⟨readsW_mono (hx i hi).1 hp, readsW_mono (hx i hi).2 hp⟩)
      (fun i hi => readsW_mono (hs i hi) hp)
      (fun i x s t hu1 hu2 hur hx1 hx2 hs1 => tableTile_safe false i us[m] x rs[m] s
        hu1 hu2 hx1 hx2 hur hs1)) fun q hq hi hhi => ?_
    apply Safe.pure
    intro t ht i hbound j hj
    by_cases hlt : i < m
    · rw [Vector.getElem_push_lt hlt]; exact readsW_mono (hlo i hlt j hj) (by omega)
    · have : i = m := by omega
      subst i
      have hh := readsW_mono (hhi j hj) ht
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hh

theorem lastRequestGrid_safe (xs : Vector SparsePair 275) (ss : Vector (Word 39) 275)
    (us : Vector SparsePair 16) (rs : Vector (Word 39) 16) {k : Nat}
    (hx : SparsePairsReads k xs) (hs : SparseWordsReads k ss)
    (hu : SparsePairsReads k us) (hr : SparseWordsReads k rs) :
    Safe k (lastRequestGrid xs ss us rs) SparseGridReads := by
  have hup : SparsePairsReads k us.pop := by
    intro i hi; simpa only [Vector.getElem_pop] using hu i (by omega)
  have hrp : SparseWordsReads k rs.pop := by
    intro i hi; simpa only [Vector.getElem_pop] using hr i (by omega)
  unfold lastRequestGrid
  refine Safe.bind (scheduledNonFinalGrid_safe xs ss us.pop rs.pop hx hs hup hrp) fun p hp lo hlo => ?_
  refine Safe.bind (indexedRow_safe (tableTile true) us[15] rs[15] xs ss
    (readsW_mono (hu 15 (by omega)).1 hp) (readsW_mono (hu 15 (by omega)).2 hp)
    (readsW_mono (hr 15 (by omega)) hp)
    (fun i hi => ⟨readsW_mono (hx i hi).1 hp, readsW_mono (hx i hi).2 hp⟩)
    (fun i hi => readsW_mono (hs i hi) hp)
    (fun i x s t hu1 hu2 hur hx1 hx2 hs1 => tableTile_safe true i us[15] x rs[15] s
      hu1 hu2 hx1 hx2 hur hs1)) fun q hq hi hhi => ?_
  apply Safe.pure
  intro t ht i hbound j hj
  by_cases hlt : i < 15
  · rw [Vector.getElem_push_lt hlt]; exact readsW_mono (hlo i hlt j hj) (by omega)
  · have : i = 15 := by omega
    subst i
    have hh := readsW_mono (hhi j hj) ht
    simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hh

end GF2BatchTileTree
