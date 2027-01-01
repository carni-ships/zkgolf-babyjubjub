import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.Eight63OutputMetadata
import Solution.BabyJubJubScalarMulGF2.FastSeedComplete
import Solution.BabyJubJubScalarMulGF2.LastRequestBothChecked
import Solution.BabyJubJubScalarMulGF2.LastRequestGridComplete
import Solution.BabyJubJubScalarMulGF2.LastRequestGridSound
import Solution.BabyJubJubScalarMulGF2.LastRequestLoopSafe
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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridSetupMetadata
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidatesComplete
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidatesSound
import Solution.BabyJubJubScalarMulGF2.OddGF2RealShadowOuterBoundBridge
import Solution.BabyJubJubScalarMulGF2.OddGF2ThreeHStop
import Solution.BabyJubJubScalarMulGF2.OddHighGuardComplete
import Solution.BabyJubJubScalarMulGF2.RawCandidateChecked
import Solution.BabyJubJubScalarMulGF2.RawCandidatesElab
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedJointComplete
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedLoopMetadata
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedOuterSound

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2Core GF2Arith GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GroupLaw MontCurve
open GF2BatchTileTree.HighWindowLoopSelected
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] lastRequestBothBoundTopRns oddRawCandidates oddSelectedSeedStartFast actualLoop
attribute [local irreducible] wordVal scalarFlags scalarSigns

def lastRequestBothGridLoopRnsSelected (p q : MontRnsWire) (ca cb : Word 126) := do
  let both ← lastRequestBothBoundTopRns p q ca cb
  let out := both.1
  let rows ← oddRawCandidates out.1.1
  let start ← oddSelectedSeedStartFast out
  let result ← actualLoop out rows start
  pure ((out, rows, start, result), both.2)

theorem lastRequestBothGridLoopRnsSelected_cost (p q : MontRnsWire) (a b : Word 126) :
    CostIs (lastRequestBothGridLoopRnsSelected p q a b) ⟨11006829,10991896⟩ := by
  unfold lastRequestBothGridLoopRnsSelected
  exact costIs_eq (CostIs.bind (lastRequestBothBoundTopRns_cost p q a b) fun both =>
    CostIs.bind (oddRawCandidates_cost both.1.1.1) fun rows =>
    CostIs.bind (oddSelectedSeedStartFast_cost both.1) fun start =>
    CostIs.bind (actualLoop_cost both.1 rows start) fun result =>
    CostIs.pure ((both.1, rows, start, result), both.2)) (by decide +kernel)

theorem lastRequestBothGridLoopRnsSelected_elab (p q : MontRnsWire) (a b : Word 126) :
    ElabSpec (lastRequestBothGridLoopRnsSelected p q a b) 11006829 := by
  unfold lastRequestBothGridLoopRnsSelected
  exact (ElabSpec.bind (lastRequestBothBoundTopRns_elab p q a b) fun both =>
    ElabSpec.bind (raw_candidates_elab both.1.1.1) fun rows =>
    ElabSpec.bind (oddSelectedSeedStartFast_elab both.1) fun start =>
    ElabSpec.bind (actualLoop_elab both.1 rows start) fun result =>
    ElabSpec.pure ((both.1, rows, start, result), both.2)).eq (by decide +kernel)

theorem lastRequestBothGridLoopRnsSelected_sound (e : Environment K) (P Q : Point) (p q : MontRnsWire)
    (a b : Word 126) (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hp : WeierRnsWireValid e P p) (hq : WeierRnsWireValid e Q q) :
    soundJudge e (lastRequestBothGridLoopRnsSelected p q a b) (fun r =>
      OddGridBoundTopFacts e (signedFallback P) (signedFallback Q) Q a b r.1.1 ∧
      OddRealShadowBoundResult e (signedFallback P) (signedFallback Q) r.1.1 r.1.2.2.2 ∧
      WeierRnsWireValid e (smul 2 P) r.2) := by
  unfold lastRequestBothGridLoopRnsSelected
  refine soundJudge.bind (lastRequestBothBoundTopRns_sound e P Q p q a b hP hQ ann hp hq) fun both hb => ?_
  refine soundJudge.bind (oddRawCandidates_sound e _ _ Q both.1.1.1 (signedFallback_on hP) (signedFallback_on hQ) ann hb.1.1) fun rows hrows => ?_
  refine soundJudge.bind (oddSelectedSeedStartFast_sound e _ _ Q a b both.1 hb.1 (signedFallback_on hP) (signedFallback_on hQ) ann) fun start hs => ?_
  refine soundJudge.bind (oddSelectedHighLoopOuterBoundSound e P Q a b hP hQ ann both.1 rows start hb.1 hrows hs) fun result hr => ?_
  exact soundJudge.pure _ ⟨hb.1, hr, hb.2⟩

theorem lastRequestBothGridLoopRnsSelected_checked {aff : Prop} (p q : MontRnsWire) (a b : Word 126)
    (hp : aff → AffineMR p) (hq : aff → AffineMR q)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (lastRequestBothGridLoopRnsSelected p q a b) (fun r =>
      OddGridSetupAffine r.1.1.1 ∧ AffineMR r.1.2.2.2 ∧ AffineMR r.2 ∧
      Affine r.1.1.2.1.2) := by
  unfold lastRequestBothGridLoopRnsSelected
  refine Checked.bind (lastRequestBothBoundTopRns_checked p q a b hp hq ha hb) fun both hboth => ?_
  refine Checked.bind (oddRawCandidates_checked_of_project_affine both.1.1.1
    (fun h => oddGridCells_project_affine _ (hboth h).1.1)) fun rows hrows => ?_
  refine Checked.bind (oddSelectedSeedStartFast_checked_of_affine both.1
    (fun h => (hboth h).2.1.1) (fun h => (hboth h).1.1)
    (fun h => (hboth h).2.2.2.1 0 (by decide))) fun start hstart => ?_
  refine Checked.bind (selected_actual_loop_checked both.1 rows start hstart
    (fun i hi h => (loop_selected_affine both.1 (hboth h).2.2.2.1 i hi).1)
    (fun i hi h => (loop_selected_affine both.1 (hboth h).2.2.2.1 i hi).2)) fun result hresult => ?_
  apply Checked.pure
  intro h
  exact ⟨(hboth h).1, hresult h, (hboth h).2.2.2.2, (hboth h).2.1.2⟩



theorem lastRequestBothGridLoopRnsSelected_safe (p q : MontRnsWire) (a b : Word 126) {n : ℕ}
    (hp : ReadsMR n p) (hq : ReadsMR n q) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (lastRequestBothGridLoopRnsSelected p q a b) (fun l res =>
      ReadsMR l res.2 ∧ ReadsMR l res.1.1.1.1.qdouble ∧ ReadsMR l res.1.2.2.2) := by
  unfold lastRequestBothGridLoopRnsSelected
  refine Safe.bind (lastRequestBothBoundTopRns_grid_safe p q a b hp hq ha hb) fun j hj both hboth => ?_
  refine Safe.bind (oddRawCandidates_safe_of_project_reads both.1.1.1
    (oddGridCells_project_reads _ hboth.1)) fun k hk rows hrows => ?_
  refine Safe.bind (oddSelectedSeedStartFast_safe_of_reads both.1 (hboth.2.2.2.1.1.mono hk)
    (lastRequest_grid_reads_mono hboth.1 hk)
    ((hboth.2.2.2.2.2 0 (by decide)).mono hk)) fun l hl start hstart => ?_
  have ht := hboth.2.2.2.1.1.mono (hk.trans hl)
  have hd := hboth.2.2.2.2.1.1
  have hw := hboth.2.2.2.2.2
  refine Safe.bind (selected_actual_loop_safe_of_request_reads both.1 rows start hstart
    (fun i hi => (loop_selected_reads _ (fun i hi => (hw i hi).mono (hk.trans hl)) i hi).1)
    (fun i hi => (loop_selected_reads _ (fun i hi => (hw i hi).mono (hk.trans hl)) i hi).2)
    ht (fun d h => ⟨((hd d h).1).mono (hk.trans hl), ((hd d h).2).mono (hk.trans hl)⟩)
    (fun i => ⟨readsM_mono (hrows i).1 hl, readsM_mono (hrows i).2 hl⟩)) fun m hm result hresult => ?_
  apply Safe.pure
  intro t ht'
  exact ⟨readsMR_mono hboth.2.2.1 (by omega), readsMR_mono hboth.2.1 (by omega), readsMR_mono hresult ht'⟩



theorem lastRequestBothGridLoopRnsSelected_seed_complete (e : ProverEnvironment K) (P Q : Point) (p q : MontRnsWire)
    (a b : Word 126) (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hp : WeierRnsWireValid e.toEnvironment P p) (hq : WeierRnsWireValid e.toEnvironment Q q)
    (post : OddGridBoundTopOutput → MontRnsWire → Prop)
    (hloop : ∀ out (rows : Vector (MontWire × MontWire) 8) start,
      OddGridBoundTopFacts e.toEnvironment (signedFallback P) (signedFallback Q) Q a b out →
      (∀ d : Fin 8, OddRawCandidateFacts e.toEnvironment (signedFallback P) (signedFallback Q) out.1.1 d rows[d]) →
      (∃ d : Fin 8, (∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[0][i].eval e.toEnvironment = if i = d.val then 1 else 0) ∧ ∃ B, Tagged (joint (signedFallback P) (signedFallback Q) (1 + 2 * (d.val % 2)) (d.val / 2)) B ∧ WeierRnsWireValid e.toEnvironment B start) →
      completeJudge e (actualLoop out rows start) (post out)) :
    completeJudge e (lastRequestBothGridLoopRnsSelected p q a b) (fun r =>
      OddGridBoundTopFacts e.toEnvironment (signedFallback P) (signedFallback Q) Q a b r.1.1 ∧
      (∀ d : Fin 8, OddRawCandidateFacts e.toEnvironment (signedFallback P) (signedFallback Q) r.1.1.1.1 d r.1.2.1[d]) ∧
      (∃ d : Fin 8, (∀ i (hi : i < 8), (scalarFlags r.1.1.2.1.1 r.1.1.2.2.1.1)[0][i].eval e.toEnvironment = if i = d.val then 1 else 0) ∧ ∃ B, Tagged (joint (signedFallback P) (signedFallback Q) (1 + 2 * (d.val % 2)) (d.val / 2)) B ∧ WeierRnsWireValid e.toEnvironment B r.1.2.2.1) ∧
      post r.1.1 r.1.2.2.2 ∧ WeierRnsWireValid e.toEnvironment (smul 2 P) r.2) := by
  unfold lastRequestBothGridLoopRnsSelected
  refine completeJudge.bind (lastRequestBothBoundTopRns_complete e P Q p q a b hP hQ ann hp hq) fun both hb => ?_
  refine completeJudge.bind (oddRawCandidates_complete e _ _ Q both.1.1.1 (signedFallback_on hP) (signedFallback_on hQ) ann hb.1.1) fun rows hr => ?_
  refine completeJudge.bind (oddSelectedSeedStartFast_valid_complete e _ _ Q a b both.1 hb.1 (signedFallback_on hP) (signedFallback_on hQ) ann) fun start hs => ?_
  refine completeJudge.bind (hloop both.1 rows start hb.1 hr hs) fun result hresult => ?_
  exact completeJudge.pure _ ⟨hb.1, hr, hs, hresult, hb.2⟩



theorem lastRequestBoundedBothGridLoopRnsSelected_complete (e : ProverEnvironment K) (P Q : Point) (p q : MontRnsWire)
    (a b : Word 126) (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hp : WeierRnsWireValid e.toEnvironment P p) (hq : WeierRnsWireValid e.toEnvironment Q q)
    (hbound : wordVal e.toEnvironment b < threeH) (hodd : a[0].eval e.toEnvironment = 1) :
    completeJudge e (lastRequestBothGridLoopRnsSelected p q a b) (fun r =>
      OddGridBoundTopFacts e.toEnvironment (signedFallback P) (signedFallback Q) Q a b r.1.1 ∧
      WeierRnsWireValid e.toEnvironment (smul 2 P) r.2 ∧
      ∃ A, Tagged (joint (signedFallback P) (signedFallback Q) (wordVal e.toEnvironment a) (wordVal e.toEnvironment b)) A ∧
        WeierRnsWireValid e.toEnvironment A r.1.2.2.2) := by
  let post : OddGridBoundTopOutput → MontRnsWire → Prop := fun _ acc =>
    ∃ A, Tagged (joint (signedFallback P) (signedFallback Q) (wordVal e.toEnvironment a) (wordVal e.toEnvironment b)) A ∧ WeierRnsWireValid e.toEnvironment A acc
  apply completeJudge.weaken (lastRequestBothGridLoopRnsSelected_seed_complete e P Q p q a b hP hQ ann hp hq post ?_)
  · intro r hr
    exact ⟨hr.1, hr.2.2.2.2, hr.2.2.2.1⟩
  · intro out rows start hout hrows hs
    have hz : out.2.1.2.eval e.toEnvironment = 0 := by
      rw [hout.2.2.1.2, ← mul_assoc, (top_bits_word_bound e.toEnvironment b).2 hbound, zero_mul]
    exact selectedHighLoop_joint_complete e _ _ Q a b out hout (signedFallback_on hP) (signedFallback_on hQ) ann rows hrows start hs hodd hz









end GF2OddAxisIntegrate
