import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.CorrectedElab
import Solution.BabyJubJubScalarMulGF2.DiscardEdToWeierFirst
import Solution.BabyJubJubScalarMulGF2.DiscardEdToWeierReuse
import Solution.BabyJubJubScalarMulGF2.DiscardRemainderTail
import Solution.BabyJubJubScalarMulGF2.DiscardSignPoint
import Solution.BabyJubJubScalarMulGF2.DiscardWeierToEd
import Solution.BabyJubJubScalarMulGF2.GetQ508Rns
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
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwap
import Solution.BabyJubJubScalarMulGF2.SelectedCandidate
import Solution.BabyJubJubScalarMulGF2.SelectedSwapChecked
import Solution.BabyJubJubScalarMulGF2.SelectedThreeHConversions
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedCaller
import Solution.BabyJubJubScalarMulGF2.ShortCoeffs
import Solution.BabyJubJubScalarMulGF2.TagFinishAffine
import Solution.BabyJubJubScalarMulGF2.TagTailPointHigh
import Solution.BabyJubJubScalarMulGF2.ThreeHOrderWindow7BTrunc3

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GF2WitgenRns GroupLaw MontCurve WeierWindow5Signed GF2Signed5Witgen
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

attribute [local irreducible] lastRequestBothGridLoopRnsSelected
def lastRequestSelectedMainDiscard (input : Var Challenge.Instances.BabyJubJubScalarMulGF2.Interface.Input K) : Circuit K (Var Output K) := do
  let wq ← getQ508Rns input.k input.x input.y
  let w := wq.1
  let z ← OptOrderWindow7BTruncRelation3.coeffsOptimized input.k
  let p ← edToWeierCircuitDiscardRnsFirst input.x input.y
  let q ← edToWeierCircuitDiscardRnsReuse w.1 w.2 wq.2.1 wq.2.2
  let a ← signPointDiscardRns z.2.2 p
  let words ← oddSwapWords z.1 z.2.1
  let points ← oddSwapPointsRns z.1[0] a q
  assertEqWire words.1[0] 1
  let res ← lastRequestBothGridLoopRnsSelected points.1 points.2 words.1 words.2
  assertEqWire res.1.1.2.1.2 0
  let qdouble ← oddQDoubleSelect z.1[0] res.2 res.1.1.1.1.qdouble
  OptTagFinish.tagFinishAffine res.1.2.2.2
  let r ← OptOther10.tagTailPointHighRns p qdouble input.k
  let xy ← weierToEdCircuitDiscard r
  pure ⟨xy.1, xy.2⟩


theorem lastRequestSelectedMainDiscard_cost (input : Var Challenge.Instances.BabyJubJubScalarMulGF2.Interface.Input K) : CostIs (lastRequestSelectedMainDiscard input) ⟨11647349,11633390⟩ := by
  unfold lastRequestSelectedMainDiscard
  exact costIs_eq (CostIs.bind (getQ508Rns_cost _ _ _) fun wq =>
    CostIs.bind (OptOrderWindow7BTruncRelation3.coeffsOptimized_cost _) fun z =>
    CostIs.bind (edToWeierCircuitDiscardRnsFirst_cost _ _) fun p => CostIs.bind (edToWeierCircuitDiscardRnsReuse_cost _ _ _ _) fun q =>
    CostIs.bind (signPointDiscardRns_cost _ _) fun a => CostIs.bind (oddSwapWords_cost _ _) fun words =>
    CostIs.bind (oddSwapPointsRns_cost _ _ _) fun points => CostIs.bind (assertEqWire_cost _ _) fun _ =>
    CostIs.bind (lastRequestBothGridLoopRnsSelected_cost _ _ _ _) fun res =>
    CostIs.bind (assertEqWire_cost _ _) fun _ => CostIs.bind (oddQDoubleSelect_cost _ _ _) fun qdouble =>
    CostIs.bind (OptTagFinish.cost _) fun _ => CostIs.bind (OptOther10.tagTailPointHighRns_cost _ _ _) fun r =>
    CostIs.bind (weierToEdCircuitDiscard_cost _) fun xy => CostIs.pure (⟨xy.1,xy.2⟩ : Var Output K)) (by decide +kernel)



theorem lastRequestSelectedMainDiscard_elab (input : Var Challenge.Instances.BabyJubJubScalarMulGF2.Interface.Input K) : ElabSpec (lastRequestSelectedMainDiscard input) 11647349 := by
  unfold lastRequestSelectedMainDiscard
  exact (ElabSpec.bind (getQ508Rns_elab _ _ _) fun wq =>
    ElabSpec.bind (OptOrderWindow7BTruncRelation3.coeffsOptimized_elab _) fun z =>
    ElabSpec.bind (edToWeierCircuitDiscardRnsFirst_elab _ _) fun p => ElabSpec.bind (edToWeierCircuitDiscardRnsReuse_elab _ _ _ _) fun q =>
    ElabSpec.bind (signPointDiscardRns_elab _ _) fun a => ElabSpec.bind (swapWords_elab _ _) fun words =>
    ElabSpec.bind (oddSwapPointsRns_elab _ _ _) fun points => ElabSpec.bind (assertEqWire_elab _ _) fun _ =>
    ElabSpec.bind (lastRequestBothGridLoopRnsSelected_elab _ _ _ _) fun res => ElabSpec.bind (assertEqWire_elab _ _) fun _ =>
    ElabSpec.bind (fastMux_elab _ _ _) fun qdouble => ElabSpec.bind (OptTagFinish.elaboration _) fun _ =>
    ElabSpec.bind (OptOther10.tagTailPointHighRns_elab _ _ _) fun r => ElabSpec.bind (weierToEdCircuitDiscard_elab r) fun xy =>
    ElabSpec.pure (⟨xy.1,xy.2⟩ : Var Output K)).eq (by decide +kernel)


theorem lastRequestSelectedMainDiscard_checked {aff : Prop} (input : Var Challenge.Instances.BabyJubJubScalarMulGF2.Interface.Input (F p2))
    (hk : aff → GF2Core.AffineW input.k) (hx : aff → GF2Core.AffineW input.x)
    (hy : aff → GF2Core.AffineW input.y) :
    Checked aff (lastRequestSelectedMainDiscard input) (fun out => GF2Core.AffineW out.x ∧ GF2Core.AffineW out.y) := by
  unfold lastRequestSelectedMainDiscard
  refine Checked.bind (getQ508Rns_checked input.k input.x input.y) fun wq hwq => ?_
  let w := wq.1
  refine Checked.bind (OptOrderWindow7BTruncRelation3.coeffsOptimized_checked input.k hk) fun z hz => ?_
  refine Checked.bind (edToWeierCircuitDiscardRnsFirst_checked input.x input.y hx hy) fun p hp => ?_
  refine Checked.bind (edToWeierCircuitDiscardRnsReuse_checked w.1 w.2 wq.2.1 wq.2.2
    (fun h => (hwq h).1) (fun h => (hwq h).2.1) (fun h => (hwq h).2.2.1) (fun h => (hwq h).2.2.2)) fun q hq => ?_
  refine Checked.bind (signPointDiscardRns_checked z.2.2 p (fun h => (hz h).2.2) hp) fun a ha => ?_
  refine Checked.bind (selectedSwapWords_checked z.1 z.2.1 (fun h => (hz h).1) (fun h => (hz h).2.1)) fun words hwords => ?_
  refine Checked.bind (oddSwapPointsRns_checked z.1[0] a q (fun h => (hz h).1 0 (by decide)) ha hq) fun points hpoints => ?_
  refine Checked.bind (assertEqWire_checked words.1[0] 1 (fun h => (hwords h).1 0 (by decide)) (fun _ => affine_const 1)) fun _ _ => ?_
  refine Checked.bind (lastRequestBothGridLoopRnsSelected_checked points.1 points.2 words.1 words.2 (fun h => (hpoints h).1) (fun h => (hpoints h).2) (fun h => (hwords h).1) (fun h => (hwords h).2)) fun res hres => ?_
  refine Checked.bind (assertEqWire_checked res.1.1.2.1.2 0 (fun h => (hres h).2.2.2) (fun _ => affine_const 0)) fun _ _ => ?_
  refine Checked.bind (selectedDouble_checked z.1[0] res.2 res.1.1.1.1.qdouble (fun h => (hz h).1 0 (by decide)) (fun h => (hres h).2.2.1) (fun h => (hres h).1.2.2.1)) fun qdouble hdouble => ?_
  refine Checked.bind (OptTagFinish.checked res.1.2.2.2 (fun h => (hres h).2.1)) fun _ _ => ?_
  refine Checked.bind (OptOther10.tagTailPointHighRns_checked p qdouble input.k hp hdouble hk) fun r hr => ?_
  refine Checked.bind (weierToEdCircuitDiscard_checked r hr) fun xy hxy => ?_
  exact Checked.pure (⟨xy.1,xy.2⟩ : Var Output (F p2)) hxy


theorem lastRequestSelectedMainDiscard_safe_of_lastRequestBothGridLoop
    (input : Var Challenge.Instances.BabyJubJubScalarMulGF2.Interface.Input K) {n : ℕ}
    (hk : ReadsW n input.k) (hx : ReadsW n input.x) (hy : ReadsW n input.y)
    (hloop : ∀ (j : ℕ) (p q : MontRnsWire) (a b : Word 126),
      ReadsMR j p → ReadsMR j q → ReadsW j a → ReadsW j b →
      Safe j (lastRequestBothGridLoopRnsSelected p q a b) (fun l res =>
        ReadsMR l res.2 ∧ ReadsMR l res.1.1.1.1.qdouble ∧ ReadsMR l res.1.2.2.2)) :
    Safe n (lastRequestSelectedMainDiscard input) (fun j xy => ReadsW j xy.x ∧ ReadsW j xy.y) := by
  unfold lastRequestSelectedMainDiscard
  refine Safe.bind (getQ508Rns_safe input.k input.x input.y hk hx hy) fun j hj wq hwq => ?_
  let w := wq.1
  refine Safe.bind (OptOrderWindow7BTruncRelation3.coeffsOptimized_safe input.k (hk.mono hj)) fun l hl z hz => ?_
  refine Safe.bind (edToWeierCircuitDiscardRnsFirst_safe input.x input.y (hx.mono (hj.trans hl)) (hy.mono (hj.trans hl))) fun t ht p hp => ?_
  refine Safe.bind (edToWeierCircuitDiscardRnsReuse_safe w.1 w.2 wq.2.1 wq.2.2
    (hwq.1.mono (le_trans hl ht)) (hwq.2.1.mono (le_trans hl ht))
    (rnsReads_mono (le_trans hl ht) hwq.2.2.1) (rnsReads_mono (le_trans hl ht) hwq.2.2.2)) fun u hu q hq => ?_
  refine Safe.bind (signPointDiscardRns_safe z.2.2 p (hz.2.2.mono (ht.trans hu)) (readsMR_mono hp hu)) fun v hv a ha => ?_
  refine Safe.bind (selectedSwapWords_safe z.1 z.2.1 (hz.1.mono (ht.trans (hu.trans hv))) (hz.2.1.mono (ht.trans (hu.trans hv)))) fun x hxx words hwords => ?_
  refine Safe.bind (oddSwapPointsRns_safe z.1[0] a q ((hz.1 0 (by decide)).mono (ht.trans (hu.trans (hv.trans hxx)))) (readsMR_mono ha hxx) (readsMR_mono hq (hv.trans hxx))) fun y hyy points hpoints => ?_
  refine Safe.bind (assertEqWire_safe y words.1[0] 1) fun s hs _ _ => ?_
  refine Safe.bind (hloop s points.1 points.2 words.1 words.2 (readsMR_mono hpoints.1 hs) (readsMR_mono hpoints.2 hs) (hwords.1.mono (hyy.trans hs)) (hwords.2.mono (hyy.trans hs))) fun e he res hres => ?_
  change Safe e (integratedRemainderTailDiscard res.1.1.2.1.2 z.1[0] p res.2 res.1.1.1.1.qdouble res.1.2.2.2 input.k) _
  exact integratedRemainderTailDiscard_safe _ _ _ _ _ _ _
    ((hz.1 0 (by decide)).mono (ht.trans (hu.trans (hv.trans (hxx.trans (hyy.trans (hs.trans he)))))))
    (readsMR_mono hp (hu.trans (hv.trans (hxx.trans (hyy.trans (hs.trans he))))))
    hres.1 hres.2.1 hres.2.2 (hk.mono (hj.trans (hl.trans (ht.trans (hu.trans (hv.trans (hxx.trans (hyy.trans (hs.trans he)))))))))

theorem lastRequestSelectedMainDiscard_safe
    (input : Var Challenge.Instances.BabyJubJubScalarMulGF2.Interface.Input K) {n : ℕ}
    (hk : ReadsW n input.k) (hx : ReadsW n input.x) (hy : ReadsW n input.y) :
    Safe n (lastRequestSelectedMainDiscard input) (fun j xy => ReadsW j xy.x ∧ ReadsW j xy.y) := by
  apply lastRequestSelectedMainDiscard_safe_of_lastRequestBothGridLoop input hk hx hy
  intro j p q a b hp hq ha hb
  exact lastRequestBothGridLoopRnsSelected_safe p q a b hp hq ha hb






end GF2OddAxisIntegrate
