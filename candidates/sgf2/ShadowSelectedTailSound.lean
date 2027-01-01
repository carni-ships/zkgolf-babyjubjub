import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.DiscardIntegratedTail
import Solution.BabyJubJubScalarMulGF2.DiscardWeierToEd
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
import Solution.BabyJubJubScalarMulGF2.OddGF2AccumulatorJoint
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwap
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwapSound
import Solution.BabyJubJubScalarMulGF2.OddGF2RealShadowOuterBoundBridge
import Solution.BabyJubJubScalarMulGF2.OddGF2SwapPointValid
import Solution.BabyJubJubScalarMulGF2.OddHighWrapper
import Solution.BabyJubJubScalarMulGF2.SelectedDoubleProof
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedMainMetadata
import Solution.BabyJubJubScalarMulGF2.ShortCoeffs
import Solution.BabyJubJubScalarMulGF2.TagFinishAffine
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble
import Solution.BabyJubJubScalarMulGF2.TagTailPointHigh

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GF2WitgenRns GroupLaw MontCurve WeierWindow5Signed GF2Signed5Witgen
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] signPoint oddSwapWords oddSwapPoints oddQDoubleSelect weierToEdCircuitDiscard

theorem lastRequestSelectedDiscard_tail_sound (e : Environment K) {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (k : Word 254) (z : Coeffs) (S : Point) (hS : OnCurve S) (hSP : S = signedBase (z.2.2.eval e).val P) (p q a : MontRnsWire)
    (hp : WeierRnsWireValid e P p) (hq : WeierRnsWireValid e Q q)
    (ha : WeierRnsWireValid e S a)
    (hc : certificate e k z) (ann : TagAnn) :
    soundJudge e (do
      let words ← oddSwapWords z.1 z.2.1
      let points ← oddSwapPointsRns z.1[0] a q
      assertEqWire words.1[0] 1
      let res ← lastRequestBothGridLoopRnsSelected points.1 points.2 words.1 words.2
      assertEqWire res.1.1.2.1.2 0
      let qdouble ← oddQDoubleSelect z.1[0] res.2 res.1.1.1.1.qdouble
      OptTagFinish.tagFinishAffine res.1.2.2.2
      let r ← OptOther10.tagTailPointHighRns p qdouble k
      let xy ← weierToEdCircuitDiscard r
      pure (⟨xy.1,xy.2⟩ : Var Output K)) (OddHighOutput e k P) := by
  refine soundJudge.bind (oddSwapWords_sound e z.1 z.2.1) fun words hw => ?_
  refine soundJudge.bind (oddSwapPointsRns_sound e z.1[0] S Q a q ha hq) fun points hpoints => ?_
  refine soundJudge.bind (assertEqWire_sound e words.1[0] 1) fun _ ho => ?_
  let P' := if z.1[0].eval e = 1 then S else Q
  let Q' := if z.1[0].eval e = 1 then Q else S
  have hv := oddSwapPointsRns_valid e z.1[0] S Q a q points ha hq hpoints
  have hP' : OnCurve P' := by dsimp [P']; split <;> assumption
  have hQ' : OnCurve Q' := by dsimp [Q']; split <;> assumption
  refine soundJudge.bind (lastRequestBothGridLoopRnsSelected_sound e P' Q' points.1 points.2 words.1 words.2 hP' hQ' ann hv.1 hv.2) fun res hr => ?_
  refine soundJudge.bind (assertEqWire_sound e res.1.1.2.1.2 0) fun _ hz => ?_
  have ho' : words.1[0].eval e = 1 := by simpa [Expression.eval] using ho
  have hz' : res.1.1.2.1.2.eval e = 0 := by simpa [Expression.eval] using hz
  obtain ⟨A, htag, hacc⟩ := oddRealShadowBound_accumulator_joint e
    (signedFallback P') (signedFallback Q') Q' words.1 words.2 res.1.1 res.1.2.2.2
    (signedFallback_on hP') (signedFallback_on hQ') hr.1 hr.2.1 ho' hz'
  have hj : joint (signedFallback P') (signedFallback Q') (wordVal e words.1) (wordVal e words.2) =
      joint (signedFallback S) (signedFallback Q) (wordVal e z.1) (wordVal e z.2.1) := by
    rw [hw.1, hw.2]
    by_cases hs : z.1[0].eval e = 1 <;> simp [P', Q', hs, joint, GroupLaw.add_comm]
  refine soundJudge.bind (selected_double_sound e z.1[0] S Q res.2 res.1.1.1.1.qdouble hr.2.2 ?_) fun qdouble hqdouble => ?_
  · exact hr.1.1.2.2.2.2.2.2.2.2.2
  · subst S
    exact integrated_finish_tail_soundDiscardRns e hP hQ k z p qdouble res.1.2.2.2 hp hqdouble hc ⟨A, hj ▸ htag, hacc⟩





end GF2OddAxisIntegrate
