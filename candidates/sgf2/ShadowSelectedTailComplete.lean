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
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwap
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwapSound
import Solution.BabyJubJubScalarMulGF2.OddGF2SwapPointValid
import Solution.BabyJubJubScalarMulGF2.OddGF2ThreeHStop
import Solution.BabyJubJubScalarMulGF2.OddHighHonestPrefix
import Solution.BabyJubJubScalarMulGF2.Order
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedMainMetadata
import Solution.BabyJubJubScalarMulGF2.ShortCoeffs
import Solution.BabyJubJubScalarMulGF2.TagFinishAffine
import Solution.BabyJubJubScalarMulGF2.TagTailPointHigh

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Specs.BabyJubJub (q Fq Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GF2WitgenRns GroupLaw MontCurve WeierWindow5Signed GF2Signed5Witgen
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] signPoint oddSwapWords oddSwapPoints oddQDoubleSelect weierToEdCircuitDiscard wordVal

theorem lastRequestSelectedDiscard_tail_complete_bounded (e : ProverEnvironment K) {P Q : Point}
    (hP : OnCurve P) (hQ : OnCurve Q) (k : Word 254) (z : Coeffs)
    (p q a : MontRnsWire) (hp : WeierRnsWireValid e.toEnvironment P p)
    (hq : WeierRnsWireValid e.toEnvironment Q q)
    (ha : WeierRnsWireValid e.toEnvironment (signedBase (z.2.2.eval e.toEnvironment).val P) a)
    (hc : certificate e.toEnvironment k z)
    (hqrel : Q = smul (wordVal e.toEnvironment k / 8) P)
    (hv : wordVal e.toEnvironment z.1 < threeH) (hb : wordVal e.toEnvironment z.2.1 < threeH)
    (ho : wordVal e.toEnvironment z.1 % 2 = 1 ∨ wordVal e.toEnvironment z.2.1 % 2 = 1)
    :
    completeJudge e (do
      let words ← oddSwapWords z.1 z.2.1
      let points ← oddSwapPointsRns z.1[0] a q
      assertEqWire words.1[0] 1
      let res ← lastRequestBothGridLoopRnsSelected points.1 points.2 words.1 words.2
      assertEqWire res.1.1.2.1.2 0
      let qdouble ← oddQDoubleSelect z.1[0] res.2 res.1.1.1.1.qdouble
      OptTagFinish.tagFinishAffine res.1.2.2.2
      let r ← OptOther10.tagTailPointHighRns p qdouble k
      let xy ← weierToEdCircuitDiscard r
      pure (⟨xy.1,xy.2⟩ : Var Output K)) (fun _ => True) := by
  refine completeJudge.bind (oddSwapWords_complete e z.1 z.2.1) fun words hw => ?_
  refine completeJudge.bind (oddSwapPointsRns_complete e z.1[0] (signedBase (z.2.2.eval e.toEnvironment).val P) Q a q ha hq) fun points hpoints => ?_
  have hodd := oddSwap_selected_odd e.toEnvironment z.1 z.2.1 words.1 hw.1
    (ho.elim (fun h => Or.inl (word_odd_low_bit e.toEnvironment z.1 h))
      (fun h => Or.inr (word_odd_low_bit e.toEnvironment z.2.1 h)))
  refine completeJudge.bind (oddParity_assert_complete e words.1 hodd) fun _ _ => ?_
  let S := signedBase (z.2.2.eval e.toEnvironment).val P
  let P' := if z.1[0].eval e.toEnvironment = 1 then S else Q
  let Q' := if z.1[0].eval e.toEnvironment = 1 then Q else S
  have hS : OnCurve S := signedBase_on hP _
  have hP' : OnCurve P' := by dsimp [P']; split <;> assumption
  have hQ' : OnCurve Q' := by dsimp [Q']; split <;> assumption
  have hpoints' := oddSwapPointsRns_valid e.toEnvironment z.1[0] S Q a q points ha hq hpoints
  have hbound : wordVal e.toEnvironment words.2 < threeH := by
    rw [hw.2]
    split <;> assumption
  refine completeJudge.bind (lastRequestBoundedBothGridLoopRnsSelected_complete e P' Q' points.1 points.2 words.1 words.2 hP' hQ' smul_curve_order hpoints'.1 hpoints'.2 hbound hodd) fun res hr => ?_
  refine completeJudge.bind (boundedThreeH_overflow_assert_complete e _ _ _ z.1 z.2.1 words.1 words.2 res.1.1 hv hb hw.2 hr.1) fun _ _ => ?_
  have haxis : (if z.1[0].eval e.toEnvironment = 1 then Q' else P') = Q := by
    by_cases h : z.1[0].eval e.toEnvironment = 1 <;> simp [P', Q', h]
  refine completeJudge.bind (oddQDoubleSelect_complete e z.1[0] Q P' Q' res.2 res.1.1.1.1.qdouble hr.2.1 hr.1.1.2.2.2.2.2.2.2.2.2 haxis) fun qdouble hdouble => ?_
  have hj : joint (signedFallback P') (signedFallback Q') (wordVal e.toEnvironment words.1) (wordVal e.toEnvironment words.2) =
      joint (signedFallback S) (signedFallback Q) (wordVal e.toEnvironment z.1) (wordVal e.toEnvironment z.2.1) := by
    rw [hw.1, hw.2]
    by_cases hs : z.1[0].eval e.toEnvironment = 1 <;> simp [P', Q', hs, joint, GroupLaw.add_comm]
  obtain ⟨A, htag, hacc⟩ := hr.2.2
  exact integrated_finish_tail_completeDiscardRns e hP hQ k z p qdouble res.1.2.2.2 hp hdouble hc hqrel ⟨A, hj ▸ htag, hacc⟩




end GF2OddAxisIntegrate
