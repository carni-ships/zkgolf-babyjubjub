import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.DiscardEdToWeierFirst
import Solution.BabyJubJubScalarMulGF2.DiscardEdToWeierReuse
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
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwap
import Solution.BabyJubJubScalarMulGF2.OddGF2ThreeHStop
import Solution.BabyJubJubScalarMulGF2.OddHighWrapper
import Solution.BabyJubJubScalarMulGF2.Order
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedMainMetadata
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedTailComplete
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedTailSound
import Solution.BabyJubJubScalarMulGF2.ShortCoeffs
import Solution.BabyJubJubScalarMulGF2.ShortCurve
import Solution.BabyJubJubScalarMulGF2.ShortWitness
import Solution.BabyJubJubScalarMulGF2.TagFinishAffine
import Solution.BabyJubJubScalarMulGF2.TagTailPointHigh
import Solution.BabyJubJubScalarMulGF2.ThreeHOrderWindow7BTrunc3

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Specs.BabyJubJub (q Fq Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GF2WitgenRns GroupLaw MontCurve WeierWindow5Signed GF2Signed5Witgen
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] getQ508Rns edToWeierCircuitDiscardRnsReuse edToWeierCircuitDiscardRnsFirst signPoint oddSwapWords oddSwapPoints oddQDoubleSelect 
attribute [local irreducible] OptOrderWindow7BTruncRelation3.coeffsOptimized OptTagFinish.tagFinishAffine wordVal

theorem lastRequestSelectedMainDiscard_sound (e : Environment K) (input : Var Challenge.Instances.BabyJubJubScalarMulGF2.Interface.Input K) (P : Point)
    (hx : wordVal e input.x < Specs.BabyJubJub.q) (hy : wordVal e input.y < Specs.BabyJubJub.q)
    (hxP : (wordVal e input.x : Specs.BabyJubJub.Fq) = P.x)
    (hyP : (wordVal e input.y : Specs.BabyJubJub.Fq) = P.y) (hP : OnCurve P) :
    soundJudge e (lastRequestSelectedMainDiscard input) (OddHighOutput e input.k P) := by
  unfold lastRequestSelectedMainDiscard
  refine soundJudge.bind (getQ508Rns_sound e input.k input.x input.y) fun wq hwq => ?_
  let w := wq.1
  let Q := pointOf e w.1 w.2
  have hQ : OnCurve Q := hwq.1.2.2
  refine soundJudge.bind (OptOrderWindow7BTruncRelation3.coeffsOptimized_sound e input.k) fun z hz => ?_
  refine soundJudge.bind (edToWeierCircuitDiscardRnsFirst_sound e input.x input.y P hx hy hxP hyP hP) fun p hp => ?_
  refine soundJudge.bind (edToWeierCircuitDiscardRnsReuse_sound e w.1 w.2 wq.2.1 wq.2.2 Q
    hwq.1.1 hwq.1.2.1 rfl rfl hwq.2.1 hwq.2.2 hQ) fun q hq => ?_
  refine soundJudge.bind (signPointDiscardRns_sound e _ _ _ hp) fun a ha => ?_
  exact lastRequestSelectedDiscard_tail_sound e hP hQ input.k z _ (signedBase_on hP _) rfl p q a hp hq ha hz smul_curve_order



theorem lastRequestSelectedMainDiscard_complete (e : ProverEnvironment K)
    (input : Var Challenge.Instances.BabyJubJubScalarMulGF2.Interface.Input K) (P : Point)
    (hx : wordVal e.toEnvironment input.x < q) (hy : wordVal e.toEnvironment input.y < q)
    (hxP : (wordVal e.toEnvironment input.x : Fq) = P.x)
    (hyP : (wordVal e.toEnvironment input.y : Fq) = P.y) (hP : OnCurve P)
    :
    completeJudge e (lastRequestSelectedMainDiscard input) (fun _ => True) := by
  have hp0 : pointOf e.toEnvironment input.x input.y = P := by
    unfold pointOf
    rw [hxP, hyP]
  have hc : CurveValid e.toEnvironment input.x input.y :=
    ⟨hx, hy, show OnCurve (pointOf e.toEnvironment input.x input.y) from hp0.symm ▸ hP⟩
  unfold lastRequestSelectedMainDiscard
  refine completeJudge.bind (getQ508Rns_complete e input.k input.x input.y hc) fun wq hw0 => ?_
  let w := wq.1
  let Q := pointOf e.toEnvironment w.1 w.2
  obtain ⟨hw, hq, hxR, hyR⟩ := hw0
  rw [hp0] at hq
  have hQ : OnCurve Q := hw.2.2
  refine completeJudge.bind (OptOrderWindow7BTruncRelation3.coeffsOptimized_complete_bounds_odd e input.k) fun z hz => ?_
  refine completeJudge.bind (edToWeierCircuitDiscardRnsFirst_complete e input.x input.y P hx hy hxP hyP hP) fun p hp => ?_
  refine completeJudge.bind (edToWeierCircuitDiscardRnsReuse_complete e w.1 w.2 wq.2.1 wq.2.2 Q
    hw.1 hw.2.1 rfl rfl hxR hyR hQ) fun u hu => ?_
  refine completeJudge.bind (signPointDiscardRns_complete e z.2.2 P p hp) fun a ha => ?_
  exact lastRequestSelectedDiscard_tail_complete_bounded e hP hQ input.k z p u a hp hu ha hz.1 hq hz.2.1 hz.2.2.1 hz.2.2.2





end GF2OddAxisIntegrate
