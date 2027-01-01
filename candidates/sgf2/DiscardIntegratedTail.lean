import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.DiscardWeierToEd
import Solution.BabyJubJubScalarMulGF2.IntegratedSignedFinish
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortCoeffs
import Solution.BabyJubJubScalarMulGF2.SignedFallbackMath
import Solution.BabyJubJubScalarMulGF2.TagFinishAffine
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.TagTailPointHigh

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open Solution.BabyJubJubScalarMulGF2
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree Short GF2Batch
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open WeierWindow5Signed
open Solution.BabyJubJubScalarMulGF2.WeierWindow5Signed
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] weierToEdCircuitDiscard






theorem integrated_finish_tail_soundDiscardRns (env : Environment K) {P Q : Point}
    (hP : OnCurve P) (hQ : OnCurve Q) (k : Word 254) (z : Coeffs)
    (p : MontRnsWire) (q2 acc : MontRnsWire)
    (hp : WeierRnsWireValid env P p) (hq2 : WeierRnsWireValid env (smul 2 Q) q2)
    (hc : certificate env k z)
    (hr : ∃ A, Tagged (joint (signedFallback (signedBase (z.2.2.eval env).val P))
      (signedFallback Q) (wordVal env z.1) (wordVal env z.2.1)) A ∧ WeierLoose env A acc) :
    soundJudge env (do
      OptTagFinish.tagFinishAffine acc
      let r ← OptOther10.tagTailPointHighRns p q2 k
      let xy ← weierToEdCircuitDiscard r
      pure (⟨xy.1, xy.2⟩ : Var Output K)) (fun o =>
        let R := mul (wordVal env k) P
        wordVal env o.x = R.x.val ∧ wordVal env o.y = R.y.val) := by
  refine soundJudge.bind (xor_signedProofFinish_sound env hP hQ k z acc hc hr) fun _ hfinish => ?_
  refine soundJudge.bind (OptOther10.tagTailPointHighRns_sound env hP hQ p q2 k hp hq2 hfinish) fun r hr' => ?_
  refine soundJudge.bind (weierToEdCircuitDiscard_sound env _ r (smul_onCurve hP _) hr') fun xy hxy => ?_
  exact soundJudge.pure (⟨xy.1, xy.2⟩ : Var Output K) (by
    simpa only [mul_eq_smul hP (wordVal_lt env k)] using hxy)

theorem integrated_finish_tail_completeDiscardRns (e : ProverEnvironment K) {P Q : Point}
    (hP : OnCurve P) (hQ : OnCurve Q) (k : Word 254) (z : Coeffs)
    (p : MontRnsWire) (q2 acc : MontRnsWire)
    (hp : WeierRnsWireValid e.toEnvironment P p)
    (hq2 : WeierRnsWireValid e.toEnvironment (smul 2 Q) q2)
    (hc : certificate e.toEnvironment k z)
    (hq : Q = smul (wordVal e.toEnvironment k / 8) P)
    (hr : ∃ A, Tagged (joint (signedFallback (signedBase (z.2.2.eval e.toEnvironment).val P))
      (signedFallback Q) (wordVal e.toEnvironment z.1) (wordVal e.toEnvironment z.2.1)) A ∧
      WeierRnsWireValid e.toEnvironment A acc) :
    completeJudge e (do
      OptTagFinish.tagFinishAffine acc
      let r ← OptOther10.tagTailPointHighRns p q2 k
      let xy ← weierToEdCircuitDiscard r
      pure (⟨xy.1, xy.2⟩ : Var Output K)) (fun _ => True) := by
  refine completeJudge.bind (xor_signedProofFinish_complete e hP hQ k z acc hc hq hr) fun _ _ => ?_
  refine completeJudge.bind (OptOther10.tagTailPointHighRns_complete e hP hQ p q2 k hp hq2 (by rw [hq])) fun r hr' => ?_
  refine completeJudge.bind (weierToEdCircuitDiscard_complete e _ r (smul_onCurve hP _) hr') fun xy _ => ?_
  exact completeJudge.pure (⟨xy.1, xy.2⟩ : Var Output K) trivial






end GF2BatchTileTree
