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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.IntegratedTagSemantic
import Solution.BabyJubJubScalarMulGF2.Order
import Solution.BabyJubJubScalarMulGF2.OrderPrime
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortCoeffs
import Solution.BabyJubJubScalarMulGF2.SignedFallbackJoint
import Solution.BabyJubJubScalarMulGF2.SignedFallbackMath
import Solution.BabyJubJubScalarMulGF2.TagMath
namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve zero)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem xor_signedFinishWeaken_sound (e : Environment K) {Z : Point} (hZ : OnCurve Z) (ann : TagAnn)
    (acc : MontRnsWire) (hr : ∃ A, Tagged Z A ∧ WeierLoose e A acc) :
    soundJudge e (OptTagFinish.tagFinishAffine acc) (fun _ => smul 8 Z = zero) := by
  obtain ⟨A, ha, hm⟩ := hr
  obtain ⟨hi,hv⟩ := tag_regular ha.on hm.2.2.1 (ha.nonzero2 hZ ann)
  refine soundJudge.weaken (OptOther.xor_tag_sound e acc ha.on hm hi hv) fun _ h4 => ?_
  exact (ha.finish hZ).mp h4


open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve zero)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem xor_signedFinish_complete (e : ProverEnvironment K) {Z : Point} (hZ : OnCurve Z) (ann : TagAnn)
    (acc : MontRnsWire) (hr : ∃ A, Tagged Z A ∧ WeierRnsWireValid e.toEnvironment A acc)
    (h8 : smul 8 Z = zero) : completeJudge e (OptTagFinish.tagFinishAffine acc) (fun _ => True) := by
  obtain ⟨A, ha, hm⟩ := hr
  obtain ⟨hi,hv⟩ := tag_regular ha.on hm.2.2.1 (ha.nonzero2 hZ ann)
  exact OptOther.xor_tag_complete e acc ha.on hm hi hv ((ha.finish hZ).mpr h8)


open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem xor_signedProofFinish_sound (e : Environment K) {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (k : Word 254) (z : Coeffs) (acc : MontRnsWire) (hc : certificate e k z)
    (hr : ∃ A, Tagged (joint (signedFallback (signedBase (z.2.2.eval e).val P)) (signedFallback Q)
      (wordVal e z.1) (wordVal e z.2.1)) A ∧ WeierLoose e A acc) :
    soundJudge e (OptTagFinish.tagFinishAffine acc) (fun _ => smul 8 Q = smul 8 (smul (wordVal e k / 8) P)) := by
  have hs := signedBase_on hP (z.2.2.eval e).val
  obtain ⟨A, ha', hm⟩ := hr
  have ha := signedFallback_tagged hs hQ (wordVal e z.1) (wordVal e z.2.1) ha'
  have hJ := joint_on hs hQ (wordVal e z.1) (wordVal e z.2.1)
  refine soundJudge.weaken (xor_signedFinishWeaken_sound e hJ smul_curve_order acc ⟨A, ha, hm⟩) fun _ h8 => ?_
  obtain ⟨hd,c,he⟩ := hc
  exact recover order_prime smul_curve_order hP hQ
    (f2_val_lt _) hd (wordVal_lt e z.2.1) he h8


open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem xor_signedProofFinish_complete (e : ProverEnvironment K) {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (k : Word 254) (z : Coeffs) (acc : MontRnsWire) (hc : certificate e.toEnvironment k z)
    (hq : Q = smul (wordVal e.toEnvironment k / 8) P)
    (hr : ∃ A, Tagged (joint (signedFallback (signedBase (z.2.2.eval e.toEnvironment).val P)) (signedFallback Q)
      (wordVal e.toEnvironment z.1) (wordVal e.toEnvironment z.2.1)) A ∧ WeierRnsWireValid e.toEnvironment A acc) :
    completeJudge e (OptTagFinish.tagFinishAffine acc) (fun _ => True) := by
  have hs := signedBase_on hP (z.2.2.eval e.toEnvironment).val
  obtain ⟨A, ha', hm⟩ := hr
  have ha := signedFallback_tagged hs hQ (wordVal e.toEnvironment z.1) (wordVal e.toEnvironment z.2.1) ha'
  have hJ := joint_on hs hQ (wordVal e.toEnvironment z.1) (wordVal e.toEnvironment z.2.1)
  obtain ⟨hd,c,he⟩ := hc
  have h8 := reference_zero hP (smul_curve_order hP) (f2_val_lt _) he
  rw [← hq] at h8
  exact xor_signedFinish_complete e hJ smul_curve_order acc ⟨A,ha,hm⟩ h8





end Solution.BabyJubJubScalarMulGF2.Short
