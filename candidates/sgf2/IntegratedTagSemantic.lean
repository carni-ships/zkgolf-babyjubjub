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
import Solution.BabyJubJubScalarMulGF2.TagFinishAffine
import Solution.BabyJubJubScalarMulGF2.TagFinishMath
import Solution.BabyJubJubScalarMulGF2.TagFinishXor

namespace OptOther
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short
open GroupLaw MontCurve MontComplete WeierCurve WeierRnsStep
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem ca_lt_q : ca < q := by decide
theorem cb_lt_q : cb < q := by decide

theorem const_ca (e : Environment K) : wordVal e (constWord 254 ca) = ca := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt (by decide)]

theorem const_cb (e : Environment K) : wordVal e (constWord 254 cb) = cb := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt (by decide)]

theorem xor_tag_sound (e : Environment K) {P : Point} (m : MontRnsWire)
    (hP : OnCurve P) (hm : WeierLoose e P m)
    (hi : (montRepOfEnv e (m.1, m.2.1, m.2.2.1)).isInf = false)
    (hv : (montRepOfEnv e (m.1, m.2.1, m.2.2.1)).v ≠ 0) :
    soundJudge e (OptTagFinish.tagFinishAffine m) (fun _ => smul 4 P = order2) := by
  refine soundJudge.weaken (OptTagFinish.sound e m) fun _ h => ?_
  apply (tagFinishMath_iff hP hm.2.2.1 hi hv).2
  change ((wordVal e m.1 : Fq) = (ca : Fq) ∨ (wordVal e m.1 : Fq) = (cb : Fq))
  rcases h with h | h
  · left; change wordVal e m.1 = ca at h; rw [h]
  · right; change wordVal e m.1 = cb at h; rw [h]

theorem xor_tag_complete (e : ProverEnvironment K) {P : Point} (m : MontRnsWire)
    (hP : OnCurve P) (hm : WeierRnsWireValid e.toEnvironment P m)
    (hi : (montRepOfEnv e.toEnvironment (m.1, m.2.1, m.2.2.1)).isInf = false)
    (hv : (montRepOfEnv e.toEnvironment (m.1, m.2.1, m.2.2.1)).v ≠ 0)
    (h4 : smul 4 P = order2) : completeJudge e (OptTagFinish.tagFinishAffine m) (fun _ => True) := by
  apply OptTagFinish.complete
  have hs := (tagFinishMath_iff hP hm.2.2.1 hi hv).1 h4
  change ((wordVal e.toEnvironment m.1 : Fq) = (ca : Fq) ∨ (wordVal e.toEnvironment m.1 : Fq) = (cb : Fq)) at hs
  rcases hs with h | h
  · left
    change wordVal e.toEnvironment m.1 = ca
    have hv' := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hm.1, ZMod.val_natCast_of_lt ca_lt_q] at hv'
  · right
    change wordVal e.toEnvironment m.1 = cb
    have hv' := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hm.1, ZMod.val_natCast_of_lt cb_lt_q] at hv'



end OptOther
