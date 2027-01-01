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
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncRelation3Base
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncRelation3Complete
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncRelation3Sound
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ThreeHHonestBounds

namespace OptOrderWindow7BTruncRelation3
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.Short
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open GroupLaw MontCurve MontComplete GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
attribute [local irreducible] reduceProgramThreeH reduceBitsThreeH

-- This is only the relation-checking prefix, not the bounded odd-axis component.
def coeffsOptimized (k : Word 254) : Circuit K Coeffs := do
  let w ← reduceWitnessThreeH (upper k)
  checkRelation (upper k) w.1 w.2.1 w.2.2.1 w.2.2.2
  pure (w.1, w.2.1, w.2.2.2)

theorem coeffsOptimized_cost (k : Word 254) :
    CostIs (coeffsOptimized k) ⟨39013,39012⟩ :=
  costIs_eq (CostIs.bind (CostIs.bind (allocWord_cost _ _) fun _ => CostIs.pure _) fun _ =>
  CostIs.bind (checkRelation_cost _ _ _ _ _) fun _ => CostIs.pure _) (by rfl)

theorem coeffsOptimized_elab (k : Word 254) :
    ElabSpec (coeffsOptimized k) 39013 :=
  ElabSpec.bind (ElabSpec.bind (allocReduceProgramThreeH_elab _) fun _ => ElabSpec.pure _) fun _ =>
  ElabSpec.bind (checkRelation_elab _ _ _ _ _) fun _ => ElabSpec.pure _

theorem coeffsOptimized_checked {aff : Prop} (k : Word 254) (hk : aff → GF2Core.AffineW k) :
    Checked aff (coeffsOptimized k) AffineCoeffs :=
  Checked.bind (reduceWitnessThreeH_checked (upper k)) fun w hw =>
  Checked.bind (checkRelation_checked _ _ _ _ _
    (fun h => upper_ok (hk h) (affine_constWord _ _)) (fun h => (hw h).1)
    (fun h => (hw h).2.1) (fun h => (hw h).2.2.1) (fun h => (hw h).2.2.2)) fun _ _ =>
  Checked.pure _ fun h => ⟨(hw h).1, (hw h).2.1, (hw h).2.2.2⟩

theorem coeffsOptimized_safe {m : ℕ} (k : Word 254) (hk : ReadsW m k) :
    Safe m (coeffsOptimized k) ReadsCoeffs := by
  have h : ReadsW m (upper k) := upper_ok hk (reads_constWord _ _ _)
  refine Safe.bind (reduceWitnessThreeH_safe _ h) fun j hj w hw => ?_
  refine Safe.bind (checkRelation_safe _ _ _ _ _ (readsW_mono h hj)
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2) fun l hl _ _ => ?_
  exact Safe.pure _ fun i hi => readsCoeffs_mono ⟨hw.1, hw.2.1, hw.2.2.2⟩ (hl.trans hi)

theorem reduceWitnessThreeH_sound (e : Environment K) (k : Word 254) :
    soundJudge e (reduceWitnessThreeH k) (fun _ => True) :=
  soundJudge.bind (allocWord_sound e 380 _) fun raw _ => soundJudge.pure (unpack raw) trivial

theorem coeffsOptimized_sound (e : Environment K) (k : Word 254) :
    soundJudge e (coeffsOptimized k) (certificate e k) := by
  refine soundJudge.bind (reduceWitnessThreeH_sound e _) fun w _ => ?_
  refine soundJudge.bind (checkRelation_sound e _ _ _ _ _ (upper_lt e k)) fun _ hw => ?_
  change CheckedRelation e (upper k) w.1 w.2.1 w.2.2.1 w.2.2.2 at hw
  rw [checked_iff, upper_val] at hw
  exact soundJudge.pure _ ⟨hw.1, _, hw.2⟩

theorem coeffsOptimized_complete (e : ProverEnvironment K) (k : Word 254) :
    completeJudge e (coeffsOptimized k) (certificate e.toEnvironment k) := by
  have h := reduceThreeH_complete_of_eval e (upper k) (sealIR (reduceProgramThreeH (upper k)))
    (upper_lt _ _) (evalSealedReduceProgramThreeH _ _)
  refine completeJudge.bind h fun w hw => ?_
  have hc := (checked_iff e.toEnvironment (upper k) w.1 w.2.1 w.2.2.1 w.2.2.2).mpr ⟨hw.1, hw.2.2⟩
  refine completeJudge.bind (checkRelation_complete e _ _ _ _ _ (upper_lt _ k) hc) fun _ _ => ?_
  rw [checked_iff, upper_val] at hc
  exact completeJudge.pure _ ⟨hc.1, _, hc.2⟩

theorem coeffsOptimized_complete_denominator_bound (e : ProverEnvironment K) (k : Word 254) :
    completeJudge e (coeffsOptimized k) (fun z =>
      certificate e.toEnvironment k z ∧ wordVal e.toEnvironment z.2.1 < threeH) := by
  have h := reduceThreeH_complete_of_eval e (upper k) (sealIR (reduceProgramThreeH (upper k)))
    (upper_lt _ _) (evalSealedReduceProgramThreeH _ _)
  refine completeJudge.bind h fun w hw => ?_
  have hc := (checked_iff e.toEnvironment (upper k) w.1 w.2.1 w.2.2.1 w.2.2.2).mpr ⟨hw.1, hw.2.2⟩
  refine completeJudge.bind (checkRelation_complete e _ _ _ _ _ (upper_lt _ k) hc) fun _ _ => ?_
  rw [checked_iff, upper_val] at hc
  exact completeJudge.pure _ ⟨⟨hc.1, _, hc.2⟩, hw.2.1⟩


theorem coeffsOptimized_complete_bounds_odd (env : ProverEnvironment K) (k : Word 254) :
    completeJudge env (coeffsOptimized k) (fun z =>
      certificate env.toEnvironment k z ∧
      wordVal env.toEnvironment z.1 < threeH ∧
      wordVal env.toEnvironment z.2.1 < threeH ∧
      (wordVal env.toEnvironment z.1 % 2 = 1 ∨ wordVal env.toEnvironment z.2.1 % 2 = 1)) := by
  have h := reduceWitnessThreeH_complete_values env (upper k) (upper_lt _ _)
  refine completeJudge.bind h fun w hw => ?_
  have hp := resultThreeH_valid (reduceValue (upper k) env)
  have he := resultThreeH_eq (reduceValue (upper k) env)
  have hc : CheckedRelation env.toEnvironment (upper k) w.1 w.2.1 w.2.2.1 w.2.2.2 := by
    apply (checked_iff _ _ _ _ _ _).mpr
    constructor
    · rw [hw.2.1]; exact hp.pos
    · rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]; exact he
  refine completeJudge.bind (checkRelation_complete env _ _ _ _ _ (upper_lt _ k) hc) fun _ _ => ?_
  rw [checked_iff, upper_val] at hc
  refine completeJudge.pure _ ⟨⟨hc.1, _, hc.2⟩, ?_, ?_, ?_⟩
  · rw [hw.1]; exact resultThreeH_small _
  · rw [hw.2.1]; exact resultThreeH_denominator _
  · rw [hw.1, hw.2.1]; exact resultThreeH_has_odd_axis _


end OptOrderWindow7BTruncRelation3
