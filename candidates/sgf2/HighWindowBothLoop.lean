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
import Solution.BabyJubJubScalarMulGF2.DeferredFinalCore
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeCoreFast
import Solution.BabyJubJubScalarMulGF2.HighWindowBothStep
import Solution.BabyJubJubScalarMulGF2.HighWindowFirst
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Shadow
import Solution.BabyJubJubScalarMulGF2.TangentReplacementDefs
import Solution.BabyJubJubScalarMulGF2.TangentSquareNZ


section





namespace Solution.BabyJubJubScalarMulGF2.HighWindowBothLoop
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve add)
open GroupLaw MontCurve GF2Core GF2MontHelpers GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd WeierTable17 GF2BatchTileTree Short GF2RnsVec
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def loop (start : MontRnsWire) (shadows : Vector (Circuit K MontWire) 63)
    (xs ys : Vector RnsVal 63) : (w : ℕ) → w ≤ 62 → Circuit K MontRnsWire
  | 0, _ => pure start
  | w+1, hw => do
    let acc ← loop start shadows xs ys w (by omega)
    let shadow ← shadows[w+1]
    HighWindowBothStep.step acc shadow xs[w+1] ys[w+1]




def loopA : ℕ → ℕ | 0 => 0 | w+1 => loopA w + 508 + HighWindowBothStep.stepCost.allocations
def loopC : ℕ → ℕ | 0 => 0 | w+1 => loopC w + HighWindowBothStep.stepCost.constraints

theorem loop_cost (start : MontRnsWire) (sh : Vector (Circuit K MontWire) 63) (xs ys : Vector RnsVal 63)
    (hsh : ∀ i (hi : i < 63), CostIs sh[i] ⟨508,0⟩) (w : ℕ) (hw : w ≤ 62) :
    CostIs (loop start sh xs ys w hw) ⟨loopA w, loopC w⟩ := by
  induction w with
  | zero => simpa [loop, loopA, loopC, Count.zero] using (CostIs.pure start)
  | succ w ih =>
    rw [loop, loopA, loopC]
    exact costIs_eq (CostIs.bind (ih (by omega)) fun r => CostIs.bind (hsh (w+1) (by omega)) fun t => HighWindowBothStep.step_cost r t _ _) (by cases h : HighWindowBothStep.stepCost with | mk a c => simp [count_add_mk, Nat.add_assoc])


end Solution.BabyJubJubScalarMulGF2.HighWindowBothLoop

end

section





namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open DeferredSelectedMetadata GF2MontHelpers GF2Core GF2RnsVec GF2MontRnsStep WeierCurve WeierRnsStep Short DeferredSelected
open GF2BatchTileTree.HighWindow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def stepLength : Nat := doubleRetainedElab + HighWindowFirst.elabCount + DeferredSlopeCoreFast.elabCount + highX3NZElab + DeferredFinalCore.elabCount

theorem step_elab (acc : MontRnsWire) (t : MontWire) (xBR yBR : RnsVal) :
    ElabSpec (HighWindowBothStep.step acc t xBR yBR) stepLength := by
  unfold HighWindowBothStep.step
  refine ElabSpec.eq (ElabSpec.bind (doubleRetained_elab acc) fun p =>
    ElabSpec.bind (HighWindowFirst.circuit_elab _ _ _ _ _ _ _ _) fun r =>
    ElabSpec.bind (DeferredSlopeCoreFast.circuit_elab _ _ _ _ _ _ _ _) fun n =>
    ElabSpec.bind (highX3NZ_elab n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2) fun x =>
    ElabSpec.bind (DeferredFinalCore.circuit_elab _ _ _ _ _ _ _ _) fun y =>
    ElabSpec.pure (x.1,y.1,0,x.2,y.2)) (by simp only [stepLength, Nat.add_assoc, Nat.add_zero])


end GF2OddAxisIntegrate

end
