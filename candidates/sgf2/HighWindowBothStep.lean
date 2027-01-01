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
import Solution.BabyJubJubScalarMulGF2.DeferredFinalComplete
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeCoreFast
import Solution.BabyJubJubScalarMulGF2.HighWindowFirst
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TangentReplacementDefs
import Solution.BabyJubJubScalarMulGF2.TangentSquareNZ

namespace Solution.BabyJubJubScalarMulGF2.HighWindowBothStep
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2BatchTileTree.HighWindow
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2RnsVec GF2RnsExtra
open GF2MontHelpers GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierWitgen Short DeferredSelected
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] toRns rnsSqr thinDouble witnessPair510 weierDblLamIR
 rnsAssertQuadLinNeg2CZeroP2 weierX3DblStepRnsRetNoLt DeferredDoubleY.circuit
 HighWindowFirst.circuit DeferredSlopeCoreFast.circuit DeferredFinalCore.circuit
 highX3NZ doubleRetained

def step (acc : MontRnsWire) (t : MontWire) (xBR yBR : RnsVal) : Circuit K MontRnsWire := do
  let p ← doubleRetained acc
  let r ← HighWindowFirst.circuit p.1.1 t.1 t.2.1 p.2.1 p.1.2 p.2.2 xBR yBR
  let n ← DeferredSlopeCoreFast.circuit r.1.1 p.1.1 r.2.1 p.2.1 r.1.2 p.1.2 r.2.2 p.2.2
  let x ← highX3NZ n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2
  let y ← DeferredFinalCore.circuit n.1 p.1.1 x.1 p.2.1 n.2 p.1.2 x.2 p.2.2
  pure (x.1,y.1,0,x.2,y.2)

def stepCost : Count := doubleRetainedCost + HighWindowFirst.cost + DeferredSlopeCoreFast.cost + highX3NZCost + DeferredFinalCore.cost

private theorem assoc (a b c : Count) : (a+b)+c = a+(b+c) := by cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem add_zero (a : Count) : a + Count.zero = a := by cases a; rfl

theorem step_cost (acc : MontRnsWire) (t : MontWire) (xBR yBR : RnsVal) : CostIs (step acc t xBR yBR) stepCost := by
  unfold step
  refine costIs_eq (CostIs.bind (doubleRetained_cost acc) fun p =>
    CostIs.bind (HighWindowFirst.circuit_cost p.1.1 t.1 t.2.1 p.2.1 p.1.2 p.2.2 xBR yBR) fun r =>
    CostIs.bind (DeferredSlopeCoreFast.circuit_cost r.1.1 p.1.1 r.2.1 p.2.1 r.1.2 p.1.2 r.2.2 p.2.2) fun n =>
    CostIs.bind (highX3NZ_cost n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2) fun x =>
    CostIs.bind (DeferredFinalCore.circuit_cost n.1 p.1.1 x.1 p.2.1 n.2 p.1.2 x.2 p.2.2) fun y =>
    CostIs.pure (x.1,y.1,0,x.2,y.2)) (by simp only [stepCost, assoc, add_zero])


end Solution.BabyJubJubScalarMulGF2.HighWindowBothStep
