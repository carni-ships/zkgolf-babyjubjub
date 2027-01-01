import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.DeferredDoubleY
import Solution.BabyJubJubScalarMulGF2.DeferredFirstBounds
import Solution.BabyJubJubScalarMulGF2.DeferredGuard
import Solution.BabyJubJubScalarMulGF2.TangentSquareNZ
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
import Solution.BabyJubJubScalarMulGF2.NineReceiver
import Solution.BabyJubJubScalarMulGF2.DoubleYHint

namespace Solution.BabyJubJubScalarMulGF2.HighWindowFirst
open Challenge.F2Bits Challenge.WitgenIR Challenge.CostR1CS
open GF2BatchTileTree.HighWindow
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2MontRnsStep GF2RnsVec GF2RnsExtra WeierRnsStep WeierWitgen
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] NineRow.receiver fastToRns rnsSub witnessPair510
  highX3NZ weierAddLamIR weierAddLamFirstIR allocWord

def circuit (xp yp u v : Word 254) (helper : Word 255)
    (xpR rawYR uR vR : RnsVal) : Circuit K ((Word 254 × RnsVal) × (Word 254 × RnsVal)) := do
  let denR ← rnsSub uR xpR
  let (m, k) ← witnessPair510 (weierAddLamFirstIR xp yp u v 0 0 helper)
  DeferredGuard.guard k[253] k[254] k[255] (0 : Wire)
  let mR ← fastToRns m
  let kR ← fastToRns k
  NineRow.receiver mR denR rawYR vR kR
  let z ← highX3NZ m xp u mR xpR uR
  pure ((m,mR),z)

def cost : Count := rnsSubCost + ⟨510,0⟩ + ⟨1,2⟩ + fastToRnsCost 254 + fastToRnsCost 256 + NineRow.receiverCost + highX3NZCost
def elabCount : ℕ := rnsSubElab + 510 + 1 + fastToRnsElab 254 + fastToRnsElab 256 + NineRow.receiverElab + highX3NZElab
private theorem assoc (a b c : Count) : (a+b)+c = a+(b+c) := by cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem add_zero (a : Count) : a + Count.zero = a := by cases a; rfl

theorem circuit_cost (xp yp u v : Word 254) (helper : Word 255) (xpR rawYR uR vR : RnsVal) :
    CostIs (circuit xp yp u v helper xpR rawYR uR vR) cost := by
  unfold circuit
  refine costIs_eq (CostIs.bind (rnsSub_cost uR xpR) fun denR =>
    CostIs.bind (witnessPair510_cost _) fun mk =>
    CostIs.bind (DeferredGuard.guard_cost _ _ _ _) fun _ =>
    CostIs.bind (fastToRns_cost mk.1) fun mR =>
    CostIs.bind (fastToRns_cost mk.2) fun kR =>
    CostIs.bind (NineRow.receiver_cost mR denR rawYR vR kR) fun _ =>
    CostIs.bind (highX3NZ_cost mk.1 xp u mR xpR uR) fun z =>
    CostIs.pure ((mk.1,mR),z)) (by simp only [cost, assoc, add_zero])


theorem circuit_elab (xp yp u v : Word 254) (helper : Word 255) (xpR rawYR uR vR : RnsVal) :
    ElabSpec (circuit xp yp u v helper xpR rawYR uR vR) elabCount := by
  unfold circuit
  refine ElabSpec.eq (ElabSpec.bind (rnsSub_elab uR xpR) fun denR =>
    ElabSpec.bind (witnessPair510_elab _) fun mk =>
    ElabSpec.bind (DeferredGuard.guard_elab _ _ _ _) fun _ =>
    ElabSpec.bind (fastToRns_elab mk.1) fun mR =>
    ElabSpec.bind (fastToRns_elab mk.2) fun kR =>
    ElabSpec.bind (NineRow.receiver_elab mR denR rawYR vR kR) fun _ =>
    ElabSpec.bind (highX3NZ_elab mk.1 xp u mR xpR uR) fun z =>
    ElabSpec.pure ((mk.1,mR),z)) (by simp only [elabCount, Nat.add_assoc, Nat.add_zero])


end Solution.BabyJubJubScalarMulGF2.HighWindowFirst
