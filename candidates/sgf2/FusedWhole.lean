import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FusedBindClosed
import Solution.BabyJubJubScalarMulGF2.FusedSuffix
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
namespace Solution.BabyJubJubScalarMulGF2.FusedWhole
open Challenge.F2Bits Challenge.WitgenIR Witgen
open GF2Core GF2Witgen GF2WitgenRns WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def program (m xp xd yp : Word 254) : M K (VExpr K 510) := do
  let v ← FusedBind.stages m xp xd yp
  FusedSuffix.suffix v.1 v.2.2 v.2.1

def value (m xp xd yp : Word 254) (env : ProverEnvironment K) : Vector K 510 :=
  let v := FusedBind.prefixValue m xp xd yp
  FusedSuffix.suffixValue (fun e => (v e).1) (fun e => (v e).2.2) (fun e => (v e).2.1) env

theorem computes_program (S : Array (Step K)) (m xp xd yp : Word 254) :
    ComputesV S (program m xp xd yp) (value m xp xd yp) := by
  unfold program value
  refine Computes.bind (FusedBindClosed.computes_stages S m xp xd yp) fun S1 v hS hv => ?_
  exact FusedSuffix.computes_suffix S1 v.1 v.2.2 v.2.1 _ _ _
    ⟨hv.1, hv.2.1⟩ ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩ hv.2.2.1 hv.2.2.2.1

def programSlope (m xp xd yp : Word 254) (helper : Word 255) : M K (VExpr K 511) := do
  let v ← FusedBind.stages m xp xd yp
  FusedSuffix.suffixSlope v.1 v.2.2 v.2.1 helper

def valueSlope (m xp xd yp : Word 254) (helper : Word 255)
    (env : ProverEnvironment K) : Vector K 511 :=
  let v := FusedBind.prefixValue m xp xd yp
  FusedSuffix.suffixSlopeValue (fun e => (v e).1) (fun e => (v e).2.2) (fun e => (v e).2.1) helper env

theorem computes_programSlope (S : Array (Step K)) (m xp xd yp : Word 254) (helper : Word 255) :
    ComputesV S (programSlope m xp xd yp helper) (valueSlope m xp xd yp helper) := by
  unfold programSlope valueSlope
  refine Computes.bind (FusedBindClosed.computes_stages S m xp xd yp) fun S1 v hS hv => ?_
  exact FusedSuffix.computes_suffixSlope S1 v.1 v.2.2 v.2.1 helper _ _ _
    ⟨hv.1, hv.2.1⟩ ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩ hv.2.2.1 hv.2.2.2.1
end Solution.BabyJubJubScalarMulGF2.FusedWhole
