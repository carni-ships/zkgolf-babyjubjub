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
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2TopRequest
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem boundTopSelector._proof_1 : ¬(125 : Nat) < 126 → False := by decide
theorem boundTopSelector._proof_2 : ¬(124 : Nat) < 126 → False := by decide
theorem boundTopSelector._proof_3 : (125 : Nat) < 126 := by decide
theorem boundTopSelector._proof_4 : (124 : Nat) < 126 := by decide


def BoundTopSelectorFacts (e : Environment K) (T : Eight63Table) (a b : Word 126)
    (out : (Word 8 × Wire) × (List DigitOut × Wire) × Vector (Word 1134) 63) : Prop :=
  TopRequestRel e a[125] b[124] b[125] out.2.1.2 out.1 ∧
  ScalarSelectorFacts e T a b out.1.1 (out.2.1, out.2.2)






end GF2OddTransfer
