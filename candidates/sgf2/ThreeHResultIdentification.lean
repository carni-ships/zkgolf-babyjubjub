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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OddGF2ThreeHStep
namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
attribute [local irreducible] resultThreeH reduceValue bitsVec quotient
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem threeHResult_identified (k : Word 254) (e : ProverEnvironment K) :
    bitsVec (resultThreeH (reduceValue k e))
      (quotient (reduceValue k e) (resultThreeH (reduceValue k e))) =
      reduceBitsThreeH (reduceValue k e) := rfl
end Solution.BabyJubJubScalarMulGF2.Short
