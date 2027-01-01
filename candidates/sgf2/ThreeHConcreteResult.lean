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
import Solution.BabyJubJubScalarMulGF2.ThreeHConcretePairBridge


section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
set_option allowUnsafeReducibility true
attribute [local irreducible] reduceProgramThreeH reduceBitsThreeH reduceValue
  resultThreeH finalRegsThreeH bitsVec quotient threeH Computes ComputesV threeHConcretePair
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem computesReduceProgramThreeH (k : Word 254) :
    ComputesV #[] (reduceProgramThreeH k) (fun e => reduceBitsThreeH (reduceValue k e)) :=
  threeHConcreteBridgePartial k (threeHConcretePair_final k) (threeHConcretePair_valid k)
    (threeHConcretePair_small k) (threeHConcretePair_identified k)
end Solution.BabyJubJubScalarMulGF2.Short

end

section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
attribute [local irreducible] reduceProgramThreeH reduceBitsThreeH reduceValue
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem evalSealedReduceProgramThreeH (k : Word 254) (e : ProverEnvironment K) :
    (sealIR (reduceProgramThreeH k)).eval e = reduceBitsThreeH (reduceValue k e) :=
  evalSealedReduceProgramThreeH_of_result k (computesReduceProgramThreeH k) e
end Solution.BabyJubJubScalarMulGF2.Short

end
