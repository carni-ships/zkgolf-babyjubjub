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
import Solution.BabyJubJubScalarMulGF2.ThreeHReduceComposition
import Solution.BabyJubJubScalarMulGF2.ThreeHResultIdentification
import Solution.BabyJubJubScalarMulGF2.ThreeHResultProperties


section



namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
set_option allowUnsafeReducibility true
attribute [local irreducible] reduceProgramThreeH reduceBitsThreeH reduceValue
  resultThreeH finalRegsThreeH bitsVec quotient threeH
  Computes ComputesV
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def threeHConcretePair (k : Word 254) (e : ProverEnvironment K) : Pair := resultThreeH (reduceValue k e)
attribute [local irreducible] threeHConcretePair
set_option linter.defProp false in
def threeHConcreteBridgePartial (k : Word 254) :=
  computesReduceProgramThreeH_of_identified k (threeHConcretePair k)
end Solution.BabyJubJubScalarMulGF2.Short

end

section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
set_option allowUnsafeReducibility true
attribute [local irreducible] reduceProgramThreeH reduceBitsThreeH reduceValue
  resultThreeH finalRegsThreeH bitsVec quotient threeH Computes ComputesV
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem threeHConcretePair_final (k : Word 254) :
    Computes EvalsRegs #[] (finalRegsThreeH k) (threeHConcretePair k) :=
  computesFinalThreeH k

theorem threeHConcretePair_valid (k : Word 254) :
    ∀ e, ValidThreeH (reduceValue k e) (threeHConcretePair k e) :=
  threeHResult_valid k

theorem threeHConcretePair_small (k : Word 254) :
    ∀ e, (threeHConcretePair k e).v < threeH :=
  threeHResult_small k

theorem threeHConcretePair_identified (k : Word 254) :
    ∀ e, bitsVec (threeHConcretePair k e)
      (quotient (reduceValue k e) (threeHConcretePair k e)) =
      reduceBitsThreeH (reduceValue k e) :=
  threeHResult_identified k
end Solution.BabyJubJubScalarMulGF2.Short

end
