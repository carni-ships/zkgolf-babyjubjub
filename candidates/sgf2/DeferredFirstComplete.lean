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
import Solution.BabyJubJubScalarMulGF2.DeferredFirstBounds
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
namespace Solution.BabyJubJubScalarMulGF2.DeferredFirstCore
open Challenge.F2Bits Challenge.WitgenIR Challenge.CostR1CS
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2MontRnsStep GF2RnsVec GF2RnsExtra WeierRnsStep WeierWitgen
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] DeferredBounds.T DeferredBounds.B DeferredBounds.Q DeferredBounds.C32
attribute [local irreducible] rnsSub allocWord

end Solution.BabyJubJubScalarMulGF2.DeferredFirstCore
