import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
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
import Solution.BabyJubJubScalarMulGF2.OddGF2SetupMetadata
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep GF2RnsVec GF2RnsOps Short WeierRnsStep WeierRnsAdd
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def OddGridSetupAffine (r : OddGridOutput × Vector (RnsVal × RnsVal) 8) : Prop :=
  OddSetupAffine r.1 ∧ AffineMR r.1.pstep ∧ AffineMR r.1.qdouble ∧ OddGridProp RnsAffine r.2

def OddGridSetupReads (n : ℕ) (r : OddGridOutput × Vector (RnsVal × RnsVal) 8) : Prop :=
  OddSetupReads n r.1 ∧ ReadsMR n r.1.pstep ∧ ReadsMR n r.1.qdouble ∧ OddGridProp (RnsReads n) r.2




end GF2BatchTileTree
