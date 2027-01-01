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
import Solution.BabyJubJubScalarMulGF2.RnsPackFields
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2RnsVec GF2RnsOps
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem unpack_affine (a : Word 549) (ha : GF2Core.AffineW a) : RnsAffine (unpackRnsFields a) := by
  simp only [RnsAffine, unpackRnsFields, PairAffine, FermAffine]
  repeat' constructor
  all_goals first | exact affine_sliceWord _ _ ha | trivial

theorem unpack_reads {k : ℕ} (a : Word 549) (ha : ReadsW k a) : RnsReads k (unpackRnsFields a) := by
  simp only [RnsReads, unpackRnsFields, PairReads, FermReads]
  repeat' constructor
  all_goals first | exact reads_sliceWord _ _ ha | trivial
end GF2BatchTileTree
