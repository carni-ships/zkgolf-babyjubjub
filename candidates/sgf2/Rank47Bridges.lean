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
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Tile4Pilot
import Solution.BabyJubJubScalarMulGF2.WeierTable17


section

















end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def tile (A B X Y : Word 16) (r s : Word 47) : Circuit K (Word 16) := do
  let q ← colAnd (r47MixedLeft A Y) (r47MixedRight B X)
  pure (r47Out q r s)

def tileResult (env : Environment K) (A B X Y out : Word 16) : Prop :=
  out[0].eval env = (A[0].eval env * X[0].eval env + B[0].eval env * Y[0].eval env) + (A[1].eval env * X[4].eval env + B[1].eval env * Y[4].eval env) + (A[2].eval env * X[8].eval env + B[2].eval env * Y[8].eval env) + (A[3].eval env * X[12].eval env + B[3].eval env * Y[12].eval env) ∧
  out[1].eval env = (A[0].eval env * X[1].eval env + B[0].eval env * Y[1].eval env) + (A[1].eval env * X[5].eval env + B[1].eval env * Y[5].eval env) + (A[2].eval env * X[9].eval env + B[2].eval env * Y[9].eval env) + (A[3].eval env * X[13].eval env + B[3].eval env * Y[13].eval env) ∧
  out[2].eval env = (A[0].eval env * X[2].eval env + B[0].eval env * Y[2].eval env) + (A[1].eval env * X[6].eval env + B[1].eval env * Y[6].eval env) + (A[2].eval env * X[10].eval env + B[2].eval env * Y[10].eval env) + (A[3].eval env * X[14].eval env + B[3].eval env * Y[14].eval env) ∧
  out[3].eval env = (A[0].eval env * X[3].eval env + B[0].eval env * Y[3].eval env) + (A[1].eval env * X[7].eval env + B[1].eval env * Y[7].eval env) + (A[2].eval env * X[11].eval env + B[2].eval env * Y[11].eval env) + (A[3].eval env * X[15].eval env + B[3].eval env * Y[15].eval env) ∧
  out[4].eval env = (A[4].eval env * X[0].eval env + B[4].eval env * Y[0].eval env) + (A[5].eval env * X[4].eval env + B[5].eval env * Y[4].eval env) + (A[6].eval env * X[8].eval env + B[6].eval env * Y[8].eval env) + (A[7].eval env * X[12].eval env + B[7].eval env * Y[12].eval env) ∧
  out[5].eval env = (A[4].eval env * X[1].eval env + B[4].eval env * Y[1].eval env) + (A[5].eval env * X[5].eval env + B[5].eval env * Y[5].eval env) + (A[6].eval env * X[9].eval env + B[6].eval env * Y[9].eval env) + (A[7].eval env * X[13].eval env + B[7].eval env * Y[13].eval env) ∧
  out[6].eval env = (A[4].eval env * X[2].eval env + B[4].eval env * Y[2].eval env) + (A[5].eval env * X[6].eval env + B[5].eval env * Y[6].eval env) + (A[6].eval env * X[10].eval env + B[6].eval env * Y[10].eval env) + (A[7].eval env * X[14].eval env + B[7].eval env * Y[14].eval env) ∧
  out[7].eval env = (A[4].eval env * X[3].eval env + B[4].eval env * Y[3].eval env) + (A[5].eval env * X[7].eval env + B[5].eval env * Y[7].eval env) + (A[6].eval env * X[11].eval env + B[6].eval env * Y[11].eval env) + (A[7].eval env * X[15].eval env + B[7].eval env * Y[15].eval env) ∧
  out[8].eval env = (A[8].eval env * X[0].eval env + B[8].eval env * Y[0].eval env) + (A[9].eval env * X[4].eval env + B[9].eval env * Y[4].eval env) + (A[10].eval env * X[8].eval env + B[10].eval env * Y[8].eval env) + (A[11].eval env * X[12].eval env + B[11].eval env * Y[12].eval env) ∧
  out[9].eval env = (A[8].eval env * X[1].eval env + B[8].eval env * Y[1].eval env) + (A[9].eval env * X[5].eval env + B[9].eval env * Y[5].eval env) + (A[10].eval env * X[9].eval env + B[10].eval env * Y[9].eval env) + (A[11].eval env * X[13].eval env + B[11].eval env * Y[13].eval env) ∧
  out[10].eval env = (A[8].eval env * X[2].eval env + B[8].eval env * Y[2].eval env) + (A[9].eval env * X[6].eval env + B[9].eval env * Y[6].eval env) + (A[10].eval env * X[10].eval env + B[10].eval env * Y[10].eval env) + (A[11].eval env * X[14].eval env + B[11].eval env * Y[14].eval env) ∧
  out[11].eval env = (A[8].eval env * X[3].eval env + B[8].eval env * Y[3].eval env) + (A[9].eval env * X[7].eval env + B[9].eval env * Y[7].eval env) + (A[10].eval env * X[11].eval env + B[10].eval env * Y[11].eval env) + (A[11].eval env * X[15].eval env + B[11].eval env * Y[15].eval env) ∧
  out[12].eval env = (A[12].eval env * X[0].eval env + B[12].eval env * Y[0].eval env) + (A[13].eval env * X[4].eval env + B[13].eval env * Y[4].eval env) + (A[14].eval env * X[8].eval env + B[14].eval env * Y[8].eval env) + (A[15].eval env * X[12].eval env + B[15].eval env * Y[12].eval env) ∧
  out[13].eval env = (A[12].eval env * X[1].eval env + B[12].eval env * Y[1].eval env) + (A[13].eval env * X[5].eval env + B[13].eval env * Y[5].eval env) + (A[14].eval env * X[9].eval env + B[14].eval env * Y[9].eval env) + (A[15].eval env * X[13].eval env + B[15].eval env * Y[13].eval env) ∧
  out[14].eval env = (A[12].eval env * X[2].eval env + B[12].eval env * Y[2].eval env) + (A[13].eval env * X[6].eval env + B[13].eval env * Y[6].eval env) + (A[14].eval env * X[10].eval env + B[14].eval env * Y[10].eval env) + (A[15].eval env * X[14].eval env + B[15].eval env * Y[14].eval env) ∧
  out[15].eval env = (A[12].eval env * X[3].eval env + B[12].eval env * Y[3].eval env) + (A[13].eval env * X[7].eval env + B[13].eval env * Y[7].eval env) + (A[14].eval env * X[11].eval env + B[14].eval env * Y[11].eval env) + (A[15].eval env * X[15].eval env + B[15].eval env * Y[15].eval env)

theorem tile_cost (A B X Y : Word 16) (r s : Word 47) : CostIs (tile A B X Y r s) ⟨47,47⟩ := by
  unfold tile
  exact costIs_eq (CostIs.bind (colAnd_cost _ _) fun _ => CostIs.pure _) rfl




end GF2BatchTileTree

end
