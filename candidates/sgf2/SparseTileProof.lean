import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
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
import Solution.BabyJubJubScalarMulGF2.SparseProjectionKeep
import Solution.BabyJubJubScalarMulGF2.WeierTable17

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem sparsePairTile_sound (env : Environment K) (A B X Y : Word 16) (r s : Word 39)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0) :
    soundJudge env (sparsePairTile A B X Y r s) (tileResult env A B X Y) := by
  unfold sparsePairTile
  apply soundJudge.bind (colAnd_sound env _ _)
  intro q hq
  apply soundJudge.pure
  exact reference_cross_bridge env A B X Y q (innerFull r) (innerFull s)
    (sparse_projection env A B X Y q r s hq hr hs hB hY)

theorem sparsePairTile_complete (env : ProverEnvironment K) (A B X Y : Word 16) (r s : Word 39)
    (hr : ∀ i (hi : i < 39), r[i].eval env.toEnvironment = (innerKeep (r47Left A))[i].eval env.toEnvironment * (innerKeep (r47Left B))[i].eval env.toEnvironment)
    (hs : ∀ i (hi : i < 39), s[i].eval env.toEnvironment = (innerKeep (r47Right X))[i].eval env.toEnvironment * (innerKeep (r47Right Y))[i].eval env.toEnvironment)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env.toEnvironment = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env.toEnvironment = 0) :
    completeJudge env (sparsePairTile A B X Y r s) (tileResult env.toEnvironment A B X Y) := by
  unfold sparsePairTile
  apply completeJudge.bind (colAnd_complete env _ _)
  intro q hq
  apply completeJudge.pure
  exact reference_cross_bridge env.toEnvironment A B X Y q (innerFull r) (innerFull s)
    (sparse_projection env.toEnvironment A B X Y q r s hq hr hs hB hY)

end GF2BatchTileTree
