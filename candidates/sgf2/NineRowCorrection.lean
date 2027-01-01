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
import Solution.BabyJubJubScalarMulGF2.NineRowTile
import Solution.BabyJubJubScalarMulGF2.WeierTable17
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def innerTableCorrection (X Y : Word 16) : Circuit K (Word 39) := colAnd (innerKeep (r47Right X)) (innerKeep (r47Right Y))
def innerRequestCorrection (A B : Word 16) : Circuit K (Word 39) := colAnd (innerKeep (r47Left A)) (innerKeep (r47Left B))
theorem innerTableCorrection_cost (X Y : Word 16) : CostIs (innerTableCorrection X Y) ⟨39,39⟩ := colAnd_cost _ _
theorem innerRequestCorrection_cost (A B : Word 16) : CostIs (innerRequestCorrection A B) ⟨39,39⟩ := colAnd_cost _ _
theorem innerTableCorrection_sound (env : Environment K) (X Y : Word 16) :
    soundJudge env (innerTableCorrection X Y) (fun q => ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env) := colAnd_sound env _ _
theorem innerRequestCorrection_sound (env : Environment K) (A B : Word 16) :
    soundJudge env (innerRequestCorrection A B) (fun q => ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env) := colAnd_sound env _ _
theorem innerTableCorrection_complete (env : ProverEnvironment K) (X Y : Word 16) :
    completeJudge env (innerTableCorrection X Y) (fun q => ∀ i (hi : i < 39), q[i].eval env.toEnvironment = (innerKeep (r47Right X))[i].eval env.toEnvironment * (innerKeep (r47Right Y))[i].eval env.toEnvironment) := colAnd_complete env _ _
theorem innerRequestCorrection_complete (env : ProverEnvironment K) (A B : Word 16) :
    completeJudge env (innerRequestCorrection A B) (fun q => ∀ i (hi : i < 39), q[i].eval env.toEnvironment = (innerKeep (r47Left A))[i].eval env.toEnvironment * (innerKeep (r47Left B))[i].eval env.toEnvironment) := colAnd_complete env _ _
theorem innerTableCorrection_checked {aff : Prop} (X Y : Word 16) (hX : aff → WordQ Affine X) (hY : aff → WordQ Affine Y) : Checked aff (innerTableCorrection X Y) GF2Core.AffineW :=
  colAnd_checked _ _ (fun h => law_innerKeep _ (law_r47Right affineLaw X (hX h))) (fun h => law_innerKeep _ (law_r47Right affineLaw Y (hY h)))
theorem innerRequestCorrection_checked {aff : Prop} (A B : Word 16) (hA : aff → WordQ Affine A) (hB : aff → WordQ Affine B) : Checked aff (innerRequestCorrection A B) GF2Core.AffineW :=
  colAnd_checked _ _ (fun h => law_innerKeep _ (law_r47Left affineLaw A (hA h))) (fun h => law_innerKeep _ (law_r47Left affineLaw B (hB h)))
theorem innerTableCorrection_safe {n : ℕ} (X Y : Word 16) (hX : WordQ (Reads n) X) (hY : WordQ (Reads n) Y) : Safe n (innerTableCorrection X Y) (fun n w => ReadsW n w) :=
  colAnd_safe _ _ (law_innerKeep _ (law_r47Right (readsLaw n) X hX)) (law_innerKeep _ (law_r47Right (readsLaw n) Y hY))
theorem innerRequestCorrection_safe {n : ℕ} (A B : Word 16) (hA : WordQ (Reads n) A) (hB : WordQ (Reads n) B) : Safe n (innerRequestCorrection A B) (fun n w => ReadsW n w) :=
  colAnd_safe _ _ (law_innerKeep _ (law_r47Left (readsLaw n) A hA)) (law_innerKeep _ (law_r47Left (readsLaw n) B hB))
theorem innerTableCorrection_elab (X Y : Word 16) : ElabSpec (innerTableCorrection X Y) 39 := colAnd_elab _ _
theorem innerRequestCorrection_elab (A B : Word 16) : ElabSpec (innerRequestCorrection A B) 39 := colAnd_elab _ _
end GF2BatchTileTree
