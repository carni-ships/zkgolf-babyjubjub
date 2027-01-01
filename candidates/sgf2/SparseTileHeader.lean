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


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def isOmitted (i : Nat) : Bool :=
  i == 15 || i == 17 || i == 19 || i == 26 || i == 29 || i == 30 || i == 34 || i == 39

def sparseLeft (A Y : Word 16) : Word 47 := Vector.ofFn fun i =>
  if isOmitted i.val then (r47Left A)[i] else (r47MixedLeft A Y)[i]

def sparseRight (B X : Word 16) : Word 47 := Vector.ofFn fun i =>
  if isOmitted i.val then (r47Right X)[i] else (r47MixedRight B X)[i]

def sparsePairTile (A B X Y : Word 16) (r s : Word 39) : Circuit K (Word 16) := do
  let q ← colAnd (sparseLeft A Y) (sparseRight B X)
  pure (r47Out q (innerFull r) (innerFull s))

theorem sparsePairTile_cost (A B X Y : Word 16) (r s : Word 39) :
    CostIs (sparsePairTile A B X Y r s) ⟨47,47⟩ := by
  unfold sparsePairTile
  exact costIs_eq (CostIs.bind (colAnd_cost _ _) fun _ => CostIs.pure _) rfl

theorem kept_not_omitted (j : Fin 39) : isOmitted (innerIndices[j.val]).val = false := by
  fin_cases j <;> rfl

theorem sparse_kept_left (A Y : Word 16) :
    innerKeep (sparseLeft A Y) = innerKeep (r47MixedLeft A Y) := by
  apply Vector.ext
  intro i hi
  let j : Fin 39 := ⟨i, hi⟩
  rw [innerKeep_index _ j, innerKeep_index _ j]
  simp only [sparseLeft, Vector.getElem_ofFn, kept_not_omitted, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem sparse_kept_right (B X : Word 16) :
    innerKeep (sparseRight B X) = innerKeep (r47MixedRight B X) := by
  apply Vector.ext
  intro i hi
  let j : Fin 39 := ⟨i, hi⟩
  rw [innerKeep_index _ j, innerKeep_index _ j]
  simp only [sparseRight, Vector.getElem_ofFn, kept_not_omitted, Bool.false_eq_true, ↓reduceIte]
  rfl

end GF2BatchTileTree

end

section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem sparse_hkeep (env : Environment K) (A B X Y : Word 16) (q : Word 47)
    (hq : ∀ i (hi : i < 47), q[i].eval env = (sparseLeft A Y)[i].eval env * (sparseRight B X)[i].eval env) :
    ∀ j (hj : j < 39), (innerKeep q)[j].eval env =
      (innerKeep (r47MixedLeft A Y))[j].eval env * (innerKeep (r47MixedRight B X))[j].eval env := by
    intro j hj
    rw [← sparse_kept_left A Y, ← sparse_kept_right B X]
    let k : Fin 39 := ⟨j, hj⟩
    change (innerKeep q)[k.val].eval env = (innerKeep (sparseLeft A Y))[k.val].eval env * (innerKeep (sparseRight B X))[k.val].eval env
    rw [innerKeep_index, innerKeep_index, innerKeep_index]
    exact hq _ _

end GF2BatchTileTree

end
