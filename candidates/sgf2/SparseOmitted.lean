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
import Solution.BabyJubJubScalarMulGF2.SparseTileHeader


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem sparse_omitted_zero (env : Environment K) (B Y : Word 16)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (i : ℕ) (hi : i < 47)
    (h : i = 15 ∨ i = 17 ∨ i = 19 ∨ i = 26 ∨ i = 29 ∨ i = 30 ∨ i = 34 ∨ i = 39) :
    (r47Left B)[i].eval env * (r47Right Y)[i].eval env = 0 := by
  rcases h with h | h | h | h | h | h | h | h <;> subst i <;>
    simp [r47Left, r47Right, Expression.eval, hB, hY]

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

theorem sparse_omitted_left (A Y : Word 16) (i : Nat) (hi : i < 47)
    (ho : isOmitted i = true) : (sparseLeft A Y)[i] = (r47Left A)[i] := by
  simp only [sparseLeft, Vector.getElem_ofFn, ho, ↓reduceIte]
  rfl

theorem sparse_omitted_right (B X : Word 16) (i : Nat) (hi : i < 47)
    (ho : isOmitted i = true) : (sparseRight B X)[i] = (r47Right X)[i] := by
  simp only [sparseRight, Vector.getElem_ofFn, ho, ↓reduceIte]
  rfl

end GF2BatchTileTree

end
