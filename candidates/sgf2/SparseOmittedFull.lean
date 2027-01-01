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
import Solution.BabyJubJubScalarMulGF2.SparseOmitted


section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem sparse_omitted_full (env : Environment K) (r : Word 39) (i : Nat) (hi : i < 47)
    (ho : i = 15 ∨ i = 17 ∨ i = 19 ∨ i = 26 ∨ i = 29 ∨ i = 30 ∨ i = 34 ∨ i = 39) :
    (innerFull r)[i].eval env = 0 := by
  rcases ho with h | h | h | h | h | h | h | h <;> subst i <;> rfl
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

theorem sparse_omitted_projection (env : Environment K) (A B X Y : Word 16)
    (q : Word 47) (r s : Word 39)
    (hq : ∀ i (hi : i < 47), q[i].eval env = (sparseLeft A Y)[i].eval env * (sparseRight B X)[i].eval env)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (i : ℕ) (hi : i < 47)
    (ho : i = 15 ∨ i = 17 ∨ i = 19 ∨ i = 26 ∨ i = 29 ∨ i = 30 ∨ i = 34 ∨ i = 39) :
    q[i].eval env + (innerFull r)[i].eval env + (innerFull s)[i].eval env =
      (r47Left A)[i].eval env * (r47Right X)[i].eval env +
      (r47Left B)[i].eval env * (r47Right Y)[i].eval env := by
  have hb : isOmitted i = true := by
    rcases ho with h | h | h | h | h | h | h | h <;> subst i <;> rfl
  have hleft := sparse_omitted_left A Y i hi hb
  have hright := sparse_omitted_right B X i hi hb
  have hr := sparse_omitted_full env r i hi ho
  have hs := sparse_omitted_full env s i hi ho
  have hz := sparse_omitted_zero env B Y hB hY i hi ho
  have hp := hq i hi
  rw [hleft, hright] at hp
  rw [hr, hs, hz, hp]
  simp only [add_zero]

end GF2BatchTileTree

end
