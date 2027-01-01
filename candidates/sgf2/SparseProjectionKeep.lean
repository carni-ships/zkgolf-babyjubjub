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
import Solution.BabyJubJubScalarMulGF2.SparseOmittedFull
import Solution.BabyJubJubScalarMulGF2.SparseTileHeader


section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem sparse_projection_keep (env : Environment K) (A B X Y : Word 16)
    (q : Word 47) (r s : Word 39)
    (hq : ∀ i (hi : i < 47), q[i].eval env = (sparseLeft A Y)[i].eval env * (sparseRight B X)[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (j : Fin 39) :
    q[(innerIndices[j.val]).val].eval env + (innerFull r)[(innerIndices[j.val]).val].eval env + (innerFull s)[(innerIndices[j.val]).val].eval env =
      (r47Left A)[(innerIndices[j.val]).val].eval env * (r47Right X)[(innerIndices[j.val]).val].eval env +
      (r47Left B)[(innerIndices[j.val]).val].eval env * (r47Right Y)[(innerIndices[j.val]).val].eval env := by
  have qj := sparse_hkeep env A B X Y q hq j.val j.isLt
  have rj := hr j.val j.isLt
  have sj := hs j.val j.isLt
  simp only [innerKeep_index] at qj
  rw [innerKeep_index, innerKeep_index] at rj
  rw [innerKeep_index, innerKeep_index] at sj
  simp only [innerFull_index]
  rw [mixed_left_index A Y (innerIndices[j.val]), mixed_right_index B X (innerIndices[j.val])] at qj
  simp only [Expression.eval] at qj
  rw [qj, rj, sj]
  ring_nf
  simp only [show (2 : K) = 0 by decide, zero_mul, mul_zero, zero_add, add_zero]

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

theorem sparse_projection (env : Environment K) (A B X Y : Word 16)
    (q : Word 47) (r s : Word 39)
    (hq : ∀ i (hi : i < 47), q[i].eval env = (sparseLeft A Y)[i].eval env * (sparseRight B X)[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (i : ℕ) (hi : i < 47) :
    q[i].eval env + (innerFull r)[i].eval env + (innerFull s)[i].eval env =
      (r47Left A)[i].eval env * (r47Right X)[i].eval env +
      (r47Left B)[i].eval env * (r47Right Y)[i].eval env := by
  by_cases h15 : i = 15
  · exact sparse_omitted_projection env A B X Y q r s hq hB hY i hi (Or.inl h15)
  by_cases h17 : i = 17
  · exact sparse_omitted_projection env A B X Y q r s hq hB hY i hi (Or.inr (Or.inl h17))
  by_cases h19 : i = 19
  · exact sparse_omitted_projection env A B X Y q r s hq hB hY i hi (Or.inr (Or.inr (Or.inl h19)))
  by_cases h26 : i = 26
  · exact sparse_omitted_projection env A B X Y q r s hq hB hY i hi (Or.inr (Or.inr (Or.inr (Or.inl h26))))
  by_cases h29 : i = 29
  · exact sparse_omitted_projection env A B X Y q r s hq hB hY i hi (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h29)))))
  by_cases h30 : i = 30
  · exact sparse_omitted_projection env A B X Y q r s hq hB hY i hi (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h30))))))
  by_cases h34 : i = 34
  · exact sparse_omitted_projection env A B X Y q r s hq hB hY i hi (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h34)))))))
  by_cases h39 : i = 39
  · exact sparse_omitted_projection env A B X Y q r s hq hB hY i hi (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h39)))))))
  obtain ⟨j, hj⟩ := innerIndices_cover ⟨i, hi⟩ h15 h17 h19 h26 h29 h30 h34 h39
  change (innerIndices[j.val]).val = i at hj
  have h := sparse_projection_keep env A B X Y q r s hq hr hs hB hY j
  simpa only [hj] using h

end GF2BatchTileTree

end
