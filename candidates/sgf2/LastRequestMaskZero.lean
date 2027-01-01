import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.LastRequestMaskedTile
import Solution.BabyJubJubScalarMulGF2.LastRequestTileSchedules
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

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem tileRhsAt_zero_col1 (env : Environment K) (A B X Y : Word 16) (i : Fin 4)
    (hx : ∀ k (hk : k < 16), k % 4 = 1 → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), k % 4 = 1 → Y[k].eval env = 0) :
    tileRhsAt env A B X Y i 1 = 0 := by
  simp [tileRhsAt, tileIndex, hx 1 (by decide) (by decide), hx 5 (by decide) (by decide),
    hx 9 (by decide) (by decide), hx 13 (by decide) (by decide),
    hy 1 (by decide) (by decide), hy 5 (by decide) (by decide),
    hy 9 (by decide) (by decide), hy 13 (by decide) (by decide)]

theorem tileRhsAt_zero_col2 (env : Environment K) (A B X Y : Word 16) (i : Fin 4)
    (hx : ∀ k (hk : k < 16), k % 4 = 2 → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), k % 4 = 2 → Y[k].eval env = 0) :
    tileRhsAt env A B X Y i 2 = 0 := by
  simp [tileRhsAt, tileIndex, hx 2 (by decide) (by decide), hx 6 (by decide) (by decide),
    hx 10 (by decide) (by decide), hx 14 (by decide) (by decide),
    hy 2 (by decide) (by decide), hy 6 (by decide) (by decide),
    hy 10 (by decide) (by decide), hy 14 (by decide) (by decide)]

theorem tileRhsAt_zero_col3 (env : Environment K) (A B X Y : Word 16) (i : Fin 4)
    (hx : ∀ k (hk : k < 16), k % 4 = 3 → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), k % 4 = 3 → Y[k].eval env = 0) :
    tileRhsAt env A B X Y i 3 = 0 := by
  simp [tileRhsAt, tileIndex, hx 3 (by decide) (by decide), hx 7 (by decide) (by decide),
    hx 11 (by decide) (by decide), hx 15 (by decide) (by decide),
    hy 3 (by decide) (by decide), hy 7 (by decide) (by decide),
    hy 11 (by decide) (by decide), hy 15 (by decide) (by decide)]

theorem tileRhsAt_zero_row3 (env : Environment K) (A B X Y : Word 16) (j : Fin 4)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → A[k].eval env = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → B[k].eval env = 0) :
    tileRhsAt env A B X Y 3 j = 0 := by
  simp [tileRhsAt, tileIndex, hA 12 (by decide) (by decide), hA 13 (by decide) (by decide),
    hA 14 (by decide) (by decide), hA 15 (by decide) (by decide),
    hB 12 (by decide) (by decide), hB 13 (by decide) (by decide),
    hB 14 (by decide) (by decide), hB 15 (by decide) (by decide)]

theorem tileRhsAt_zero_col1_or_row3 (env : Environment K) (A B X Y : Word 16) (i j : Fin 4)
    (hij : i = 3 ∨ j = 1)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → A[k].eval env = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → B[k].eval env = 0)
    (hx : ∀ k (hk : k < 16), k % 4 = 1 → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), k % 4 = 1 → Y[k].eval env = 0) :
    tileRhsAt env A B X Y i j = 0 := by
  rcases hij with rfl | rfl
  · exact tileRhsAt_zero_row3 env A B X Y j hA hB
  · exact tileRhsAt_zero_col1 env A B X Y i hx hy

theorem tileRhsAt_zero_col3_or_row3 (env : Environment K) (A B X Y : Word 16) (i j : Fin 4)
    (hij : i = 3 ∨ j = 3)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → A[k].eval env = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → B[k].eval env = 0)
    (hx : ∀ k (hk : k < 16), k % 4 = 3 → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), k % 4 = 3 → Y[k].eval env = 0) :
    tileRhsAt env A B X Y i j = 0 := by
  rcases hij with rfl | rfl
  · exact tileRhsAt_zero_row3 env A B X Y j hA hB
  · exact tileRhsAt_zero_col3 env A B X Y i hx hy

theorem tileRhsAt_zero_col23 (env : Environment K) (A B X Y : Word 16) (i : Fin 4) (j : Fin 4)
    (hj : j = 2 ∨ j = 3)
    (hx : ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → Y[k].eval env = 0) :
    tileRhsAt env A B X Y i j = 0 := by
  rcases hj with rfl | rfl
  · exact tileRhsAt_zero_col2 env A B X Y i (fun k hk h => hx k hk (Or.inl h))
      (fun k hk h => hy k hk (Or.inl h))
  · exact tileRhsAt_zero_col3 env A B X Y i (fun k hk h => hx k hk (Or.inr h))
      (fun k hk h => hy k hk (Or.inr h))

theorem tileRhsAt_zero_col23_or_row3 (env : Environment K) (A B X Y : Word 16) (i j : Fin 4)
    (hij : i = 3 ∨ j = 2 ∨ j = 3)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → A[k].eval env = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → B[k].eval env = 0)
    (hx : ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → Y[k].eval env = 0) :
    tileRhsAt env A B X Y i j = 0 := by
  rcases hij with rfl | hj
  · exact tileRhsAt_zero_row3 env A B X Y j hA hB
  · exact tileRhsAt_zero_col23 env A B X Y i j hj hx hy

theorem nf137_maskzero (env : Environment K) (A B X Y : Word 16)
    (hx : ∀ k (hk : k < 16), k % 4 = 1 → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), k % 4 = 1 → Y[k].eval env = 0) :
    ∀ i j : Fin 4, nf137Mask[tileIndex i j] = true → tileRhsAt env A B X Y i j = 0 := by
  intro i j hm
  fin_cases i <;> fin_cases j <;> simp [nf137Mask, tileIndex] at hm ⊢
  all_goals exact tileRhsAt_zero_col1 env A B X Y _ hx hy

theorem nf274_maskzero (env : Environment K) (A B X Y : Word 16)
    (hx : ∀ k (hk : k < 16), k % 4 = 3 → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), k % 4 = 3 → Y[k].eval env = 0) :
    ∀ i j : Fin 4, nf274Mask[tileIndex i j] = true → tileRhsAt env A B X Y i j = 0 := by
  intro i j hm
  fin_cases i <;> fin_cases j <;> simp [nf274Mask, tileIndex] at hm ⊢
  all_goals exact tileRhsAt_zero_col3 env A B X Y _ hx hy

theorem nf283_maskzero (env : Environment K) (A B X Y : Word 16)
    (hx : ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → Y[k].eval env = 0) :
    ∀ i j : Fin 4, nf283Mask[tileIndex i j] = true → tileRhsAt env A B X Y i j = 0 := by
  intro i j hm
  fin_cases i <;> fin_cases j <;> simp [nf283Mask, tileIndex] at hm ⊢
  all_goals exact tileRhsAt_zero_col23 env A B X Y _ _ (by decide) hx hy

theorem f137_maskzero (env : Environment K) (A B X Y : Word 16)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → A[k].eval env = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → B[k].eval env = 0)
    (hx : ∀ k (hk : k < 16), k % 4 = 1 → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), k % 4 = 1 → Y[k].eval env = 0) :
    ∀ i j : Fin 4, f137Mask[tileIndex i j] = true → tileRhsAt env A B X Y i j = 0 := by
  intro i j hm
  fin_cases i <;> fin_cases j <;> simp [f137Mask, tileIndex] at hm ⊢
  all_goals exact tileRhsAt_zero_col1_or_row3 env A B X Y _ _ (by decide) hA hB hx hy

theorem f274_maskzero (env : Environment K) (A B X Y : Word 16)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → A[k].eval env = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → B[k].eval env = 0)
    (hx : ∀ k (hk : k < 16), k % 4 = 3 → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), k % 4 = 3 → Y[k].eval env = 0) :
    ∀ i j : Fin 4, f274Mask[tileIndex i j] = true → tileRhsAt env A B X Y i j = 0 := by
  intro i j hm
  fin_cases i <;> fin_cases j <;> simp [f274Mask, tileIndex] at hm ⊢
  all_goals exact tileRhsAt_zero_col3_or_row3 env A B X Y _ _ (by decide) hA hB hx hy

theorem f283_maskzero (env : Environment K) (A B X Y : Word 16)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → A[k].eval env = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → B[k].eval env = 0)
    (hx : ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → X[k].eval env = 0)
    (hy : ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → Y[k].eval env = 0) :
    ∀ i j : Fin 4, f283Mask[tileIndex i j] = true → tileRhsAt env A B X Y i j = 0 := by
  intro i j hm
  fin_cases i <;> fin_cases j <;> simp [f283Mask, tileIndex] at hm ⊢
  all_goals exact tileRhsAt_zero_col23_or_row3 env A B X Y _ _ (by decide) hA hB hx hy

theorem ordFinal_maskzero (env : Environment K) (A B X Y : Word 16)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → A[k].eval env = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → B[k].eval env = 0) :
    ∀ i j : Fin 4, ordFinalMask[tileIndex i j] = true → tileRhsAt env A B X Y i j = 0 := by
  intro i j hm
  fin_cases i <;> fin_cases j <;> simp [ordFinalMask, tileIndex] at hm ⊢
  all_goals exact tileRhsAt_zero_row3 env A B X Y _ hA hB

end GF2BatchTileTree
