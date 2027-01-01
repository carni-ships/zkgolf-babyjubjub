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
import Solution.BabyJubJubScalarMulGF2.OddGF2TopInclusiveFold
import Solution.BabyJubJubScalarMulGF2.OddGF2WordLowFold

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Replace low-fold inputs in the top-inclusive identities with whole words. -/
theorem word_row_arithmetic (e : Environment K) (a b : Word 126)
    (rows : List (Fin 8 × Wire)) (top : ℕ) (overflow : Wire)
    (ho : 1 + oddInput e (scalarDigits a b) + (4 : ℤ)^62 * (2 * ((a[125].eval e).val : ℤ)) =
      rowOdd e rows + (4 : ℤ)^62 * (1 + 2 * ((top % 2 : ℕ) : ℤ)))
    (he : evenInput e (scalarDigits a b) + (4 : ℤ)^62 *
      (((b[124].eval e).val : ℤ) + 2 * ((b[125].eval e).val : ℤ)) =
      rowEven e rows + (4 : ℤ)^62 * (((top / 2 : ℕ) : ℤ) + 4 * ((overflow.eval e).val : ℤ))) :
    1 + ((wordVal e a : ℕ) : ℤ) = ((a[0].eval e).val : ℤ) +
      rowOdd e rows + (4 : ℤ)^62 * (1 + 2 * ((top % 2 : ℕ) : ℤ)) ∧
    ((wordVal e b : ℕ) : ℤ) = rowEven e rows + (4 : ℤ)^62 *
      (((top / 2 : ℕ) : ℤ) + 4 * ((overflow.eval e).val : ℤ)) := by
  obtain ⟨ha, hb⟩ := scalarDigits_words e a b
  constructor
  · calc
      1 + ((wordVal e a : ℕ) : ℤ) = ((a[0].eval e).val : ℤ) +
          (1 + oddInput e (scalarDigits a b) + (4 : ℤ)^62 * (2 * ((a[125].eval e).val : ℤ))) := by rw [ha]; ring
      _ = _ := by rw [ho]; ring
  · rw [hb, he]
end GF2OddTransfer
