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
import Solution.BabyJubJubScalarMulGF2.OddGF2RadixFold


section


namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem scalarDigits_low_slices (e : Environment K) (a b : Word 126) :
    oddInput e (scalarDigits a b) = 2 * (((wordVal e a / 2) % 2^124 : ℕ) : ℤ) ∧
    evenInput e (scalarDigits a b) = ((wordVal e b % 2^124 : ℕ) : ℤ) := by
  have ha := radixFour_fold (oddDigitsNat e (scalarDigits a b)) (wordVal e a / 2) (by
    intro i hi
    have hi' : i < 62 := by simpa [oddDigitsNat, scalarDigits] using hi
    have hd := scalarDigits_a_digit e a b ⟨i, hi'⟩
    simp only [oddDigitsNat, List.getElem_map]
    rw [Nat.div_div_eq_div_mul]
    have hp : (4 : ℕ)^i = 2^(2*i) := by rw [Nat.pow_mul]
    rw [hp]
    simpa [Nat.pow_succ, Nat.mul_comm] using hd)
  have hb := radixFour_fold (evenDigitsNat e (scalarDigits a b)) (wordVal e b) (by
    intro i hi
    have hi' : i < 62 := by simpa [evenDigitsNat, scalarDigits] using hi
    have hd := scalarDigits_b_digit e a b ⟨i, hi'⟩
    simp only [evenDigitsNat, List.getElem_map]
    simpa [Nat.pow_mul] using hd)
  have hl₁ : (oddDigitsNat e (scalarDigits a b)).length = 62 := by simp only [oddDigitsNat, List.length_map, scalarDigits, List.length_ofFn]
  have hl₂ : (evenDigitsNat e (scalarDigits a b)).length = 62 := by simp only [evenDigitsNat, List.length_map, scalarDigits, List.length_ofFn]
  rw [hl₁] at ha
  rw [hl₂] at hb
  have hp : (4 : ℕ)^62 = 2^124 := by norm_num
  rw [hp] at ha hb
  constructor
  · rw [oddInput_fold, ha]
  · rw [evenInput_fold, hb]
end GF2OddTransfer

end

section


namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The low digit folds and explicit high bits reconstruct both supplied words. -/
theorem scalarDigits_words (e : Environment K) (a b : Word 126) :
    ((wordVal e a : ℕ) : ℤ) = ((a[0].eval e).val : ℤ) +
      oddInput e (scalarDigits a b) + (4 : ℤ)^62 * (2 * ((a[125].eval e).val : ℤ)) ∧
    ((wordVal e b : ℕ) : ℤ) = evenInput e (scalarDigits a b) + (4 : ℤ)^62 *
      (((b[124].eval e).val : ℤ) + 2 * ((b[125].eval e).val : ℤ)) := by
  obtain ⟨ha, hb⟩ := scalarDigits_low_slices e a b
  have h1 := oddCoefficient_word_high_split e a
  have h2 := evenCoefficient_word_high_split e b
  have h1z : ((wordVal e a : ℕ) : ℤ) = ((a[0].eval e).val : ℤ) +
      2 * (((wordVal e a / 2) % 2^124 : ℕ) : ℤ) + 2^125 * ((a[125].eval e).val : ℤ) := by exact_mod_cast h1
  have h2z : ((wordVal e b : ℕ) : ℤ) = ((wordVal e b % 2^124 : ℕ) : ℤ) +
      2^124 * ((b[124].eval e).val : ℤ) + 2^125 * ((b[125].eval e).val : ℤ) := by exact_mod_cast h2
  simp only [Nat.cast_ofNat] at h1z h2z
  have hp : (4 : ℤ)^62 = 2^124 := by norm_num
  have hp2 : (2 : ℤ)^125 = 2 * 2^124 := by norm_num
  rw [hp2] at h1z h2z
  rw [ha, hb, hp]
  constructor
  · convert h1z using 1 <;> ring
  · convert h2z using 1 <;> ring
end GF2OddTransfer

end
