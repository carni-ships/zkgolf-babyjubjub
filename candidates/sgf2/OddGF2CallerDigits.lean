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
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.ShortTable


section



namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Each lower recoder input is read directly from the supplied coefficient words. -/
theorem scalarDigits_caller_bits (a b : Word 126) (i : Fin 62) :
    (scalarDigits a b)[i.val]'(by simp [scalarDigits]) =
      (a[2*i.val+1]'(by omega), a[2*i.val+2]'(by omega),
       b[2*i.val]'(by omega), b[2*i.val+1]'(by omega)) := by
  simp only [scalarDigits, List.getElem_ofFn]

/-- The second coefficient's recoder pair is the caller's radix-four digit. -/
theorem scalarDigits_b_digit (e : Environment K) (a b : Word 126) (i : Fin 62) :
    (((scalarDigits a b)[i.val]'(by simp [scalarDigits])).2.2.1.eval e).val +
      2 * (((scalarDigits a b)[i.val]'(by simp [scalarDigits])).2.2.2.eval e).val =
      wordVal e b / 2^(2*i.val) % 4 := by
  rw [scalarDigits_caller_bits]
  simpa [Short.two_bits, Short.digit, Vector.getElem_ofFn, Nat.add_zero] using
    (Short.digit_val e b i.val (by omega))

/-- The odd-axis pair is the two-bit digit of the first coefficient after dropping its low bit. -/
theorem scalarDigits_a_digit (e : Environment K) (a b : Word 126) (i : Fin 62) :
    (((scalarDigits a b)[i.val]'(by simp [scalarDigits])).1.eval e).val +
      2 * (((scalarDigits a b)[i.val]'(by simp [scalarDigits])).2.1.eval e).val =
      wordVal e a / 2^(2*i.val+1) % 4 := by
  rw [scalarDigits_caller_bits]
  rw [← GF2Signed5Recode.wordVal_bit_at', ← GF2Signed5Recode.wordVal_bit_at']
  have hp : 2 * i.val + 2 = (2 * i.val + 1) + 1 := by omega
  have hd : wordVal e a / 2^(2*i.val+2) = wordVal e a / 2^(2*i.val+1) / 2 := by
    rw [hp, Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hd]
  omega

end GF2OddTransfer

end

section


namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Decompose the first coefficient around the omitted low bit and top bit. -/
theorem oddCoefficient_word_high_split (e : Environment K) (a : Word 126) :
    wordVal e a = (a[0].eval e).val +
      2 * ((wordVal e a / 2) % 2^124) + 2^125 * (a[125].eval e).val := by
  have h0 := GF2Signed5Recode.wordVal_bit_at' e a 0 (by omega)
  have h125 := GF2Signed5Recode.wordVal_bit_at' e a 125 (by omega)
  have hbound := wordVal_lt e a
  norm_num at h0 h125 hbound ⊢
  omega

/-- Decompose the second coefficient into its low 124 bits and two top bits. -/
theorem evenCoefficient_word_high_split (e : Environment K) (b : Word 126) :
    wordVal e b = wordVal e b % 2^124 +
      2^124 * (b[124].eval e).val + 2^125 * (b[125].eval e).val := by
  have h124 := GF2Signed5Recode.wordVal_bit_at' e b 124 (by omega)
  have h125 := GF2Signed5Recode.wordVal_bit_at' e b 125 (by omega)
  have hbound := wordVal_lt e b
  norm_num at h124 h125 hbound ⊢
  omega
end GF2OddTransfer

end
