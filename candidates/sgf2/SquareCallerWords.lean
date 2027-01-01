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
import Solution.BabyJubJubScalarMulGF2.QuotientCertificates
import Solution.BabyJubJubScalarMulGF2.SquareCircuitBridge
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep


section



namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps

/-- The high-window inputs are existing wires, with a zero extension for the quotient. -/
def squareXLow (x : Word 254) : Word 221 := sliceWord 0 221 x
def squareXHigh (x : Word 254) : Word 33 := sliceWord 221 33 x
def squareKLow (x : Word 255) : Word 221 := sliceWord 0 221 x
def squareKHigh (x : Word 255) : Word 35 := sliceWord 221 35 x

theorem squareX_split (x : Word 254) : squareXLow x ++ squareXHigh x = x := by
  ext i hi
  by_cases h : i < 221
  · simp only [Vector.getElem_append_left h, squareXLow, sliceWord, Vector.getElem_ofFn,
      Nat.zero_add, dif_pos (show i < 254 by omega)]
  · simp only [Vector.getElem_append_right (show i < 221 + 33 from hi) (by omega : 221 ≤ i),
      squareXHigh, sliceWord, Vector.getElem_ofFn,
      dif_pos (show 221 + (i - 221) < 254 by omega), Nat.add_sub_of_le (by omega : 221 ≤ i)]
    simp only [dif_pos (show i < 254 by omega)]

theorem squareK_split (x : Word 255) : squareKLow x ++ squareKHigh x = x ++ constWord 1 0 := by
  ext i hi
  by_cases h : i < 221
  · simp only [Vector.getElem_append_left h, squareKLow, sliceWord, Vector.getElem_ofFn,
      Nat.zero_add, dif_pos (show i < 255 by omega), Vector.getElem_append_left (show i < 255 by omega)]
  · by_cases hk : i < 255
    · simp only [Vector.getElem_append_right (show i < 221 + 35 from hi) (by omega : 221 ≤ i),
        squareKHigh, sliceWord, Vector.getElem_ofFn,
        dif_pos (show 221 + (i - 221) < 255 by omega), Nat.add_sub_of_le (by omega : 221 ≤ i),
        Vector.getElem_append_left hk]
      simp only [dif_pos hk]
    · simp only [Vector.getElem_append_right (show i < 221 + 35 from hi) (by omega : 221 ≤ i),
        squareKHigh, sliceWord, Vector.getElem_ofFn,
        dif_neg (show ¬ 221 + (i - 221) < 255 by omega),
        Vector.getElem_append_right (show i < 255 + 1 from hi) (by omega : 255 ≤ i), constWord]
      simp [constBit]

theorem squareK_val (env : Environment K) (x : Word 255) :
    wordVal env (squareKLow x ++ squareKHigh x) = wordVal env x := by
  rw [squareK_split, wordVal_append, wordVal_constWord, Nat.zero_mod]
  simp
end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Specs.BabyJubJub (q)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] wordVal



theorem word254_bound (env : Environment K) (x : Word 254) :
    0 ≤ (wordVal env x : ℤ) ∧ (wordVal env x : ℤ) < certT := by
  constructor
  · exact Nat.cast_nonneg _
  · have h := wordVal_lt env x
    change (wordVal env x : ℤ) < (2 : ℤ)^254
    exact_mod_cast h




end GF2BatchTileTree.HighWindow

end
