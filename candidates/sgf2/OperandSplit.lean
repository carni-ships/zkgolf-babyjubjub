import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.WordSplit

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

theorem highValue_word (env : Environment K) {n : Nat} (w : Word n) :
    highValue env w.toList n = (wordVal env w : ℤ) := by
  rw [wordVal_list, intRangeSum]
  rfl

/-- The retained high wires and the discarded low wires exactly reconstruct
    the original operand, and both pieces satisfy their bit-width bounds. -/
theorem operand_split (env : Environment K) {lo hi : Nat}
    (low : Word lo) (high : Word hi) :
    (wordVal env (low ++ high) : ℤ) =
      highValue env high.toList hi * (2:ℤ)^lo + wordVal env low ∧
    0 ≤ (wordVal env low : ℤ) ∧ (wordVal env low : ℤ) < (2:ℤ)^lo ∧
    0 ≤ highValue env high.toList hi ∧ highValue env high.toList hi < (2:ℤ)^hi := by
  rw [highValue_word, wordVal_append]
  have hl := wordVal_lt env low
  have hh := wordVal_lt env high
  constructor
  · push_cast
    ring
  · constructor
    · exact Nat.cast_nonneg _
    constructor
    · exact_mod_cast hl
    constructor
    · exact Nat.cast_nonneg _
    · exact_mod_cast hh

/-- A difference of two low pieces remains bounded by one radix. -/
theorem low_difference_bound (env : Environment K) {lo : Nat}
    (x y : Word lo) :
    -(2:ℤ)^lo ≤ (wordVal env x : ℤ) - wordVal env y ∧
      (wordVal env x : ℤ) - wordVal env y ≤ (2:ℤ)^lo := by
  have hx := wordVal_lt env x
  have hy := wordVal_lt env y
  have hx' : (wordVal env x : ℤ) < (2:ℤ)^lo := by exact_mod_cast hx
  have hy' : (wordVal env y : ℤ) < (2:ℤ)^lo := by exact_mod_cast hy
  have h0x : 0 ≤ (wordVal env x : ℤ) := Nat.cast_nonneg _
  have h0y : 0 ≤ (wordVal env y : ℤ) := Nat.cast_nonneg _
  constructor <;> omega

attribute [local irreducible] highValue






end GF2BatchTileTree.HighWindow
