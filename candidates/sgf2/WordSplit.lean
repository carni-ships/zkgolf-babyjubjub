import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.QuotientBridge

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

/-- A word is represented by exactly the weighted list of its wires. -/
theorem wordVal_list (env : Environment K) {n : Nat} (w : Word n) :
    (wordVal env w : Int) =
      ((List.range n).map fun i => (2:Int)^i *
        (((w.toList.getD i 0).eval env).val : Int)).sum := by
  rw [wordVal_eq_sum, intRangeSum]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp [h, mul_comm]

/-- Actual low/high quotient words satisfy the split required by the
    signed-digit interval; no witness independence is assumed. -/
theorem splitWord_quotient_interval (env : Environment K)
    {lo hi : Nat} (low : Word lo) (high : Word hi) (h c d : Nat)
    (hlen : hi = h+c)
    (ha : (h = 34 ∧ (d = 1 ∨ d = 2) ∧ hi ≤ 37) ∨
      (h = 33 ∧ d = 1 ∧ hi ≤ 35)) :
    certLower h c d * (2:Int)^lo ≤
      (2:Int)^lo * certT *
        ((bucketValue env (quotientBuckets high.toList h d 42 true) : Int) -
         (bucketValue env (quotientBuckets high.toList h d 42 false) : Int)) -
        d*certQ*(wordVal env (low ++ high) : Int) ∧
    (2:Int)^lo * certT *
        ((bucketValue env (quotientBuckets high.toList h d 42 true) : Int) -
         (bucketValue env (quotientBuckets high.toList h d 42 false) : Int)) -
        d*certQ*(wordVal env (low ++ high) : Int) ≤
      certUpper h c d * (2:Int)^lo := by
  subst hi
  apply active_quotientBuckets_interval env high.toList h c d ((2:Int)^lo)
    (wordVal env low) (wordVal env (low ++ high))
  · simp
  · simpa using ha
  · positivity
  · constructor
    · exact Nat.cast_nonneg _
    · have hl := wordVal_lt env low
      exact_mod_cast (Nat.le_of_lt hl)
  · rw [wordVal_append, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, wordVal_list env high]
    ring

end GF2BatchTileTree.HighWindow
