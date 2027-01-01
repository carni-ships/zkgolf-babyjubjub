import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

/-!
# Top-bit arithmetic for the two truncated subtractions

Both relation-checker refinements replace an `n`-bit `subWord` by an `(n-1)`-bit
`subWord` whose low difference is exact, and reconstruct the dropped top bit as
the affine expression `1 + carry + topBit`.  This file proves the corresponding
natural-number identities independently of the circuit wiring.
-/

namespace OptOrderWindow7BTruncRelation3

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core

/-- Value of the affine top-bit expression `1 + x + y` for two bits. -/
theorem bit_three_val (x y : K) :
    (1 + x + y).val = if x.val = y.val then 1 else 0 := by
  rcases f2_cases x with rfl | rfl <;> rcases f2_cases y with rfl | rfl <;> decide

theorem expr_three_val (env : Environment K) (x y : Wire) :
    ((1 + x + y).eval env).val =
      if (x.eval env).val = (y.eval env).val then 1 else 0 := by
  simpa only [Expression.eval] using bit_three_val (x.eval env) (y.eval env)

/-- Reconstructing a `378`-bit difference from a `377`-bit subtraction of
`a` and `b`, with `a < 2^377`, `b = bLow + 2^377 * bTop`. -/
theorem lhs_top_arith
    (aLow bLow diff cLow bTop t : ℕ)
    (_haLt : aLow < 2^377) (_hbLt : bLow < 2^377) (_hdLt : diff < 2^377)
    (hc : cLow < 2) (hbt : bTop < 2)
    (ht : t = if cLow = bTop then 1 else 0)
    (hlow : aLow + 2^377 = diff + bLow + 2^377 * cLow) :
    aLow + 2^378 = (diff + 2^377 * t) + (bLow + 2^377 * bTop) +
      2^378 * (if bTop = 0 ∧ cLow = 1 then 1 else 0) := by
  rcases (by omega : cLow = 0 ∨ cLow = 1) with rfl | rfl <;>
    rcases (by omega : bTop = 0 ∨ bTop = 1) with rfl | rfl <;>
    simp only [ht] <;> norm_num <;> omega

/-- Reconstructing a `127`-bit difference from a `126`-bit subtraction of
`a < 2^126` and `b = bLow + 2^126 * bTop`, with the free top bit
`h = (1 + cLow + bTop)`. -/
theorem rhs_top_arith
    (a bLow diff cLow bTop h : ℕ)
    (_haLt : a < 2^126) (_hbLt : bLow < 2^126) (_hdLt : diff < 2^126)
    (hc : cLow < 2) (hbt : bTop < 2)
    (hh : h = if cLow = bTop then 1 else 0)
    (hreach : bTop = 1 → cLow = 1)
    (hlow : a + 2^126 = diff + bLow + 2^126 * cLow) :
    a + 2^127 = (diff + 2^126 * h) + (bLow + 2^126 * bTop) + 2^127 * (1 - h) ∧
    diff + 2^126 * h * (2^252 - 1) =
      (diff + 2^126 * h) + 2^127 * (h * (2^251 - 1)) := by
  constructor
  · rcases (by omega : cLow = 0 ∨ cLow = 1) with rfl | rfl <;>
      rcases (by omega : bTop = 0 ∨ bTop = 1) with rfl | rfl <;>
      simp only [hh] <;> norm_num <;> omega
  · have h127 : 2^127 = 2 * 2^126 := by
      rw [show 127 = 126 + 1 by omega, pow_add]; ring
    have h252 : 2^252 = 2 * 2^251 := by
      rw [show 252 = 251 + 1 by omega, pow_add]; ring
    rw [h127, h252]
    ring

end OptOrderWindow7BTruncRelation3
