import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.Rectangle33Bounds
import Solution.BabyJubJubScalarMulGF2.TriangleSymmetry

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

/-- The actual XOR triangle supplies a nonnegative square approximation error;
    its upper bound preserves the shared input bits of both rectangle axes. -/
theorem actualSquare33_interval (env : Environment K) (a : List Wire)
    (ha : a.length = 33) :
    let A := ∑ i ∈ Finset.range 33, (2:ℤ)^i * (((a.getD i 0).eval env).val : ℤ)
    let F := A - (bucketValue env (triangleBuckets a 33 42) : ℤ)
    0 ≤ (2:ℤ)^33*F - A*A ∧ 2*((2:ℤ)^33*F - A*A) ≤ 33*(2:ℤ)^33 := by
  dsimp only
  have hr := actualRectangle33_interval env a a ha ha
  dsimp only at hr
  have ht : (bucketValue env (rectangleBuckets a a 33 0 42) : ℤ) =
      2 * (bucketValue env (triangleBuckets a 33 42) : ℤ) := by
    exact_mod_cast rectangle_self_is_double_triangle env a 33 42
  rw [ht] at hr
  constructor <;> nlinarith
end GF2BatchTileTree.HighWindow
