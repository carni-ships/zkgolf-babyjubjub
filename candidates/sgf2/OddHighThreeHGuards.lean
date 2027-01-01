import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ThreeHRelationOnly

namespace GF2BatchTileTree
open Solution.BabyJubJubScalarMulGF2.Short

/-- Arithmetic half of the top-two-bit bound, for any low part and two binary digits. -/
theorem top_two_bits_threeH_arithmetic (lo a b : ℕ)
    (hlo : lo < 2^124) (ha : a < 2) (hb : b < 2) :
    (a = 0 ∨ b = 0) ↔ lo + 2^124 * a + 2^125 * b < threeH := by
  norm_num [threeH] at hlo ⊢
  omega

/-- The 3H denominator bound alone cannot justify the retained bit-125 guard. -/
theorem threeH_bound_does_not_imply_denominator_guard_bound :
    ∃ n : ℕ, n < threeH ∧ ¬ n < 2^125 := by
  refine ⟨2^125, ?_, ?_⟩ <;> norm_num [threeH]



end GF2BatchTileTree
