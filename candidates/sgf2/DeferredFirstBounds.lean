import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.SelectedCore

namespace Solution.BabyJubJubScalarMulGF2.DeferredFirstBounds
open DeferredBounds
attribute [local irreducible] T Q firstBias

private theorem lower_num : 0 < firstBias - 2*Q*Q - 2*Q := by unfold firstBias Q; decide
private theorem upper_num : firstBias + 2*Q*Q + Q < Q*(2^256) := by unfold firstBias Q; decide
private theorem guard_lo : Q*(2^253) ≤ firstBias - 2*Q*Q - 2*Q := by unfold firstBias Q; decide
private theorem q_pos : 0 < Q := by unfold Q; decide

theorem honest_range (p y v yp old helper : ℤ)
    (hp : |p| ≤ Q*Q) (hy : |y| ≤ Q*Q+Q) (hv : 0 ≤ v ∧ v ≤ Q)
    (heq : p+yp-v-Q*old+firstBias = 0)
    (hraw : y = yp+Q*(helper-T)) :
    0 ≤ old+helper-T ∧ old+helper-T < 2^256 := by
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  constructor <;> nlinarith [lower_num, upper_num, q_pos]
theorem honest_guard_range (p y v yp old helper : ℤ)
    (hp : |p| ≤ Q*Q) (hy : |y| ≤ Q*Q+Q) (hv : 0 ≤ v ∧ v ≤ Q)
    (heq : p+yp-v-Q*old+firstBias = 0)
    (hraw : y = yp+Q*(helper-T)) :
    2^253 ≤ old+helper-T ∧ old+helper-T < 2^256 := by
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  have hkey : Q*(old+helper-T) = y - v + p + firstBias := by linarith
  constructor
  · have hlow : Q*(2^253) ≤ y - v + p + firstBias := by
      nlinarith [guard_lo, hv.1, hv.2, hy0, hp0]
    have hQpos : 0 < Q := q_pos
    have h1 : Q*(2^253) ≤ Q*(old+helper-T) := by linarith
    exact le_of_mul_le_mul_left h1 hQpos
  · have hhigh : y - v + p + firstBias < Q*(2^256) := by
      nlinarith [upper_num, hv.1, hy1, hp1]
    have hQpos : 0 < Q := q_pos
    have h1 : Q*(old+helper-T) < Q*(2^256) := by linarith
    exact lt_of_mul_lt_mul_left h1 (le_of_lt hQpos)

end Solution.BabyJubJubScalarMulGF2.DeferredFirstBounds
