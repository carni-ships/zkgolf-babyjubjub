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
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep

namespace Solution.BabyJubJubScalarMulGF2.Short
open Specs.BabyJubJub
open GroupLaw MontCurve MontComplete WeierCurve

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem double_eq_zero_iff {P : Point} (hP : OnCurve P) :
    add P P = zero ↔ P.x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact add_self_ne_zero_of_x_ne_zero hP hx h
  · intro hx
    rcases onCurve_x_eq_zero hP hx with h | h
    · rw [h, zero_add]
    · rw [h, add_order2_self]

theorem double_x_zero_iff {P : Point} (hP : OnCurve P) :
    (add P P).x = 0 ↔ P.x = 0 ∨ P.y = 0 := by
  have heq := ((add_eq_iff hP hP).mp rfl).1
  have hden := (add_denom_ne_zero hP hP).1
  have htwo : (2 : Fq) ≠ 0 := by decide
  constructor
  · intro h
    rw [h, zero_mul] at heq
    have hm : P.x * P.y = 0 := by
      have : (2 : Fq) * (P.x * P.y) = 0 := by linear_combination -heq
      exact (mul_eq_zero.mp this).resolve_left htwo
    exact mul_eq_zero.mp hm
  · rintro (hx | hy)
    · rw [hx] at heq
      simp only [zero_mul, mul_zero, _root_.add_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_right (by simpa [hx] using hden)
    · rw [hy] at heq
      simp only [zero_mul, mul_zero, _root_.add_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_right (by simpa [hy] using hden)

theorem four_eq_zero_iff {P : Point} (hP : OnCurve P) :
    smul 4 P = zero ↔ P.x = 0 ∨ P.y = 0 := by
  have h2 : smul 2 P = add P P := by simp [smul, zero_add]
  rw [show 4 = 2 * 2 by decide, smul_mul hP, h2]
  rw [show smul 2 (add P P) = add (add P P) (add P P) by simp [smul, zero_add]]
  rw [double_eq_zero_iff (add_onCurve hP hP), double_x_zero_iff hP]

theorem four_weier_iff {P : Point} {w : MontRep} (hP : OnCurve P)
    (hw : WeierRepValid P w) :
    smul 4 P = zero ↔ w.isInf = true ∨ w.u = A3 ∨ w.u = A3 + 1 := by
  have hm : MontRepValid P ⟨w.u - A3, w.v, w.isInf⟩ := hw
  rw [four_eq_zero_iff hP]
  by_cases hz : P = zero
  · subst P
    have hi : w.isInf = true := (montRepValid_isInf_iff hm).2 rfl
    simp [zero, hi]
  by_cases ho : P = order2
  · subst P
    have h := hm
    simp only [MontRepValid, order2_ne_zero, if_false, if_pos rfl] at h
    have hu : w.u = A3 := sub_eq_zero.mp h.2.1
    simp [order2, hu]
  have hx : P.x ≠ 0 := by
    intro h
    rcases onCurve_x_eq_zero hP h with h | h
    · exact hz h
    · exact ho h
  have hy : P.y ≠ 1 := fun h => hz (onCurve_y_eq_one hP h)
  have h := hm
  simp only [MontRepValid, hz, ho, if_false] at h
  have hi : w.isInf = false := h.1
  have hu : w.u - A3 = (1 + P.y) / (1 - P.y) := h.2.1
  have hd : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hune : w.u ≠ A3 := by
    intro hw0
    have hm0 : (edToMont P).u = 0 := by rw [← h.2.1, hw0, sub_self]
    exact edToMont_u_ne_zero hP hy hx hm0
  have heq : w.u = A3 + 1 ↔ P.y = 0 := by
    constructor
    · intro h1
      rw [h1] at hu
      have hm : (1 : Fq) + P.y = 1 - P.y := by
        have := (eq_div_iff hd).mp (by simpa using hu)
        linear_combination -this
      have htwo : (2 : Fq) ≠ 0 := by decide
      have : (2 : Fq) * P.y = 0 := by linear_combination hm
      exact (mul_eq_zero.mp this).resolve_left htwo
    · intro h0
      rw [h0] at hu
      have : w.u - A3 = 1 := by simpa using hu
      linear_combination this
  simp [hx, hi, hune, heq]

end Solution.BabyJubJubScalarMulGF2.Short
