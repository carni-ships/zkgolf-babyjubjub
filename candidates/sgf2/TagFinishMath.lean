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
import Solution.BabyJubJubScalarMulGF2.ShortTorsionMath

namespace Solution.BabyJubJubScalarMulGF2.Short
open Specs.BabyJubJub
open GroupLaw MontCurve MontComplete WeierCurve
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def y8 : Fq := 17061719626832259898845741003733890968968767993363194771977168648564009544074
private theorem y8_ne : y8 ≠ 0 := by decide
private theorem y8_root : d * y8 ^ 4 - 2 * a * y8 ^ 2 + a = 0 := by decide

private theorem twice_eq_order2_iff {P : Point} (hP : OnCurve P) :
    add P P = order2 ↔ P.y = 0 := by
  constructor
  · intro h
    have hx : P.x = 0 ∨ P.y = 0 := (double_x_zero_iff hP).mp (by rw [h]; rfl)
    rcases hx with hx | hy
    · rcases onCurve_x_eq_zero hP hx with hz | ho
      · rw [hz, zero_add] at h
        exact False.elim (order2_ne_zero h.symm)
      · rw [ho, add_order2_self] at h
        exact False.elim (order2_ne_zero h.symm)
    · exact hy
  · intro hy
    apply (add_eq_iff hP hP).mpr
    unfold OnCurve at hP
    simp [hy] at hP
    simp only [order2, hy, mul_zero, zero_mul, add_zero, sub_zero, neg_mul, one_mul,
      zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true] at *
    constructor <;> simp_all
    linear_combination -hP

private theorem four_order2_iff {P : Point} (hP : OnCurve P) :
    smul 4 P = order2 ↔ (add P P).y = 0 := by
  have h2 : smul 2 P = add P P := by simp [smul, zero_add]
  rw [show 4 = 2 * 2 by decide, smul_mul hP, h2]
  rw [show smul 2 (add P P) = add (add P P) (add P P) by simp [smul, zero_add]]
  exact twice_eq_order2_iff (add_onCurve hP hP)

private theorem doubled_y_zero_iff {P : Point} (hP : OnCurve P) :
    (add P P).y = 0 ↔ P.y ^ 2 = a * P.x ^ 2 := by
  have heq := ((add_eq_iff hP hP).mp rfl).2
  have hden := (add_denom_ne_zero hP hP).2
  constructor
  · intro h
    rw [h, zero_mul] at heq
    linear_combination -heq
  · intro h
    have hzero : (add P P).y * (1 - d * P.x * P.x * P.y * P.y) = 0 := by
      rw [heq]; linear_combination h
    exact (mul_eq_zero.mp hzero).resolve_right hden

private theorem y8_classify {P : Point} (hP : OnCurve P) :
    (add P P).y = 0 ↔ P.y = y8 ∨ P.y = -y8 := by
  rw [doubled_y_zero_iff hP]
  constructor
  · intro he
    have hc := hP
    unfold OnCurve at hc
    have hz : (P.y ^ 2 - y8 ^ 2) * (d * y8 ^ 2 * P.y ^ 2 - a) = 0 := by
      have hr := y8_root
      linear_combination -y8 ^ 2 * a * hc - y8 ^ 2 * (a - d * P.y ^ 2) * he - P.y ^ 2 * hr
    rcases mul_eq_zero.mp hz with hz | hz
    · have hz' : (P.y - y8) * (P.y + y8) = 0 := by linear_combination hz
      rcases mul_eq_zero.mp hz' with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    · exfalso
      obtain ⟨r, hr⟩ := a_isSquare
      have hy : P.y ≠ 0 := by
        intro hy
        rw [hy] at hz
        have : a = 0 := by simpa using hz
        exact (by decide : a ≠ 0) this
      apply d_not_isSquare
      refine ⟨r / (y8 * P.y), ?_⟩
      have hden : y8 * P.y ≠ 0 := mul_ne_zero y8_ne hy
      field_simp [y8_ne, hy]
      linear_combination hz + hr
  · rintro (hy | hy) <;> rw [hy]
    all_goals
      have hc := hP
      unfold OnCurve at hc
      rw [hy] at hc
      have hr := y8_root
      have hn : a - d * y8 ^ 2 ≠ 0 := by decide
      have hm : (a - d * y8 ^ 2) * (y8 ^ 2 - a * P.x ^ 2) = 0 := by
        linear_combination -hr - a * hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hn)

private def x8a : Fq := 16844677244244390442524007062882072103043144410301043074654172183949743209193
private def x8b : Fq := 5207167245944361550688922101840675726116230069291695210849463345244271118934

theorem tagFinishMath_iff {P : Point} {w : MontRep} (hP : OnCurve P)
    (hw : WeierRepValid P w) (hi : w.isInf = false) (hv : w.v ≠ 0) :
    smul 4 P = order2 ↔ w.u = x8a ∨ w.u = x8b := by
  have hm := weierRepValid_iff.mp hw
  have hz : P ≠ zero := by
    intro hp
    have := (montRepValid_isInf_iff hm).mpr hp
    simp [hi] at this
  have ho : P ≠ order2 := by
    intro hp
    apply hv
    exact (montRepValid_v_eq_zero_iff hP hm hi).mpr hp
  have hy : P.y ≠ 1 := fun h => hz (onCurve_y_eq_one hP h)
  have hden : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hu : w.u - A3 = (1 + P.y) / (1 - P.y) := by
    simp [MontRepValid, hz, ho, edToMont] at hm
    exact hm.2.1
  have hp := (eq_div_iff hden).mp hu
  have ha : (x8a - A3) * (1 - y8) = 1 + y8 := by decide
  have hb : (x8b - A3) * (1 - -y8) = 1 + -y8 := by decide
  rw [four_order2_iff hP, y8_classify hP]
  constructor
  · rintro (h | h)
    · left
      have hn : 1 - y8 ≠ 0 := by decide
      have he : (w.u - x8a) * (1 - y8) = 0 := by
        rw [h] at hp
        linear_combination hp - ha
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
    · right
      have hn : 1 - -y8 ≠ 0 := by decide
      have he : (w.u - x8b) * (1 - -y8) = 0 := by
        rw [h] at hp
        linear_combination hp - hb
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)
  · rintro (h | h)
    · left
      have hn : x8a - A3 + 1 ≠ 0 := by decide
      have he : (x8a - A3 + 1) * (P.y - y8) = 0 := by
        rw [h] at hp
        linear_combination ha - hp
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
    · right
      have hn : x8b - A3 + 1 ≠ 0 := by decide
      have he : (x8b - A3 + 1) * (P.y - -y8) = 0 := by
        rw [h] at hp
        linear_combination hb - hp
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)

end Solution.BabyJubJubScalarMulGF2.Short
