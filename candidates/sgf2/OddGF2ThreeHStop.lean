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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ReduceMath

/-! Two extra ordinary Euclidean steps after the existing reduction. -/
namespace Solution.BabyJubJubScalarMulGF2.Short

def threeH : ℕ := 3 * 2^124

def advanceThreeH (x : Pair) : Pair :=
  if threeH ≤ x.v then
    ⟨x.v, x.u % x.v, x.b, x.a + x.u / x.v * x.b, !x.neg⟩
  else x

structure ValidThreeH (k : ℕ) (x : Pair) : Prop where
  bound : x.u ≤ Specs.BabyJubJub.order
  large : threeH ≤ x.u
  lt : x.v < x.u
  pos : 0 < x.b
  mono : x.a ≤ x.b
  det : x.u * x.b + x.v * x.a = Specs.BabyJubJub.order
  rel : Relation k x

theorem Valid.toThreeH {k : ℕ} {x : Pair} (h : Valid k x) : ValidThreeH k x := by
  exact ⟨h.bound, (show threeH ≤ limit by decide).trans h.large,
    h.lt, h.pos, h.mono, h.det, h.rel⟩

private theorem relation_three_advance {k : ℕ} {x : Pair} (h : Relation k x)
    (hv : threeH ≤ x.v) : Relation k (advanceThreeH x) := by
  obtain ⟨A, B, h⟩ := h
  refine ⟨B, A + x.u / x.v * B, ?_⟩
  have hd : x.v * (x.u / x.v) + x.u % x.v = x.u := Nat.div_add_mod x.u x.v
  cases e : x.neg <;> simp [advanceThreeH,hv,e] at h ⊢
  · refine ⟨h.2, ?_⟩
    calc
      _ = x.u % x.v + k * x.a + (x.u / x.v) * (k * x.b) := by ring
      _ = _ := by rw [h.2]; linear_combination hd + h.1
  · refine ⟨h.2, ?_⟩
    calc
      _ = k * x.a + (x.u / x.v) * (k * x.b) := by ring
      _ = _ := by rw [h.1]; linear_combination -hd + (x.u / x.v) * h.2

theorem ValidThreeH.advance {k : ℕ} {x : Pair} (h : ValidThreeH k x) :
    ValidThreeH k (advanceThreeH x) := by
  by_cases hv : threeH ≤ x.v
  · have hp : 0 < x.v := lt_of_lt_of_le (by decide : 0 < threeH) hv
    have hq := Nat.div_pos h.lt.le hp
    have hb : x.b ≤ x.u / x.v * x.b := by simpa using Nat.mul_le_mul_right x.b hq
    have hd : x.v * (x.u / x.v) + x.u % x.v = x.u := Nat.div_add_mod x.u x.v
    have hr := relation_three_advance h.rel hv
    simp only [advanceThreeH,if_pos hv] at hr ⊢
    refine ⟨h.lt.le.trans h.bound, hv, Nat.mod_lt x.u hp, ?_, ?_, ?_, hr⟩
    · exact lt_of_lt_of_le h.pos (hb.trans (Nat.le_add_left _ _))
    · exact hb.trans (Nat.le_add_left _ _)
    · calc
        _ = (x.v * (x.u / x.v) + x.u % x.v) * x.b + x.v * x.a := by ring
        _ = _ := by rw [hd,h.det]
  · simpa [advanceThreeH,hv] using h

private theorem second_remainder_small {a b t : ℕ}
    (ht : 0 < t) (ha : a < 2 * t) (hb : t ≤ b) (hba : b < a) :
    a % b < t := by
  have hp : 0 < b := lt_of_lt_of_le ht hb
  have hq : 1 ≤ a / b := Nat.div_pos hba.le hp
  have hm : b ≤ b * (a / b) := by simpa using Nat.mul_le_mul_left b hq
  have hd := Nat.div_add_mod a b
  omega

theorem two_extra_small {x : Pair} (hv : x.v < limit) :
    (advanceThreeH (advanceThreeH x)).v < threeH := by
  by_cases h : threeH ≤ x.v
  · have hp : 0 < x.v := lt_of_lt_of_le (by decide : 0 < threeH) h
    have hr := Nat.mod_lt x.u hp
    by_cases hh : threeH ≤ x.u % x.v
    · have hmod : x.v % (x.u % x.v) < threeH :=
        second_remainder_small (by decide) (by dsimp [limit, threeH] at hv ⊢; omega) hh hr
      simpa [advanceThreeH, h, hh] using hmod
    · simpa [advanceThreeH, h, hh] using (Nat.lt_of_not_ge hh)
  · simpa [advanceThreeH, h] using (Nat.lt_of_not_ge h)

def resultThreeH (k : ℕ) : Pair :=
  advanceThreeH (advanceThreeH (result k))

theorem resultThreeH_valid (k : ℕ) : ValidThreeH k (resultThreeH k) :=
  (result_valid k).toThreeH.advance.advance

theorem resultThreeH_small (k : ℕ) : (resultThreeH k).v < threeH :=
  two_extra_small (result_small k)

theorem ValidThreeH.denominator {k : ℕ} {x : Pair} (h : ValidThreeH k x) :
    x.b < threeH := by
  have hb : threeH * x.b ≤ Specs.BabyJubJub.order :=
    (Nat.mul_le_mul_right _ h.large).trans ((Nat.le_add_right _ _).trans h.det.le)
  norm_num [threeH, Specs.BabyJubJub.order] at hb ⊢
  omega

theorem resultThreeH_denominator (k : ℕ) : (resultThreeH k).b < threeH :=
  (resultThreeH_valid k).denominator

theorem resultThreeH_has_odd_axis (k : ℕ) :
    (resultThreeH k).v % 2 = 1 ∨ (resultThreeH k).b % 2 = 1 := by
  have hv := Nat.mod_lt (resultThreeH k).v (by decide : 0 < 2)
  have hb := Nat.mod_lt (resultThreeH k).b (by decide : 0 < 2)
  by_contra hn
  push_neg at hn
  have hv0 : (resultThreeH k).v % 2 = 0 := by omega
  have hb0 : (resultThreeH k).b % 2 = 0 := by omega
  have hdiv : 2 ∣ (resultThreeH k).u * (resultThreeH k).b +
      (resultThreeH k).v * (resultThreeH k).a :=
    dvd_add (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hb0) _)
      (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hv0) _)
  rw [(resultThreeH_valid k).det] at hdiv
  exact (by decide : ¬ 2 ∣ Specs.BabyJubJub.order) hdiv

theorem resultThreeH_eq (k : ℕ) :
    k * (resultThreeH k).b + (resultThreeH k).v * sign (resultThreeH k) =
    Specs.BabyJubJub.order * quotient k (resultThreeH k) +
      (resultThreeH k).v * (1 - sign (resultThreeH k)) := by
  obtain ⟨A,B,h⟩ := (resultThreeH_valid k).rel
  have hv : (resultThreeH k).v < Specs.BabyJubJub.order :=
    (resultThreeH_valid k).lt.trans_le (resultThreeH_valid k).bound
  have hp : 0 < Specs.BabyJubJub.order := by decide
  cases e : (resultThreeH k).neg <;> simp [e,sign,quotient,numerator] at h ⊢
  · rw [h.2, Nat.mul_add_div hp, Nat.div_eq_of_lt hv, Nat.add_zero]
  · rw [add_comm _ (resultThreeH k).v,h.2, Nat.mul_div_cancel_left _ hp]

end Solution.BabyJubJubScalarMulGF2.Short
