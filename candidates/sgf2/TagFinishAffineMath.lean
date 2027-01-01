import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Mathlib.Tactic.LinearCombination

namespace Solution.BabyJubJubScalarMulGF2.Short
open GF2Core

private theorem affine_line_bit (x a b t : K) :
    x + a = t * (a + b) ↔ (t = 0 ∧ x = a) ∨ (t = 1 ∧ x = b) := by
  rcases f2_cases x with rfl | rfl <;>
  rcases f2_cases a with rfl | rfl <;>
  rcases f2_cases b with rfl | rfl <;>
  rcases f2_cases t with rfl | rfl <;> decide

/-- A line over GF(2) has exactly its two endpoints, even for arbitrary witnesses. -/
theorem affine_line_iff {ι : Type} (p : ι) (x a b : ι → K) (hp : a p ≠ b p) :
    (∀ i, i ≠ p → x i + a i = (x p + a p) * (a i + b i)) ↔ x = a ∨ x = b := by
  classical
  have pivot : x p + a p = (x p + a p) * (a p + b p) := by
    rcases f2_cases (x p) with hx | hx <;>
    rcases f2_cases (a p) with ha | ha <;>
    rcases f2_cases (b p) with hb | hb <;>
    simp_all
  constructor
  · intro h
    rcases f2_cases (x p + a p) with ht | ht
    · left
      funext i
      have hi := if hpi : i = p then hpi ▸ pivot else h i hpi
      exact ((affine_line_bit _ _ _ _).mp hi).resolve_right (by simp [ht]) |>.2
    · right
      funext i
      have hi := if hpi : i = p then hpi ▸ pivot else h i hpi
      exact ((affine_line_bit _ _ _ _).mp hi).resolve_left (by simp [ht]) |>.2
  · rintro (hx | hx) i hi
    · rw [hx]; simp [f2_add_self]
    · rw [hx]
      have ht : b p + a p = 1 := by
        rcases f2_cases (a p) with ha | ha <;>
        rcases f2_cases (b p) with hb | hb <;>
        simp_all
      rw [ht, one_mul, add_comm]

private def ca : ℕ := 16844677244244390442524007062882072103043144410301043074654172183949743209193
private def cb : ℕ := 5207167245944361550688922101840675726116230069291695210849463345244271118934

private def constantBit (n : ℕ) (i : Fin 254) : K := if n.testBit i.val then 1 else 0

/-- The concrete tag constants differ at the pivot bit. -/
theorem tag_constants_pivot : constantBit ca 0 ≠ constantBit cb 0 := by decide

/-- The proposed 253 equations accept exactly the two concrete tag bit vectors. -/
theorem tag_affine_line_iff (x : Fin 254 → K) :
    (∀ i, i ≠ 0 → x i + constantBit ca i =
      (x 0 + constantBit ca 0) * (constantBit ca i + constantBit cb i)) ↔
      x = constantBit ca ∨ x = constantBit cb :=
  affine_line_iff 0 x (constantBit ca) (constantBit cb) tag_constants_pivot
end Solution.BabyJubJubScalarMulGF2.Short
