import Challenge.Specs.BabyJubJub
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

/-!
# Complete Affine Montgomery Representation for BabyJubJub

Provides a total representation `MontRep` (`u, v : Fq`, `isInf : Bool`) for every
`OnCurve P` point on BabyJubJub (including `O = (0, 1)` and the unique order-2 point `(0, -1)`):
- `P = (0, 1)`  ↔ `isInf = true`
- `P = (0, -1)` ↔ `isInf = false ∧ u = 0 ∧ v = 0`
- otherwise     ↔ `isInf = false ∧ u = (edToMont P).u ∧ v = (edToMont P).v`

Proves exact correspondence of `montDblComplete_spec` and `montAddComplete_spec` with
`Specs.BabyJubJub.add` for ALL `OnCurve P Q` with zero exceptions.
-/

namespace Solution.BabyJubJubScalarMulGF2.MontComplete

open Specs.BabyJubJub
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve

set_option maxRecDepth 4000

/-- Complete affine Montgomery representation of a BabyJubJub point. -/
structure MontRep where
  u : Fq
  v : Fq
  isInf : Bool
  deriving DecidableEq

/-- The unique order-2 point `(0, -1)` on BabyJubJub. -/
def order2 : Point := ⟨0, -1⟩

theorem order2_onCurve : OnCurve order2 := by
  unfold OnCurve order2
  ring

private theorem eq_zero_of_sq_eq_zero' {x : Fq} (h : x ^ 2 = 0) : x = 0 :=
  mul_self_eq_zero.mp (by rwa [← sq])

theorem onCurve_y_eq_one {P : Point} (hP : OnCurve P) (hy : P.y = 1) : P = zero := by
  cases P with | mk px py =>
  simp only at hy
  subst hy
  unfold OnCurve at hP
  have h1 : (a - d) * px ^ 2 = 0 := by linear_combination hP
  have had : (a - d : Fq) ≠ 0 := by decide
  have hx2 : px ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left had
  have hx0 : px = 0 := eq_zero_of_sq_eq_zero' hx2
  subst hx0
  rfl

theorem onCurve_x_eq_zero {P : Point} (hP : OnCurve P) (hx : P.x = 0) :
    P = zero ∨ P = order2 := by
  cases P with | mk px py =>
  simp only at hx
  subst hx
  unfold OnCurve at hP
  have h1 : (py - 1) * (py + 1) = 0 := by linear_combination hP
  rcases mul_eq_zero.mp h1 with h | h
  · left
    have : py = 1 := sub_eq_zero.mp h
    subst this; rfl
  · right
    have : py = -1 := eq_neg_of_add_eq_zero_left h
    subst this; rfl

theorem onCurve_y_eq_neg_one {P : Point} (hP : OnCurve P) (hy : P.y = -1) : P = order2 := by
  cases P with | mk px py =>
  simp only at hy
  subst hy
  unfold OnCurve at hP
  have h1 : (a - d) * px ^ 2 = 0 := by linear_combination hP
  have had : (a - d : Fq) ≠ 0 := by decide
  have hx2 : px ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left had
  have hx0 : px = 0 := eq_zero_of_sq_eq_zero' hx2
  subst hx0
  rfl

theorem edToMont_u_ne_zero {P : Point} (hP : OnCurve P) (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    (edToMont P).u ≠ 0 := by
  unfold edToMont
  have h1y : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have h1py : (1 : Fq) + P.y ≠ 0 := by
    intro h
    have hpy : P.y = -1 := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h)
    have hord := onCurve_y_eq_neg_one hP hpy
    exact hx (by rw [hord]; rfl)
  exact div_ne_zero h1py h1y

/-- Validity relation between an Edwards point `P` and its `MontRep`. -/
def MontRepValid (P : Point) (m : MontRep) : Prop :=
  if P = zero then m.isInf = true
  else if P = order2 then m.isInf = false ∧ m.u = 0 ∧ m.v = 0
  else m.isInf = false ∧ m.u = (edToMont P).u ∧ m.v = (edToMont P).v

theorem montRepValid_zero (u v : Fq) : MontRepValid zero ⟨u, v, true⟩ := by
  simp [MontRepValid]

theorem order2_ne_zero : order2 ≠ zero := by
  intro h
  have hy : (-1 : Fq) = 1 := congrArg Point.y h
  have h2 : (2 : Fq) ≠ 0 := by decide
  apply h2; linear_combination -hy

theorem montRepValid_order2 : MontRepValid order2 ⟨0, 0, false⟩ := by
  simp [MontRepValid, order2_ne_zero]

theorem montRepValid_regular {P : Point} (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    MontRepValid P ⟨(edToMont P).u, (edToMont P).v, false⟩ := by
  have hz : P ≠ zero := fun h => hy (by rw [h]; rfl)
  have ho : P ≠ order2 := fun h => hx (by rw [h]; rfl)
  simp [MontRepValid, hz, ho]

theorem montRepValid_isInf_iff {P : Point} {m : MontRep} (hm : MontRepValid P m) :
    m.isInf = true ↔ P = zero := by
  unfold MontRepValid at hm
  split_ifs at hm with hz ho
  · exact ⟨fun _ => hz, fun _ => hm⟩
  · exact ⟨fun h => absurd (hm.1.symm.trans h) (by decide), fun h => absurd h hz⟩
  · exact ⟨fun h => absurd (hm.1.symm.trans h) (by decide), fun h => absurd h hz⟩

theorem montRepValid_onMont {P : Point} {m : MontRep} (hP : OnCurve P)
    (hm : MontRepValid P m) (hinf : m.isInf = false) :
    OnMont ⟨m.u, m.v⟩ := by
  unfold MontRepValid at hm
  split_ifs at hm with hz ho
  · exact absurd (hm.symm.trans hinf) (by decide)
  · rcases hm with ⟨_, hu, hv⟩
    unfold OnMont; rw [hu, hv]; ring
  · rcases hm with ⟨_, hu, hv⟩
    have hy : P.y ≠ 1 := fun h => hz (onCurve_y_eq_one hP h)
    have hx : P.x ≠ 0 := fun h => by
      rcases onCurve_x_eq_zero hP h with rfl | rfl
      · exact hz rfl
      · exact ho rfl
    have hM := edToMont_onMont hP hy hx
    unfold OnMont at hM ⊢
    rw [hu, hv]; exact hM

theorem montRepValid_v_eq_zero_iff {P : Point} {m : MontRep} (hP : OnCurve P)
    (hm : MontRepValid P m) (hinf : m.isInf = false) :
    m.v = 0 ↔ P = order2 := by
  unfold MontRepValid at hm
  split_ifs at hm with hz ho
  · exact absurd (hm.symm.trans hinf) (by decide)
  · exact ⟨fun _ => ho, fun _ => hm.2.2⟩
  · rcases hm with ⟨_, _, hv⟩
    have hy : P.y ≠ 1 := fun h => hz (onCurve_y_eq_one hP h)
    have hx : P.x ≠ 0 := fun h => by
      rcases onCurve_x_eq_zero hP h with rfl | rfl
      · exact hz rfl
      · exact ho rfl
    have hvne := edToMont_v_ne_zero hP hy hx
    exact ⟨fun h => absurd (hv.symm.trans h) hvne, fun h => absurd h ho⟩

theorem montRepValid_u_eq_zero_iff {P : Point} {m : MontRep} (hP : OnCurve P)
    (hm : MontRepValid P m) (hinf : m.isInf = false) :
    m.u = 0 ↔ P = order2 := by
  unfold MontRepValid at hm
  split_ifs at hm with hz ho
  · exact absurd (hm.symm.trans hinf) (by decide)
  · exact ⟨fun _ => ho, fun _ => hm.2.1⟩
  · rcases hm with ⟨_, hu, _⟩
    have hy : P.y ≠ 1 := fun h => hz (onCurve_y_eq_one hP h)
    have hx : P.x ≠ 0 := fun h => by
      rcases onCurve_x_eq_zero hP h with rfl | rfl
      · exact hz rfl
      · exact ho rfl
    have hune := edToMont_u_ne_zero hP hy hx
    exact ⟨fun h => absurd (hu.symm.trans h) hune, fun h => absurd h ho⟩

theorem montRepValid_u_add_one_ne_zero {P : Point} {m : MontRep} (hP : OnCurve P)
    (hm : MontRepValid P m) (hinf : m.isInf = false) :
    m.u + 1 ≠ 0 := by
  unfold MontRepValid at hm
  split_ifs at hm with hz ho
  · exact absurd (hm.symm.trans hinf) (by decide)
  · rw [hm.2.1]; simp
  · rw [hm.2.1]
    exact edToMont_u_add_one_ne_zero (fun h => hz (onCurve_y_eq_one hP h))

/-! ## Input / Output Conversion Specs -/

theorem edToMont_circuit_spec {P : Point} (hP : OnCurve P) {u v : Fq}
    (hu : (if P.y = 1 then (1 : Fq) else 1 - P.y) * u = 1 + P.y)
    (hv : (if P.x = 0 then (1 : Fq) else P.x) * v = u) :
    MontRepValid P ⟨u, v, decide (P.y = 1)⟩ := by
  by_cases hy : P.y = 1
  · have hz : P = zero := onCurve_y_eq_one hP hy
    subst hz
    simp [MontRepValid, zero]
  · have hinf : decide (P.y = 1) = false := decide_eq_false hy
    have h1y : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    simp only [hy, ↓reduceIte] at hu
    have hu_eq : u = (1 + P.y) / (1 - P.y) := eq_div_of_mul_eq h1y (by rw [mul_comm]; exact hu)
    by_cases hx : P.x = 0
    · have ho : P = order2 := (onCurve_x_eq_zero hP hx).resolve_left (fun h => hy (by rw [h]; rfl))
      subst ho
      simp only [order2, ↓reduceIte, one_mul] at hu_eq hv
      have hu0 : u = 0 := by rw [hu_eq]; ring
      have hv0 : v = 0 := by rw [hv, hu0]
      rw [hinf, hu0, hv0]
      exact montRepValid_order2
    · simp only [hx, ↓reduceIte] at hv
      have hv_eq : v = (1 + P.y) / ((1 - P.y) * P.x) := by
        have h1 : v = u / P.x := eq_div_of_mul_eq hx (by rw [mul_comm]; exact hv)
        rw [h1, hu_eq, div_div]
      rw [hinf]
      have hreg := montRepValid_regular hy hx
      unfold edToMont at hreg
      rw [hu_eq, hv_eq]
      exact hreg

theorem montToEd_circuit_spec {P : Point} {m : MontRep} (hP : OnCurve P)
    (hm : MontRepValid P m) {xRaw yRaw : Fq}
    (hx : (if m.isInf = true ∨ m.v = 0 then (1 : Fq) else m.v) * xRaw = m.u)
    (hy : (if m.isInf = true then (1 : Fq) else m.u + 1) * yRaw = m.u - 1) :
    (if m.isInf = true then (0 : Fq) else xRaw) = P.x ∧
    (if m.isInf = true then (1 : Fq) else yRaw) = P.y := by
  by_cases hinf : m.isInf = true
  · have hz : P = zero := (montRepValid_isInf_iff hm).mp hinf
    subst hz
    simp [hinf, zero]
  · have hinfF : m.isInf = false := Bool.eq_false_iff.mpr hinf
    simp only [hinfF, Bool.false_eq_true, ↓reduceIte, false_or] at hx hy ⊢
    by_cases hv0 : m.v = 0
    · have ho : P = order2 := (montRepValid_v_eq_zero_iff hP hm hinfF).mp hv0
      have hu0 : m.u = 0 := (montRepValid_u_eq_zero_iff hP hm hinfF).mpr ho
      simp only [hv0, ↓reduceIte, one_mul, hu0] at hx hy
      rw [ho]
      refine ⟨hx, ?_⟩
      simpa [order2] using hy
    · simp only [hv0, ↓reduceIte] at hx
      have hz : P ≠ zero := fun h => hinf ((montRepValid_isInf_iff hm).mpr h)
      have ho : P ≠ order2 := fun h => hv0 ((montRepValid_v_eq_zero_iff hP hm hinfF).mpr h)
      have hPy : P.y ≠ 1 := fun h => hz (onCurve_y_eq_one hP h)
      have hPx : P.x ≠ 0 := fun h => by
        rcases onCurve_x_eq_zero hP h with rfl | rfl
        · exact hz rfl
        · exact ho rfl
      have hmu : m.u = (edToMont P).u := by
        unfold MontRepValid at hm; simp [hz, ho] at hm; exact hm.2.1
      have hmv : m.v = (edToMont P).v := by
        unfold MontRepValid at hm; simp [hz, ho] at hm; exact hm.2.2
      have hu1 : m.u + 1 ≠ 0 := montRepValid_u_add_one_ne_zero hP hm hinfF
      have hx_eq : xRaw = m.u / m.v := eq_div_of_mul_eq hv0 (by rw [mul_comm]; exact hx)
      have hy_eq : yRaw = (m.u - 1) / (m.u + 1) := eq_div_of_mul_eq hu1 (by rw [mul_comm]; exact hy)
      have hback := montToEd_edToMont hP hPy hPx
      rw [hx_eq, hy_eq, hmu, hmv]
      exact ⟨congrArg Point.x hback, congrArg Point.y hback⟩

/-! ## Complete Affine Montgomery Doubling -/

theorem add_order2_self : add order2 order2 = zero := by
  rw [add_eq_iff order2_onCurve order2_onCurve]
  unfold order2 zero
  constructor <;> ring

theorem add_order2_left {P : Point} (hP : OnCurve P) :
    add order2 P = ⟨-P.x, -P.y⟩ := by
  rw [add_eq_iff order2_onCurve hP]
  unfold order2
  constructor <;> ring

theorem add_order2_right {P : Point} (hP : OnCurve P) :
    add P order2 = ⟨-P.x, -P.y⟩ := by
  rw [add_comm]; exact add_order2_left hP

theorem edToMont_neg_xy {P : Point} (hP : OnCurve P) (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    edToMont ⟨-P.x, -P.y⟩ = ⟨1 / (edToMont P).u, -(edToMont P).v / (edToMont P).u ^ 2⟩ := by
  have h1y : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hu : (edToMont P).u ≠ 0 := edToMont_u_ne_zero hP hy hx
  have h1py : (1 : Fq) + P.y ≠ 0 := by
    intro h; apply hu; unfold edToMont; simp [h]
  unfold edToMont at *
  simp only [MontPoint.mk.injEq] at *
  constructor
  · field_simp [h1y, h1py]
    ring
  · field_simp [h1y, h1py, hx]
    ring

theorem add_self_ne_zero_of_x_ne_zero {P : Point} (hP : OnCurve P) (hx : P.x ≠ 0) :
    add P P ≠ zero := by
  intro h
  have h1 := (add_eq_iff hP hP).mp h
  unfold zero at h1
  have hx0 : 2 * P.x * P.y = 0 := by linear_combination -h1.1
  have h2 : (2 : Fq) ≠ 0 := by decide
  have hpy : P.y = 0 := by
    have hxy : P.x * P.y = 0 := by
      have : 2 * (P.x * P.y) = 0 := by linear_combination hx0
      exact (mul_eq_zero.mp this).resolve_left h2
    exact (mul_eq_zero.mp hxy).resolve_left hx
  have hy1 : (1 : Fq) = -a * P.x ^ 2 := by
    have := h1.2
    rw [hpy] at this
    linear_combination this
  unfold OnCurve at hP
  rw [hpy] at hP
  have : (0 : Fq) = 2 := by linear_combination -hy1 + hP
  exact h2 this.symm

/-- Pure algebraic doubling correspondence for regular points `P` (`P.y ≠ 1 ∧ P.x ≠ 0`). -/
theorem montDbl_regular {P : Point} (hP : OnCurve P) (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    let u := (edToMont P).u
    let v := (edToMont P).v
    let lam := (3 * u ^ 2 + 2 * A_mont * u + 1) / (2 * v)
    let u3 := lam ^ 2 - A_mont - 2 * u
    let v3 := lam * (u - u3) - v
    MontRepValid (add P P) ⟨u3, v3, false⟩ := by
  intro u v lam u3 v3
  have hM : OnMont ⟨u, v⟩ := edToMont_onMont hP hy hx
  have hv : v ≠ 0 := edToMont_v_ne_zero hP hy hx
  have hu1 : u + 1 ≠ 0 := edToMont_u_add_one_ne_zero hy
  have h2 : (2 : Fq) ≠ 0 := by decide
  have h2v : 2 * v ≠ 0 := mul_ne_zero h2 hv
  have hPeq : P = montToEd ⟨u, v⟩ := (montToEd_edToMont hP hy hx).symm
  have hPx_eq : P.x = u / v := by rw [hPeq]; rfl
  have hPy_eq : P.y = (u - 1) / (u + 1) := by rw [hPeq]; rfl
  have hadd := (add_eq_iff hP hP).mp rfl
  have ha : a = (168700 : Fq) := rfl
  have hd : d = (168696 : Fq) := rfl
  rw [ha, hd] at hadd
  unfold OnMont A_mont at hM
  have hR_ne_zero : add P P ≠ zero := add_self_ne_zero_of_x_ne_zero hP hx
  have hRy_ne1 : (add P P).y ≠ 1 := fun h => hR_ne_zero (onCurve_y_eq_one (add_onCurve hP hP) h)
  -- Check if add P P = order2 (i.e., P.y = 0, u = 1)
  by_cases hord : add P P = order2
  · have hRx0 : (add P P).x = 0 := by rw [hord]; rfl
    have h1 := hadd.1
    rw [hRx0, zero_mul] at h1
    have hxy0 : 2 * P.x * P.y = 0 := by linear_combination -h1
    have hPy0 : P.y = 0 := by
      have : 2 * (P.x * P.y) = 0 := by linear_combination hxy0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)).resolve_left hx
    have hu_eq1 : u = 1 := by
      show (1 + P.y) / (1 - P.y) = 1
      rw [hPy0]; norm_num
    have hv2 : v ^ 2 = A_mont + 2 := by
      unfold A_mont; rw [hu_eq1] at hM; linear_combination hM
    have hlam_eq : lam = v := by
      show (3 * u ^ 2 + 2 * A_mont * u + 1) / (2 * v) = v
      rw [hu_eq1, div_eq_iff h2v]
      linear_combination -2 * hv2
    have hu3_eq : u3 = 0 := by
      show lam ^ 2 - A_mont - 2 * u = 0
      rw [hlam_eq, hu_eq1, hv2]; ring
    have hv3_eq : v3 = 0 := by
      show lam * (u - u3) - v = 0
      rw [hlam_eq, hu_eq1, hu3_eq]; ring
    rw [hord, hu3_eq, hv3_eq]
    exact montRepValid_order2
  · have hRx_ne0 : (add P P).x ≠ 0 := fun h => by
      rcases onCurve_x_eq_zero (add_onCurve hP hP) h with h0 | ho
      · exact hR_ne_zero h0
      · exact hord ho
    set D_plus : Fq := v ^ 2 * (u + 1) ^ 2 + 168696 * u ^ 2 * (u - 1) ^ 2
    set D_minus : Fq := v ^ 2 * (u + 1) ^ 2 - 168696 * u ^ 2 * (u - 1) ^ 2
    set N_x : Fq := 2 * u * v * (u + 1) * (u - 1)
    set N_y : Fq := v ^ 2 * (u - 1) ^ 2 - 168700 * u ^ 2 * (u + 1) ^ 2
    have hRx_poly : (add P P).x * D_plus = N_x := by
      have h1 := hadd.1
      rw [hPx_eq, hPy_eq] at h1
      have hmul := congrArg (· * (v ^ 2 * (u + 1) ^ 2)) h1
      have hL : (add P P).x * (1 + 168696 * (u / v) * (u / v) * ((u - 1) / (u + 1)) * ((u - 1) / (u + 1))) *
          (v ^ 2 * (u + 1) ^ 2) = (add P P).x * D_plus := by
        dsimp only [D_plus]; field_simp [hv, hu1]
      have hR : (u / v * ((u - 1) / (u + 1)) + (u - 1) / (u + 1) * (u / v)) *
          (v ^ 2 * (u + 1) ^ 2) = N_x := by
        dsimp only [N_x]; field_simp [hv, hu1]; ring
      rw [hL, hR] at hmul; exact hmul
    have hRy_poly : (add P P).y * D_minus = N_y := by
      have h2' := hadd.2
      rw [hPx_eq, hPy_eq] at h2'
      have hmul := congrArg (· * (v ^ 2 * (u + 1) ^ 2)) h2'
      have hL : (add P P).y * (1 - 168696 * (u / v) * (u / v) * ((u - 1) / (u + 1)) * ((u - 1) / (u + 1))) *
          (v ^ 2 * (u + 1) ^ 2) = (add P P).y * D_minus := by
        dsimp only [D_minus]; field_simp [hv, hu1]
      have hR : ((u - 1) / (u + 1) * ((u - 1) / (u + 1)) - 168700 * (u / v) * (u / v)) *
          (v ^ 2 * (u + 1) ^ 2) = N_y := by
        dsimp only [N_y]; field_simp [hv, hu1]
      rw [hL, hR] at hmul; exact hmul
    have hden := add_denom_ne_zero hP hP
    have hD_plus_ne : D_plus ≠ 0 := by
      intro hz; apply hden.1
      rw [hd, hPx_eq, hPy_eq]
      have h := congrArg (· / (v ^ 2 * (u + 1) ^ 2)) hz
      have hL : D_plus / (v ^ 2 * (u + 1) ^ 2) =
          1 + 168696 * (u / v) * (u / v) * ((u - 1) / (u + 1)) * ((u - 1) / (u + 1)) := by
        dsimp only [D_plus]; field_simp [hv, hu1]
      rw [hL, zero_div] at h; exact h
    have hD_minus_ne : D_minus ≠ 0 := by
      intro hz; apply hden.2
      rw [hd, hPx_eq, hPy_eq]
      have h := congrArg (· / (v ^ 2 * (u + 1) ^ 2)) hz
      have hL : D_minus / (v ^ 2 * (u + 1) ^ 2) =
          1 - 168696 * (u / v) * (u / v) * ((u - 1) / (u + 1)) * ((u - 1) / (u + 1)) := by
        dsimp only [D_minus]; field_simp [hv, hu1]
      rw [hL, zero_div] at h; exact h
    have hDmNy_ne : D_minus - N_y ≠ 0 := by
      intro hz; apply hRy_ne1
      have : (add P P).y * D_minus = 1 * D_minus := by rw [hRy_poly, one_mul]; linear_combination -hz
      exact mul_right_cancel₀ hD_minus_ne this
    have hNx_ne : N_x ≠ 0 := by
      intro hz; apply hRx_ne0
      have : (add P P).x * D_plus = 0 := by rw [hRx_poly, hz]
      exact (mul_eq_zero.mp this).resolve_right hD_plus_ne
    have h4v2 : (4 : Fq) * v ^ 2 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 2 hv)
    have hu3_simp : u3 = (u ^ 2 - 1) ^ 2 / (4 * v ^ 2) := by
      show ((3 * u ^ 2 + 2 * A_mont * u + 1) / (2 * v)) ^ 2 - A_mont - 2 * u =
        (u ^ 2 - 1) ^ 2 / (4 * v ^ 2)
      unfold A_mont
      rw [div_pow, eq_div_iff h4v2]
      have h2v_sq : (2 * v) ^ 2 = 4 * v ^ 2 := by ring
      rw [h2v_sq, sub_mul, sub_mul, div_mul_cancel₀ _ h4v2]
      linear_combination -(4 * 168698 + 8 * u) * hM
    have hu3 : u3 = (edToMont (add P P)).u := by
      have h1Ry : (1 : Fq) - (add P P).y ≠ 0 := sub_ne_zero.mpr (Ne.symm hRy_ne1)
      have hu_frac : (edToMont (add P P)).u = (D_minus + N_y) / (D_minus - N_y) := by
        show (1 + (add P P).y) / (1 - (add P P).y) = (D_minus + N_y) / (D_minus - N_y)
        rw [div_eq_div_iff h1Ry hDmNy_ne]
        linear_combination 2 * hRy_poly
      rw [hu_frac, hu3_simp, div_eq_div_iff h4v2 hDmNy_ne]
      dsimp only [D_minus, N_y]
      linear_combination (-4 * u ^ 5 + 8 * u ^ 3 - 8 * u ^ 2 * v ^ 2 - 4 * u - 8 * v ^ 2) * hM
    have hv3 : v3 = (edToMont (add P P)).v := by
      have hv_eq : (edToMont (add P P)).v = (edToMont (add P P)).u / (add P P).x := by
        unfold edToMont; rw [div_div]
      rw [hv_eq, ← hu3]
      have hrx_eq : (add P P).x = N_x / D_plus := (eq_div_iff hD_plus_ne).mpr hRx_poly
      rw [hrx_eq, div_div_eq_mul_div, eq_div_iff hNx_ne]
      show (lam * (u - u3) - v) * N_x = u3 * D_plus
      rw [hu3_simp]
      dsimp only [lam, N_x, D_plus]
      unfold A_mont
      have h8v3 : (8 : Fq) * v ^ 3 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero 3 hv)
      apply mul_right_cancel₀ h8v3
      have hL : ((3 * u ^ 2 + 2 * 168698 * u + 1) / (2 * v) * (u - (u ^ 2 - 1) ^ 2 / (4 * v ^ 2)) - v) *
          (2 * u * v * (u + 1) * (u - 1)) * (8 * v ^ 3) =
          ((3 * u ^ 2 + 2 * 168698 * u + 1) * (4 * u * v ^ 2 - (u ^ 2 - 1) ^ 2) - 8 * v ^ 4) *
          (2 * u * v * (u + 1) * (u - 1)) := by
        have h1 : (2 * v) * (4 * v ^ 2) = 8 * v ^ 3 := by ring
        calc _ = (((3 * u ^ 2 + 2 * 168698 * u + 1) / (2 * v) * (u - (u ^ 2 - 1) ^ 2 / (4 * v ^ 2)) - v) * (8 * v ^ 3)) *
              (2 * u * v * (u + 1) * (u - 1)) := by ring
          _ = _ := by
            congr 1
            rw [sub_mul, ← h1, ← mul_assoc, mul_right_comm _ _ (2 * v), div_mul_cancel₀ _ h2v, mul_assoc, sub_mul, div_mul_cancel₀ _ h4v2]
            ring
      have hR : (u ^ 2 - 1) ^ 2 / (4 * v ^ 2) * (v ^ 2 * (u + 1) ^ 2 + 168696 * u ^ 2 * (u - 1) ^ 2) * (8 * v ^ 3) =
          2 * v * (u ^ 2 - 1) ^ 2 * (v ^ 2 * (u + 1) ^ 2 + 168696 * u ^ 2 * (u - 1) ^ 2) := by
        have h1 : (8 * v ^ 3 : Fq) = (4 * v ^ 2) * (2 * v) := by ring
        calc _ = ((u ^ 2 - 1) ^ 2 / (4 * v ^ 2) * (4 * v ^ 2)) * (2 * v) * (v ^ 2 * (u + 1) ^ 2 + 168696 * u ^ 2 * (u - 1) ^ 2) := by
              rw [h1]; ring
          _ = _ := by rw [div_mul_cancel₀ _ h4v2]; ring
      rw [hL, hR]
      linear_combination (6 * u ^ 6 * v - 4 * u ^ 5 * v - 14 * u ^ 4 * v - 16 * u ^ 3 * v ^ 3 +
        8 * u ^ 3 * v + 10 * u ^ 2 * v + 16 * u * v ^ 3 - 4 * u * v - 2 * v) * hM
    have hreg := montRepValid_regular hRy_ne1 hRx_ne0
    rw [hu3, hv3]
    exact hreg

/-- Complete doubling circuit spec: works for ALL `OnCurve P`. -/
theorem montDblComplete_spec {P : Point} {m : MontRep} (hP : OnCurve P)
    (hm : MontRepValid P m) {lam u3 v3 : Fq}
    (hlam : (if m.isInf = true ∨ m.v = 0 then (1 : Fq) else 2 * m.v) * lam =
      3 * m.u ^ 2 + 2 * A_mont * m.u + 1)
    (hu3 : u3 = lam ^ 2 - A_mont - 2 * m.u)
    (hv3 : v3 = lam * (m.u - u3) - m.v) :
    MontRepValid (add P P) ⟨u3, v3, decide (m.isInf = true ∨ m.v = 0)⟩ := by
  by_cases hinf : m.isInf = true ∨ m.v = 0
  · rw [decide_eq_true hinf]
    rcases hinf with h1 | h2
    · have hz : P = zero := (montRepValid_isInf_iff hm).mp h1
      subst hz; rw [GroupLaw.zero_add]; exact montRepValid_zero u3 v3
    · by_cases hi : m.isInf = true
      · have hz : P = zero := (montRepValid_isInf_iff hm).mp hi
        subst hz; rw [GroupLaw.zero_add]; exact montRepValid_zero u3 v3
      · have ho : P = order2 := (montRepValid_v_eq_zero_iff hP hm (Bool.eq_false_iff.mpr hi)).mp h2
        subst ho; rw [add_order2_self]; exact montRepValid_zero u3 v3
  · rw [decide_eq_false hinf]
    push Not at hinf
    rcases hinf with ⟨hinfF, hvne⟩
    have hinfEq : m.isInf = false := Bool.eq_false_iff.mpr hinfF
    have hz : P ≠ zero := fun h => hinfF ((montRepValid_isInf_iff hm).mpr h)
    have ho : P ≠ order2 := fun h => hvne ((montRepValid_v_eq_zero_iff hP hm hinfEq).mpr h)
    have hPy : P.y ≠ 1 := fun h => hz (onCurve_y_eq_one hP h)
    have hPx : P.x ≠ 0 := fun h => by
      rcases onCurve_x_eq_zero hP h with rfl | rfl
      · exact hz rfl
      · exact ho rfl
    have hmu : m.u = (edToMont P).u := by
      unfold MontRepValid at hm; simp [hz, ho] at hm; exact hm.2.1
    have hmv : m.v = (edToMont P).v := by
      unfold MontRepValid at hm; simp [hz, ho] at hm; exact hm.2.2
    have h2v : (2 : Fq) * m.v ≠ 0 := mul_ne_zero (by decide) hvne
    have hlam' : lam = (3 * m.u ^ 2 + 2 * A_mont * m.u + 1) / (2 * m.v) := by
      simp only [hinfF, Bool.false_eq_true, hvne, or_self, ↓reduceIte] at hlam
      exact eq_div_of_mul_eq h2v (by rw [mul_comm]; exact hlam)
    rw [hv3, hu3, hlam', hmu, hmv]
    exact montDbl_regular hP hPy hPx

/-! ## Complete Affine Montgomery Addition -/

/-- When two regular points have the same Montgomery `u`, either `P = Q` or `P = edNeg Q`. -/
theorem eq_or_edNeg_of_same_u {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (hPy : P.y ≠ 1) (hPx : P.x ≠ 0) (hQy : Q.y ≠ 1) (hQx : Q.x ≠ 0)
    (hu : (edToMont P).u = (edToMont Q).u) :
    P = Q ∨ Q = edNeg P := by
  have hMP := edToMont_onMont hP hPy hPx
  have hMQ := edToMont_onMont hQ hQy hQx
  unfold OnMont at hMP hMQ
  have hv2 : (edToMont P).v ^ 2 = (edToMont Q).v ^ 2 := by rw [hMP, hMQ, hu]
  have hfac : ((edToMont Q).v - (edToMont P).v) * ((edToMont Q).v + (edToMont P).v) = 0 := by
    linear_combination -hv2
  rcases mul_eq_zero.mp hfac with h | h
  · left
    have hv : (edToMont P).v = (edToMont Q).v := (sub_eq_zero.mp h).symm
    have hm : edToMont P = edToMont Q := by
      cases h1 : edToMont P; cases h2 : edToMont Q
      simp only [h1, h2] at hu hv
      congr
    rw [← montToEd_edToMont hP hPy hPx, ← montToEd_edToMont hQ hQy hQx, hm]
  · right
    have hv : (edToMont Q).v = -(edToMont P).v := eq_neg_of_add_eq_zero_left h
    have hm : edToMont Q = edToMont (edNeg P) := by
      rw [edToMont_edNeg]
      unfold montNeg
      cases h1 : edToMont P; cases h2 : edToMont Q
      simp only [h1, h2] at hu hv
      exact congrArg₂ MontPoint.mk hu.symm hv
    have hNegP : OnCurve (edNeg P) := edNeg_onCurve hP
    have hNegPy : (edNeg P).y ≠ 1 := hPy
    have hNegPx : (edNeg P).x ≠ 0 := neg_ne_zero.mpr hPx
    rw [← montToEd_edToMont hQ hQy hQx, ← montToEd_edToMont hNegP hNegPy hNegPx, hm]

/-- Complete unified addition circuit spec: works for ALL `OnCurve P Q`. -/
theorem montAddComplete_spec {P Q : Point} {mP mQ : MontRep}
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hmP : MontRepValid P mP) (hmQ : MontRepValid Q mQ)
    {lam u3 v3 : Fq}
    (hlam :
      let isNeg := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && (decide (mP.v ≠ mQ.v) || decide (mP.v = 0))
      let isDbl := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && decide (mP.v = mQ.v) && decide (mP.v ≠ 0)
      let num := if isDbl then 3 * mP.u ^ 2 + 2 * A_mont * mP.u + 1 else mQ.v - mP.v
      let den := if isDbl then 2 * mP.v else mQ.u - mP.u
      let denSafe := if mP.isInf || mQ.isInf || isNeg then (1 : Fq) else den
      denSafe * lam = num)
    (hu3 : u3 = lam ^ 2 - A_mont - mP.u - mQ.u)
    (hv3 : v3 = lam * (mP.u - u3) - mP.v) :
    let isNeg := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && (decide (mP.v ≠ mQ.v) || decide (mP.v = 0))
    let outInf := (mP.isInf && mQ.isInf) || isNeg
    let outU := if mP.isInf then mQ.u else if mQ.isInf then mP.u else u3
    let outV := if mP.isInf then mQ.v else if mQ.isInf then mP.v else v3
    MontRepValid (add P Q) ⟨outU, outV, outInf⟩ := by
  intro isNeg outInf outU outV
  -- Case 1: mP.isInf = true
  by_cases hPinf : mP.isInf = true
  · have hPz : P = zero := (montRepValid_isInf_iff hmP).mp hPinf
    subst hPz
    rw [GroupLaw.zero_add]
    have hNegF : isNeg = false := by simp [isNeg, hPinf]
    have hOutInf : outInf = mQ.isInf := by simp [outInf, hPinf, hNegF]
    have hOutU : outU = mQ.u := by simp [outU, hPinf]
    have hOutV : outV = mQ.v := by simp [outV, hPinf]
    rw [hOutU, hOutV, hOutInf]
    exact hmQ
  -- Case 2: mQ.isInf = true
  · have hPinfF : mP.isInf = false := Bool.eq_false_iff.mpr hPinf
    by_cases hQinf : mQ.isInf = true
    · have hQz : Q = zero := (montRepValid_isInf_iff hmQ).mp hQinf
      subst hQz
      rw [GroupLaw.add_zero]
      have hNegF : isNeg = false := by simp [isNeg, hQinf]
      have hOutInf : outInf = false := by simp [outInf, hPinfF, hNegF]
      have hOutU : outU = mP.u := by simp [outU, hPinfF, hQinf]
      have hOutV : outV = mP.v := by simp [outV, hPinfF, hQinf]
      rw [hOutU, hOutV, hOutInf, ← hPinfF]
      exact hmP
    -- Case 3: Both non-infinity
    · have hQinfF : mQ.isInf = false := Bool.eq_false_iff.mpr hQinf
      have hPz : P ≠ zero := fun h => hPinf ((montRepValid_isInf_iff hmP).mpr h)
      have hQz : Q ≠ zero := fun h => hQinf ((montRepValid_isInf_iff hmQ).mpr h)
      have hPy : P.y ≠ 1 := fun h => hPz (onCurve_y_eq_one hP h)
      have hQy : Q.y ≠ 1 := fun h => hQz (onCurve_y_eq_one hQ h)
      -- Subcase 3a: mP.u = mQ.u
      by_cases heqU : mP.u = mQ.u
      · by_cases hNegCase : mP.v ≠ mQ.v ∨ mP.v = 0
        · -- isNeg = true -> add P Q = zero
          have hNegT : isNeg = true := by
            rcases hNegCase with h | h <;> simp [isNeg, hPinfF, hQinfF, heqU, h]
          have hOutInf : outInf = true := by simp [outInf, hNegT]
          rw [hOutInf]
          have hSumZero : add P Q = zero := by
            by_cases hPv0 : mP.v = 0
            · have hPo : P = order2 := (montRepValid_v_eq_zero_iff hP hmP hPinfF).mp hPv0
              have hPu0 : mP.u = 0 := (montRepValid_u_eq_zero_iff hP hmP hPinfF).mpr hPo
              have hQu0 : mQ.u = 0 := heqU.symm.trans hPu0
              have hQo : Q = order2 := (montRepValid_u_eq_zero_iff hQ hmQ hQinfF).mp hQu0
              rw [hPo, hQo, add_order2_self]
            · have hPvne : mP.v ≠ mQ.v := hNegCase.resolve_right hPv0
              have hPo : P ≠ order2 := fun h => hPv0 ((montRepValid_v_eq_zero_iff hP hmP hPinfF).mpr h)
              have hPu0 : mP.u ≠ 0 := fun h => hPo ((montRepValid_u_eq_zero_iff hP hmP hPinfF).mp h)
              have hQo : Q ≠ order2 := fun h => hPu0 (heqU.trans ((montRepValid_u_eq_zero_iff hQ hmQ hQinfF).mpr h))
              have hPx : P.x ≠ 0 := fun h => by
                rcases onCurve_x_eq_zero hP h with rfl | rfl <;> contradiction
              have hQx : Q.x ≠ 0 := fun h => by
                rcases onCurve_x_eq_zero hQ h with rfl | rfl <;> contradiction
              have hPmu : mP.u = (edToMont P).u := by unfold MontRepValid at hmP; simp [hPz, hPo] at hmP; exact hmP.2.1
              have hPmv : mP.v = (edToMont P).v := by unfold MontRepValid at hmP; simp [hPz, hPo] at hmP; exact hmP.2.2
              have hQmu : mQ.u = (edToMont Q).u := by unfold MontRepValid at hmQ; simp [hQz, hQo] at hmQ; exact hmQ.2.1
              have hQmv : mQ.v = (edToMont Q).v := by unfold MontRepValid at hmQ; simp [hQz, hQo] at hmQ; exact hmQ.2.2
              rcases eq_or_edNeg_of_same_u hP hQ hPy hPx hQy hQx (hPmu.symm.trans (heqU.trans hQmu)) with rfl | rfl
              · exact absurd (hPmv.trans hQmv.symm) hPvne
              · exact add_edNeg hP
          rw [hSumZero]
          exact montRepValid_zero outU outV
        · -- isDbl = true -> P = Q regular, doubling formula!
          push Not at hNegCase
          rcases hNegCase with ⟨heqV, hPvne⟩
          have hPo : P ≠ order2 := fun h => hPvne ((montRepValid_v_eq_zero_iff hP hmP hPinfF).mpr h)
          have hPu0 : mP.u ≠ 0 := fun h => hPo ((montRepValid_u_eq_zero_iff hP hmP hPinfF).mp h)
          have hQo : Q ≠ order2 := fun h => hPu0 (heqU.trans ((montRepValid_u_eq_zero_iff hQ hmQ hQinfF).mpr h))
          have hPx : P.x ≠ 0 := fun h => by
            rcases onCurve_x_eq_zero hP h with rfl | rfl <;> contradiction
          have hQx : Q.x ≠ 0 := fun h => by
            rcases onCurve_x_eq_zero hQ h with rfl | rfl <;> contradiction
          have hPmu : mP.u = (edToMont P).u := by unfold MontRepValid at hmP; simp [hPz, hPo] at hmP; exact hmP.2.1
          have hPmv : mP.v = (edToMont P).v := by unfold MontRepValid at hmP; simp [hPz, hPo] at hmP; exact hmP.2.2
          have hQmu : mQ.u = (edToMont Q).u := by unfold MontRepValid at hmQ; simp [hQz, hQo] at hmQ; exact hmQ.2.1
          have hQmv : mQ.v = (edToMont Q).v := by unfold MontRepValid at hmQ; simp [hQz, hQo] at hmQ; exact hmQ.2.2
          have hPQ : P = Q := by
            have hM : edToMont P = edToMont Q := by
              cases h1 : edToMont P; cases h2 : edToMont Q
              simp only [h1, h2] at hPmu hPmv hQmu hQmv
              congr
              · exact hPmu.symm.trans (heqU.trans hQmu)
              · exact hPmv.symm.trans (heqV.trans hQmv)
            rw [← montToEd_edToMont hP hPy hPx, ← montToEd_edToMont hQ hQy hQx, hM]
          have hQvne : mQ.v ≠ 0 := heqV ▸ hPvne
          have hNegF : isNeg = false := by simp [isNeg, hPinfF, hQinfF, heqU, heqV, hQvne]
          have hOutInf : outInf = false := by simp [outInf, hPinfF, hNegF]
          have hOutU : outU = u3 := by simp [outU, hPinfF, hQinfF]
          have hOutV : outV = v3 := by simp [outV, hPinfF, hQinfF]
          rw [hOutU, hOutV, hOutInf, ← hPQ]
          have hDblT : (!mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && decide (mP.v = mQ.v) && decide (mP.v ≠ 0)) = true := by
            simp [hPinfF, hQinfF, heqU, heqV, hQvne]
          have hlamDbl : (2 * mP.v) * lam = 3 * mP.u ^ 2 + 2 * A_mont * mP.u + 1 := by
            dsimp only at hlam
            rw [hDblT] at hlam
            have h1 := hlam
            simp only [hPinfF, hQinfF, heqU, heqV, hQvne, Bool.not_false, Bool.false_or,
              decide_true, Bool.and_self, ne_eq, not_true_eq_false, decide_false,
              Bool.false_or, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1
            rwa [heqU, heqV]
          have h2v : (2 : Fq) * mP.v ≠ 0 := mul_ne_zero (by decide) hPvne
          have hlamEq : lam = (3 * mP.u ^ 2 + 2 * A_mont * mP.u + 1) / (2 * mP.v) :=
            eq_div_of_mul_eq h2v (by rw [mul_comm]; exact hlamDbl)
          have hu3Eq : u3 = lam ^ 2 - A_mont - 2 * mP.u := by rw [hu3, ← heqU]; ring
          rw [hv3, hu3Eq, hlamEq, hPmu, hPmv]
          exact montDbl_regular hP hPy hPx
      -- Subcase 3b: mP.u ≠ mQ.u
      · have hNegF : isNeg = false := by simp [isNeg, hPinfF, hQinfF, heqU]
        have hOutInf : outInf = false := by simp [outInf, hPinfF, hNegF]
        have hOutU : outU = u3 := by simp [outU, hPinfF, hQinfF]
        have hOutV : outV = v3 := by simp [outV, hPinfF, hQinfF]
        rw [hOutU, hOutV, hOutInf]
        have hDblF : (!mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && decide (mP.v = mQ.v) && decide (mP.v ≠ 0)) = false := by
          simp [heqU]
        have hlamAdd : (mQ.u - mP.u) * lam = mQ.v - mP.v := by
          dsimp only at hlam
          rw [hDblF] at hlam
          simpa [hPinfF, hQinfF, heqU] using hlam
        have hdu : mQ.u - mP.u ≠ 0 := sub_ne_zero.mpr (Ne.symm heqU)
        have hlamEq : lam = (mQ.v - mP.v) / (mQ.u - mP.u) :=
          eq_div_of_mul_eq hdu (by rw [mul_comm]; exact hlamAdd)
        -- Sub-subcase: P = order2 (mP.u = 0, mP.v = 0)
        by_cases hPo : P = order2
        · have hPu0 : mP.u = 0 := (montRepValid_u_eq_zero_iff hP hmP hPinfF).mpr hPo
          have hPv0 : mP.v = 0 := (montRepValid_v_eq_zero_iff hP hmP hPinfF).mpr hPo
          have hQu0 : mQ.u ≠ 0 := fun h => heqU (hPu0.trans h.symm)
          have hQo : Q ≠ order2 := fun h => hQu0 ((montRepValid_u_eq_zero_iff hQ hmQ hQinfF).mpr h)
          have hQx : Q.x ≠ 0 := fun h => by
            rcases onCurve_x_eq_zero hQ h with rfl | rfl <;> contradiction
          have hQmu : mQ.u = (edToMont Q).u := by unfold MontRepValid at hmQ; simp [hQz, hQo] at hmQ; exact hmQ.2.1
          have hQmv : mQ.v = (edToMont Q).v := by unfold MontRepValid at hmQ; simp [hQz, hQo] at hmQ; exact hmQ.2.2
          have hMQ := edToMont_onMont hQ hQy hQx
          unfold OnMont at hMQ
          have hlamQ : lam = mQ.v / mQ.u := by rw [hlamEq, hPu0, hPv0, sub_zero, sub_zero]
          have hu3Q : u3 = 1 / mQ.u := by
            rw [hu3, hlamQ, hPu0, hQmu, hQmv]
            have hQu_ne : (edToMont Q).u ≠ 0 := hQmu ▸ hQu0
            field_simp [hQu_ne]
            linear_combination hMQ
          have hv3Q : v3 = -mQ.v / mQ.u ^ 2 := by
            rw [hv3, hlamQ, hu3Q, hPu0, hPv0]
            field_simp [hQu0]; ring
          rw [hPo, add_order2_left hQ, hu3Q, hv3Q, hQmu, hQmv]
          have hNegQy : (-Q.y : Fq) ≠ 1 := by
            intro h
            have : Q.y = -1 := by linear_combination -h
            exact hQo (onCurve_y_eq_neg_one hQ this)
          have hNegQx : (-Q.x : Fq) ≠ 0 := neg_ne_zero.mpr hQx
          have hreg := montRepValid_regular (P := ⟨-Q.x, -Q.y⟩) hNegQy hNegQx
          rw [edToMont_neg_xy hQ hQy hQx] at hreg
          exact hreg
        -- Sub-subcase: Q = order2 (mQ.u = 0, mQ.v = 0)
        · by_cases hQo : Q = order2
          · have hQu0 : mQ.u = 0 := (montRepValid_u_eq_zero_iff hQ hmQ hQinfF).mpr hQo
            have hQv0 : mQ.v = 0 := (montRepValid_v_eq_zero_iff hQ hmQ hQinfF).mpr hQo
            have hPu0 : mP.u ≠ 0 := fun h => heqU (h.trans hQu0.symm)
            have hPx : P.x ≠ 0 := fun h => by
              rcases onCurve_x_eq_zero hP h with rfl | rfl <;> contradiction
            have hPmu : mP.u = (edToMont P).u := by unfold MontRepValid at hmP; simp [hPz, hPo] at hmP; exact hmP.2.1
            have hPmv : mP.v = (edToMont P).v := by unfold MontRepValid at hmP; simp [hPz, hPo] at hmP; exact hmP.2.2
            have hMP := edToMont_onMont hP hPy hPx
            unfold OnMont at hMP
            have hlamP : lam = mP.v / mP.u := by
              rw [hlamEq, hQu0, hQv0, zero_sub, zero_sub, neg_div_neg_eq]
            have hu3P : u3 = 1 / mP.u := by
              rw [hu3, hlamP, hQu0, hPmu, hPmv]
              have hPu_ne : (edToMont P).u ≠ 0 := hPmu ▸ hPu0
              field_simp [hPu_ne]
              linear_combination hMP
            have hv3P : v3 = -mP.v / mP.u ^ 2 := by
              rw [hv3, hlamP, hu3P]
              field_simp [hPu0]
              ring
            rw [hQo, add_order2_right hP, hu3P, hv3P, hPmu, hPmv]
            have hNegPy : (-P.y : Fq) ≠ 1 := by
              intro h
              have : P.y = -1 := by linear_combination -h
              exact hPo (onCurve_y_eq_neg_one hP this)
            have hNegPx : (-P.x : Fq) ≠ 0 := neg_ne_zero.mpr hPx
            have hreg := montRepValid_regular (P := ⟨-P.x, -P.y⟩) hNegPy hNegPx
            rw [edToMont_neg_xy hP hPy hPx] at hreg
            exact hreg
          -- Sub-subcase: Both P and Q regular, mP.u ≠ mQ.u
          · have hPx : P.x ≠ 0 := fun h => by
              rcases onCurve_x_eq_zero hP h with rfl | rfl <;> contradiction
            have hQx : Q.x ≠ 0 := fun h => by
              rcases onCurve_x_eq_zero hQ h with rfl | rfl <;> contradiction
            have hPmu : mP.u = (edToMont P).u := by unfold MontRepValid at hmP; simp [hPz, hPo] at hmP; exact hmP.2.1
            have hPmv : mP.v = (edToMont P).v := by unfold MontRepValid at hmP; simp [hPz, hPo] at hmP; exact hmP.2.2
            have hQmu : mQ.u = (edToMont Q).u := by unfold MontRepValid at hmQ; simp [hQz, hQo] at hmQ; exact hmQ.2.1
            have hQmv : mQ.v = (edToMont Q).v := by unfold MontRepValid at hmQ; simp [hQz, hQo] at hmQ; exact hmQ.2.2
            have hUneq : (edToMont P).u ≠ (edToMont Q).u := fun h => heqU (hPmu.trans (h.trans hQmu.symm))
            have hR_ne_zero : add P Q ≠ zero := by
              intro h
              have hQneg : Q = edNeg P := by
                calc Q = add zero Q := (GroupLaw.zero_add Q).symm
                  _ = add (add (edNeg P) P) Q := by rw [add_comm (edNeg P) P, add_edNeg hP]
                  _ = add (edNeg P) (add P Q) := add_assoc (edNeg_onCurve hP) hP hQ
                  _ = add (edNeg P) zero := by rw [h]
                  _ = edNeg P := GroupLaw.add_zero (edNeg P)
              apply hUneq
              rw [hQneg, edToMont_edNeg]; rfl
            have hRy_ne1 : (add P Q).y ≠ 1 := fun h => hR_ne_zero (onCurve_y_eq_one (add_onCurve hP hQ) h)
            by_cases hRo : add P Q = order2
            · -- Q = add order2 (edNeg P) = ⟨P.x, -P.y⟩
              have hQeq : Q = ⟨P.x, -P.y⟩ := by
                have h1 : Q = add (edNeg P) order2 := by
                  calc Q = add zero Q := (GroupLaw.zero_add Q).symm
                    _ = add (add (edNeg P) P) Q := by rw [add_comm (edNeg P) P, add_edNeg hP]
                    _ = add (edNeg P) (add P Q) := add_assoc (edNeg_onCurve hP) hP hQ
                    _ = add (edNeg P) order2 := by rw [hRo]
                rw [h1, add_order2_right (edNeg_onCurve hP)]
                unfold edNeg; simp
              have hQmont : edToMont Q = ⟨1 / (edToMont P).u, (edToMont P).v / (edToMont P).u ^ 2⟩ := by
                have h2 : Q = edNeg ⟨-P.x, -P.y⟩ := by rw [hQeq]; unfold edNeg; simp
                rw [h2, edToMont_edNeg, edToMont_neg_xy hP hPy hPx]
                unfold montNeg; simp [neg_div]
              have hPu_ne : (edToMont P).u ≠ 0 := edToMont_u_ne_zero hP hPy hPx
              have hMP := edToMont_onMont hP hPy hPx
              unfold OnMont at hMP
              have hQmu' : mQ.u = 1 / mP.u := by rw [hQmu, hQmont, hPmu]
              have hQmv' : mQ.v = mP.v / mP.u ^ 2 := by rw [hQmv, hQmont, hPmu, hPmv]
              have hPu_ne' : mP.u ≠ 0 := hPmu ▸ hPu_ne
              have h1mU2 : 1 - mP.u ^ 2 ≠ 0 := by
                intro h
                apply heqU
                rw [hQmu', eq_div_iff hPu_ne']
                linear_combination -h
              have hlam_eq : lam = mP.v / mP.u := by
                rw [hlamEq, hQmu', hQmv']
                have hden : 1 / mP.u - mP.u ≠ 0 := by
                  intro h; apply heqU; rw [hQmu']; exact (sub_eq_zero.mp h).symm
                field_simp [hPu_ne', hden]
              have hu3_eq : u3 = 0 := by
                rw [hu3, hlam_eq, hQmu', hPmu, hPmv]
                field_simp [hPu_ne]
                linear_combination hMP
              have hv3_eq : v3 = 0 := by
                rw [hv3, hlam_eq, hu3_eq]
                field_simp [hPu_ne']; ring
              rw [hRo, hu3_eq, hv3_eq]
              exact montRepValid_order2
            · -- Regular add P Q!
              have hRx_ne0 : (add P Q).x ≠ 0 := fun h => by
                rcases onCurve_x_eq_zero (add_onCurve hP hQ) h with h0 | ho
                · exact hR_ne_zero h0
                · exact hRo ho
              have hAdd := edToMont_add hP hQ hPy hPx hQy hQx hRy_ne1 hRx_ne0 hUneq
              have hreg := montRepValid_regular hRy_ne1 hRx_ne0
              rw [hAdd] at hreg
              unfold montAdd at hreg
              rw [hv3, hu3, hlamEq, hPmu, hPmv, hQmu, hQmv]
              exact hreg

end Solution.BabyJubJubScalarMulGF2.MontComplete
