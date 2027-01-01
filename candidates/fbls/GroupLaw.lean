import Challenge.Specs.BabyJubJub
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.GroupLaw

open Specs.BabyJubJub

theorem a_isSquare : IsSquare a := by
  refine ⟨(7214280148105020021932206872019688659210616427216992810330019057549499971851 : Fq), ?_⟩
  decide

theorem d_ne_zero : d ≠ 0 := by
  decide

private def powModAux (b e m acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel + 1 =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      powModAux ((b * b) % m) (e / 2) m acc' fuel

private theorem powModAux_correct (b e m acc : Nat) (fuel : Nat) (hf : e < 2 ^ fuel) :
    ((powModAux b e m acc fuel : Nat) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e := by
  induction fuel generalizing b e acc with
  | zero =>
    have he : e = 0 := by omega
    subst he
    simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    by_cases he : e = 0
    · subst he; simp
    · simp only [beq_iff_eq, he, ↓reduceIte]
      have hf' : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [Nat.pow_succ] using hf
      rw [ih ((b * b) % m) (e / 2) _ hf']
      push_cast
      have hmod : ((b * b) % m : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
        rw [← Nat.cast_mul, ZMod.natCast_mod]
      rw [hmod]
      rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
      · simp only [h2, ↓reduceIte, Nat.zero_ne_one]
        have he2 : e = 2 * (e / 2) := by omega
        conv_rhs => rw [he2]
        rw [pow_mul, sq]
      · simp only [h2, ↓reduceIte]
        rw [← Nat.cast_mul, ZMod.natCast_mod]
        push_cast
        have he2 : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [he2]
        rw [pow_succ, pow_mul, sq]
        ring

set_option maxRecDepth 4000 in
theorem d_not_isSquare : ¬ IsSquare d := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    intro h0
    apply d_ne_zero
    rw [hx, h0, zero_mul]
  have h1 : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have h2 : d ^ ((q - 1) / 2) = 1 := by
    have hq : 2 * ((q - 1) / 2) = q - 1 := by unfold q; norm_num
    calc d ^ ((q - 1) / 2)
      _ = (x ^ 2) ^ ((q - 1) / 2) := by rw [hx, sq]
      _ = x ^ (2 * ((q - 1) / 2)) := by rw [← pow_mul]
      _ = x ^ (q - 1) := by rw [hq]
      _ = 1 := h1
  have h3 : (168696 : Fq) ^ 10944121435919637611123202872628637544274182200208017171849102093287904247808 = -1 := by
    have hpow := powModAux_correct 168696 10944121435919637611123202872628637544274182200208017171849102093287904247808 q 1 255 (by norm_num)
    have heval : powModAux 168696 10944121435919637611123202872628637544274182200208017171849102093287904247808 q 1 255 = q - 1 := by
      rfl
    rw [heval] at hpow
    have hpow' : ((q - 1 : Nat) : Fq) = (168696 : Fq) ^ 10944121435919637611123202872628637544274182200208017171849102093287904247808 := by
      simpa using hpow
    rw [← hpow']
    decide
  have h2' : (168696 : Fq) ^ 10944121435919637611123202872628637544274182200208017171849102093287904247808 = 1 := by
    simpa [d, q] using h2
  rw [h3] at h2'
  have h4 : (-1 : Fq) ≠ 1 := by decide
  exact h4 h2'

theorem add_denom_ne_zero {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) :
    let t := d * P.x * Q.x * P.y * Q.y
    1 + t ≠ 0 ∧ 1 - t ≠ 0 := by
  intro t
  have hnot : ∀ e : Fq, e ^ 2 = 1 → t ≠ e := by
    intro e he ht
    have h1 : e * P.x * P.y * (a * Q.x ^ 2 + Q.y ^ 2) = Q.x * Q.y * (a * P.x ^ 2 + P.y ^ 2) := by
      rw [hP, hQ]
      have hd : d * P.x * Q.x * P.y * Q.y = e := ht
      calc e * P.x * P.y * (1 + d * Q.x ^ 2 * Q.y ^ 2)
        _ = e * P.x * P.y + (e * Q.x * Q.y) * (d * P.x * Q.x * P.y * Q.y) := by ring
        _ = e * P.x * P.y + (e * Q.x * Q.y) * e := by rw [hd]
        _ = e * P.x * P.y + e ^ 2 * (Q.x * Q.y) := by ring
        _ = e * P.x * P.y + Q.x * Q.y := by rw [he, one_mul]
        _ = Q.x * Q.y + P.x * P.y * (d * P.x * Q.x * P.y * Q.y) := by rw [hd]; ring
        _ = Q.x * Q.y * (1 + d * P.x ^ 2 * P.y ^ 2) := by ring
    have hfac : (P.x * Q.y - e * Q.x * P.y) * (e * P.y * Q.y - a * P.x * Q.x) = 0 := by
      calc (P.x * Q.y - e * Q.x * P.y) * (e * P.y * Q.y - a * P.x * Q.x)
        _ = (e * P.x * P.y * Q.y ^ 2 + e * a * P.x * Q.x ^ 2 * P.y) -
            (e ^ 2 * Q.x * Q.y * P.y ^ 2 + a * P.x ^ 2 * Q.x * Q.y) := by ring
        _ = e * P.x * P.y * (a * Q.x ^ 2 + Q.y ^ 2) -
            (1 * Q.x * Q.y * P.y ^ 2 + a * P.x ^ 2 * Q.x * Q.y) := by rw [he]; ring
        _ = e * P.x * P.y * (a * Q.x ^ 2 + Q.y ^ 2) -
            Q.x * Q.y * (a * P.x ^ 2 + P.y ^ 2) := by ring
        _ = 0 := sub_eq_zero.mpr h1
    rcases mul_eq_zero.mp hfac with hxy | hyx
    · apply d_not_isSquare
      have hsq : d * (P.x * Q.y) ^ 2 = 1 := by
        have hx : P.x * Q.y = e * Q.x * P.y := sub_eq_zero.mp hxy
        calc d * (P.x * Q.y) ^ 2
          _ = d * (P.x * Q.y) * (P.x * Q.y) := by ring
          _ = d * (P.x * Q.y) * (e * Q.x * P.y) := by rw [hx]
          _ = e * t := by simp only [t]; ring
          _ = e ^ 2 := by rw [ht, sq]
          _ = 1 := he
      refine ⟨(P.x * Q.y)⁻¹, ?_⟩
      have hnz : P.x * Q.y ≠ 0 := by
        intro hz
        simp [hz] at hsq
      have hmul := congrArg (· * (P.x * Q.y)⁻¹ ^ 2) hsq
      calc d = d * ((P.x * Q.y) * (P.x * Q.y)⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hnz, one_pow, mul_one]
        _ = (d * (P.x * Q.y) ^ 2) * (P.x * Q.y)⁻¹ ^ 2 := by ring
        _ = 1 * (P.x * Q.y)⁻¹ ^ 2 := by rw [hsq]
        _ = (P.x * Q.y)⁻¹ * (P.x * Q.y)⁻¹ := by ring
    · apply d_not_isSquare
      obtain ⟨r, hr⟩ := a_isSquare
      have hsq : d * (r * P.x * Q.x) ^ 2 = 1 := by
        have hy : e * P.y * Q.y = a * P.x * Q.x := sub_eq_zero.mp hyx
        calc d * (r * P.x * Q.x) ^ 2
          _ = d * (r * r) * P.x * Q.x * (P.x * Q.x) := by ring
          _ = d * a * P.x * Q.x * (P.x * Q.x) := by rw [← hr]
          _ = d * P.x * Q.x * (a * P.x * Q.x) := by ring
          _ = d * P.x * Q.x * (e * P.y * Q.y) := by rw [← hy]
          _ = e * t := by simp only [t]; ring
          _ = e ^ 2 := by rw [ht, sq]
          _ = 1 := he
      refine ⟨(r * P.x * Q.x)⁻¹, ?_⟩
      have hnz : r * P.x * Q.x ≠ 0 := by
        intro hz
        simp [hz] at hsq
      calc d = d * ((r * P.x * Q.x) * (r * P.x * Q.x)⁻¹) ^ 2 := by rw [mul_inv_cancel₀ hnz, one_pow, mul_one]
        _ = (d * (r * P.x * Q.x) ^ 2) * (r * P.x * Q.x)⁻¹ ^ 2 := by ring
        _ = 1 * (r * P.x * Q.x)⁻¹ ^ 2 := by rw [hsq]
        _ = (r * P.x * Q.x)⁻¹ * (r * P.x * Q.x)⁻¹ := by ring
  refine ⟨?_, ?_⟩
  · intro h
    exact hnot (-1) (by ring) (by linear_combination h)
  · intro h
    exact hnot 1 (by ring) (by linear_combination -h)

theorem zero_onCurve : OnCurve zero := by
  simp [OnCurve, zero]

theorem base8_onCurve : OnCurve base8 := by
  decide

theorem add_onCurve {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) :
    OnCurve (add P Q) := by
  obtain ⟨hd1, hd2⟩ := add_denom_ne_zero hP hQ
  simp only [OnCurve, add] at hP hQ ⊢
  set t := d * P.x * Q.x * P.y * Q.y
  have hP' : a * P.x ^ 2 + P.y ^ 2 - (1 + d * P.x ^ 2 * P.y ^ 2) = 0 := sub_eq_zero.mpr hP
  have hQ' : a * Q.x ^ 2 + Q.y ^ 2 - (1 + d * Q.x ^ 2 * Q.y ^ 2) = 0 := sub_eq_zero.mpr hQ
  have h1 : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
  have h2 : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 hd2
  rw [mul_pow, mul_pow, inv_pow, inv_pow]
  field_simp [hd1, hd2, h1, h2]
  apply sub_eq_zero.mp
  linear_combination
    (-a^2*d*P.x^2*Q.x^4*Q.y^2 - 2*a^2*Q.x^4*Q.y^2 + a^2*Q.x^4 + a*d^2*P.x^2*Q.x^4*Q.y^4 - a*d*P.x^2*Q.x^2*Q.y^4 - a*d*Q.x^4*P.y^2*Q.y^2 - 2*a*Q.x^2*Q.y^4 + d^3*P.x^2*Q.x^4*P.y^2*Q.y^4 + d^2*Q.x^4*P.y^2*Q.y^4 - d*Q.x^2*P.y^2*Q.y^4 + Q.x^4*Q.y^4*(2*a*d - d^2) + Q.x^2*Q.y^2*(4*a - 2*d) + Q.y^4) * hP' +
    (a^2*d*P.x^4*Q.x^2*Q.y^2 - a^2*P.x^2*Q.x^2 - a*P.x^2*Q.y^2 - a*Q.x^2*P.y^2 + a*Q.x^2 + d*Q.x^2*P.y^4*Q.y^2 + P.x^2*Q.x^2*Q.y^2*(2*a^2 - 2*a*d) + Q.x^2*P.y^2*Q.y^2*(2*a - 2*d) + Q.x^2*Q.y^2*(-2*a + d) - P.y^2*Q.y^2 + Q.y^2 + 1) * hQ'

theorem add_comm (P Q : Point) : add P Q = add Q P := by
  simp only [add, Point.mk.injEq]
  constructor <;> ring

theorem zero_add (P : Point) : add zero P = P := by
  simp only [add, zero, mul_zero, zero_mul, add_zero, _root_.zero_add, one_mul, mul_one,
    sub_zero, inv_one]

theorem add_zero (P : Point) : add P zero = P := by
  rw [add_comm, zero_add]

private lemma add_frac_x {x12n x12d y12n y12d x3 y3 : Fq}
    (hx : x12d ≠ 0) (hy : y12d ≠ 0)
    (hden : 1 + d * (x12n * x12d⁻¹) * x3 * (y12n * y12d⁻¹) * y3 ≠ 0) :
    ((x12n * x12d⁻¹) * y3 + (y12n * y12d⁻¹) * x3) *
      (1 + d * (x12n * x12d⁻¹) * x3 * (y12n * y12d⁻¹) * y3)⁻¹ =
    (x12n * y12d * y3 + y12n * x12d * x3) *
      (x12d * y12d + d * x12n * x3 * y12n * y3)⁻¹ := by
  have hden2 : x12d * y12d + d * x12n * x3 * y12n * y3 ≠ 0 := by
    intro hz
    apply hden
    have : 1 + d * (x12n * x12d⁻¹) * x3 * (y12n * y12d⁻¹) * y3 =
        (x12d * y12d + d * x12n * x3 * y12n * y3) * (x12d * y12d)⁻¹ := by
      field_simp [hx, hy]
    rw [this, hz, zero_mul]
  field_simp [hx, hy, hden, hden2]

private lemma add_frac_y {x12n x12d y12n y12d x3 y3 : Fq}
    (hx : x12d ≠ 0) (hy : y12d ≠ 0)
    (hden : 1 - d * (x12n * x12d⁻¹) * x3 * (y12n * y12d⁻¹) * y3 ≠ 0) :
    ((y12n * y12d⁻¹) * y3 - a * (x12n * x12d⁻¹) * x3) *
      (1 - d * (x12n * x12d⁻¹) * x3 * (y12n * y12d⁻¹) * y3)⁻¹ =
    (y12n * x12d * y3 - a * x12n * y12d * x3) *
      (x12d * y12d - d * x12n * x3 * y12n * y3)⁻¹ := by
  have hden2 : x12d * y12d - d * x12n * x3 * y12n * y3 ≠ 0 := by
    intro hz
    apply hden
    have : 1 - d * (x12n * x12d⁻¹) * x3 * (y12n * y12d⁻¹) * y3 =
        (x12d * y12d - d * x12n * x3 * y12n * y3) * (x12d * y12d)⁻¹ := by
      field_simp [hx, hy]
    rw [this, hz, zero_mul]
  field_simp [hx, hy, hden, hden2]

private lemma add_frac_x_r {x1 y1 x23n x23d y23n y23d : Fq}
    (hx : x23d ≠ 0) (hy : y23d ≠ 0)
    (hden : 1 + d * x1 * (x23n * x23d⁻¹) * y1 * (y23n * y23d⁻¹) ≠ 0) :
    (x1 * (y23n * y23d⁻¹) + y1 * (x23n * x23d⁻¹)) *
      (1 + d * x1 * (x23n * x23d⁻¹) * y1 * (y23n * y23d⁻¹))⁻¹ =
    (x1 * y23n * x23d + y1 * x23n * y23d) *
      (x23d * y23d + d * x1 * x23n * y1 * y23n)⁻¹ := by
  have hden2 : x23d * y23d + d * x1 * x23n * y1 * y23n ≠ 0 := by
    intro hz
    apply hden
    have : 1 + d * x1 * (x23n * x23d⁻¹) * y1 * (y23n * y23d⁻¹) =
        (x23d * y23d + d * x1 * x23n * y1 * y23n) * (x23d * y23d)⁻¹ := by
      field_simp [hx, hy]
    rw [this, hz, zero_mul]
  field_simp [hx, hy, hden, hden2]

private lemma add_frac_y_r {x1 y1 x23n x23d y23n y23d : Fq}
    (hx : x23d ≠ 0) (hy : y23d ≠ 0)
    (hden : 1 - d * x1 * (x23n * x23d⁻¹) * y1 * (y23n * y23d⁻¹) ≠ 0) :
    (y1 * (y23n * y23d⁻¹) - a * x1 * (x23n * x23d⁻¹)) *
      (1 - d * x1 * (x23n * x23d⁻¹) * y1 * (y23n * y23d⁻¹))⁻¹ =
    (y1 * y23n * x23d - a * x1 * x23n * y23d) *
      (x23d * y23d - d * x1 * x23n * y1 * y23n)⁻¹ := by
  have hden2 : x23d * y23d - d * x1 * x23n * y1 * y23n ≠ 0 := by
    intro hz
    apply hden
    have : 1 - d * x1 * (x23n * x23d⁻¹) * y1 * (y23n * y23d⁻¹) =
        (x23d * y23d - d * x1 * x23n * y1 * y23n) * (x23d * y23d)⁻¹ := by
      field_simp [hx, hy]
    rw [this, hz, zero_mul]
  field_simp [hx, hy, hden, hden2]

set_option maxHeartbeats 800000 in
theorem add_assoc {P Q R : Point} (hP : OnCurve P) (hQ : OnCurve Q) (hR : OnCurve R) :
    add (add P Q) R = add P (add Q R) := by
  have hPQ := add_onCurve hP hQ
  have hQR := add_onCurve hQ hR
  obtain ⟨hpq1, hpq2⟩ := add_denom_ne_zero hP hQ
  obtain ⟨hqr1, hqr2⟩ := add_denom_ne_zero hQ hR
  obtain ⟨hpqr1, hpqr2⟩ := add_denom_ne_zero hPQ hR
  obtain ⟨hp_qr1, hp_qr2⟩ := add_denom_ne_zero hP hQR
  have hP' : a * P.x ^ 2 + P.y ^ 2 - (1 + d * P.x ^ 2 * P.y ^ 2) = 0 := sub_eq_zero.mpr hP
  have hQ' : a * Q.x ^ 2 + Q.y ^ 2 - (1 + d * Q.x ^ 2 * Q.y ^ 2) = 0 := sub_eq_zero.mpr hQ
  have hR' : a * R.x ^ 2 + R.y ^ 2 - (1 + d * R.x ^ 2 * R.y ^ 2) = 0 := sub_eq_zero.mpr hR
  simp only [add] at hpqr1 hpqr2 hp_qr1 hp_qr2 ⊢
  simp only [Point.mk.injEq]
  constructor
  · rw [add_frac_x hpq1 hpq2 hpqr1, add_frac_x_r hqr1 hqr2 hp_qr1]
    have hl : (1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y) +
        d * (P.x * Q.y + P.y * Q.x) * R.x * (P.y * Q.y - a * P.x * Q.x) * R.y ≠ 0 := by
      intro hz
      apply hpqr1
      rw [← mul_left_inj' (mul_ne_zero hpq1 hpq2), zero_mul]
      calc (1 + d * ((P.x * Q.y + P.y * Q.x) * (1 + d * P.x * Q.x * P.y * Q.y)⁻¹) * R.x *
            ((P.y * Q.y - a * P.x * Q.x) * (1 - d * P.x * Q.x * P.y * Q.y)⁻¹) * R.y) *
            ((1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y))
        _ = (1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y) +
            d * (P.x * Q.y + P.y * Q.x) * R.x * (P.y * Q.y - a * P.x * Q.x) * R.y *
            ((1 + d * P.x * Q.x * P.y * Q.y) * (1 + d * P.x * Q.x * P.y * Q.y)⁻¹) *
            ((1 - d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y)⁻¹) := by ring
        _ = (1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y) +
            d * (P.x * Q.y + P.y * Q.x) * R.x * (P.y * Q.y - a * P.x * Q.x) * R.y := by
            rw [mul_inv_cancel₀ hpq1, mul_inv_cancel₀ hpq2, mul_one, mul_one]
        _ = 0 := hz
    have hr : (1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y) +
        d * P.x * (Q.x * R.y + Q.y * R.x) * P.y * (Q.y * R.y - a * Q.x * R.x) ≠ 0 := by
      intro hz
      apply hp_qr1
      rw [← mul_left_inj' (mul_ne_zero hqr1 hqr2), zero_mul]
      calc (1 + d * P.x * ((Q.x * R.y + Q.y * R.x) * (1 + d * Q.x * R.x * Q.y * R.y)⁻¹) * P.y *
            ((Q.y * R.y - a * Q.x * R.x) * (1 - d * Q.x * R.x * Q.y * R.y)⁻¹)) *
            ((1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y))
        _ = (1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y) +
            d * P.x * (Q.x * R.y + Q.y * R.x) * P.y * (Q.y * R.y - a * Q.x * R.x) *
            ((1 + d * Q.x * R.x * Q.y * R.y) * (1 + d * Q.x * R.x * Q.y * R.y)⁻¹) *
            ((1 - d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y)⁻¹) := by ring
        _ = (1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y) +
            d * P.x * (Q.x * R.y + Q.y * R.x) * P.y * (Q.y * R.y - a * Q.x * R.x) := by
            rw [mul_inv_cancel₀ hqr1, mul_inv_cancel₀ hqr2, mul_one, mul_one]
        _ = 0 := hz
    rw [mul_inv_eq_iff_eq_mul₀ hl]
    conv_rhs => rw [mul_right_comm]
    rw [eq_mul_inv_iff_mul_eq₀ hr]
    have heq : ((P.x * Q.y + P.y * Q.x) * (1 - d * P.x * Q.x * P.y * Q.y) * R.y +
        (P.y * Q.y - a * P.x * Q.x) * (1 + d * P.x * Q.x * P.y * Q.y) * R.x) *
        ((1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y) +
          d * P.x * (Q.x * R.y + Q.y * R.x) * P.y * (Q.y * R.y - a * Q.x * R.x)) =
        (P.x * (Q.y * R.y - a * Q.x * R.x) * (1 + d * Q.x * R.x * Q.y * R.y) +
          P.y * (Q.x * R.y + Q.y * R.x) * (1 - d * Q.x * R.x * Q.y * R.y)) *
        ((1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y) +
          d * (P.x * Q.y + P.y * Q.x) * R.x * (P.y * Q.y - a * P.x * Q.x) * R.y) := by
      apply sub_eq_zero.mp
      linear_combination
        (-a^2*d*P.x*Q.x^4*R.x^2*Q.y*R.y - a^2*d*P.x*Q.x^3*R.x^3*Q.y^2 + a*d^2*P.x*Q.x^4*R.x^2*Q.y^3*R.y + a*d*P.x*Q.x^3*R.x*Q.y^2 - a*d*Q.x^4*R.x*P.y*Q.y*R.y^2 + a*d*Q.x^2*R.x^3*P.y*Q.y^3 - d^2*P.x*Q.x^3*R.x*Q.y^4*R.y^2 + d^2*Q.x^4*R.x*P.y*Q.y^3*R.y^2 + d^2*Q.x^3*R.x^2*P.y*Q.y^4*R.y + d*P.x*Q.x^2*Q.y^3*R.y^3 - d*P.x*Q.x^2*Q.y^3*R.y + d*P.x*Q.x*R.x*Q.y^4*R.y^2 + d*Q.x^3*P.y*Q.y^2*R.y^3 - d*Q.x^3*P.y*Q.y^2*R.y - d*Q.x^2*R.x*P.y*Q.y^3 - d*Q.x*R.x^2*P.y*Q.y^4*R.y) * hP' +
        (-a^3*P.x^3*Q.x*R.x^3 + a^2*d*P.x^3*Q.x^2*R.x^2*Q.y*R.y + a^2*d*P.x^3*Q.x*R.x^3*R.y^2 - a^2*P.x^3*Q.x*R.x*R.y^2 + a^2*P.x^3*Q.x*R.x + a^2*P.x^3*R.x^2*Q.y*R.y + a^2*P.x^2*Q.x*R.x^2*P.y*R.y + a^2*P.x^2*R.x^3*P.y*Q.y - a^2*P.x*Q.x*R.x^3*P.y^2 + a^2*P.x*Q.x*R.x^3 - a*d^2*P.x^2*Q.x^2*R.x^3*P.y*Q.y*R.y^2 - a*d*P.x^3*Q.x*R.x*Q.y^2*R.y^2 - a*d*P.x^3*R.x^2*Q.y*R.y^3 + a*d*P.x^2*Q.x^2*R.x*P.y*Q.y*R.y^2 + a*d*P.x^2*Q.x*R.x^2*P.y*Q.y^2*R.y - a*d*P.x^2*Q.x*R.x^2*P.y*R.y^3 - a*d*P.x^2*R.x^3*P.y*Q.y*R.y^2 + a*d*P.x*Q.x^2*R.x^2*P.y^2*Q.y*R.y - a*d*P.x*Q.x^2*R.x^2*Q.y*R.y + a*d*P.x*Q.x*R.x^3*P.y^2*R.y^2 - a*d*P.x*Q.x*R.x^3*R.y^2 + a*P.x^3*Q.y*R.y^3 - a*P.x^3*Q.y*R.y + a*P.x^2*Q.x*P.y*R.y^3 - a*P.x^2*Q.x*P.y*R.y + a*P.x^2*R.x*P.y*Q.y*R.y^2 - a*P.x^2*R.x*P.y*Q.y - a*P.x*Q.x*R.x*P.y^2*R.y^2 + a*P.x*Q.x*R.x*P.y^2 + a*P.x*Q.x*R.x*R.y^2 - a*P.x*Q.x*R.x + a*P.x*R.x^2*P.y^2*Q.y*R.y - a*P.x*R.x^2*Q.y*R.y + a*Q.x*R.x^2*P.y^3*R.y - a*Q.x*R.x^2*P.y*R.y + a*R.x^3*P.y^3*Q.y - a*R.x^3*P.y*Q.y - d^2*P.x^2*Q.x*R.x^2*P.y*Q.y^2*R.y^3 - d^2*P.x*Q.x^2*R.x^2*P.y^2*Q.y*R.y^3 + d^2*P.x*Q.x*R.x^3*P.y^2*Q.y^2*R.y^2 - d*P.x*Q.x*R.x*P.y^2*Q.y^2*R.y^2 + d*P.x*Q.x*R.x*Q.y^2*R.y^2 - d*P.x*R.x^2*P.y^2*Q.y*R.y^3 + d*P.x*R.x^2*Q.y*R.y^3 + d*Q.x^2*R.x*P.y^3*Q.y*R.y^2 - d*Q.x^2*R.x*P.y*Q.y*R.y^2 + d*Q.x*R.x^2*P.y^3*Q.y^2*R.y - d*Q.x*R.x^2*P.y^3*R.y^3 - d*Q.x*R.x^2*P.y*Q.y^2*R.y + d*Q.x*R.x^2*P.y*R.y^3 - d*R.x^3*P.y^3*Q.y*R.y^2 + d*R.x^3*P.y*Q.y*R.y^2 + P.x*P.y^2*Q.y*R.y^3 - P.x*P.y^2*Q.y*R.y - P.x*Q.y*R.y^3 + P.x*Q.y*R.y + Q.x*P.y^3*R.y^3 - Q.x*P.y^3*R.y - Q.x*P.y*R.y^3 + Q.x*P.y*R.y + R.x*P.y^3*Q.y*R.y^2 - R.x*P.y^3*Q.y - R.x*P.y*Q.y*R.y^2 + R.x*P.y*Q.y) * hQ' +
        (a^3*P.x^3*Q.x^3*R.x - a^2*P.x^3*Q.x^2*Q.y*R.y + a^2*P.x^3*Q.x*R.x*Q.y^2 - a^2*P.x^3*Q.x*R.x - a^2*P.x^2*Q.x^3*P.y*R.y + a^2*P.x*Q.x^3*R.x*P.y^2 - a^2*P.x*Q.x^3*R.x - a*P.x^3*Q.y^3*R.y + a*P.x^3*Q.y*R.y + a*P.x^2*Q.x*P.y*R.y - a*P.x^2*R.x*P.y*Q.y^3 + a*P.x^2*R.x*P.y*Q.y + a*P.x*Q.x^2*Q.y*R.y - a*P.x*Q.x*R.x*P.y^2 - a*P.x*Q.x*R.x*Q.y^2 + a*P.x*Q.x*R.x - a*Q.x^3*P.y^3*R.y + a*Q.x^3*P.y*R.y - a*Q.x^2*R.x*P.y^3*Q.y + a*Q.x^2*R.x*P.y*Q.y + P.x^2*Q.x^2*R.x*P.y*Q.y*(-a^2 + a*d) + P.x^2*Q.x*P.y*Q.y^2*R.y*(-a + d) + P.x*Q.x^2*P.y^2*Q.y*R.y*(-a + d) + P.x*Q.x*R.x*P.y^2*Q.y^2*(a - d) - P.x*P.y^2*Q.y^3*R.y + P.x*P.y^2*Q.y*R.y + P.x*Q.y^3*R.y - P.x*Q.y*R.y - Q.x*P.y^3*Q.y^2*R.y + Q.x*P.y^3*R.y + Q.x*P.y*Q.y^2*R.y - Q.x*P.y*R.y - R.x*P.y^3*Q.y^3 + R.x*P.y^3*Q.y + R.x*P.y*Q.y^3 - R.x*P.y*Q.y) * hR'
    exact heq
  · rw [add_frac_y hpq1 hpq2 hpqr2, add_frac_y_r hqr1 hqr2 hp_qr2]
    have hl : (1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y) -
        d * (P.x * Q.y + P.y * Q.x) * R.x * (P.y * Q.y - a * P.x * Q.x) * R.y ≠ 0 := by
      intro hz
      apply hpqr2
      rw [← mul_left_inj' (mul_ne_zero hpq1 hpq2), zero_mul]
      calc (1 - d * ((P.x * Q.y + P.y * Q.x) * (1 + d * P.x * Q.x * P.y * Q.y)⁻¹) * R.x *
            ((P.y * Q.y - a * P.x * Q.x) * (1 - d * P.x * Q.x * P.y * Q.y)⁻¹) * R.y) *
            ((1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y))
        _ = (1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y) -
            d * (P.x * Q.y + P.y * Q.x) * R.x * (P.y * Q.y - a * P.x * Q.x) * R.y *
            ((1 + d * P.x * Q.x * P.y * Q.y) * (1 + d * P.x * Q.x * P.y * Q.y)⁻¹) *
            ((1 - d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y)⁻¹) := by ring
        _ = (1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y) -
            d * (P.x * Q.y + P.y * Q.x) * R.x * (P.y * Q.y - a * P.x * Q.x) * R.y := by
            rw [mul_inv_cancel₀ hpq1, mul_inv_cancel₀ hpq2, mul_one, mul_one]
        _ = 0 := hz
    have hr : (1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y) -
        d * P.x * (Q.x * R.y + Q.y * R.x) * P.y * (Q.y * R.y - a * Q.x * R.x) ≠ 0 := by
      intro hz
      apply hp_qr2
      rw [← mul_left_inj' (mul_ne_zero hqr1 hqr2), zero_mul]
      calc (1 - d * P.x * ((Q.x * R.y + Q.y * R.x) * (1 + d * Q.x * R.x * Q.y * R.y)⁻¹) * P.y *
            ((Q.y * R.y - a * Q.x * R.x) * (1 - d * Q.x * R.x * Q.y * R.y)⁻¹)) *
            ((1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y))
        _ = (1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y) -
            d * P.x * (Q.x * R.y + Q.y * R.x) * P.y * (Q.y * R.y - a * Q.x * R.x) *
            ((1 + d * Q.x * R.x * Q.y * R.y) * (1 + d * Q.x * R.x * Q.y * R.y)⁻¹) *
            ((1 - d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y)⁻¹) := by ring
        _ = (1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y) -
            d * P.x * (Q.x * R.y + Q.y * R.x) * P.y * (Q.y * R.y - a * Q.x * R.x) := by
            rw [mul_inv_cancel₀ hqr1, mul_inv_cancel₀ hqr2, mul_one, mul_one]
        _ = 0 := hz
    rw [mul_inv_eq_iff_eq_mul₀ hl]
    conv_rhs => rw [mul_right_comm]
    rw [eq_mul_inv_iff_mul_eq₀ hr]
    have heq : ((P.y * Q.y - a * P.x * Q.x) * (1 + d * P.x * Q.x * P.y * Q.y) * R.y -
        a * (P.x * Q.y + P.y * Q.x) * (1 - d * P.x * Q.x * P.y * Q.y) * R.x) *
        ((1 + d * Q.x * R.x * Q.y * R.y) * (1 - d * Q.x * R.x * Q.y * R.y) -
          d * P.x * (Q.x * R.y + Q.y * R.x) * P.y * (Q.y * R.y - a * Q.x * R.x)) =
        (P.y * (Q.y * R.y - a * Q.x * R.x) * (1 + d * Q.x * R.x * Q.y * R.y) -
          a * P.x * (Q.x * R.y + Q.y * R.x) * (1 - d * Q.x * R.x * Q.y * R.y)) *
        ((1 + d * P.x * Q.x * P.y * Q.y) * (1 - d * P.x * Q.x * P.y * Q.y) -
          d * (P.x * Q.y + P.y * Q.x) * R.x * (P.y * Q.y - a * P.x * Q.x) * R.y) := by
      apply sub_eq_zero.mp
      linear_combination
        (a^2*d*P.x*Q.x^4*R.x*Q.y*R.y^2 - a^2*d*P.x*Q.x^2*R.x^3*Q.y^3 - a^2*d*Q.x^4*R.x^2*P.y*Q.y*R.y - a^2*d*Q.x^3*R.x^3*P.y*Q.y^2 - a*d^2*P.x*Q.x^4*R.x*Q.y^3*R.y^2 - a*d^2*P.x*Q.x^3*R.x^2*Q.y^4*R.y + a*d^2*Q.x^4*R.x^2*P.y*Q.y^3*R.y - a*d*P.x*Q.x^3*Q.y^2*R.y^3 + a*d*P.x*Q.x^3*Q.y^2*R.y + a*d*P.x*Q.x^2*R.x*Q.y^3 + a*d*P.x*Q.x*R.x^2*Q.y^4*R.y + a*d*Q.x^3*R.x*P.y*Q.y^2 - d^2*Q.x^3*R.x*P.y*Q.y^4*R.y^2 + d*Q.x^2*P.y*Q.y^3*R.y^3 - d*Q.x^2*P.y*Q.y^3*R.y + d*Q.x*R.x*P.y*Q.y^4*R.y^2) * hP' +
        (-a^3*P.x^3*Q.x*R.x^2*R.y - a^3*P.x^3*R.x^3*Q.y - a^3*P.x^2*Q.x*R.x^3*P.y - a^2*d*P.x^3*Q.x^2*R.x*Q.y*R.y^2 - a^2*d*P.x^3*Q.x*R.x^2*Q.y^2*R.y + a^2*d*P.x^3*Q.x*R.x^2*R.y^3 + a^2*d*P.x^3*R.x^3*Q.y*R.y^2 + a^2*d*P.x^2*Q.x^2*R.x^2*P.y*Q.y*R.y + a^2*d*P.x^2*Q.x*R.x^3*P.y*R.y^2 - a^2*P.x^3*Q.x*R.y^3 + a^2*P.x^3*Q.x*R.y - a^2*P.x^3*R.x*Q.y*R.y^2 + a^2*P.x^3*R.x*Q.y - a^2*P.x^2*Q.x*R.x*P.y*R.y^2 + a^2*P.x^2*Q.x*R.x*P.y + a^2*P.x^2*R.x^2*P.y*Q.y*R.y - a^2*P.x*Q.x*R.x^2*P.y^2*R.y + a^2*P.x*Q.x*R.x^2*R.y - a^2*P.x*R.x^3*P.y^2*Q.y + a^2*P.x*R.x^3*Q.y - a^2*Q.x*R.x^3*P.y^3 + a^2*Q.x*R.x^3*P.y - a*d^2*P.x^2*Q.x^2*R.x^2*P.y*Q.y*R.y^3 + a*d^2*P.x^2*Q.x*R.x^3*P.y*Q.y^2*R.y^2 + a*d^2*P.x*Q.x^2*R.x^3*P.y^2*Q.y*R.y^2 - a*d*P.x^2*Q.x*R.x*P.y*Q.y^2*R.y^2 - a*d*P.x^2*R.x^2*P.y*Q.y*R.y^3 - a*d*P.x*Q.x^2*R.x*P.y^2*Q.y*R.y^2 + a*d*P.x*Q.x^2*R.x*Q.y*R.y^2 - a*d*P.x*Q.x*R.x^2*P.y^2*Q.y^2*R.y + a*d*P.x*Q.x*R.x^2*P.y^2*R.y^3 + a*d*P.x*Q.x*R.x^2*Q.y^2*R.y - a*d*P.x*Q.x*R.x^2*R.y^3 + a*d*P.x*R.x^3*P.y^2*Q.y*R.y^2 - a*d*P.x*R.x^3*Q.y*R.y^2 + a*d*Q.x^2*R.x^2*P.y^3*Q.y*R.y - a*d*Q.x^2*R.x^2*P.y*Q.y*R.y + a*d*Q.x*R.x^3*P.y^3*R.y^2 - a*d*Q.x*R.x^3*P.y*R.y^2 + a*P.x^2*P.y*Q.y*R.y^3 - a*P.x^2*P.y*Q.y*R.y - a*P.x*Q.x*P.y^2*R.y^3 + a*P.x*Q.x*P.y^2*R.y + a*P.x*Q.x*R.y^3 - a*P.x*Q.x*R.y - a*P.x*R.x*P.y^2*Q.y*R.y^2 + a*P.x*R.x*P.y^2*Q.y + a*P.x*R.x*Q.y*R.y^2 - a*P.x*R.x*Q.y - a*Q.x*R.x*P.y^3*R.y^2 + a*Q.x*R.x*P.y^3 + a*Q.x*R.x*P.y*R.y^2 - a*Q.x*R.x*P.y + a*R.x^2*P.y^3*Q.y*R.y - a*R.x^2*P.y*Q.y*R.y + d^2*P.x*Q.x*R.x^2*P.y^2*Q.y^2*R.y^3 - d*Q.x*R.x*P.y^3*Q.y^2*R.y^2 + d*Q.x*R.x*P.y*Q.y^2*R.y^2 - d*R.x^2*P.y^3*Q.y*R.y^3 + d*R.x^2*P.y*Q.y*R.y^3 + P.y^3*Q.y*R.y^3 - P.y^3*Q.y*R.y - P.y*Q.y*R.y^3 + P.y*Q.y*R.y) * hQ' +
        (a^3*P.x^3*Q.x^3*R.y + a^3*P.x^3*Q.x^2*R.x*Q.y + a^3*P.x^2*Q.x^3*R.x*P.y + a^2*P.x^3*Q.x*Q.y^2*R.y - a^2*P.x^3*Q.x*R.y + a^2*P.x^3*R.x*Q.y^3 - a^2*P.x^3*R.x*Q.y - a^2*P.x^2*Q.x*R.x*P.y + a^2*P.x*Q.x^3*P.y^2*R.y - a^2*P.x*Q.x^3*R.y - a^2*P.x*Q.x^2*R.x*Q.y + a^2*Q.x^3*R.x*P.y^3 - a^2*Q.x^3*R.x*P.y - a*P.x^2*P.y*Q.y^3*R.y + a*P.x^2*P.y*Q.y*R.y - a*P.x*Q.x*P.y^2*R.y - a*P.x*Q.x*Q.y^2*R.y + a*P.x*Q.x*R.y + a*P.x*R.x*P.y^2*Q.y^3 - a*P.x*R.x*P.y^2*Q.y - a*P.x*R.x*Q.y^3 + a*P.x*R.x*Q.y - a*Q.x^2*P.y^3*Q.y*R.y + a*Q.x^2*P.y*Q.y*R.y + a*Q.x*R.x*P.y^3*Q.y^2 - a*Q.x*R.x*P.y^3 - a*Q.x*R.x*P.y*Q.y^2 + a*Q.x*R.x*P.y + P.x^2*Q.x^2*P.y*Q.y*R.y*(-a^2 + a*d) + P.x^2*Q.x*R.x*P.y*Q.y^2*(a^2 - a*d) + P.x*Q.x^2*R.x*P.y^2*Q.y*(a^2 - a*d) + P.x*Q.x*P.y^2*Q.y^2*R.y*(a - d) - P.y^3*Q.y^3*R.y + P.y^3*Q.y*R.y + P.y*Q.y^3*R.y - P.y*Q.y*R.y) * hR'
    exact heq

section ScalarMul

def smul (n : ℕ) (P : Point) : Point :=
  match n with
  | 0 => zero
  | n + 1 => add (smul n P) P

theorem smul_onCurve {P : Point} (hP : OnCurve P) (n : ℕ) : OnCurve (smul n P) := by
  induction n with
  | zero => exact zero_onCurve
  | succ n ih => exact add_onCurve ih hP

theorem smul_add {P : Point} (hP : OnCurve P) (m n : ℕ) :
    smul (m + n) P = add (smul m P) (smul n P) := by
  induction n with
  | zero => simp [smul, add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, smul, ih, smul, add_assoc (smul_onCurve hP m) (smul_onCurve hP n) hP]

theorem smul_mul {P : Point} (hP : OnCurve P) (m n : ℕ) :
    smul (m * n) P = smul m (smul n P) := by
  induction m with
  | zero => simp [smul]
  | succ m ih =>
    rw [Nat.succ_mul, smul_add hP (m * n) n, ih, smul]

theorem step_succ (k : ℕ) (P acc : Point) (i : ℕ) :
    step k P acc (i + 1) = step (k / 2) P acc i := by
  simp only [step, Nat.testBit_succ]

theorem foldl_range_reverse_succ (k : ℕ) (P : Point) (n : ℕ) :
    (List.range (n + 1)).reverse.foldl (step k P) zero =
      step k P ((List.range n).reverse.foldl (step (k / 2) P) zero) 0 := by
  have h1 : (List.range (n + 1)).reverse = (List.range n).reverse.map (· + 1) ++ [0] := by
    rw [List.range_succ_eq_map, List.reverse_cons, List.map_reverse]
  rw [h1, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  congr 2
  funext x y
  exact step_succ k P x y

theorem mul_range_eq_smul {P : Point} (hP : OnCurve P) (n k : ℕ) :
    (List.range n).reverse.foldl (step k P) zero = smul (k % 2 ^ n) P := by
  induction n generalizing k with
  | zero => simp [Nat.mod_one, smul]
  | succ n ih =>
    rw [foldl_range_reverse_succ, ih (k / 2)]
    simp only [step]
    have h2 : add (smul (k / 2 % 2 ^ n) P) (smul (k / 2 % 2 ^ n) P) =
        smul (2 * (k / 2 % 2 ^ n)) P := by
      rw [← smul_add hP, two_mul]
    rw [h2]
    have hbit : k.testBit 0 = decide (k % 2 = 1) := by
      simp [Nat.testBit_zero]
    rw [hbit]
    have hmod : k % 2 ^ (n + 1) = k % 2 + 2 * (k / 2 % 2 ^ n) := by
      rw [Nat.pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · simp only [hk0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
      congr 1
      omega
    · simp only [hk1, decide_true, ↓reduceIte]
      change smul (2 * (k / 2 % 2 ^ n) + 1) P = smul (k % 2 ^ (n + 1)) P
      congr 1
      omega

theorem mul_eq_smul {P : Point} (hP : OnCurve P) {k : ℕ} (hk : k < 2 ^ scalarBits) :
    mul k P = smul k P := by
  unfold mul
  rw [mul_range_eq_smul hP, Nat.mod_eq_of_lt hk]

def basePow16 : ℕ → Point
  | 0 => base8
  | j + 1 =>
    let Q := basePow16 j
    let Q2 := add Q Q
    let Q4 := add Q2 Q2
    let Q8 := add Q4 Q4
    add Q8 Q8

theorem basePow16_onCurve (j : ℕ) : OnCurve (basePow16 j) := by
  induction j with
  | zero => exact base8_onCurve
  | succ j ih =>
    simp only [basePow16]
    exact add_onCurve (add_onCurve (add_onCurve (add_onCurve ih ih) (add_onCurve ih ih))
      (add_onCurve (add_onCurve ih ih) (add_onCurve ih ih)))
      (add_onCurve (add_onCurve (add_onCurve ih ih) (add_onCurve ih ih))
        (add_onCurve (add_onCurve ih ih) (add_onCurve ih ih)))

theorem basePow16_eq_smul (j : ℕ) : basePow16 j = smul (2 ^ (4 * j)) base8 := by
  induction j with
  | zero => simp [basePow16, smul, zero_add]
  | succ j ih =>
    simp only [basePow16]
    rw [ih]
    have hP := base8_onCurve
    rw [← smul_add hP, ← smul_add hP, ← smul_add hP, ← smul_add hP]
    congr 1
    rw [Nat.mul_add, Nat.pow_add]
    norm_num
    ring

end ScalarMul
end Solution.BabyJubJubScalarMulFixedBaseBLS12381.GroupLaw

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.GroupLaw

open Specs.BabyJubJub

theorem add_eq_iff {P Q R : Point} (hP : OnCurve P) (hQ : OnCurve Q) :
    add P Q = R ↔
      R.x * (1 + d * P.x * Q.x * P.y * Q.y) = P.x * Q.y + P.y * Q.x ∧
      R.y * (1 - d * P.x * Q.x * P.y * Q.y) = P.y * Q.y - a * P.x * Q.x := by
  obtain ⟨hd1, hd2⟩ := add_denom_ne_zero hP hQ
  cases R
  simp only [add, Point.mk.injEq]
  constructor
  · rintro ⟨hx, hy⟩
    rw [← hx, ← hy]
    refine ⟨?_, ?_⟩
    · rw [mul_assoc, inv_mul_cancel₀ hd1, mul_one]
    · rw [mul_assoc, inv_mul_cancel₀ hd2, mul_one]
  · rintro ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · rw [mul_inv_eq_iff_eq_mul₀ hd1]
      exact hx.symm
    · rw [mul_inv_eq_iff_eq_mul₀ hd2]
      exact hy.symm

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.GroupLaw
