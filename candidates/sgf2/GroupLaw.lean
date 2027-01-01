import Challenge.Specs.BabyJubJub
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section





namespace Solution.BabyJubJubScalarMulGF2.GroupLaw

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
end Solution.BabyJubJubScalarMulGF2.GroupLaw

namespace Solution.BabyJubJubScalarMulGF2.GroupLaw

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

end Solution.BabyJubJubScalarMulGF2.GroupLaw

end

section


set_option maxRecDepth 4000

namespace Solution.BabyJubJubScalarMulGF2.MontCurve

open Specs.BabyJubJub
open Solution.BabyJubJubScalarMulGF2.GroupLaw

def A_mont : Fq := 168698

structure MontPoint where
  u : Fq
  v : Fq
  deriving DecidableEq

def OnMont (M : MontPoint) : Prop :=
  M.v ^ 2 = M.u ^ 3 + A_mont * M.u ^ 2 + M.u

def edNeg (P : Point) : Point := ⟨-P.x, P.y⟩

def montNeg (M : MontPoint) : MontPoint := ⟨M.u, -M.v⟩

def edToMont (P : Point) : MontPoint :=
  ⟨(1 + P.y) / (1 - P.y), (1 + P.y) / ((1 - P.y) * P.x)⟩

def montToEd (M : MontPoint) : Point :=
  ⟨M.u / M.v, (M.u - 1) / (M.u + 1)⟩

def montAdd (P Q : MontPoint) : MontPoint :=
  let lam := (Q.v - P.v) / (Q.u - P.u)
  let u3 := lam ^ 2 - A_mont - P.u - Q.u
  let v3 := lam * (P.u - u3) - P.v
  ⟨u3, v3⟩

private theorem eq_zero_of_sq_eq_zero {x : Fq} (h : x ^ 2 = 0) : x = 0 :=
  mul_self_eq_zero.mp (by rwa [← sq])

theorem edNeg_onCurve {P : Point} (hP : OnCurve P) : OnCurve (edNeg P) := by
  unfold OnCurve edNeg at *
  simpa using hP

theorem add_edNeg {P : Point} (hP : OnCurve P) : add P (edNeg P) = zero := by
  rw [add_eq_iff hP (edNeg_onCurve hP)]
  unfold edNeg zero OnCurve at *
  constructor
  · ring
  · linear_combination -hP

theorem edNeg_zero : edNeg zero = zero := by
  unfold edNeg zero; simp

theorem edNeg_add {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) :
    edNeg (add P Q) = add (edNeg P) (edNeg Q) := by
  rw [eq_comm, add_eq_iff (edNeg_onCurve hP) (edNeg_onCurve hQ)]
  have h1 := (add_eq_iff hP hQ).mp rfl
  unfold edNeg at *
  constructor
  · linear_combination -h1.1
  · linear_combination h1.2

theorem smul_edNeg {P : Point} (hP : OnCurve P) (n : ℕ) :
    smul n (edNeg P) = edNeg (smul n P) := by
  induction n with
  | zero => simp [smul, edNeg_zero]
  | succ n ih =>
    simp only [smul]
    rw [ih, ← edNeg_add (smul_onCurve hP n) hP]

theorem smul_add_point {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (n : ℕ) :
    smul n (add P Q) = add (smul n P) (smul n Q) := by
  induction n with
  | zero => simp [smul, zero_add]
  | succ n ih =>
    simp only [smul]
    rw [ih]
    have h1 := smul_onCurve hP n
    have h2 := smul_onCurve hQ n
    calc add (add (smul n P) (smul n Q)) (add P Q)
      _ = add (smul n P) (add (smul n Q) (add P Q)) := add_assoc h1 h2 (add_onCurve hP hQ)
      _ = add (smul n P) (add (add (smul n Q) P) Q) := by rw [← add_assoc h2 hP hQ]
      _ = add (smul n P) (add (add P (smul n Q)) Q) := by rw [add_comm (smul n Q) P]
      _ = add (smul n P) (add P (add (smul n Q) Q)) := by rw [add_assoc hP h2 hQ]
      _ = add (add (smul n P) P) (add (smul n Q) Q) := (add_assoc h1 hP (add_onCurve h2 hQ)).symm

theorem edToMont_edNeg (P : Point) : edToMont (edNeg P) = montNeg (edToMont P) := by
  unfold edToMont edNeg montNeg
  congr 1
  simp [mul_neg, div_neg]

theorem edToMont_onMont {P : Point} (hP : OnCurve P) (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    OnMont (edToMont P) := by
  unfold OnMont edToMont A_mont
  have h1y : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have ha : a = (168700 : Fq) := rfl
  have hd : d = (168696 : Fq) := rfl
  unfold OnCurve at hP
  rw [ha, hd] at hP
  field_simp [h1y, hx]
  linear_combination -(1 + P.y) * hP

theorem edToMont_u_add_one_ne_zero {P : Point} (hy : P.y ≠ 1) :
    (edToMont P).u + 1 ≠ 0 := by
  unfold edToMont
  have h1y : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have h2 : (2 : Fq) ≠ 0 := by decide
  rw [div_add_one h1y]
  have : 1 + P.y + (1 - P.y) = 2 := by ring
  rw [this]
  exact div_ne_zero h2 h1y

theorem edToMont_v_ne_zero {P : Point} (hP : OnCurve P) (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    (edToMont P).v ≠ 0 := by
  unfold edToMont
  have h1y : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have h1py : (1 : Fq) + P.y ≠ 0 := by
    intro h
    have hpy : P.y = -1 := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h)
    unfold OnCurve at hP
    rw [hpy] at hP
    have h4 : (a - d) * P.x ^ 2 = 0 := by linear_combination hP
    have had : (a - d : Fq) ≠ 0 := by decide
    have hx2 : P.x ^ 2 = 0 := (mul_eq_zero.mp h4).resolve_left had
    exact hx (eq_zero_of_sq_eq_zero hx2)
  exact div_ne_zero h1py (mul_ne_zero h1y hx)

theorem montToEd_edToMont {P : Point} (hP : OnCurve P) (hy : P.y ≠ 1) (hx : P.x ≠ 0) :
    montToEd (edToMont P) = P := by
  have h1y : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hu1 : (edToMont P).u + 1 ≠ 0 := edToMont_u_add_one_ne_zero hy
  have hv : (edToMont P).v ≠ 0 := edToMont_v_ne_zero hP hy hx
  have h2 : (2 : Fq) ≠ 0 := by decide
  have h1py : (1 : Fq) + P.y ≠ 0 := by
    intro h; apply hv; unfold edToMont; simp [h]
  unfold montToEd edToMont at *
  cases P with | mk px py =>
  simp only [Point.mk.injEq] at *
  constructor
  · field_simp [h1y, hx, h1py]
  · field_simp [h1y, hu1, h2]
    have hnum : 1 + py - (1 - py) = 2 * py := by ring
    have hden : 1 + py + (1 - py) = 2 := by ring
    rw [hnum, hden, mul_div_cancel_left₀ _ h2]

theorem edToMont_add {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (hPy : P.y ≠ 1) (hPx : P.x ≠ 0) (hQy : Q.y ≠ 1) (hQx : Q.x ≠ 0)
    (hRy : (add P Q).y ≠ 1) (hRx : (add P Q).x ≠ 0)
    (hu : (edToMont P).u ≠ (edToMont Q).u) :
    edToMont (add P Q) = montAdd (edToMont P) (edToMont Q) := by
  set MP := edToMont P
  set MQ := edToMont Q
  have hMP : OnMont MP := edToMont_onMont hP hPy hPx
  have hMQ : OnMont MQ := edToMont_onMont hQ hQy hQx
  have huP1 : MP.u + 1 ≠ 0 := edToMont_u_add_one_ne_zero hPy
  have huQ1 : MQ.u + 1 ≠ 0 := edToMont_u_add_one_ne_zero hQy
  have hvP : MP.v ≠ 0 := edToMont_v_ne_zero hP hPy hPx
  have hvQ : MQ.v ≠ 0 := edToMont_v_ne_zero hQ hQy hQx
  have hPeq : P = montToEd MP := (montToEd_edToMont hP hPy hPx).symm
  have hQeq : Q = montToEd MQ := (montToEd_edToMont hQ hQy hQx).symm
  have hPx_eq : P.x = MP.u / MP.v := by rw [hPeq]; rfl
  have hPy_eq : P.y = (MP.u - 1) / (MP.u + 1) := by rw [hPeq]; rfl
  have hQx_eq : Q.x = MQ.u / MQ.v := by rw [hQeq]; rfl
  have hQy_eq : Q.y = (MQ.u - 1) / (MQ.u + 1) := by rw [hQeq]; rfl
  have hdu : MQ.u - MP.u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hadd := (add_eq_iff hP hQ).mp rfl
  have ha : a = (168700 : Fq) := rfl
  have hd : d = (168696 : Fq) := rfl
  rw [ha, hd] at hadd
  unfold OnMont A_mont at hMP hMQ
  set uP := MP.u; set vP := MP.v; set uQ := MQ.u; set vQ := MQ.v
  -- Polynomialized Edwards addition equations in (uP, vP, uQ, vQ)
  set D_plus : Fq := vP * vQ * (uP + 1) * (uQ + 1) + 168696 * uP * uQ * (uP - 1) * (uQ - 1)
  set D_minus : Fq := vP * vQ * (uP + 1) * (uQ + 1) - 168696 * uP * uQ * (uP - 1) * (uQ - 1)
  set N_x : Fq := uP * vQ * (uP + 1) * (uQ - 1) + uQ * vP * (uP - 1) * (uQ + 1)
  set N_y : Fq := vP * vQ * (uP - 1) * (uQ - 1) - 168700 * uP * uQ * (uP + 1) * (uQ + 1)
  have hRx_poly : (add P Q).x * D_plus = N_x := by
    have h1 := hadd.1
    rw [hPx_eq, hPy_eq, hQx_eq, hQy_eq] at h1
    have hmul := congrArg (· * (vP * vQ * (uP + 1) * (uQ + 1))) h1
    have hL : (add P Q).x * (1 + 168696 * (uP / vP) * (uQ / vQ) * ((uP - 1) / (uP + 1)) * ((uQ - 1) / (uQ + 1))) *
        (vP * vQ * (uP + 1) * (uQ + 1)) = (add P Q).x * D_plus := by
      dsimp only [D_plus]; field_simp [hvP, hvQ, huP1, huQ1]
    have hR : (uP / vP * ((uQ - 1) / (uQ + 1)) + (uP - 1) / (uP + 1) * (uQ / vQ)) *
        (vP * vQ * (uP + 1) * (uQ + 1)) = N_x := by
      dsimp only [N_x]; field_simp [hvP, hvQ, huP1, huQ1]
    rw [hL, hR] at hmul; exact hmul
  have hRy_poly : (add P Q).y * D_minus = N_y := by
    have h2 := hadd.2
    rw [hPx_eq, hPy_eq, hQx_eq, hQy_eq] at h2
    have hmul := congrArg (· * (vP * vQ * (uP + 1) * (uQ + 1))) h2
    have hL : (add P Q).y * (1 - 168696 * (uP / vP) * (uQ / vQ) * ((uP - 1) / (uP + 1)) * ((uQ - 1) / (uQ + 1))) *
        (vP * vQ * (uP + 1) * (uQ + 1)) = (add P Q).y * D_minus := by
      dsimp only [D_minus]; field_simp [hvP, hvQ, huP1, huQ1]
    have hR : ((uP - 1) / (uP + 1) * ((uQ - 1) / (uQ + 1)) - 168700 * (uP / vP) * (uQ / vQ)) *
        (vP * vQ * (uP + 1) * (uQ + 1)) = N_y := by
      dsimp only [N_y]; field_simp [hvP, hvQ, huP1, huQ1]
    rw [hL, hR] at hmul; exact hmul
  have hden := add_denom_ne_zero hP hQ
  have hD_plus_ne : D_plus ≠ 0 := by
    intro hz
    apply hden.1
    rw [hd, hPx_eq, hPy_eq, hQx_eq, hQy_eq]
    have h := congrArg (· / (vP * vQ * (uP + 1) * (uQ + 1))) hz
    have hL : D_plus / (vP * vQ * (uP + 1) * (uQ + 1)) =
        1 + 168696 * (uP / vP) * (uQ / vQ) * ((uP - 1) / (uP + 1)) * ((uQ - 1) / (uQ + 1)) := by
      dsimp only [D_plus]; field_simp [hvP, hvQ, huP1, huQ1]
    rw [hL, zero_div] at h; exact h
  have hD_minus_ne : D_minus ≠ 0 := by
    intro hz
    apply hden.2
    rw [hd, hPx_eq, hPy_eq, hQx_eq, hQy_eq]
    have h := congrArg (· / (vP * vQ * (uP + 1) * (uQ + 1))) hz
    have hL : D_minus / (vP * vQ * (uP + 1) * (uQ + 1)) =
        1 - 168696 * (uP / vP) * (uQ / vQ) * ((uP - 1) / (uP + 1)) * ((uQ - 1) / (uQ + 1)) := by
      dsimp only [D_minus]; field_simp [hvP, hvQ, huP1, huQ1]
    rw [hL, zero_div] at h; exact h
  have hDmNy_ne : D_minus - N_y ≠ 0 := by
    intro hz
    apply hRy
    have : (add P Q).y * D_minus = 1 * D_minus := by rw [hRy_poly, one_mul]; linear_combination -hz
    exact mul_right_cancel₀ hD_minus_ne this
  have hNx_ne : N_x ≠ 0 := by
    intro hz; apply hRx
    have : (add P Q).x * D_plus = 0 := by rw [hRx_poly, hz]
    exact (mul_eq_zero.mp this).resolve_right hD_plus_ne
  -- Prove u3 equality
  have hu3 : (edToMont (add P Q)).u = (montAdd MP MQ).u := by
    have h1Ry : (1 : Fq) - (add P Q).y ≠ 0 := sub_ne_zero.mpr (Ne.symm hRy)
    have hu_frac : (edToMont (add P Q)).u = (D_minus + N_y) / (D_minus - N_y) := by
      show (1 + (add P Q).y) / (1 - (add P Q).y) = (D_minus + N_y) / (D_minus - N_y)
      rw [div_eq_div_iff h1Ry hDmNy_ne]
      linear_combination 2 * hRy_poly
    rw [hu_frac]
    show (D_minus + N_y) / (D_minus - N_y) = ((vQ - vP) / (uQ - uP)) ^ 2 - 168698 - uP - uQ
    have hcleared : (D_minus + N_y) * (uQ - uP) ^ 2 =
        ((vQ - vP) ^ 2 - (168698 + uP + uQ) * (uQ - uP) ^ 2) * (D_minus - N_y) := by
      dsimp only [D_minus, N_y]
      linear_combination (-4*uP^2*uQ^2 - 337396*uP^2*uQ - 337396*uP*uQ^2 - 4*uP*uQ + 4*uP*vQ^2 + 4*uQ*vQ^2 + vP*(-2*uP*vQ - 2*uQ*vQ)) * hMP + (4*uP^4 + 4*uP^3*uQ + 674792*uP^3 - 4*uP^2*uQ^2 + 337396*uP^2*uQ + 4*uP^2 - 337396*uP*uQ^2 + vQ*(-2*uP*vP - 2*uQ*vP)) * hMQ
    rw [div_eq_iff hDmNy_ne]
    have hmul := congrArg (· / (uQ - uP) ^ 2) hcleared
    have hdu2 : (uQ - uP) ^ 2 ≠ 0 := pow_ne_zero 2 hdu
    field_simp [hdu, hdu2] at hmul ⊢
    linear_combination hcleared
  -- Prove v3 equality
  have hv3 : (edToMont (add P Q)).v = (montAdd MP MQ).v := by
    have hv_eq : (edToMont (add P Q)).v = (edToMont (add P Q)).u / (add P Q).x := by
      unfold edToMont; rw [div_div]
    rw [hv_eq, hu3]
    have hrx_eq : (add P Q).x = N_x / D_plus := (eq_div_iff hD_plus_ne).mpr hRx_poly
    rw [hrx_eq]
    show (((vQ - vP) / (uQ - uP)) ^ 2 - 168698 - uP - uQ) / (N_x / D_plus) =
      ((vQ - vP) / (uQ - uP)) * (uP - (((vQ - vP) / (uQ - uP)) ^ 2 - 168698 - uP - uQ)) - vP
    have hcleared : ((vQ - vP) ^ 2 - (168698 + uP + uQ) * (uQ - uP) ^ 2) * D_plus * (uQ - uP) =
        ((vQ - vP) * (uP * (uQ - uP) ^ 2 - ((vQ - vP) ^ 2 - (168698 + uP + uQ) * (uQ - uP) ^ 2)) - vP * (uQ - uP) ^ 3) * N_x := by
      dsimp only [D_plus, N_x]
      linear_combination (-168696*uP^3*uQ^2 + 168696*uP^3*uQ - 3*uP^2*uQ^4 - 168703*uP^2*uQ^3 - 337397*uP^2*uQ^2 + 5*uP^2*uQ*vQ^2 - 168697*uP^2*uQ - uP^2*vQ^2 + 2*uP*uQ^5 + 168703*uP*uQ^4 + 337401*uP*uQ^3 - 5*uP*uQ^2*vQ^2 + 506093*uP*uQ^2 + uP*uQ - uP*vQ^2 - 2*uQ^5 - 168700*uQ^4 - 168698*uQ^3 + uQ^2*vQ^2 + uQ*vQ^2 + vP^2*(-uP*uQ^2 - uP*uQ + uQ^2 + uQ) + vP*(-2*uP^2*uQ*vQ + 4*uP*uQ^2*vQ + 2*uP*uQ*vQ - 2*uQ^2*vQ - 2*uQ*vQ)) * hMP + (3*uP^5*uQ + uP^5 - 2*uP^4*uQ^2 + 674787*uP^4*uQ + uP^4 - 674786*uP^3*uQ^2 - 337395*uP^3*uQ - uP^3 + 168696*uP^2*uQ^3 + 506090*uP^2*uQ^2 - 337395*uP^2*uQ - uP^2 - 168696*uP*uQ^3 + 168698*uP*uQ^2 + vQ^2*(uP^2*uQ - uP^2 + uP*uQ - uP) + vQ*(-4*uP^2*uQ*vP + 2*uP^2*vP + 2*uP*uQ^2*vP - 2*uP*uQ*vP + 2*uP*vP)) * hMQ
    field_simp [hNx_ne, hD_plus_ne, hdu]
    linear_combination hcleared
  cases h1 : edToMont (add P Q)
  cases h2 : montAdd MP MQ
  simp only [MontPoint.mk.injEq]
  exact ⟨by simpa [h1, h2] using hu3, by simpa [h1, h2] using hv3⟩

/-! ### Order-4 coset point `P4` and half-generator `G_half` -/

def x4Nat : ℕ := 18930368022820495955728484915491405972470733850014661777449844430438130630919
def v4Nat : ℕ := 14673962723734255200314198873237586429337747973199041533368185129026308523766
def x4 : Fq := (x4Nat : Fq)
def v4 : Fq := (v4Nat : Fq)

def P4 : Point := ⟨x4, 0⟩

theorem P4_onCurve : OnCurve P4 := by
  unfold OnCurve P4 x4 x4Nat a d; decide

theorem v4_eq_a_mul_x4 : v4 = a * x4 := by
  unfold v4 v4Nat x4 x4Nat a; decide

theorem v4_mul_x4 : v4 * x4 = 1 := by
  unfold v4 v4Nat x4 x4Nat; decide

theorem P4_ne_zero : P4 ≠ zero := by
  unfold P4 zero x4 x4Nat; decide

def l_order : ℕ := 2736030358979909402780800718157159386076813972158567259200215660948447373041

theorem add_P4_P4 : add P4 P4 = ⟨0, -1⟩ := by
  rw [add_eq_iff P4_onCurve P4_onCurve]
  unfold P4 x4 x4Nat a d; decide

theorem smul_4_P4 : smul 4 P4 = zero := by
  have h2 : smul 2 P4 = ⟨0, -1⟩ := by
    simp only [smul, zero_add]; exact add_P4_P4
  have h4 : smul 4 P4 = add (smul 2 P4) (smul 2 P4) := by
    have h22 : (4 : ℕ) = 2 + 2 := rfl
    rw [h22, smul_add P4_onCurve 2 2]
  rw [h4, h2]
  have hon : OnCurve ⟨0, -1⟩ := by unfold OnCurve; ring
  rw [add_eq_iff hon hon]
  unfold zero a d
  constructor <;> ring

theorem smul_l_P4 : smul l_order P4 = P4 := by
  have hdiv : l_order = (l_order / 4) * 4 + 1 := by unfold l_order; decide
  conv_lhs => rw [hdiv]
  rw [smul_add P4_onCurve, smul_mul P4_onCurve, smul_4_P4]
  have hz : ∀ n, smul n zero = zero := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [smul, ih, zero_add]
  rw [hz, zero_add]
  simp [smul, zero_add]

def G_half_xNat : ℕ := 9948139313319326567538585976434296874021944789429458993825623013113438161408
def G_half_yNat : ℕ := 5754705828006165357341407866267251848778924039034508968461663781341611574458
def G_half : Point := ⟨G_half_xNat, G_half_yNat⟩

theorem G_half_onCurve : OnCurve G_half := by
  unfold OnCurve G_half G_half_xNat G_half_yNat a d; decide

theorem add_G_half_self : add G_half G_half = base8 := by
  rw [add_eq_iff G_half_onCurve G_half_onCurve]
  unfold G_half G_half_xNat G_half_yNat base8 a d; decide

/-! ### Pure `Nat` binary trace verification of `smul l_order G_half = zero` -/

def checkEdStepNat (px py qx qy rx ry : ℕ) : Bool :=
  let t := ((px * qx) % q) * ((py * qy) % q) % q
  let dt := (168696 * t) % q
  ((rx * (1 + dt)) % q == (px * qy + py * qx) % q) &&
  ((ry * (q + 1 - dt)) % q == (py * qy + q - ((168700 * ((px * qx) % q)) % q)) % q)

theorem checkEdStepNat_sound {px py qx qy rx ry : ℕ} (h : checkEdStepNat px py qx qy rx ry = true)
    (hP : OnCurve ⟨px, py⟩) (hQ : OnCurve ⟨qx, qy⟩) :
    add ⟨px, py⟩ ⟨qx, qy⟩ = ⟨rx, ry⟩ := by
  simp only [checkEdStepNat, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hx, hy⟩ := h
  rw [add_eq_iff hP hQ]
  have hd_cast : ((168696 : ℕ) : Fq) = d := rfl
  have ha_cast : ((168700 : ℕ) : Fq) = a := rfl
  have hdt_lt : (168696 * (((px * qx) % q * ((py * qy) % q)) % q)) % q < q := Nat.mod_lt _ (by decide)
  have hax_lt : (168700 * ((px * qx) % q)) % q < q := Nat.mod_lt _ (by decide)
  constructor
  · have h1 := congrArg (fun n : ℕ => (n : Fq)) hx
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hd_cast] at h1
    linear_combination h1
  · have h2 := congrArg (fun n : ℕ => (n : Fq)) hy
    have hsub1 : ((q + 1 - (168696 * (((px * qx) % q * ((py * qy) % q)) % q)) % q : ℕ) : Fq) =
        1 - d * (px : Fq) * (qx : Fq) * (py : Fq) * (qy : Fq) := by
      rw [Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, ZMod.natCast_self, Nat.cast_one,
        ZMod.natCast_mod, Nat.cast_mul, hd_cast]
      ring
    have hsub2 : ((py * qy + q - (168700 * ((px * qx) % q)) % q : ℕ) : Fq) =
        (py : Fq) * (qy : Fq) - a * (px : Fq) * (qx : Fq) := by
      rw [Nat.cast_sub (by omega)]
      simp only [Nat.cast_add, ZMod.natCast_self,
        ZMod.natCast_mod, Nat.cast_mul, ha_cast]
      ring
    simp only [ZMod.natCast_mod, Nat.cast_mul, hsub1, hsub2] at h2
    linear_combination h2

def checkBinTrace (gx gy : ℕ) : ℕ → ℕ → ℕ → List (Bool × ℕ × ℕ × ℕ × ℕ) → Bool
  | px, py, accN, [] => (px == 0) && (py == 1) && (accN == l_order)
  | px, py, accN, (b, dx, dy, nx, ny) :: rest =>
    checkEdStepNat px py px py dx dy &&
    (if b then checkEdStepNat dx dy gx gy nx ny else (nx == dx) && (ny == dy)) &&
    checkBinTrace gx gy nx ny (2 * accN + if b then 1 else 0) rest

theorem checkBinTrace_sound {gx gy : ℕ} (hG : OnCurve ⟨gx, gy⟩) :
    ∀ (tr : List (Bool × ℕ × ℕ × ℕ × ℕ)) (px py accN : ℕ),
      (⟨px, py⟩ : Point) = smul accN ⟨gx, gy⟩ →
      checkBinTrace gx gy px py accN tr = true →
      smul l_order ⟨gx, gy⟩ = zero
  | [], px, py, accN, hacc, hchk => by
    simp only [checkBinTrace, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨hpx, hpy⟩, hn⟩ := hchk
    rw [← hn, ← hacc, hpx, hpy]; rfl
  | (b, dx, dy, nx, ny) :: rest, px, py, accN, hacc, hchk => by
    simp only [checkBinTrace, Bool.and_eq_true] at hchk
    obtain ⟨⟨hdbl, hstep⟩, hrest⟩ := hchk
    have hP_on : OnCurve ⟨px, py⟩ := hacc ▸ smul_onCurve hG accN
    have hdbl_eq : add ⟨px, py⟩ ⟨px, py⟩ = ⟨dx, dy⟩ := checkEdStepNat_sound hdbl hP_on hP_on
    have hd_smul : (⟨dx, dy⟩ : Point) = smul (2 * accN) ⟨gx, gy⟩ := by
      rw [← hdbl_eq, hacc, two_mul, smul_add hG]
    have hd_on : OnCurve ⟨dx, dy⟩ := hd_smul ▸ smul_onCurve hG (2 * accN)
    have hn_smul : (⟨nx, ny⟩ : Point) = smul (2 * accN + if b then 1 else 0) ⟨gx, gy⟩ := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hstep ⊢
        rw [hstep.1, hstep.2, hd_smul, Nat.add_zero]
      | true =>
        simp only [↓reduceIte] at hstep ⊢
        have hs := checkEdStepNat_sound hstep hd_on hG
        rw [← hs, hd_smul]; rfl
    exact checkBinTrace_sound hG rest nx ny _ hn_smul hrest

def lOrderTrace : List (Bool × ℕ × ℕ × ℕ × ℕ) :=
[
  (true, 0, 1, 9948139313319326567538585976434296874021944789429458993825623013113438161408, 5754705828006165357341407866267251848778924039034508968461663781341611574458),
  (true, 5299619240641551281634865583518297030282874472190772894086521144482721001553, 16950150798460657717958625567821834550301663161624707787222815936182638968203, 18287348554373663631422908601982906423545637673556070659665085088630157601035, 3195994787305394317705074717236914324077809845461886433533838442264079399179),
  (false, 2763488322167937039616325905516046217694264098671987087929565332380420898366, 15305195750036305661220525648961313310481046260814497672243197092298550508693, 2763488322167937039616325905516046217694264098671987087929565332380420898366, 15305195750036305661220525648961313310481046260814497672243197092298550508693),
  (false, 10483991165196995731760716870725509190315033255344071753161464961897900552628, 16822899191463256771813724222715007505997804748105685077895991386716774358231, 10483991165196995731760716870725509190315033255344071753161464961897900552628, 16822899191463256771813724222715007505997804748105685077895991386716774358231),
  (false, 13745444942333935831105476262872495530232646590228527111681360848540626474828, 12593235468414968750242085888471035041062129592669413010808753916989521208231, 13745444942333935831105476262872495530232646590228527111681360848540626474828, 12593235468414968750242085888471035041062129592669413010808753916989521208231),
  (false, 18153584759852955321993060909315686508515263790058719796143606868729795593935, 6508671331239705069506722850208743045976028031090591091395110337207569614260, 18153584759852955321993060909315686508515263790058719796143606868729795593935, 6508671331239705069506722850208743045976028031090591091395110337207569614260),
  (false, 6746289764529063117757275978151137209280572017166985325039920625187571527186, 1131369846817699207467818622880768934338418324444440514270575019143804497556, 6746289764529063117757275978151137209280572017166985325039920625187571527186, 1131369846817699207467818622880768934338418324444440514270575019143804497556),
  (true, 16928049722608597595603303603867784587481607124437215289320242908492463571317, 7146365008264901078149709207065336778482980225871062186676418911186804319112, 2494798624848473321143302689441553930929469712083539366286427247754959054164, 11497282753420845381865955576927035940186346202444119705535752076317074778086),
  (true, 10021699547290242611835832609084457845252160196122248438531038231471474898733, 8651694350100714760618955228174066662015745342508649359278818715600485827352, 19475637357110441561814406048647049444796842295124818171926002064914400164809, 12655145275285443037643931907175739282061523161152271705937637457338656835491),
  (false, 9860809853468951128597597891883512972484392092360794603529074875851277822067, 8228968292700160890373376357186111953622916386504378410249996944417485154636, 9860809853468951128597597891883512972484392092360794603529074875851277822067, 8228968292700160890373376357186111953622916386504378410249996944417485154636),
  (false, 21558547461902947569938305037086227351530871090181761107869216680831205349624, 19702938559792297744439110037002180313701770438495809274329011390573852425682, 21558547461902947569938305037086227351530871090181761107869216680831205349624, 19702938559792297744439110037002180313701770438495809274329011390573852425682),
  (true, 21190688890280414279287501995294752649986672674650851546253740631463828796063, 2744898290629477188075681906566844963995890991160159267267317674861571588420, 5514560874757896087729378626064652035644884011279810808594807679147870445267, 21228316408677953603775739858219883053865851532274867335156577464343059079239),
  (false, 8388236461462065974341166068217711414444641636115289048857500043767905595879, 727191138867541156522361791103764796837816614354412558596171066947338147571, 8388236461462065974341166068217711414444641636115289048857500043767905595879, 727191138867541156522361791103764796837816614354412558596171066947338147571),
  (false, 19958392038282828305097439323527011343610508193846924863544215607552347714128, 19527904125988019534623669229907519996930127445883934808446858092345660018750, 19958392038282828305097439323527011343610508193846924863544215607552347714128, 19527904125988019534623669229907519996930127445883934808446858092345660018750),
  (false, 141310357856049300218322373064718008328182977561998956443087222134117459028, 20874047254507133305846840034562806922038027383074884016561029193413180233375, 141310357856049300218322373064718008328182977561998956443087222134117459028, 20874047254507133305846840034562806922038027383074884016561029193413180233375),
  (true, 4353213848890960557829571272416821456937842020802576610525332356856642310723, 18407621804470387162996618492481966502173112029325794556605538195245148113252, 12494497362011071689575379058504023514052838018736354402953638058373169871819, 6145402779918551577126619095512235753509713596581863439271171357011343705836),
  (false, 16446893551900567090392828692330982546963207243251905427141733361932762416601, 19594097397923322564375765295299236041862710289382594262414460278332919227301, 16446893551900567090392828692330982546963207243251905427141733361932762416601, 19594097397923322564375765295299236041862710289382594262414460278332919227301),
  (false, 19865022042352649869548619323323610443858580108282349449560207066324309347939, 19294547338242701163086142420219573041919484310264369585707515986320598941959, 19865022042352649869548619323323610443858580108282349449560207066324309347939, 19294547338242701163086142420219573041919484310264369585707515986320598941959),
  (true, 9467922168183129445646226063119185835323505425585199140977403789590547677717, 17932886788018758769197060638703811786050929387145705045167664729258372125887, 12717154382134343058244239123259665737333928547441686891474905375411444205008, 2783058159615531098564951699848485986763952312533722550773165547633392545830),
  (true, 3383304035780796735514578927077485511295022889168288013043269396115359113495, 12050420638530765547225264401574795990479829723777312703941455928689152071502, 7231737094151638094050854420303476445036837153675646626155711343075143807596, 12871491775272978536462820413708045630709548597588372914007685304976925480797),
  (true, 12446763274538462704228738646735370768129604042888140830549813356349657848442, 18308152191471377140739832073182488131555192316150572894131233620448503450623, 15487914906237011239633307075071989255029875489696065231768647214101167917911, 4585107614147141390877626058544025857336372784797120532934288523683074471523),
  (false, 15999130637200666684788329896925956056199872929289130582012873150372073281012, 21592450054641394326141430470396311212278970168168937692931349737981301148071, 15999130637200666684788329896925956056199872929289130582012873150372073281012, 21592450054641394326141430470396311212278970168168937692931349737981301148071),
  (false, 4367010069849311290989003631528372357715356863275084152465239706701570376183, 8081388986663238740072455934537167040084309480130891225880805829423956113856, 4367010069849311290989003631528372357715356863275084152465239706701570376183, 8081388986663238740072455934537167040084309480130891225880805829423956113856),
  (true, 7895074181387738499197130161951163907128501413488654391096589010761987192970, 11683391390422143585567983708965339838971257956772056535919563167722213501164, 18911743523865595922060452160775266165532122514204724093675927186829142805088, 4131462539484966298494749229878439167754143172035683983783186110667736107584),
  (true, 2469698679169125785996251792837328300530438746919472792458182995835119142899, 591940410123893577194040164732274446464903757269938734405034174813228074057, 15752443594899879617658040237892350855498534430378846780782097802740736552111, 17571731348088601180215235754865786981359421382280177167796275727351962174207),
  (true, 5210728298202939696936033777594882693446340730069007424680955247547555372011, 15791497130233253625885139581377631092006350285611438232543154381328347861884, 8650706919078538711384035722342650814155296043475462634114897399550294661750, 2196037726614099821280383715117778036976730798896961213664615860628639522035),
  (false, 652296945459655242106923349099224501794619857200844958984926461578911788689, 3143490894062169722075689430343842984458119725860803208059109510713815739043, 652296945459655242106923349099224501794619857200844958984926461578911788689, 3143490894062169722075689430343842984458119725860803208059109510713815739043),
  (false, 11935417164089782972453679135846746252970268784329829486177485188689445683738, 20183822533393328773471148219596654558834342748986471494133161368926377937109, 11935417164089782972453679135846746252970268784329829486177485188689445683738, 20183822533393328773471148219596654558834342748986471494133161368926377937109),
  (true, 7911442653490922560709119873256713063639161295659505470010315771884358637109, 16053424705983006554907671850747176512452629930277539784512573057686758424548, 5823483784839717571888778767161427179342883800157296022071132067945208793763, 4777305341180295001803645098604514547187171832965346747216506862440310160608),
  (false, 8658839886456190609626122130649761688824874485437037008074479521728421362642, 14869407829521208882934487412261315992532180712888726007965436481171127521105, 8658839886456190609626122130649761688824874485437037008074479521728421362642, 14869407829521208882934487412261315992532180712888726007965436481171127521105),
  (true, 8894622492257389658305433973473279390416863086303487078842585243479111790193, 19800539310400245807511854194748084930741896756468547421853951450971545929436, 18318878744818650877250074399572783645973514594763411828446835983614347067283, 3109822683742552273407566541885823969588225688422703409503701662330902594664),
  (true, 13945922985214092236916594940652807582970037039458136547792068862449933141265, 19378482003216995556047081232303864949621661829374751170279049055209794167733, 15359074385156193510471346862891590161330266966783600464478848552723728212392, 13221073971404602372433555593941747676750660100393977771755706724827020949093),
  (true, 5354667289923799007519108324896556345510057647048133361828050155617952530905, 5033975452019446342553391838402646357309684491969415739013471069565464076193, 3144067913204323440001134802115950730341505617678675910974288677147485594582, 5562915503199201160365486177621295338553046221407429572057765552142425179302),
  (false, 21236094042207495011978277068193490624910998145290470889151894121887989696732, 6977723673412538029828539995569458424247847052698837046099625672087887143209, 21236094042207495011978277068193490624910998145290470889151894121887989696732, 6977723673412538029828539995569458424247847052698837046099625672087887143209),
  (false, 14414546882272769170992392727518582674692492030963010688452969747594646765198, 16010191516143993156454702746201177888220083276761275145540546178303457288080, 14414546882272769170992392727518582674692492030963010688452969747594646765198, 16010191516143993156454702746201177888220083276761275145540546178303457288080),
  (false, 10206966124231381642137361705700560425074298062949557139472268118780632717397, 2891568668620268170155791207682151036173146342656709038718824101083976183044, 10206966124231381642137361705700560425074298062949557139472268118780632717397, 2891568668620268170155791207682151036173146342656709038718824101083976183044),
  (false, 5862486591143714458790277225999530713897186283348168634547656064287783992416, 20858007793628777242700057035385280832921721837966225871688598876123607723282, 5862486591143714458790277225999530713897186283348168634547656064287783992416, 20858007793628777242700057035385280832921721837966225871688598876123607723282),
  (true, 21254543279603376411195448478905617392760047998369119032945059221049993799965, 18264255147949034080962100777267526495222559439826261912813853041808962241636, 18274585070384460608268486296441546112552906749189433812089495728167361216235, 5579566687806769752325997326892862942682734610479898112835878712283937953526),
  (false, 14335107210777092291013071423547075632076735809850390020266542630517837741628, 12488394929239398518272924740182110594232669603647064847934403336204671395617, 14335107210777092291013071423547075632076735809850390020266542630517837741628, 12488394929239398518272924740182110594232669603647064847934403336204671395617),
  (false, 13495346866734288305387880524530487454676970950640235274462057538445829850605, 13205388565931669336729759934955172264668637410143207199097691965102552962115, 13495346866734288305387880524530487454676970950640235274462057538445829850605, 13205388565931669336729759934955172264668637410143207199097691965102552962115),
  (true, 4689157247955047371606603387772231232844018034586174835375402713174772150378, 16395064789968308276335452419374071670532334621069673913691219506662043174485, 12577945750209441184238040570113286637475360502560498726032444491910613067671, 8459313465070023509379359415889987982789136927170152897255651774173185858871),
  (true, 4001656597263695411573480878288100642621481248930415741855386457852835062944, 13562648084158447802019234200697425089581195292010315656997441387201360430625, 15311729671953075392064136111021280630933919230333781785476587367267411961130, 674736924173070222353444161885996881369861369422745407629435545501320940491),
  (false, 16645420282219465050536642341700746015596710231037345463399744341571131172831, 5194436422221725118685343143672269069948941135793560632310551640708682260450, 16645420282219465050536642341700746015596710231037345463399744341571131172831, 5194436422221725118685343143672269069948941135793560632310551640708682260450),
  (false, 15630179630529490236815891507330324009365973219920262343344015778577889172767, 12540841850384233766753132927159395066642125729504294882183262358641084975510, 15630179630529490236815891507330324009365973219920262343344015778577889172767, 12540841850384233766753132927159395066642125729504294882183262358641084975510),
  (false, 1755587212633993959755822080862297886043215726150711574558711261102333618959, 17571525862772508174483729452749097966720798916475154392991825423178496309707, 1755587212633993959755822080862297886043215726150711574558711261102333618959, 17571525862772508174483729452749097966720798916475154392991825423178496309707),
  (true, 6393290598255167112123537221359610854038847360663294828932728976547480499515, 965737261938098745594444102652080963976589299524995648387276510557022367943, 15806510297227537952903139824916038343721563707221912199537748225982224125661, 13295758258152568779139563355080394447178001851090191391501450399407608528725),
  (true, 18935451935119452438786532527646941161405261951255142206195885107232713655726, 5469572711228339295114885080829202245732496018713490554965965337335217488939, 15196014791675868876077389266514633433280531965838906384148701229714975040006, 12570654339280693216267046579666449198038381908244024670523207132200770209642),
  (false, 13812622474685738373509288683723090325085585705468727534883106526341652926791, 9558397317471641472971151086288082999046911835196324311448040096150043511864, 13812622474685738373509288683723090325085585705468727534883106526341652926791, 9558397317471641472971151086288082999046911835196324311448040096150043511864),
  (true, 8865822374048787321822439717302821765048350705226233467096512806846048934355, 13237016217685944029786198968614470220570652101270483842577899533714072948457, 15990579926327275575699279839589320584507704439689806229807793685775657124512, 7985734005031207863667612379636863967791606996862418937020419611083312303322),
  (false, 19018200439366022193075387786015475261975619237628814301617323586888521926643, 21256881853111651425233850551468527255955868375695226878319636789361840346240, 19018200439366022193075387786015475261975619237628814301617323586888521926643, 21256881853111651425233850551468527255955868375695226878319636789361840346240),
  (false, 6774912564616521228327712700702933061682606596907935305125169346631346246270, 3697366393009359423364646960029148617355132417640036112006559099314700128529, 6774912564616521228327712700702933061682606596907935305125169346631346246270, 3697366393009359423364646960029148617355132417640036112006559099314700128529),
  (false, 2643396701110915632014782751090734461800978522247858719438392600876834965786, 12320025159822736026802852100707140216327610425941831418894957569020719918506, 2643396701110915632014782751090734461800978522247858719438392600876834965786, 12320025159822736026802852100707140216327610425941831418894957569020719918506),
  (false, 20569432177572227283872637791666919176116615003413472872211427406946111689740, 17736804348853945892191965519901708919618185822083709018656920858992911036918, 20569432177572227283872637791666919176116615003413472872211427406946111689740, 17736804348853945892191965519901708919618185822083709018656920858992911036918),
  (false, 18811281968455371119589887352628052360917675967093514887650853739289908962599, 9530443226356592330610283074731112428039850468340104780866587397190531091566, 18811281968455371119589887352628052360917675967093514887650853739289908962599, 9530443226356592330610283074731112428039850468340104780866587397190531091566),
  (false, 7490431166503716657486476678443903117260031304591331033560139423194549980983, 13724884478018952459250039136102395794777511517225282734087812445735058030524, 7490431166503716657486476678443903117260031304591331033560139423194549980983, 13724884478018952459250039136102395794777511517225282734087812445735058030524),
  (false, 1057101923614311935345164541802370386108617227030674266666832284291533018239, 9388930669449636638587728061597875831674733167805725200932741956950886873628, 1057101923614311935345164541802370386108617227030674266666832284291533018239, 9388930669449636638587728061597875831674733167805725200932741956950886873628),
  (true, 12630752859266469037369035026846276861309031749339094062093178387574289531865, 3432664833066456442394276083991719811321763824150891806185228818550494989623, 7222897853376390952801048289146047999834671193790164147112916829864995462171, 7020543406955129031242682906241399105886793731806841488317011664072829332025),
  (false, 14902770934055142089459922547056013631359434809198155959829879772894461637994, 2995206900156076596094913532429650457300057331615480232863346800464005954520, 14902770934055142089459922547056013631359434809198155959829879772894461637994, 2995206900156076596094913532429650457300057331615480232863346800464005954520),
  (true, 11655187959329577298165207525909447721720638968009018182509421224216864951274, 9637910573328351273537794298618157801641357604165115841248310862394184924645, 12195312724573596032679018051269370839003133327022716035603273535980679393820, 9164513392750366326689128252901277822354326959009337195893964988856729543688),
  (false, 11929111562128398243396753621553891274084228875078617700202576348485359075628, 9754987279637903555421354547379346884592335205188390234655590672458644949565, 11929111562128398243396753621553891274084228875078617700202576348485359075628, 9754987279637903555421354547379346884592335205188390234655590672458644949565),
  (false, 6633556028394595947271591192134043895122797408070495074458304722424121875421, 16910039033872527001151277298079588248399046391697505712554420336523380304469, 6633556028394595947271591192134043895122797408070495074458304722424121875421, 16910039033872527001151277298079588248399046391697505712554420336523380304469),
  (true, 21247736766904172084093362457265296353085456384581049485809724532329548941542, 20169513064248578509989610307512300964715730486093919257416637634574558269115, 7985212184215581139026157490012386929804083599061056924879957524029965236996, 11960269449497971348654143953720877545253720710965069120845214925947166595650),
  (true, 3421376656343735716289367056855481240438065967413630560721312909320739118725, 9200476864009156212617489789536836027565622250602284925187042334125342651411, 13774573047637827468220589791813486116745013155868086429806676075570942110785, 15527013078665644382297784893188919318157696773945417839810128055134465056088),
  (false, 1476440923951283401177852180338303875406765324211103190498308129734849274112, 19566814506568032344413571741271929908759150953170009332869854001745683081686, 1476440923951283401177852180338303875406765324211103190498308129734849274112, 19566814506568032344413571741271929908759150953170009332869854001745683081686),
  (true, 18712895044208210171052797681584354835714151560466774625141215701526502430573, 9080208444804930807923442792931908829537114422930335303272541992673561819683, 13705319530349986042884418556528015954870334257189101294974031926641213535398, 9822208240371284396621476354746339783403211607979533120628619742665626386519),
  (true, 15525469775741006927367113533074222767115518803981102623076248756667831380649, 9478416674659552483432798102091036321833893572675870901353712228644532592660, 6315797087613621768516650046138367804112915539828444807654494786585304139147, 2110652897210757623826820539689925923926416816781969688545286015902712563492),
  (true, 21355460120681015663606757158409577511924122600985527444803275164855070901522, 3884643417422320430091964283159384537681392573039477870427297571661594659202, 21508627727827795052137453433434162222512057508011026862728824287084870361326, 10045803199408150639882362562545288599231796202468696044871244143385912956015),
  (false, 20174870068358826398273881167170340830351341645610951670468653016344326884738, 7102941596909928021274962157779641060812342945231923711825045843366154318685, 20174870068358826398273881167170340830351341645610951670468653016344326884738, 7102941596909928021274962157779641060812342945231923711825045843366154318685),
  (false, 3402242295888187755775524520204347976473136132334837202475652287554882126778, 15786672055549017085287567544884668109095910343425243971927067376842010533060, 3402242295888187755775524520204347976473136132334837202475652287554882126778, 15786672055549017085287567544884668109095910343425243971927067376842010533060),
  (false, 6200501766499896510503095577199661442056089345235200827003804143233133087663, 18800800972862976406181306252573934282143556454565620928857986070672643365014, 6200501766499896510503095577199661442056089345235200827003804143233133087663, 18800800972862976406181306252573934282143556454565620928857986070672643365014),
  (false, 3157117624763848822650107734186323842959423739357078376579300361639374805557, 19799774656559827652995294363582250077852071410842116213327972593717439512640, 3157117624763848822650107734186323842959423739357078376579300361639374805557, 19799774656559827652995294363582250077852071410842116213327972593717439512640),
  (true, 18737800112007945755343173605749411073686259862242994422165366378163575922835, 21733591178472939401364103888285481316510480344825016156198716504983897963346, 20412300912711526557393123994393929347341016670696869510947944886149606935206, 14682915638744710576440255175661710512973011547202961860029450626232313148000),
  (false, 14532395789763381747192580745855646005682997090828613772589327467796566246458, 17661815128585420719695099663933590966963225961495183390940457658737435081327, 14532395789763381747192580745855646005682997090828613772589327467796566246458, 17661815128585420719695099663933590966963225961495183390940457658737435081327),
  (true, 12833680322819056948678313442780216864278531227816123807732721592797916915633, 19570029715427997498179118402707238497700679248004325894359184462049879765947, 1016188172688015623026655494592308060025769017674516829652536752091750205149, 11473837613538858945612007426445954222345304959044412436238082557041798405575),
  (false, 16066142322057368190120764709037802475294630988420016534731465784067565040768, 20998247533190467258051345190471195547115396176358297442428682213826110341030, 16066142322057368190120764709037802475294630988420016534731465784067565040768, 20998247533190467258051345190471195547115396176358297442428682213826110341030),
  (false, 18087314627532491722656430671247687075030645297657108964413566257067858827330, 10648067993266519545174467591162934873527076980915820161749025619011553671295, 18087314627532491722656430671247687075030645297657108964413566257067858827330, 10648067993266519545174467591162934873527076980915820161749025619011553671295),
  (false, 3282520969679243090898912364781000061390575045256037696562650854224420173082, 10455247703239852354242252446363747409965627271999603579579637690015475401376, 3282520969679243090898912364781000061390575045256037696562650854224420173082, 10455247703239852354242252446363747409965627271999603579579637690015475401376),
  (false, 9380543499499736924723555629259097258094948982268050005956996738095878970864, 9132331500187785254918681381246516705290628442275347716094557859933380430040, 9380543499499736924723555629259097258094948982268050005956996738095878970864, 9132331500187785254918681381246516705290628442275347716094557859933380430040),
  (false, 20457026834023034657428601833192428798819253382342855784499552321459440115782, 21557492518202566042873246293099676959853994924628829710106514592100669850032, 20457026834023034657428601833192428798819253382342855784499552321459440115782, 21557492518202566042873246293099676959853994924628829710106514592100669850032),
  (true, 5047631945686319258677427733984612018613121484061685291634451181890523522007, 2717000576447797888093794938053182987674578580872952986392787744507403686303, 18500998042498103773205839282227099965890207037368187329525603930667101611468, 12194020579698906360517114683631805215225679225024935491098600326950431994797),
  (false, 1274287365676945100771356280623320611532368444153862613384591786218022946523, 9438202785637069931010366036498839987932666512347126612893906360833726200262, 1274287365676945100771356280623320611532368444153862613384591786218022946523, 9438202785637069931010366036498839987932666512347126612893906360833726200262),
  (false, 17695425479140161571152941023601770403320110030553449637753184194063885590792, 12553207868393508096810708510476890478909154106205952154606337015580020480924, 17695425479140161571152941023601770403320110030553449637753184194063885590792, 12553207868393508096810708510476890478909154106205952154606337015580020480924),
  (false, 21596614115510711958301717075074284398773162316790103393360741163995328745290, 21736051813255726186369191811729610934269989779555223938215040258633198338047, 21596614115510711958301717075074284398773162316790103393360741163995328745290, 21736051813255726186369191811729610934269989779555223938215040258633198338047),
  (true, 4839029124744129294500717876468977299242734951862688344453626891590472302393, 10607688659235448406678140471181511901165289558831796180595087895206322811283, 6615727086770030173206617286811691875680647880803811572529837344780134408802, 15666660517325404429991539399997021470394643191267304183781569503956118722364),
  (false, 4116382656771751649043465055805847119542311026744324563289975574347759653087, 2361173531216496367734497947764088560095058927855235040672964539571450507869, 4116382656771751649043465055805847119542311026744324563289975574347759653087, 2361173531216496367734497947764088560095058927855235040672964539571450507869),
  (true, 19955865857306777982225251829222419863623318969961306359782435350057135404561, 14886576324411812364170454957096103255497706412885379033223461890127722635845, 19956537955117160870007145686926311173543049883632597658827147793807316924588, 8165262227946964129249343675162085292483746286587450843656069677171372268315),
  (true, 6277458351819326649410518976713832035681913084345801284777751811662876113621, 18711641002018072521432299141331705672853491673230515762033277666713045789991, 6485434512050933337534855787185881718961721480208879204979640343482527854722, 13462638603596269180440648797528627738113119080994681395703535263808901167192),
  (false, 11163426829988449299415541027062336896257032704035955586637158179401633312089, 21296047392384746243531435601511638210198907536480208568478603639917987621919, 11163426829988449299415541027062336896257032704035955586637158179401633312089, 21296047392384746243531435601511638210198907536480208568478603639917987621919),
  (true, 9440317614678571133391535558693192780541651825315945740646869677315889933257, 21472358183850350078009370034219984173122597053510654024738408490888084040566, 8148471497068443565321803687703724634636061789703378770425174964357859956544, 10194774391864652034700255163302402890201087903418469336199927211589898354916),
  (true, 3878362563085851272832757247371477377928215438679942643671048705743117350005, 6410226873739203058123963191647791246845570226758682423626217264388946531311, 19010289632111339402668965553428915061271836731470948664140603990349061255948, 10694397270541994928101184251193271002945958658476554768659162737649943811904),
  (false, 7048404901714615898576944281093345700586948067668682454634001203937128680779, 11110884665972545482088430454066247347573510085568166325083908012626451361766, 7048404901714615898576944281093345700586948067668682454634001203937128680779, 11110884665972545482088430454066247347573510085568166325083908012626451361766),
  (true, 13556375097223985691536122765191039692681242000137801007288449231587396944887, 1705671781981824360632050333102346384456298736943240058460259330317634331492, 20870733905237204211782911041027697134047882239702241823622283156685077303963, 12797768626422806641983436316855737656460488659743680476021049002377878007488),
  (true, 8352147262152140198300806610792716981590550436613182847690523001202456666002, 1112051744486327530038654768011091982460952850552176136543923640968016801476, 20882497128666306168782623546278177804002038951722853394494029024706530207935, 14540327461257730220973587513539282967846775575397207208422607429911208484054),
  (false, 18427368037092442896501798276748705226802939214388673563776878287599215496440, 5955950598542822708653836011414858953751371853376399251311749634863271448695, 18427368037092442896501798276748705226802939214388673563776878287599215496440, 5955950598542822708653836011414858953751371853376399251311749634863271448695),
  (true, 6491994933961610944680420850983577105365274491879431005401969800984673563160, 20063533936645976299046196356540701539039551961095941672110164479846875349803, 8827688949270394679186574122997178571603600491350097054773666729309333915888, 21696264599258480786389435512648744082328218531649420738054792717466592973978),
  (false, 5459601841021399931228897545095226145563672485647821482794412257302301493000, 20222504706591823144551362700933895400130673057296042979620285439789705359613, 5459601841021399931228897545095226145563672485647821482794412257302301493000, 20222504706591823144551362700933895400130673057296042979620285439789705359613),
  (false, 19604954969452224122362708772961415470507888601089802101866945062976227868078, 9770466952417483126114311711456884870451680813766648829657464798416655157048, 19604954969452224122362708772961415470507888601089802101866945062976227868078, 9770466952417483126114311711456884870451680813766648829657464798416655157048),
  (false, 17703429901940124505963562643991903156217282632362809165584040818933196515545, 5368862930773452423086766071367325604273578430208987736144674308418948561345, 17703429901940124505963562643991903156217282632362809165584040818933196515545, 5368862930773452423086766071367325604273578430208987736144674308418948561345),
  (false, 449513061914981198700011015740720780687698677124355340448629071502981070733, 10281410113939914885131902654833965502819550696541220494919071719314522847456, 449513061914981198700011015740720780687698677124355340448629071502981070733, 10281410113939914885131902654833965502819550696541220494919071719314522847456),
  (false, 12903046150718647183748068938997178743571541035717200881221193402042678801081, 12197225404601718508200343906698062090801670235070159694419629698396537767698, 12903046150718647183748068938997178743571541035717200881221193402042678801081, 12197225404601718508200343906698062090801670235070159694419629698396537767698),
  (false, 10826600140031930769637173245427456298957802528952875518129347568502677904982, 8918912369102132552072029612431433969924181221798193706261632424019158124581, 10826600140031930769637173245427456298957802528952875518129347568502677904982, 8918912369102132552072029612431433969924181221798193706261632424019158124581),
  (true, 18641865591550426725214461709272725849469967486085425506680461059733569460228, 2846189612778066442938843655472360830843954757567645350225211776799662059742, 20034440672100771438400620800783669845865729365499759681374288288616161138160, 2408927289948859448236228330473859296275206432970008129036017153466043403900),
  (true, 19607417690450906120587072372531294797679964407623556108559086718393109495142, 7004082563728082746621156668783118507046370774449058152271174177191969474419, 17875327036335993253935677259172925098337700134941059161942473082240987981032, 239688285182559824369955774842941534032254532607315716496193344047260867338),
  (false, 14678091081793244767513132567426976174797629090335923245584905411099727175672, 14288524397081795016474577961070353344956315090512626800773399410646191145975, 14678091081793244767513132567426976174797629090335923245584905411099727175672, 14288524397081795016474577961070353344956315090512626800773399410646191145975),
  (false, 6158992522152995913812784822776994982119321418823585805215363098829619805008, 2419296058730019704902272142543885026072669734206284208653357129880642433527, 6158992522152995913812784822776994982119321418823585805215363098829619805008, 2419296058730019704902272142543885026072669734206284208653357129880642433527),
  (false, 16701959244730081743213792193135323931815576434738251310340305287301131298057, 14159083814607759098976852941615485916622397699548379975866038658243541715530, 16701959244730081743213792193135323931815576434738251310340305287301131298057, 14159083814607759098976852941615485916622397699548379975866038658243541715530),
  (false, 8963655744367426483277867277888348712127531143180372915135608237015311526029, 15572506786661617452292225794694412371271673983774677473394911003852359746355, 8963655744367426483277867277888348712127531143180372915135608237015311526029, 15572506786661617452292225794694412371271673983774677473394911003852359746355),
  (false, 7180525284515918522953761044403576504348884084900570285924092963052687207714, 7978767618748484334194473860452130674451868899857573250632358953075601826303, 7180525284515918522953761044403576504348884084900570285924092963052687207714, 7978767618748484334194473860452130674451868899857573250632358953075601826303),
  (false, 6174574413998881503408187712018518907432124390667665947000590159998175120390, 15056790134519706040138180088566634865456884055195047933903838654610634499724, 6174574413998881503408187712018518907432124390667665947000590159998175120390, 15056790134519706040138180088566634865456884055195047933903838654610634499724),
  (true, 6632238440938313223145016718117932351337069101254098775260578685525062542272, 16337501141597859323289265443038990776005930860848706680536046445280424379371, 12018586780552593176969944383543687430051635133260304399992335052860812304811, 12266613624834253622860857119248143432118661258996077205995989313467111605177),
  (false, 19494438288568527045847737905127453684241071316261589113644283680854270804869, 7265270963655460636230241392426398098701230434633450330834850118222850965556, 19494438288568527045847737905127453684241071316261589113644283680854270804869, 7265270963655460636230241392426398098701230434633450330834850118222850965556),
  (true, 2075941875752085488553629379370816331955451676779367061662648517757870733096, 12780523647430386069972207023833861482377763789486963108493991246153542577868, 19771353079982145753111246040258009742806610434718407691318091414637321209884, 19512040726515473619485015943906012850186948420035217505618139864259872767114),
  (false, 2295025715969722787969347236870680999147208650844533928923314475333312966746, 12605861060169355605244379497069429588807356338132517518419735025811924814668, 2295025715969722787969347236870680999147208650844533928923314475333312966746, 12605861060169355605244379497069429588807356338132517518419735025811924814668),
  (true, 293297783167780554914626496076916015293560305834946759624094739446695504740, 7081163476744468887368123496505029680531534980984420978920841361215020251584, 17416081902901074804580115465313698290423805259508836474458188063435265937226, 4346467845172617488590768338604220819592651684350370786695862992162758200717),
  (true, 997069690334025895172857190557879754893035675200386728748696574088207138139, 4746705163807639150314552113748810002424110486438517889904606837128066238445, 8768609146326666002676362638542482116241872102627582513622409328201350409952, 11190613336660060271023594043447925717861093612752997327947751798007741532859),
  (false, 2704993023908164185502893907457736611490594873513011997419595134698334797752, 3029366040567334739981664123811513388318626023021828158516058518841830132279, 2704993023908164185502893907457736611490594873513011997419595134698334797752, 3029366040567334739981664123811513388318626023021828158516058518841830132279),
  (false, 8730411059540156300194783418032678714440456981332992050700085885940932362298, 8211281773809532534873862560032991184944220139430906791287448904655802633180, 8730411059540156300194783418032678714440456981332992050700085885940932362298, 8211281773809532534873862560032991184944220139430906791287448904655802633180),
  (false, 19475866133256759537300941547800117850819452174561592246875055664304833763458, 6788781232088324194716698707838092603721815217078191983168122237409634216252, 19475866133256759537300941547800117850819452174561592246875055664304833763458, 6788781232088324194716698707838092603721815217078191983168122237409634216252),
  (false, 1807089243446010772932798351007376091963857169883136072722187593170740032556, 14389308786937194526993573794732917759741198721333739775740912183907405681056, 1807089243446010772932798351007376091963857169883136072722187593170740032556, 14389308786937194526993573794732917759741198721333739775740912183907405681056),
  (true, 2488689421152924536788358394086422802443346625272050037510906554912995521646, 18912155819889844056544476033618037017502863610195857343975582750997283161018, 9527420893354008723995817231384765064375633749408087767471489659528393898147, 16578687723613195491787202793172513199469029954335075295790605221706989305098),
  (false, 7793845088747989336430346876930824748981504094249495778364151966060948771680, 3084772005681634031535276207513582719641475934817344442370614636149930366940, 7793845088747989336430346876930824748981504094249495778364151966060948771680, 3084772005681634031535276207513582719641475934817344442370614636149930366940),
  (true, 3094298484546149685155659599022192685907270204610658572091662330957374844434, 6573840086449749922319630387003385733419890093818383630508136723591838255676, 19195967783791117776267585555776320258434359015605467880518312113479138518376, 18551067846787440014095207534494367891707154103214771926799103017030594827346),
  (true, 7998926143588659540826032972596953581610962342758063386146601691625926817710, 11902134337381989626934155451987526841260096240284068675217424480799092816136, 14455370059147024264079452939431152233163047662079305387860071009765523811139, 13759974868086946976943051663014045021562127161704182280185279729636891286599),
  (true, 2898636253636551137389552541917978497775783195756846277644439275984504651790, 12545380760894308022508213249840210913705274331352343913441586643351508742298, 1105734138081340736243263029353848017577944242790910125142723312006708902398, 2345979603790673693345180672109644623000033726775537745374136975864850025221),
  (false, 12021364332554266648733713363848181030890959516572574922435822249352942213000, 8612518815463387420462528138323605585421516977085959663272270720315156674214, 12021364332554266648733713363848181030890959516572574922435822249352942213000, 8612518815463387420462528138323605585421516977085959663272270720315156674214),
  (true, 5457552952860714754634285114154532574480535639463385454518403204407480463588, 7469360687088972094714387765301020472279085605960805601850141792894443311573, 17440674540238333081434193163566063933651978814922796364605792551095050100518, 1830654189550878062468465045169958191022671151493634864151056900469989184028),
  (false, 3109237770829574294850587206294296046895835073064693760951894699437976216741, 14773917225666447131286628568070608399050922054394317454308382237018255462057, 3109237770829574294850587206294296046895835073064693760951894699437976216741, 14773917225666447131286628568070608399050922054394317454308382237018255462057),
  (true, 1278265819174926165497813529474184536985714617912643153656369298721019167846, 21135161841324928048411721061588663069526748870874301933510563033531651331278, 10632428022129685558992683051401920485483553630255395262584838686114408745530, 17411768363830013886684950451057532062007148465316437839239465774071784971540),
  (false, 5378041895721451249791824804530293558576140760833498151161327241767611231922, 16407743308760577067132757212246741808948669723751905319809776479397510632916, 5378041895721451249791824804530293558576140760833498151161327241767611231922, 16407743308760577067132757212246741808948669723751905319809776479397510632916),
  (true, 19917311656835582312156079226529590141266723585439676687332290727553429635530, 11346174384621192724773990739717609024746891419063589520224572317193255262045, 4930116864977017185433919324907098739533655785944650194379419296979426012440, 20342309472460386553371388307765673268866490020600580053706577046060986047538),
  (true, 8405263573654869892911794838578026498365861964880350645777966700612242315640, 9387711619233855732509648391839777375576494514051451966584122253761391724825, 7644158088230583922243321946669353309524945763475353978528064030193106243825, 953436993698013569826995754557657752763697672475921748975288452997726535783),
  (false, 7215811452887197348718935585465903934936401019425631152817535982748630414243, 7278427331196124860488612397785247297278755431001587243514149998819820264369, 7215811452887197348718935585465903934936401019425631152817535982748630414243, 7278427331196124860488612397785247297278755431001587243514149998819820264369),
  (false, 3776499262808373414340494893123666015320581412785770470196570481202374495088, 5052301319616526055987959247858105093816269476974221276346442387641928457907, 3776499262808373414340494893123666015320581412785770470196570481202374495088, 5052301319616526055987959247858105093816269476974221276346442387641928457907),
  (true, 1350086059880258874081607219885425185152805134919798127416336677624321072481, 12613563782016932961004559947677747709650792917995523089177410596107335963587, 7994764923500933761063136923534488042014943098911242832556585599706203255390, 7344202225462715889606263001485779254858949071525582757192660554075159402973),
  (true, 2588534267340374612729969133259430847479921534693878880496840818989375885473, 12377391317587789784914675330770414558599440680532427257119846405247837997931, 7201686734832853473199374802859696226243373332865413412385686904822942738761, 15379710682663162741078334982245973963499545333930675578741182889749310503638),
  (true, 15802696534035808672737901201293759546846993268974777204058088601102047486295, 13939617802320162838466263737258467215712815504852030303507583993707216624492, 14103698760555309924347071565169476793570765973580012993061924059324431243288, 20650092328942039287677191268313338922462182664362044792965128827601888610199),
  (true, 9325453416301339659372128010185059147512373168926763266949228185194136268004, 1318015240655980378044557258799514079260386373811390318039910101420752754261, 7865806665033308781830402786406991017869729388340363151951635980940404480316, 364303680587229514840231417472864362502957267822413921776895411015350175071),
  (true, 13241539460805298726229601598713000378249834918561731350149255744554257747703, 21548975090434178469228181301926977371899868611449886418128725006355788778555, 1686259178591901502511773014220576005954778448428549802998389021275499247033, 17173040197539204506930834535137704581607656841900188459757070330697875292639),
  (false, 2232704568939443636152848670480869431721390150263847000659849852956891027927, 14303866928275046350282302153864437360547034335952199889725217663111493064302, 2232704568939443636152848670480869431721390150263847000659849852956891027927, 14303866928275046350282302153864437360547034335952199889725217663111493064302),
  (true, 20977392269002928197559064810152601826271196411001977047573839898255135821555, 14580774331390312007431528347144620187261692423719439923007630371761188634836, 3968674066719701745106880982809296659825548275773037215571932616455760833117, 19200106120154885243095984001425691074701988753462634757376928541516241124394),
  (true, 19726967823177936769615913475876338307496769640958076174878222748194058720623, 6017951758608295542308671811118827639584289873175875259557009495952473870650, 5843576124807940538553439051323988984236568497095328048447374886235164338477, 2449849493397685688333511458066278665053804809538195675755186668765322293466),
  (true, 14689537512843794574878187970770188053059347733469262116296005853100843881422, 3525968922322868925035313047835181022129846900057531632733372464143173549633, 20401064880686018658856008139011840991646455320964409380619887641306112857016, 1416526186603699319806488665660673824999387813565659159214645379018427446107),
  (false, 1768393705170970602357371392605844434771098324037730311826301363205208295618, 5101465249094073937811897981446666809486755097242437701427065970165618986805, 1768393705170970602357371392605844434771098324037730311826301363205208295618, 5101465249094073937811897981446666809486755097242437701427065970165618986805),
  (true, 19838482709412396525722356203371623699947808066515380255710975193537583933096, 10617728067306019239893326957390515788651702843200747701898645265651786462241, 2186701174967444701880753340771873006738984654460484698908190116454789122890, 12119277648591773909527391594166266003414119822022890606610802637765343328988),
  (true, 1212987935544854570689199403445595316715801705764692933457867891843141913670, 321719181387770956084592507708636110818087047497033990298836370751711509049, 9333287517754951201241263833295743893132516161537668263348989771108149273891, 13780934974528940223650756770663098346516350938794829336110610162064584073674),
  (false, 5259460769641461778996700360100637572396813123722500980372551359633523440342, 13736073710273236658291165082461634446990030254792460437505279097868760685659, 5259460769641461778996700360100637572396813123722500980372551359633523440342, 13736073710273236658291165082461634446990030254792460437505279097868760685659),
  (true, 1201816386894167299476673791160879297198694018469883546852718310555841863434, 13406540354058313852662164201612587101438031509630650010800558549144926622991, 7550298852010289622970492455093089825634727963873573631816592220336951767159, 18646308209258947226288268822177009566283278158954698713187761469154112151923),
  (true, 19204284726304700713751243317862362644418422493412940226018003661205270926716, 19904799996154276482213308081992174340356248826947167114306777731495071321813, 5208216154519246096165581670978859545644795183447395481659974544219282987183, 10555274737624461546698072396465131676505874957206595683916797983059436466298),
  (false, 18222021436433272625879583975945558026774406428981221348865964272385153398084, 17705465170945056732146706680113692053905574412155529122044856969949484547186, 18222021436433272625879583975945558026774406428981221348865964272385153398084, 17705465170945056732146706680113692053905574412155529122044856969949484547186),
  (true, 10862806069246872039432267429696733845072997019587314002290704887432634465136, 18067180350892531158435429617486769936171659724942079098850668626376403341308, 9269162217134303763089611183345034836223936785024271892907572519805895272056, 19922110294766045349158543760358597089609058586442974990310450565532907321905),
  (true, 6081118971787935991480749622960335802303310943946720501969514696361340121448, 10001382229545272405285848943853771388813611817478813544410486082458161754484, 12834972706292900307310189603750732345849124008740079929114478731715738280156, 19181040393722928808579612427059066164571605719218618029060826436215666945335),
  (true, 1250884482557918323250742045277222363704593547541630701457734247679008195852, 12197786569544733090451863721200622655765969241142589773062344770522470910102, 11125143355372628061904874094302239647571235755540914259026312404995167114390, 1084671538247592373101479021740451609741394039817857452653919519687902533035),
  (false, 20466050074374022368854014349412969297622288254978379803692563643015384206318, 3002785517184764056013409603986300207460004162299082976983959529379290217776, 20466050074374022368854014349412969297622288254978379803692563643015384206318, 3002785517184764056013409603986300207460004162299082976983959529379290217776),
  (false, 19284174297749867384583243211338057767908997718404810679481530345531503411435, 19077376648968997899403577487394717014758079509359727104121024378280391463195, 19284174297749867384583243211338057767908997718404810679481530345531503411435, 19077376648968997899403577487394717014758079509359727104121024378280391463195),
  (false, 20691087804779338336503149015615645778678037340527576973850927493881697700470, 5163034317762640055721363040443713600146114465998807266242915517505177758787, 20691087804779338336503149015615645778678037340527576973850927493881697700470, 5163034317762640055721363040443713600146114465998807266242915517505177758787),
  (false, 2654209248451891676648902492162913770423878658748772903985815806347238030885, 1254900017650175125407696747509049802754152381393786306374195351194147335690, 2654209248451891676648902492162913770423878658748772903985815806347238030885, 1254900017650175125407696747509049802754152381393786306374195351194147335690),
  (false, 12409763084992708080628114021104300783167735455406863836722270624175660888688, 7652007971974112516536055743908546519202818100445785477990341310823009825625, 12409763084992708080628114021104300783167735455406863836722270624175660888688, 7652007971974112516536055743908546519202818100445785477990341310823009825625),
  (true, 9920759788139119092684438581480992094941699577493781301826392243026546823583, 9152150424196199349103770279852200452170087499127660379926057480972941303207, 14952764088731571870173091784589692667562628299364166893817670986646240965415, 13970079993629090746529035385947430652608425526731175720498049991770394677784),
  (true, 1978849701281426127911415032110784777897870125722771666818161740450016028932, 9135267823273009140669154280092974509406520248197104074388157287962186274193, 3918301147157723569470895665814862615928035549824086978233322349142791422218, 13975807866971023705220905606551636007926910653483044652768040751923252067831),
  (true, 7921038304008609615338329815578694281836251606638452757344451141780068122691, 4651119923000063495900297229665498045918944772838018299456478228682200782323, 2820028585200738758724908655175426017063304248581339608058480167897537598057, 2751550115169114340208316337171943465893117084993312025755916628063105323236),
  (false, 12757550353284019231416173491642981840189158537397282163737480483165072292726, 9430372795547471902279559688484983510901285166528137087960745601920458292673, 12757550353284019231416173491642981840189158537397282163737480483165072292726, 9430372795547471902279559688484983510901285166528137087960745601920458292673),
  (false, 11038773198053771149188008022562350175355398480285687978822198582645337365671, 19693467699431423706593377474358060299101571051694199388929699953420485257135, 11038773198053771149188008022562350175355398480285687978822198582645337365671, 19693467699431423706593377474358060299101571051694199388929699953420485257135),
  (true, 1686861906478320619724086287017985791515553341010003854008736206591229322582, 20872625012031226625980351573989289323785262657248870830106548885289236544025, 7312607006262083977679532056015664014487763603107887986196526434276314715609, 18104565545296572832440616331454515416591159336618631173242167114574081397049),
  (false, 5370785491076520041595011831319558779127538978264067317914960110129740749356, 11993869879003688199935999639496464041156272976627264037910935670781832668010, 5370785491076520041595011831319558779127538978264067317914960110129740749356, 11993869879003688199935999639496464041156272976627264037910935670781832668010),
  (false, 11807081586234344995695141549236912737396510674034028251437864576468542594984, 9106783121383024845327246942974355309007860790208480909959127478207149609892, 11807081586234344995695141549236912737396510674034028251437864576468542594984, 9106783121383024845327246942974355309007860790208480909959127478207149609892),
  (true, 9661725394649046081569432474146982667904743535822476370141637477886146543669, 7022430312437059441657001167495912025660139906869122584133650362729424151923, 21412835525146900502136433368715471939877856033819594160230799452957000195215, 18867105555191558223673140820627189031912292096443692964109617335826162543564),
  (false, 20416896017233366839818228717400363771163971089802032048308831078549548893194, 19736249006127136019791779622889598011225632724903014237652182586538101676069, 20416896017233366839818228717400363771163971089802032048308831078549548893194, 19736249006127136019791779622889598011225632724903014237652182586538101676069),
  (false, 10924934788676734330307456646602088696356901024142050770421718978212498462395, 470657469035293697146557331269301053169178210316021110993049736183076854155, 10924934788676734330307456646602088696356901024142050770421718978212498462395, 470657469035293697146557331269301053169178210316021110993049736183076854155),
  (false, 16294362052911213152808297337910843609361038350852300083518624184460292680794, 10292899207947858181832525393324613321325654750645117931430898697063254060533, 16294362052911213152808297337910843609361038350852300083518624184460292680794, 10292899207947858181832525393324613321325654750645117931430898697063254060533),
  (false, 4837734682987680847884471539627509394133202452607288881788787498494577620676, 18335939849039950249125038287457998358293225732625166490663396017384722801296, 4837734682987680847884471539627509394133202452607288881788787498494577620676, 18335939849039950249125038287457998358293225732625166490663396017384722801296),
  (false, 11403898339404065649007824406294721182691362219520474485421343885947468167646, 7379167392039358222659170292288115513603690169345977626919992593849321583985, 11403898339404065649007824406294721182691362219520474485421343885947468167646, 7379167392039358222659170292288115513603690169345977626919992593849321583985),
  (true, 1745750404550185187306846536214501690153764088579459322434052064988787666601, 5809026099732860246546949142142867494912583227111605480102694827273810156597, 18519856098339110782918747286790097877822492953380726354694451484287737484573, 5372385021868448562940181211590669059723895835045045499668073569989027745764),
  (true, 13353871195248408626735199447634985516223428021523399162761883733170559691080, 9568666177264803194054315511105072951840359899113928975140291082589400203141, 3305281411772850461092697032711729199118728078051027797833200770185598378360, 2447670275263712075012862319633003217340610609913862529086560090594626987050),
  (true, 7704624644165373772487420019320896733871853335273818118120251331403815183865, 14011366549920427822009447278340621104581391529278587077359138523402920044110, 17110574668243308767978200110407336904753195641789874238102218374270849066723, 16729772954465111632211359741740321177296576077123916493702684325917007342786),
  (false, 16982255511529705742300511586560574279489834862878888495077870619388664803487, 10758319953543028265143623630685402879089480568910267748290191551751112095117, 16982255511529705742300511586560574279489834862878888495077870619388664803487, 10758319953543028265143623630685402879089480568910267748290191551751112095117),
  (true, 648903164829170482379356457897571928388515279813343399609389825038321625038, 12921722993539997871724978041201828208048222551692409113702130587584919539352, 11045556375400293650444865910830569893841469593832423566554480123081160225277, 17714391314365611640317497434098632236285641947711312283059329124891872064831),
  (true, 8170737618819891416508163808304739991105673261925583814633690504550624599906, 1871395610543103675214647162731812082378986777771235704205906986837934630770, 9458274314464241365191864919684991091792751530695429801126331104363032689060, 12680473451222714798565122152982303405106678077189142780523980786138723651353),
  (true, 16041163652922702053146731548999296498140640624757528698547730586142869360028, 5485683158583045548114020662332611438946400080018516660370084673163435946691, 15025947798548422701681152692083304790689633375109643747213668150102256609321, 4160679581184793722450550281067572921111745780184565133844768459802176172455),
  (false, 20136772531938853297041321175561318382249225026217646345094099906313142877545, 16857124371114043473667433409973143168333728155552230733319869447934264178254, 20136772531938853297041321175561318382249225026217646345094099906313142877545, 16857124371114043473667433409973143168333728155552230733319869447934264178254),
  (false, 18828662444501212953850681491462546180538391003567415137219841889439092439001, 2661886889651027367895617201850862646294992632418638575823019818264082503380, 18828662444501212953850681491462546180538391003567415137219841889439092439001, 2661886889651027367895617201850862646294992632418638575823019818264082503380),
  (false, 8359469015956312046311660887518223831860700194980584520004187913960895743150, 5422898876895694144029100846402620876961892307439197090355585443048387733266, 8359469015956312046311660887518223831860700194980584520004187913960895743150, 5422898876895694144029100846402620876961892307439197090355585443048387733266),
  (false, 2868599080809423279828037171106543953849495906763359459128904407340854353518, 19553571115023473557592873046247603203978330233159120614297135979375619889346, 2868599080809423279828037171106543953849495906763359459128904407340854353518, 19553571115023473557592873046247603203978330233159120614297135979375619889346),
  (false, 8292894236633665695492153467626769785308696390785944774093832957272018773492, 13204995390440561458753505373441242053639673956107307456581453220544447071656, 8292894236633665695492153467626769785308696390785944774093832957272018773492, 13204995390440561458753505373441242053639673956107307456581453220544447071656),
  (true, 11550758350502082273903754941584499817419595631693083028075247409983391030165, 769210935168699766148503365560363502612353418117316369294790922518738027366, 2355310806385387649140137741553912461074083443107501710781929430910363693412, 6646602852600466025633613362730001053478785799516897347323184316731480014350),
  (false, 16034970186093195435812660341070993864694384954844165192792244593141060938311, 3990225571062971617202552641233450042000041129644572934737636954625147057428, 16034970186093195435812660341070993864694384954844165192792244593141060938311, 3990225571062971617202552641233450042000041129644572934737636954625147057428),
  (true, 4264987826240278633654974720891196174016703729782427875582568826528447742342, 7986025254153874360467524011584163345991793893860115765149933279875767497952, 19007651611492953512048082794567427520024439751452134721748978643595535522254, 19880555694434826836676592669587365177838143583777559670039073426845640249193),
  (false, 5901969186213625289853916836760374755366821136907588279676150568450558651986, 6189358660304364956321478420599858229468266854561724063396447365571967940345, 5901969186213625289853916836760374755366821136907588279676150568450558651986, 6189358660304364956321478420599858229468266854561724063396447365571967940345),
  (false, 14020565880869269202677374183636414600185665388925655410770960424407938876638, 13781562278539618830921474303645208572778184590600861643757969524328768218326, 14020565880869269202677374183636414600185665388925655410770960424407938876638, 13781562278539618830921474303645208572778184590600861643757969524328768218326),
  (true, 5433194481650247846160666538000817847547286423337161556551588409911842668831, 13658008668692842492165021637803267644337359292163898648705370679060708798021, 12116316958662192570886796642737188571256397096444942092743876340151336448807, 2107909947030350509499041785076961567606530907701064291066978866868588920600),
  (true, 2376441643155169508781964930656759376499555139130935383734399152885896808085, 12328877139970174972892628920087414692285064410043294488362589425443632325648, 10469229333860459582078381335446870923224318936970248992940454548792100416652, 13601153988023796388403201941901639303223408268329086697280944948867589037409),
  (false, 19113162564062226068014130981191956980796501722488100100776373796449832894490, 20358006978976731959146020251268290383230215118868149160187813388685293327664, 19113162564062226068014130981191956980796501722488100100776373796449832894490, 20358006978976731959146020251268290383230215118868149160187813388685293327664),
  (false, 11578784086809229266502924949014090852686451400415231715499331245144968876311, 19969061018034236616606922548693087584701163834588870117057197457185600609753, 11578784086809229266502924949014090852686451400415231715499331245144968876311, 19969061018034236616606922548693087584701163834588870117057197457185600609753),
  (true, 13175332481531577536846966690459308268788661368047979926274569519490702777255, 13696378569732767412327946999068999683152611735602088002533814855939538128840, 7646160387558912287771954359625261800003750100746050156288961915431230871213, 16261410005551365489670956626364512240363498823704288235045406462136062686253),
  (true, 11380602264241378400910952735228183811102310684852433859573417524046966711383, 14443651593137362747233036745329014967959886826374934345035976569475592326657, 5702794288708917911514457087314422438981119589794700548707605266983585489068, 5134433792849041143988581495110009952009560528848276200255905348816936015147),
  (true, 1920734711943591730836780158343926549333832553337773940978442706790489710042, 16823812123184290579407591483624436662501216088489621922676471905618788714008, 17309352981928921880400816634426849532113349570240644256247341287899528534496, 12233525550797772339533354968468484817782110790707877811460546057552211712375),
  (false, 19664673485598472924132501313372457527838905608967614923095262439515963361011, 13683245908927112595259126379412748755225456359899515913579101167586680694722, 19664673485598472924132501313372457527838905608967614923095262439515963361011, 13683245908927112595259126379412748755225456359899515913579101167586680694722),
  (true, 4974513533049333138721593787996960926897380128615419775734844382436129579064, 20564817418827388533524979726749904001103251715639333836480850333047938636818, 105970654975692933396671326665738027904238125208432354188419997636062748129, 19768541968129032184709463558613684131578291174980071615637502598913824432574),
  (true, 6805726909382755716671173383373496486245876312193864221740335870283492919582, 16146743520694953032302559283802349798543909658003116770519556406340371615977, 20029758686059728864055475401252589822241040959070751203957084212119234159129, 1452363930178575739193922174927119768124018208290997489836698548208016387614),
  (true, 21708295583165771723367569622551568403718265995989281402755502239953514543893, 12105424786356662706863933919083811301530052412510580881215348915508520382653, 17569082699653212229749552025944901986626771572611006605571139433929198089935, 2211775653236747012023446066109033931983895300906903495196541027333316989460),
  (false, 1942003083432097708986167269839519122955625066916910735756259558785797057892, 13235802869247858058459350566195779471741415126021857754534545539737306852214, 1942003083432097708986167269839519122955625066916910735756259558785797057892, 13235802869247858058459350566195779471741415126021857754534545539737306852214),
  (false, 3762262780795689431537009725824004690842448114321825355205069294369534775110, 8709798876478692134225385024278432177786587591151844398492819414037594762975, 3762262780795689431537009725824004690842448114321825355205069294369534775110, 8709798876478692134225385024278432177786587591151844398492819414037594762975),
  (true, 1033622244225780445380108284441741050731027650635102922363092537681008866959, 5997293900883931883149466433932926112726236143216584971284576524537307682316, 541763780772582509291028932073241183280583625828431300849783902163696649854, 21015740403281344329941629020484252732289708376233053953179503798548032094072),
  (false, 17355400645338313223825921783686125738857514082448593863965815852429983535667, 15420801669392465551863487915558284416748249375294918995336172673363129033898, 17355400645338313223825921783686125738857514082448593863965815852429983535667, 15420801669392465551863487915558284416748249375294918995336172673363129033898),
  (true, 17858692757208661519622995354967925700842848161564832194596709344764668187766, 9750677186184073254737492634814989703557768170587053925401061712332103061369, 16872534502696553590492847979805813651681530065477596848440330936718899646222, 20465040687266932276143395852045051917310091413109878491130204940860865059295),
  (false, 10155086141142686951930390082336213803094834779093029441887080755265977363474, 16665849327331290623035618680710586684433936305766171940840789914903342843756, 10155086141142686951930390082336213803094834779093029441887080755265977363474, 16665849327331290623035618680710586684433936305766171940840789914903342843756),
  (false, 17513997654528182715632595943521285465098820205049130474787657652880566330042, 11404657195748383151818424067725217142200893136738499585369518718590842309138, 17513997654528182715632595943521285465098820205049130474787657652880566330042, 11404657195748383151818424067725217142200893136738499585369518718590842309138),
  (true, 4202026087522542141934652797221984088902714922532330536854824504427638120837, 15308706842388479680798855298329084709543713672651690562491721902682195830206, 5548935609458099706905979884653745289227866722901525031982647367001569676748, 3492638475769986167916159539751143057159870984744751476986105812471759241917),
  (false, 13994406845793501465587908649214930055415147182583153170464088868883276567860, 16860235907766296865986579591464207468380173786298063169439619845979783695126, 13994406845793501465587908649214930055415147182583153170464088868883276567860, 16860235907766296865986579591464207468380173786298063169439619845979783695126),
  (true, 5056384905849376502307684072996885624256957432236857391160059857256642769617, 18873086617963578204415673774968558410194564401441020202207472451287035062551, 1559899473080453181624634009994262491662365780974726849801210103568050421747, 597977939834672070400410589932378209752450861603964851875830067696044825282),
  (true, 15131668203297286038699735017045764602818351700000152236948958726214337881956, 17158035752901362809587687117235178068045733608770633979544464611178798571772, 2814651291543400815793409323213006912349251697917458155652117034446063380738, 7366325949066014536796252871145033453280498655424501034313004147849975023099),
  (true, 5418567289400902921319807612494450326916798091469771398215194658626757900733, 4796523877935336171499202355422740454044592766333281574590189310564024644399, 11664130424904260876377562447682896892555845582242474421976619561737538398165, 15328221758412098720704668246049981198995964117680641760415253702458850241867),
  (true, 16739313945348017212427645322303551960877785193980002078921716380574702048302, 17539163817070945850384789690964621309835332728082000850480959577709623330143, 10554065840012518130836251525869074565020136210492048872157393351947593815342, 20373370623341387479933233772884282556813434509855719564513051489983051511430),
  (true, 14108609869613871174402082996672433749298562354860847403333985129446896276513, 6290168932740307453537320762653299590550643119863949101593153412834728108187, 5481112316584172921883622962635917991518134104454608837447359417605521230509, 261925041353901471731344847060341312877268758984303299644311060441379564454),
  (false, 1569014532785784448021715915511138030263567111643541612023604971315758172406, 16998902361880089046597653474725044055981155392404714718973708278859613978182, 1569014532785784448021715915511138030263567111643541612023604971315758172406, 16998902361880089046597653474725044055981155392404714718973708278859613978182),
  (true, 14876165601670114152348922781032703676438307124366854675578404149936932850886, 6682775065226378372110281580908494651359825729430425941512712413015216188779, 12072115009969962755669257214052493895370860304105318142089158945136635242579, 10193786150953222250254325226221129086899052713752170857239205166116507317060),
  (true, 4929258574369854562426012157784469668346329555524767986708622536365426577202, 16361985411218210109174507134888960834781994630493472966527254428858065781315, 16369234197094757946272883215583674555395330832200904162194733117739272693967, 4299592553495474444135561554396232695531391797353084622392243539644703933836),
  (true, 10806646019440482990561430559654442546730988743471134147723137152505960247281, 13920206221105028757724979915166294580782526359373455469984541446334270603541, 2754890585461750995662543400329560310845694109306821554550887604701998569401, 2177072551650757235465316941694295137798870841069658791235146465025830370943),
  (false, 10632523438535377957624733833053411825276454156098506905067756357391482331876, 5297189223676124137516799791892432253218764286981519695177596962834645932732, 10632523438535377957624733833053411825276454156098506905067756357391482331876, 5297189223676124137516799791892432253218764286981519695177596962834645932732),
  (false, 9821546782881565334279160193406356823834729766899466353829976695687167377735, 5644272467119775755696850623115096176288405399941138593913800426537932182773, 9821546782881565334279160193406356823834729766899466353829976695687167377735, 5644272467119775755696850623115096176288405399941138593913800426537932182773),
  (false, 11996870430921189041628691102867333923949187461662170537632209838329709109592, 20748225178971195173915436024753698487416145764468211070604714708164992532500, 11996870430921189041628691102867333923949187461662170537632209838329709109592, 20748225178971195173915436024753698487416145764468211070604714708164992532500),
  (false, 14085866467347064626330970512680309676649462251697654944326797193793687650880, 9627088858936574580657903530042788315434153030174875460878232839336370349618, 14085866467347064626330970512680309676649462251697654944326797193793687650880, 9627088858936574580657903530042788315434153030174875460878232839336370349618),
  (true, 14229038422809694697264788759810958555720126290755528836730483360519559462548, 475316275700406326284148797656596042871430804930039687770873449938494601849, 3074464823526131879815301381711519116847457871584271123386705540029254615129, 7626955510777090220908334524449801753175487536198768420951222143249054929132),
  (true, 6503711901001251179624398933389188562225882866484881555155724727631689916189, 9054632629143427893640509712391255245793840579308371683757205195750899274933, 4994676762806234545216147491502306353189481698284387191397223494388913843120, 17307873926246321491020746002166078540155533355975738504109551551518074299799),
  (true, 138721873649018285648165757110077706346159258385379602851239904115800079580, 20346326743259034905934141455756313770314452875504514148719208247819134444187, 15414792167414173784704177968689684479837069345883864746450265826300307904990, 17188411858327894757348522335248995563788740983722638770328219006824718898693),
  (false, 2990570497898490199557539872688360055314192219501029029911935303315085129310, 4082798632584117755158535935217003803888358315239361300356357854858742575224, 2990570497898490199557539872688360055314192219501029029911935303315085129310, 4082798632584117755158535935217003803888358315239361300356357854858742575224),
  (false, 16057211180893221992605146070531707423937721977270331800486186510976064695622, 4014660458331182558564825509143517945617715276719772453555945820058843996188, 16057211180893221992605146070531707423937721977270331800486186510976064695622, 4014660458331182558564825509143517945617715276719772453555945820058843996188),
  (true, 18138870902407881920251606013075278127892998237301142239198144905257855771007, 15837770148831502546474618924970380353024080628668549512387410308229057155323, 17709840512075254319241791259762174692177705694297636314497705636532373272617, 11417320607032135549520666421267541574399919119064888054652703633837206070585),
  (false, 15001041063255917184783332224913746638531929674759694565074676201055944978661, 8574954027250192122395631234586719826591089060388535092726937760090367636034, 15001041063255917184783332224913746638531929674759694565074676201055944978661, 8574954027250192122395631234586719826591089060388535092726937760090367636034),
  (false, 9980547271335681661338018006258117629883309325063075010653943109337777226669, 4843112355436627966626743240529689194110479802164031653364590620064559001359, 9980547271335681661338018006258117629883309325063075010653943109337777226669, 4843112355436627966626743240529689194110479802164031653364590620064559001359),
  (true, 17382425695714760109502687721537608990011266817124590952943726251450496450041, 13543196322716217999381894071450730339639288981641621504644424080325221485722, 11752071823194397293831611162373690820643967913432565078211818827095825533539, 1757235093432571762715331206153499461681398790555522825206494920876020413331),
  (false, 21885502857350153233740900309354106223434778995515256073838827820909895615941, 19697390229500042412273619431671762908331645606800619646247449728260964940101, 21885502857350153233740900309354106223434778995515256073838827820909895615941, 19697390229500042412273619431671762908331645606800619646247449728260964940101),
  (false, 19269319286864827315800138681854444279670836997790377792336364764862342375081, 286290987934615400929014385623190776910868346398759847587519813189785356262, 19269319286864827315800138681854444279670836997790377792336364764862342375081, 286290987934615400929014385623190776910868346398759847587519813189785356262),
  (false, 9542167122779496219077921885138360273178882170458369454421846809647010961338, 21838148083864959988289937101226556603955337840847978243645179415518195737144, 9542167122779496219077921885138360273178882170458369454421846809647010961338, 21838148083864959988289937101226556603955337840847978243645179415518195737144),
  (false, 1392344399281686753506675361958357224065026910161186288985472103365496065326, 10333430454945650041652320794928371748729353373351663667756264020919529589417, 1392344399281686753506675361958357224065026910161186288985472103365496065326, 10333430454945650041652320794928371748729353373351663667756264020919529589417),
  (true, 7076794945682359585917193104706415775948532295377980386681665638477480889554, 21408694899551014579799690222948914087049467641935454084030322488958263301441, 1210281124673673618758316334184339077777917285950401125214668191073150265916, 2268438660705085146349407750995022041831376696905711693796029528472634507940),
  (false, 19620889923886736499069650240009097302851371902663348667760982070554931985032, 16715721481893759824242981197640387387875282076931169295478313418810638338724, 19620889923886736499069650240009097302851371902663348667760982070554931985032, 16715721481893759824242981197640387387875282076931169295478313418810638338724),
  (false, 1320111201076878178849522909515841435114626751013420819380547796482837322842, 164084471141044490636939351092542467102509514484191833788982824840239437234, 1320111201076878178849522909515841435114626751013420819380547796482837322842, 164084471141044490636939351092542467102509514484191833788982824840239437234),
  (true, 8429543802117928466618525061577556844442263169719032909945656105930077719371, 12354903118823007565279190969886442130406071232389315035914438540401252099463, 1328251988250846931501640079778443672576986043531570347944978360913587319926, 7344315368553261667852391856304630386365422532451621104218522213632239808039),
  (false, 10825552890900163077521258048532057349146028929401910595077842606970494521636, 18103756738879290750617322813215877851547610527804300340413031113825464551408, 10825552890900163077521258048532057349146028929401910595077842606970494521636, 18103756738879290750617322813215877851547610527804300340413031113825464551408),
  (false, 12411259148533192429755892449130311556006339917123849981430992281666393451271, 8843195970146119768152270015130435238326977072053454698400534007011778452343, 12411259148533192429755892449130311556006339917123849981430992281666393451271, 8843195970146119768152270015130435238326977072053454698400534007011778452343),
  (true, 13239181504417566032788654799032992361496850403431653103273499243592165862958, 15631670636820145287172379973994425038417679164007711476758576151850545466485, 5931635784733020283421751792167886561359351940193662784034003878617103595409, 3915954513544529645235332364639040767527978608492596082662058556810319932476),
  (true, 13163804546783179886414374223786010117917545607777511075342954156417763562083, 12035370585041640039455032644289964535007035066818444646673908478345482872433, 20578458523472918279636575586595736498197486774621686581742777113180342626875, 10240875695868678512102068063133181715612209512739830175861100679034989076639),
  (false, 16744452810067337627577590227063916957526013041509755857391592004325665200701, 7224820944254549032159034372372868268306840066550784719347589775686575367350, 16744452810067337627577590227063916957526013041509755857391592004325665200701, 7224820944254549032159034372372868268306840066550784719347589775686575367350),
  (true, 12763748213832323685347405079337746086071087432049675084157765425614745510683, 835594924816713006095342329517809657293327026615163131735101698166779324439, 10926295896063655596159635523856483231437120233788435036332389189048930496897, 14094945589133438333395383403353885678512320329924455257637610477273666851296),
  (true, 20813645311965455062259374889348416924015924497360454680064112379799108332566, 4454537299109644461627490574845004585397081383420298240326378026962236534808, 10572478941804357800826620623419429905679101066514452786668196486490233875105, 9979066968796627310291929901799682372509488345529756769481839494682634598954),
  (true, 10823385346724234669242144201373915436552866047890565887395121483791248297656, 9493032635453769174050828525631190605491280163443591126688162786122507930629, 21094185878649007980414153397619840195056406974352227391189024952201652827221, 16204880860961718617320829063851976555518048747585046914771209979424419536810),
  (true, 19678155119125988273983420865136360445800522823893370507504876135129836657341, 2895198717758918846124100947021623510632724658760978145447686665272691768492, 5295045610385569655306223117103745031645638326685786114777825075188805308586, 9598518593380021648479131212880560823218594218330870458433831443707221410228),
  (false, 4980944308308021637852198603351538156889920411494400661247014192050414131221, 3268417472118401108448310053271366824486820640545118283805426237671683824145, 4980944308308021637852198603351538156889920411494400661247014192050414131221, 3268417472118401108448310053271366824486820640545118283805426237671683824145),
  (false, 6904534634466737287938693449084961850733779635950392158392193233492793550794, 2997955667916190954169357132153638145915367433663202014407885436612035056202, 6904534634466737287938693449084961850733779635950392158392193233492793550794, 2997955667916190954169357132153638145915367433663202014407885436612035056202),
  (false, 21684252389356118547178174909553983056914861893880628219445495109629975447350, 1048358829829221351727397162013352281514141022385127976075550477634089632625, 21684252389356118547178174909553983056914861893880628219445495109629975447350, 1048358829829221351727397162013352281514141022385127976075550477634089632625),
  (true, 11940103558519948654707819768822978214526419610986575349872581173462370334209, 5754705828006165357341407866267251848778924039034508968461663781341611574458, 0, 1)
]

theorem smul_l_G_half : smul l_order G_half = zero := by
  have hchk : checkBinTrace G_half_xNat G_half_yNat 0 1 0 lOrderTrace = true := by rfl
  exact checkBinTrace_sound G_half_onCurve lOrderTrace 0 1 0 rfl hchk

/-! ### Coset invariant: `P ∈ P4 + <G_half>` vs `Q ∈ <G_half>` -/

def InCosetP4 (P : Point) : Prop := OnCurve P ∧ smul l_order P = P4
def InSubgroupG (Q : Point) : Prop := OnCurve Q ∧ smul l_order Q = zero

theorem P4_inCoset : InCosetP4 P4 := ⟨P4_onCurve, smul_l_P4⟩

theorem G_half_inSubgroup : InSubgroupG G_half := ⟨G_half_onCurve, smul_l_G_half⟩

theorem smul_G_half_inSubgroup (n : ℕ) : InSubgroupG (smul n G_half) := by
  refine ⟨smul_onCurve G_half_onCurve n, ?_⟩
  rw [← smul_mul G_half_onCurve, mul_comm, smul_mul G_half_onCurve, smul_l_G_half]
  induction n with
  | zero => rfl
  | succ n ih => simp [smul, ih, zero_add]

theorem edNeg_inSubgroup {Q : Point} (hQ : InSubgroupG Q) : InSubgroupG (edNeg Q) := by
  refine ⟨edNeg_onCurve hQ.1, ?_⟩
  rw [smul_edNeg hQ.1, hQ.2, edNeg_zero]

theorem coset_add_subgroup {P Q : Point} (hP : InCosetP4 P) (hQ : InSubgroupG Q) :
    InCosetP4 (add P Q) := by
  refine ⟨add_onCurve hP.1 hQ.1, ?_⟩
  rw [smul_add_point hP.1 hQ.1, hP.2, hQ.2, GroupLaw.add_zero]

theorem coset_ne_zero {P : Point} (hP : InCosetP4 P) : P ≠ zero := by
  intro h; rw [h] at hP
  have hz : smul l_order zero = zero := by
    induction l_order with
    | zero => rfl
    | succ n ih => simp [smul, ih, zero_add]
  exact P4_ne_zero (hP.2.symm.trans hz)

private theorem smul_l_order2 : smul l_order (⟨0, -1⟩ : Point) = ⟨0, -1⟩ := by
  have hon2 : OnCurve ⟨0, -1⟩ := by unfold OnCurve; ring
  have h2 : add (⟨0, -1⟩ : Point) ⟨0, -1⟩ = zero := by
    rw [add_eq_iff hon2 hon2]; unfold zero a d; constructor <;> ring
  have hdiv : l_order = (l_order / 2) * 2 + 1 := by unfold l_order; decide
  conv_lhs => rw [hdiv]
  rw [smul_add hon2, smul_mul hon2]
  have hs2 : smul 2 (⟨0, -1⟩ : Point) = zero := by simp [smul, zero_add, h2]
  rw [hs2]
  have hz : ∀ n, smul n zero = zero := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [smul, ih, zero_add]
  rw [hz, zero_add]; simp [smul, zero_add]

theorem coset_x_ne_zero {P : Point} (hP : InCosetP4 P) : P.x ≠ 0 := by
  intro hx
  have hon := hP.1
  unfold OnCurve at hon
  rw [hx] at hon
  have hy2 : P.y ^ 2 = 1 := by linear_combination hon
  rcases sq_eq_one_iff.mp hy2 with hy1 | hym1
  · apply coset_ne_zero hP
    cases P; simp only at hx hy1; simp [zero, hx, hy1]
  · have hPeq : P = ⟨0, -1⟩ := by cases P; simp only at hx hym1; simp [hx, hym1]
    have hne : (⟨0, -1⟩ : Point) ≠ P4 := by unfold P4 x4 x4Nat; decide
    exact hne (smul_l_order2.symm.trans (hPeq ▸ hP.2))

theorem coset_y_ne_one {P : Point} (hP : InCosetP4 P) : P.y ≠ 1 := by
  intro hy
  have hon := hP.1
  unfold OnCurve at hon
  rw [hy] at hon
  have h4 : (a - d) * P.x ^ 2 = 0 := by linear_combination hon
  have had : (a - d : Fq) ≠ 0 := by decide
  exact coset_x_ne_zero hP (eq_zero_of_sq_eq_zero ((mul_eq_zero.mp h4).resolve_left had))

theorem subgroup_x_ne_zero {Q : Point} (hQ : InSubgroupG Q) (hne : Q ≠ zero) : Q.x ≠ 0 := by
  intro hx
  have hon := hQ.1
  unfold OnCurve at hon
  rw [hx] at hon
  have hy2 : Q.y ^ 2 = 1 := by linear_combination hon
  rcases sq_eq_one_iff.mp hy2 with hy1 | hym1
  · apply hne; cases Q; simp only at hx hy1; simp [zero, hx, hy1]
  · have hQeq : Q = ⟨0, -1⟩ := by cases Q; simp only at hx hym1; simp [hx, hym1]
    have hne0 : (⟨0, -1⟩ : Point) ≠ zero := by unfold zero; decide
    exact hne0 (smul_l_order2.symm.trans (hQeq ▸ hQ.2))

theorem subgroup_y_ne_one {Q : Point} (hQ : InSubgroupG Q) (hne : Q ≠ zero) : Q.y ≠ 1 := by
  intro hy
  have hon := hQ.1
  unfold OnCurve at hon
  rw [hy] at hon
  have h4 : (a - d) * Q.x ^ 2 = 0 := by linear_combination hon
  have had : (a - d : Fq) ≠ 0 := by decide
  exact subgroup_x_ne_zero hQ hne (eq_zero_of_sq_eq_zero ((mul_eq_zero.mp h4).resolve_left had))

theorem coset_u_ne_subgroup {P Q : Point} (hP : InCosetP4 P) (hQ : InSubgroupG Q) (hne : Q ≠ zero) :
    (edToMont P).u ≠ (edToMont Q).u := by
  intro hu
  have h1Py : (1 : Fq) - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm (coset_y_ne_one hP))
  have h1Qy : (1 : Fq) - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm (subgroup_y_ne_one hQ hne))
  unfold edToMont at hu
  have hpy_eq : P.y = Q.y := by
    have hcross : (1 + P.y) * (1 - Q.y) = (1 + Q.y) * (1 - P.y) := by
      rwa [div_eq_div_iff h1Py h1Qy] at hu
    have h2 : (2 : Fq) * (P.y - Q.y) = 0 := by linear_combination hcross
    have h2ne : (2 : Fq) ≠ 0 := by decide
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2ne)
  have hP1 := hP.1; have hQ1 := hQ.1
  unfold OnCurve at hP1 hQ1
  rw [hpy_eq] at hP1
  have hx2 : (a - d * Q.y ^ 2) * (P.x ^ 2 - Q.x ^ 2) = 0 := by linear_combination hP1 - hQ1
  have hady : a - d * Q.y ^ 2 ≠ 0 := by
    intro hz
    have h1 : Q.y ^ 2 = 1 := by linear_combination hQ1 - Q.x ^ 2 * hz
    rcases sq_eq_one_iff.mp h1 with h1' | h1'
    · exact subgroup_y_ne_one hQ hne h1'
    · rw [h1'] at hz
      have hne' : (a - d * (-1) ^ 2 : Fq) ≠ 0 := by unfold a d; decide
      exact hne' hz
  have hxeq : P.x ^ 2 = Q.x ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hx2).resolve_left hady)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxeq with hxe | hxe
  · have hPQ : P = Q := by cases P; cases Q; simp only at hxe hpy_eq; simp [hxe, hpy_eq]
    exact P4_ne_zero (hP.2.symm.trans (hPQ ▸ hQ.2))
  · have hPQ : P = edNeg Q := by
      cases P; cases Q; unfold edNeg; simp only at hxe hpy_eq ⊢; simp [hxe, hpy_eq]
    exact P4_ne_zero (hP.2.symm.trans (hPQ ▸ (edNeg_inSubgroup hQ).2))

/-! ### Final conversion from `edToMont (add R P4)` directly to `R` -/

theorem final_ed_coords {R : Point} (hR : InSubgroupG R) :
    let P := add R P4
    let M := edToMont P
    M.u + 1 ≠ 0 ∧ M.v ≠ 0 ∧
    R.x * (M.u + 1) = (-x4) * (M.u - 1) ∧
    R.y * M.v = v4 * M.u := by
  have hP : InCosetP4 (add R P4) := by
    rw [add_comm]; exact coset_add_subgroup P4_inCoset hR
  have hPy : (add R P4).y ≠ 1 := coset_y_ne_one hP
  have hPx : (add R P4).x ≠ 0 := coset_x_ne_zero hP
  have hu1 : (edToMont (add R P4)).u + 1 ≠ 0 := edToMont_u_add_one_ne_zero hPy
  have hv : (edToMont (add R P4)).v ≠ 0 := edToMont_v_ne_zero hP.1 hPy hPx
  have hPeq := montToEd_edToMont hP.1 hPy hPx
  have hadd := (add_eq_iff hR.1 P4_onCurve).mp rfl
  have hP4x : P4.x = x4 := rfl
  have hP4y : P4.y = 0 := rfl
  rw [hP4x, hP4y] at hadd
  refine ⟨hu1, hv, ?_, ?_⟩
  · have hPy_eq : (add R P4).y = ((edToMont (add R P4)).u - 1) / ((edToMont (add R P4)).u + 1) :=
      congrArg Point.y hPeq.symm
    have hx_rel : (add R P4).y = -a * R.x * x4 := by linear_combination hadd.2
    have hmul : R.x = (-x4) * (add R P4).y := by
      have ha4 : a * x4 ^ 2 = 1 := by unfold a x4 x4Nat; decide
      linear_combination x4 * hx_rel - R.x * ha4
    rw [hmul, hPy_eq]
    field_simp [hu1]
  · have hPx_eq : (add R P4).x = (edToMont (add R P4)).u / (edToMont (add R P4)).v :=
      congrArg Point.x hPeq.symm
    have hy_rel : (add R P4).x = R.y * x4 := by linear_combination hadd.1
    have hmul : R.y = v4 * (add R P4).x := by
      linear_combination -v4 * hy_rel - R.y * v4_mul_x4
    rw [hmul, hPx_eq]
    field_simp [hv]

end Solution.BabyJubJubScalarMulGF2.MontCurve

end
