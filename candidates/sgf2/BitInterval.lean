import Mathlib.Tactic

/-! Exact independent-bit interval for a public signed coefficient row. -/

open scoped BigOperators

theorem signed_bit_sum_bounds {ι : Type*} (s : Finset ι) (c x : ι → ℤ)
    (hx : ∀ i ∈ s, x i = 0 ∨ x i = 1) :
    (∑ i ∈ s, min 0 (c i)) ≤ ∑ i ∈ s, c i * x i ∧
    (∑ i ∈ s, c i * x i) ≤ ∑ i ∈ s, max 0 (c i) := by
  constructor <;> apply Finset.sum_le_sum <;> intro i hi
  · rcases hx i hi with h | h <;> simp only [h, mul_zero, mul_one]
    · exact min_le_left _ _
    · exact min_le_right _ _
  · rcases hx i hi with h | h <;> simp only [h, mul_zero, mul_one]
    · exact le_max_left _ _
    · exact le_max_right _ _

/- The actual LowSquare numerator is x² − u − v − w − qk + 4q.
   Its linear part is kept exact here, including the public bias. -/
theorem square_window_error (x u v w q k D S Q αs βs αq βq : ℤ)
    (hslo : αs * D ≤ S * D - x*x)
    (hshi : S * D - x*x ≤ βs * D)
    (hqlo : αq * D ≤ Q * D - q*k)
    (hqhi : Q * D - q*k ≤ βq * D) :
    (αs-βq)*D + u+v+w-4*q ≤
        (S-Q)*D - (x*x-u-v-w-q*k+4*q) ∧
    (S-Q)*D - (x*x-u-v-w-q*k+4*q) ≤
        (βs-αq)*D + u+v+w-4*q := by
  constructor <;> nlinarith

/-! The three deferred checks share the same signed product `r`.  These
    identities retain the original linear terms and each public bias exactly.
    The caller supplies independently proved scaled approximation bounds for
    the product, shared product, quotient, and rounded public bias. -/

theorem deferred_first_error (D p r qk bias yp v F H Q B : ℤ)
    (fpLo fpHi hpLo hpHi qLo qHi bLo bHi : ℤ)
    (hf0 : fpLo ≤ F*D-2*p) (hf1 : F*D-2*p ≤ fpHi)
    (hh0 : hpLo ≤ H*D-2*r) (hh1 : H*D-2*r ≤ hpHi)
    (hq0 : qLo ≤ Q*D-2*qk) (hq1 : Q*D-2*qk ≤ qHi)
    (hb0 : bLo ≤ B*D-2*bias) (hb1 : B*D-2*bias ≤ bHi) :
    fpLo+hpLo-qHi+bLo+2*yp+2*v ≤
      (F+H-Q+B)*D-2*(p+r-yp-v-qk+bias) ∧
    (F+H-Q+B)*D-2*(p+r-yp-v-qk+bias) ≤
      fpHi+hpHi-qLo+bHi+2*yp+2*v := by
  constructor <;> nlinarith

theorem deferred_slope_error (D p r qk bias yp F H Q B : ℤ)
    (fpLo fpHi hpLo hpHi qLo qHi bLo bHi : ℤ)
    (hf0 : fpLo ≤ F*D-2*p) (hf1 : F*D-2*p ≤ fpHi)
    (hh0 : hpLo ≤ H*D-2*r) (hh1 : H*D-2*r ≤ hpHi)
    (hq0 : qLo ≤ Q*D-2*qk) (hq1 : Q*D-2*qk ≤ qHi)
    (hb0 : bLo ≤ B*D-2*bias) (hb1 : B*D-2*bias ≤ bHi) :
    fpLo-2*hpHi-qHi+bLo-4*yp ≤
      (F-2*H-Q+B)*D-2*(p-2*r+2*yp-qk+bias) ∧
    (F-2*H-Q+B)*D-2*(p-2*r+2*yp-qk+bias) ≤
      fpHi-2*hpLo-qLo+bHi-4*yp := by
  constructor <;> nlinarith

theorem deferred_final_error (D p r qk bias yp out F H Q B : ℤ)
    (fpLo fpHi hpLo hpHi qLo qHi bLo bHi : ℤ)
    (hf0 : fpLo ≤ F*D-2*p) (hf1 : F*D-2*p ≤ fpHi)
    (hh0 : hpLo ≤ H*D-2*r) (hh1 : H*D-2*r ≤ hpHi)
    (hq0 : qLo ≤ Q*D-2*qk) (hq1 : Q*D-2*qk ≤ qHi)
    (hb0 : bLo ≤ B*D-2*bias) (hb1 : B*D-2*bias ≤ bHi) :
    fpLo-hpHi-qHi+bLo-2*yp+2*out ≤
      (F-H-Q+B)*D-2*(p-r+yp-out-qk+bias) ∧
    (F-H-Q+B)*D-2*(p-r+yp-out-qk+bias) ≤
      fpHi-hpLo-qLo+bHi-2*yp+2*out := by
  constructor <;> nlinarith

/- A 42-bit residue test is an ordinary signed interval test when the
   independently established magnitude bound rules out the adjacent wraps.
   The hypothesis on the start and width covers all seven chosen windows. -/
theorem signed_42bit_window (j a width : ℤ)
    (hjlo : -(2^41 : ℤ) < j) (hjhi : j < (2^41 : ℤ))
    (halo : -256 ≤ a) (hahi : a ≤ 0)
    (hwlo : 0 < width) (hwhi : width ≤ 256)
    (hcheck : (j-a) % (2^42 : ℤ) < width) :
    a ≤ j ∧ j < a+width := by
  omega
