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


section


namespace Solution.BabyJubJubScalarMulGF2.QuotientProbe

 theorem honest_quotient_bounds {q L s u y k : ℤ}
    (hq : 0 < q) (hL : 1 ≤ L) (hs0 : 0 ≤ s) (hs : s ≤ 2 * (q - 1))
    (hu : u ≤ L - 1) (hnu : -u ≤ L - 1) (hy0 : 0 ≤ y) (hy : y ≤ L - 1)
    (heq : s * u - 2 * y = q * (k - 2 * L)) :
    0 ≤ k ∧ k < 4 * L := by
  have hL0 : 0 ≤ L - 1 := by omega
  have hup1 := mul_le_mul_of_nonneg_left hu hs0
  have hup2 := mul_le_mul_of_nonneg_right hs hL0
  have hlo1 := mul_le_mul_of_nonneg_left hnu hs0
  have hlo2 := mul_le_mul_of_nonneg_right hs hL0
  have hprodU : s * u ≤ 2 * (q - 1) * (L - 1) := le_trans hup1 hup2
  have hprodL : -(2 * (q - 1) * (L - 1)) ≤ s * u := by nlinarith [hlo1, hlo2]
  constructor
  · by_contra hk
    have hk' : k ≤ -1 := by omega
    have hmul := mul_le_mul_of_nonneg_left hk' hq.le
    nlinarith [hprodL, hmul]
  · by_contra hk
    have hk' : 4 * L ≤ k := by omega
    have hmul := mul_le_mul_of_nonneg_left hk' hq.le
    nlinarith [hprodU, hmul]
end Solution.BabyJubJubScalarMulGF2.QuotientProbe

end

section


namespace Solution.BabyJubJubScalarMulGF2.QuotientProbe
open Specs.BabyJubJub (q)
open GF2Witgen GF2WitgenRns

theorem biased_bounds {m n xp xd yp ky kn : ℕ}
    (hm : m < q) (hn : n < q) (hxp : xp < 2^254)
    (hxd : xd < 2^254) (hyp : yp < 2^254)
    (heq : ((m:ℤ)+(n:ℤ))*((xp:ℤ)-(xd:ℤ))-2*(yp:ℤ)
      -(q:ℤ)*((ky:ℤ)+(kn:ℤ)) + (y3Bias+dblBiasQ:ℤ) = 0) :
    0 ≤ (ky:ℤ)+kn+(2^254:ℤ)-dblBiasK ∧
    (ky:ℤ)+kn+(2^254:ℤ)-dblBiasK < 4*(2^254:ℤ) := by
  have hq : (0:ℤ) < q := by norm_num [Specs.BabyJubJub.q]
  have hL : (1:ℤ) ≤ 2^254 := by norm_num
  have hs0 : (0:ℤ) ≤ (m:ℤ)+n := by positivity
  have hm' : (m:ℤ) < q := by exact_mod_cast hm
  have hn' : (n:ℤ) < q := by exact_mod_cast hn
  have hxp' : (xp:ℤ) < (2:ℤ)^254 := by exact_mod_cast hxp
  have hxd' : (xd:ℤ) < (2:ℤ)^254 := by exact_mod_cast hxd
  have hyp' : (yp:ℤ) < (2:ℤ)^254 := by exact_mod_cast hyp
  have hs : (m:ℤ)+n ≤ 2*((q:ℤ)-1) := by omega
  have hu : (xp:ℤ)-xd ≤ (2^254:ℤ)-1 := by omega
  have hnu : -((xp:ℤ)-xd) ≤ (2^254:ℤ)-1 := by omega
  have hy0 : (0:ℤ) ≤ yp := by positivity
  have hy : (yp:ℤ) ≤ (2^254:ℤ)-1 := by omega
  have heq' : ((m:ℤ)+(n:ℤ))*((xp:ℤ)-(xd:ℤ))-2*(yp:ℤ) =
      (q:ℤ)*(((ky:ℤ)+(kn:ℤ)+(2^254:ℤ)-dblBiasK)-2*(2^254:ℤ)) := by
    simp only [y3Bias, dblBiasQ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at heq
    linear_combination heq
  exact honest_quotient_bounds hq hL hs0 hs hu hnu hy0 hy heq'
end Solution.BabyJubJubScalarMulGF2.QuotientProbe

end
