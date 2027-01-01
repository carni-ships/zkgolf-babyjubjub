import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.CombinedWitness
import Solution.BabyJubJubScalarMulGF2.HonestBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.WeierWitgen


section



namespace Solution.BabyJubJubScalarMulGF2.QuotientProbe
open Specs.BabyJubJub (q)
open GF2Witgen GF2WitgenRns

theorem generator_value {ky kn : ℕ}
    (h0 : 0 ≤ (ky:ℤ) + kn + (2^254:ℤ) - dblBiasK)
    (h1 : (ky:ℤ) + kn + (2^254:ℤ) - dblBiasK < 4*(2^254:ℤ)) :
    (((ky + kn + (5 * 2^254 - dblBiasK)) % 2^256 : ℕ) : ℤ) =
      (ky:ℤ) + kn + (2^254:ℤ) - dblBiasK := by
  have hb : dblBiasK ≤ 5 * 2^254 := by
    norm_num [dblBiasK, Specs.BabyJubJub.q, montANat]
  have hpow : 2^256 = 4 * 2^254 := by norm_num
  rw [hpow]
  have hcast : (((5 * 2^254 - dblBiasK : ℕ) : ℤ)) =
      5*(2^254:ℤ) - dblBiasK := by exact_mod_cast (Nat.cast_sub hb : ((5 * 2^254 - dblBiasK : ℕ) : ℤ) = (5 * 2^254 : ℕ) - dblBiasK)
  omega
end Solution.BabyJubJubScalarMulGF2.QuotientProbe

end

section



namespace Solution.BabyJubJubScalarMulGF2.FusedRawSpec
open Specs.BabyJubJub (q Fq)
open GF2Witgen GF2WitgenRns WeierWitgen
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def raw (m xp xd yp : ℕ) : ℕ × ℕ :=
  let y := montY3SubRaw m xp xd yp
  let n := weierAddLamRaw xd y.1 xp yp 0 0
  (n.1, (y.2 + n.2 + (5 * 2^254 - dblBiasK)) % 2^256)

theorem raw_spec {m xp xd yp : ℕ}
    (hm : m < q) (hxp : xp < q) (hxd : xd < q) (hyp : yp < q)
    (hne : (xp : Fq) ≠ (xd : Fq)) :
    let (n, k) := raw m xp xd yp
    n < q ∧ ((m : ℤ) + n) * ((xp : ℤ) - xd) - 2 * (yp : ℤ) -
      (q : ℤ) * k + (2 * 2^254 * q : ℤ) = 0 := by
  have hy := montY3SubRaw_spec hm hxp hxd hyp
  rcases hY : montY3SubRaw m xp xd yp with ⟨yd, ky⟩
  rw [hY] at hy
  dsimp only at hy
  have hd : (0 : ℕ) = 0 →
      (if (0 : ℕ) = 0 then (xp : Fq) - (xd : Fq) else (2 * (yd : Fq))) ≠ 0 := by
    intro _
    simp only [↓reduceIte]
    exact sub_ne_zero.mpr hne
  have hn := weierAddLamRaw_spec hxd hy.1 hxp hyp hd
  rcases hN : weierAddLamRaw xd yd xp yp 0 0 with ⟨n, kn⟩
  rw [hN] at hn
  dsimp only at hn
  have hnEq : n * xp + yd + dblBiasQ = kn * q + (n * xd + yp) := by
    simpa only [↓reduceIte, zero_add, add_zero] using hn.2.2
  have hyZ : (m : ℤ) * ((xp : ℤ) - xd) - ((yp : ℤ) + yd) -
      (q : ℤ) * ky + (y3Bias : ℤ) = 0 := by
    have h := hy.2.2
    zify at h
    linear_combination h
  have hnZ : (n : ℤ) * ((xp : ℤ) - xd) - (yp : ℤ) + yd -
      (q : ℤ) * kn + (dblBiasQ : ℤ) = 0 := by
    zify at hnEq
    linear_combination hnEq
  have heq : ((m : ℤ) + n) * ((xp : ℤ) - xd) - 2 * (yp : ℤ) -
      (q : ℤ) * ((ky : ℤ) + kn) + (y3Bias + dblBiasQ : ℤ) = 0 := by
    linear_combination hyZ + hnZ
  have hb := QuotientProbe.biased_bounds hm hn.1 (lt_trans hxp q_lt_2_254)
    (lt_trans hxd q_lt_2_254) (lt_trans hyp q_lt_2_254) heq
  have hv := QuotientProbe.generator_value hb.1 hb.2
  dsimp only [raw]
  rw [hY, hN]
  dsimp only
  refine ⟨hn.1, ?_⟩
  rw [hv]
  simp only [y3Bias, dblBiasQ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at heq
  linear_combination heq
end Solution.BabyJubJubScalarMulGF2.FusedRawSpec

end
