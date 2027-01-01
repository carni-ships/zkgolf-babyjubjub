import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FusedRawBridge
import Solution.BabyJubJubScalarMulGF2.FusedWhole
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
namespace Solution.BabyJubJubScalarMulGF2.FusedValueBridge
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Arith GF2Witgen GF2WitgenRns WeierWitgen WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem divmod_quot_len (n x : List ℕ) : (divmod n x 16 9 512).1.length = 16 := by
  unfold divmod
  rw [(FusedBindClosed.divIter_lengths _ _ _ _ _ _).1]
  simp

attribute [local irreducible] WitgenNat.divmod

theorem lengths (m xp xd yp : Word 254) (env : ProverEnvironment K) :
    8 ≤ (FusedBind.prefixValue m xp xd yp env).1.1.length ∧
    8 ≤ (FusedBind.prefixValue m xp xd yp env).2.2.1.length := by
  constructor
  · change 8 ≤ (FusedPrefix.y3Value m xp xd yp env).1.length
    unfold FusedPrefix.y3Value
    rw [divmod_quot_len]
    decide
  · change 8 ≤ (FusedKPrefix.kValue xp xd yp
      (fun e => (FusedPrefix.y3Value m xp xd yp e).2.take 8)
      (FusedSlopePrefix.slopeValue xp xd yp
        (fun e => (FusedPrefix.y3Value m xp xd yp e).2.take 8)) env).1.length
    unfold FusedKPrefix.kValue
    rw [divmod_quot_len]
    decide

theorem bounded (m xp xd yp : Word 254) (env : ProverEnvironment K) :
    Bounded (FusedBind.prefixValue m xp xd yp env).1.1 ∧
    Bounded (FusedBind.prefixValue m xp xd yp env).2.2.1 := by
  have h := (FusedBindClosed.computes_stages #[] m xp xd yp).2
  exact ⟨h.1.bounded env, h.2.2.2.2.1.bounded env⟩
theorem pair_mod (a b : ℕ) :
    pairBitsVec510 a b = pairBitsVec510 a (b % 2^256) := by
  apply Vector.ext
  intro i hi
  simp only [pairBitsVec510, Vector.getElem_ofFn]
  split_ifs with h
  · rfl
  · have hk : i - 254 < 256 := by omega
    have hb : (b % 2^256).testBit (i - 254) = b.testBit (i - 254) := by
      rw [Nat.testBit_mod_two_pow]
      simp [hk]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_decide] at hb
    have h1 : (b % 2^256) / 2^(i - 254) % 2 < 2 := Nat.mod_lt _ (by omega)
    have h2 : b / 2^(i - 254) % 2 < 2 := Nat.mod_lt _ (by omega)
    congr 1
    omega
theorem value_raw (m xp xd yp : Word 254) (env : ProverEnvironment K) :
    FusedWhole.value m xp xd yp env =
    pairBitsVec510
      (FusedRawSpec.raw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
        (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).1
      (FusedRawSpec.raw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
        (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).2 := by
  have hb := bounded m xp xd yp env
  have hl := lengths m xp xd yp env
  have hs := FusedSum.sum_mod (FusedBind.prefixValue m xp xd yp env).1.1
    (FusedBind.prefixValue m xp xd yp env).2.2.1 (5 * 2^254 - dblBiasK)
    hb.1 hb.2 hl.1 hl.2
  simp only [FusedBind.prefixValue] at hs
  unfold FusedWhole.value FusedSuffix.suffixValue
  simp only [FusedBind.prefixValue]
  rw [pair_mod, hs]
  rw [FusedRawBridge.slope_raw, FusedRawBridge.k_raw]
  rfl

private theorem length_addc_local : ∀ (a b : List ℕ) (c : ℕ),
    (addc a b c).length = max a.length b.length + 1
  | [], [], _ => by simp [addc]
  | [], _ :: bs, c => by simp [addc, length_addc_local [] bs _]
  | _ :: as, [], c => by simp [addc, length_addc_local as [] _]
  | _ :: as, _ :: bs, c => by simp only [addc, List.length_cons, length_addc_local as bs _]; omega

private theorem bounded_take_local {xs : List ℕ} (hB : Bounded xs) (k : ℕ) : Bounded (xs.take k) :=
  fun x hx => hB x (List.mem_of_mem_take hx)

private theorem pairBitsVec511_mod (a b : ℕ) :
    pairBitsVec511 a (b % 2 ^ 257) = pairBitsVec511 a b := by
  apply Vector.ext
  intro i hi
  simp only [pairBitsVec511, Vector.getElem_ofFn]
  split_ifs with hlt
  · rfl
  · have hk : i - 254 < 257 := by omega
    have hb : (b % 2^257).testBit (i - 254) = b.testBit (i - 254) := by
      rw [Nat.testBit_mod_two_pow]
      simp [hk]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_decide] at hb
    have h1 : (b % 2^257) / 2^(i - 254) % 2 < 2 := Nat.mod_lt _ (by omega)
    have h2 : b / 2^(i - 254) % 2 < 2 := Nat.mod_lt _ (by omega)
    congr 1
    omega

private theorem y3quot_lval (m xp xd yp : Word 254) (env : ProverEnvironment K) :
    lval (FusedPrefix.y3Value m xp xd yp env).1 =
      (montY3SubRaw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
        (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).2 := by
  unfold FusedPrefix.y3Value montY3SubRaw
  rfl

theorem valueSlope_raw (m xp xd yp : Word 254) (helper : Word 255)
    (env : ProverEnvironment K) :
    FusedWhole.valueSlope m xp xd yp helper env =
    pairBitsVec511
      (FusedRawSpec.raw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
        (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).1
      ((FusedRawSpec.raw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
        (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).2 +
        4 * 2^254 - 2 * wordVal env.toEnvironment helper) := by
  set E := env.toEnvironment
  have hb := bounded m xp xd yp env
  have hl := lengths m xp xd yp env
  let yL : List ℕ × List ℕ := FusedPrefix.y3Value m xp xd yp env
  let kL : List ℕ × List ℕ := FusedKPrefix.kValue xp xd yp
    (fun e => (FusedPrefix.y3Value m xp xd yp e).2.take 8)
    (FusedSlopePrefix.slopeValue xp xd yp (fun e => (FusedPrefix.y3Value m xp xd yp e).2.take 8)) env
  let s0 := addc (yL.1.take 8) (kL.1.take 8) 0
  let b := addc s0 (ofNat (5 * 2^254 - dblBiasK) 8) 0
  have hyB : Bounded yL.1 := by simpa [yL, FusedBind.prefixValue] using hb.1
  have hkB : Bounded kL.1 := by simpa [kL, FusedBind.prefixValue] using hb.2
  have hyL : 8 ≤ yL.1.length := by simpa [yL, FusedBind.prefixValue] using hl.1
  have hkL : 8 ≤ kL.1.length := by simpa [kL, FusedBind.prefixValue] using hl.2
  have hsum_mod := FusedSum.sum_mod yL.1 kL.1 (5 * 2^254 - dblBiasK) hyB hkB hyL hkL
  have hyt : Bounded (yL.1.take 8) := bounded_take_local hyB 8
  have hkt : Bounded (kL.1.take 8) := bounded_take_local hkB 8
  have hs0B : Bounded s0 := bounded_addc _ _ 0 hyt hkt (by simp [base, W])
  have hbB : Bounded b := bounded_addc _ _ 0 hs0B (bounded_ofNat _ _) (by simp [base, W])
  have htakeY : (yL.1.take 8).length = 8 := by
    rw [List.length_take, Nat.min_eq_left hyL]
  have htakeK : (kL.1.take 8).length = 8 := by
    rw [List.length_take, Nat.min_eq_left hkL]
  have hlen_s0 : s0.length = 9 := by
    dsimp [s0]
    rw [length_addc_local, htakeY, htakeK]
    simp
  have hlen_b : b.length = 10 := by
    dsimp [b]
    rw [length_addc_local, hlen_s0, length_ofNat]
    simp
  have hlow : lval (b.take 8) = lval b % 2^256 :=
    FusedSum.low_lval b hbB (by omega)
  have hraw2 : (FusedRawSpec.raw (wordVal E m) (wordVal E xp) (wordVal E xd) (wordVal E yp)).2 =
      lval b % 2^256 := by
    have hkval : lval kL.1 =
        (weierAddLamRaw (wordVal E xd)
          (montY3SubRaw (wordVal E m) (wordVal E xp) (wordVal E xd) (wordVal E yp)).1
          (wordVal E xp) (wordVal E yp) 0 0).2 := by
      simpa [kL] using FusedRawBridge.k_raw m xp xd yp env
    have hyval : lval yL.1 =
        (montY3SubRaw (wordVal E m) (wordVal E xp) (wordVal E xd) (wordVal E yp)).2 := by
      simpa [yL] using y3quot_lval m xp xd yp env
    have hsum2 : (lval yL.1 + lval kL.1 + (5 * 2^254 - dblBiasK)) % 2^256 =
        ((montY3SubRaw (wordVal E m) (wordVal E xp) (wordVal E xd) (wordVal E yp)).2 +
          (weierAddLamRaw (wordVal E xd)
            (montY3SubRaw (wordVal E m) (wordVal E xp) (wordVal E xd) (wordVal E yp)).1
            (wordVal E xp) (wordVal E yp) 0 0).2 +
          (5 * 2^254 - dblBiasK)) % 2^256 := by
      rw [hyval, hkval]
    simp only [FusedRawSpec.raw]
    dsimp only [b, s0]
    rw [← hsum2]
    rw [hsum_mod]
  have hold : lval (b.take 8) =
      (FusedRawSpec.raw (wordVal E m) (wordVal E xp) (wordVal E xd) (wordVal E yp)).2 := by
    rw [hlow, hraw2]
  have hbase9 : (12 * 2^254 : ℕ) < base ^ 9 := by norm_num [base, W]
  have hbase8 : (wordVal E (shlWord 1 helper)) < base ^ 8 := by
    rw [wordVal_shlWord]
    have hh := wordVal_lt E helper
    norm_num [base, W] at *
    omega
  have hs2_val : lval (addc (b.take 8) (ofNat (12 * 2^254) 9) 0) =
      lval (b.take 8) + 12 * 2^254 := by
    rw [lval_addc, lval_ofNat_of_lt hbase9, add_zero]
  have hh2_val : lval (ofNat (wordVal E (shlWord 1 helper)) 8) =
      wordVal E (shlWord 1 helper) := lval_ofNat_of_lt hbase8
  have hs2B : Bounded (addc (b.take 8) (ofNat (12 * 2^254) 9) 0) := by
    apply bounded_addc _ _ 0
    · exact bounded_take_local hbB 8
    · exact bounded_ofNat _ _
    · exact (by simp [base, W] : (0 : ℕ) < base)
  have hh2B : Bounded (ofNat (wordVal E (shlWord 1 helper)) 8) := bounded_ofNat _ _
  have hlen_s2 : (ofNat (wordVal E (shlWord 1 helper)) 8).length ≤
      (addc (b.take 8) (ofNat (12 * 2^254) 9) 0).length := by
    rw [length_ofNat, length_addc_local, List.length_take, hlen_b, length_ofNat]
    simp
  have hle : lval (ofNat (wordVal E (shlWord 1 helper)) 8) ≤
      lval (addc (b.take 8) (ofNat (12 * 2^254) 9) 0) := by
    rw [hs2_val, hh2_val, wordVal_shlWord]
    have hh := wordVal_lt E helper
    have hp2 : (2 : ℕ)^1 * wordVal E helper < 2^256 := by
      have : 2^255 = 2 * 2^254 := by norm_num
      omega
    have : 12 * 2^254 ≥ 2^256 := by norm_num
    omega
  have hsub_val : lval (subb (addc (b.take 8) (ofNat (12 * 2^254) 9) 0)
      (ofNat (wordVal E (shlWord 1 helper)) 8) 0) =
      lval (addc (b.take 8) (ofNat (12 * 2^254) 9) 0) -
      lval (ofNat (wordVal E (shlWord 1 helper)) 8) :=
    lval_subb_of_le hs2B hh2B hlen_s2 hle
  unfold FusedWhole.valueSlope FusedSuffix.suffixSlopeValue
  simp only [FusedBind.prefixValue]
  change pairBitsVec511 (lval (digitsOfLimbs (FusedSlopePrefix.slopeValue xp xd yp
      (fun e => (FusedPrefix.y3Value m xp xd yp e).2.take 8) env)))
      (lval (subb (addc (b.take 8) (ofNat (12 * 2^254) 9) 0)
        (ofNat (wordVal E (shlWord 1 helper)) 8) 0)) = _
  rw [FusedRawBridge.slope_raw]
  rw [hsub_val, hs2_val, hh2_val, hold]
  rw [wordVal_shlWord]
  set r2 := (FusedRawSpec.raw (wordVal E m) (wordVal E xp) (wordVal E xd) (wordVal E yp)).2
  set h := wordVal E helper
  have hr2 : r2 < 2^256 := Nat.mod_lt _ (by norm_num)
  have hh : h < 2^255 := wordVal_lt E helper
  have hp257 : (2:ℕ)^257 = 8 * 2^254 := by
    rw [show (257:ℕ) = 3 + 254 by decide, pow_add]
    norm_num
  have hp256 : (2:ℕ)^256 = 4 * 2^254 := by
    rw [show (256:ℕ) = 2 + 254 by decide, pow_add]
    norm_num
  have hkey : r2 + 12 * 2^254 - 2^1 * h = (r2 + 4 * 2^254 - 2 * h) + 2^257 := by
    have : 2^1 * h = 2*h := by norm_num
    rw [this, hp257]
    have h1 : 12 * 2^254 = 4 * 2^254 + 8 * 2^254 := by ring
    rw [h1]; omega
  have hbound : r2 + 4 * 2^254 - 2 * h < 2^257 := by
    have hp255 : (2:ℕ)^255 = 2 * 2^254 := by
      rw [show (255:ℕ) = 1 + 254 by decide, pow_add]
      norm_num
    rw [hp256] at hr2
    rw [hp255] at hh
    rw [hp257]
    omega
  have hmod : (r2 + 4 * 2^254 - 2 * h + 2^257) % 2^257 = r2 + 4 * 2^254 - 2 * h := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hbound]
  rw [hkey]
  simp only [FusedRawSpec.raw]
  exact (pairBitsVec511_mod _ (r2 + 4 * 2^254 - 2 * h + 2^257)).symm.trans (by rw [hmod])
end Solution.BabyJubJubScalarMulGF2.FusedValueBridge
