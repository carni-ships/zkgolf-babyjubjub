import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.KaratsubaCombineTight
import Solution.BabyJubJubScalarMulGF2.KaratsubaMul8
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

/-!
# Arithmetic and tight recombination proofs for the zero-aware paired path

This file isolates the modular value lemma for the truncated primed middle
term and the two tight recombination product lemmas used by
`KaratsubaPairZ`.
-/

namespace OptKaratsuba8

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem wordVal_cast (env : Environment K) {n m : ℕ} (w : Word n) (h : n = m) :
    wordVal env (w.cast h) = wordVal env w := by
  subst h; rfl

private theorem sliceC_eq_R {N w : ℕ} (a : Word N) (off : ℕ)
    (h : off + w ≤ N) :
    GF2ConstMulQ.sliceWord a off w h = GF2RnsOps.sliceWord off w a := by
  ext i hi
  simp only [GF2ConstMulQ.sliceWord, GF2RnsOps.sliceWord, Vector.getElem_ofFn]
  split_ifs with hlt
  · rfl
  · exfalso; exact hlt (by omega)

private theorem sliceC_mod (env : Environment K) {N w : ℕ} (a : Word N) (hw : w ≤ N) :
    wordVal env (GF2ConstMulQ.sliceWord a 0 w (by omega)) ≡ wordVal env a [MOD 2 ^ w] := by
  rw [sliceC_eq_R a 0 (by omega)]
  exact_mod_cast wordVal_sliceWord_zero env w a hw

private theorem mul_pow_modEq {m x y : ℕ} (hm : 1 ≤ m)
    (h : x ≡ y [MOD 2 ^ (m - 1)]) :
    2 ^ m * x ≡ 2 ^ m * y [MOD 2 ^ (2 * m - 1)] := by
  have hpow : 2 ^ m * 2 ^ (m - 1) = 2 ^ (2 * m - 1) := by
    rw [← pow_add]; congr 1; omega
  unfold Nat.ModEq at h ⊢
  rw [← hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

/-- The truncated primed middle assembly computes `(a0+a1)(b0+b1)` modulo
    `2^(2m-1)`. -/
theorem z1_low_val (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (a0 a1 b0 b1 : Word m)
    (rsa' rsb : Word m × Wire) (plo : Word (2 * m))
    (t1' t2' : Word (m - 1)) (rt12' rz1' : Word (m - 1))
    (hrsa' : wordVal env a0 + wordVal env a1 + ((0 : Wire).eval env).val =
      wordVal env rsa'.1 + 2 ^ m * (rsa'.2.eval env).val)
    (hrsb : wordVal env b0 + wordVal env b1 + ((0 : Wire).eval env).val =
      wordVal env rsb.1 + 2 ^ m * (rsb.2.eval env).val)
    (hplo : wordVal env plo = wordVal env rsa'.1 * wordVal env rsb.1)
    (ht1 : wordVal env t1' = (rsa'.2.eval env).val *
      wordVal env (GF2ConstMulQ.sliceWord rsb.1 0 (m - 1) (by omega)))
    (ht2 : wordVal env t2' = (rsb.2.eval env).val *
      wordVal env (GF2ConstMulQ.sliceWord rsa'.1 0 (m - 1) (by omega)))
    (h12 : wordVal env rt12' = (wordVal env t1' + wordVal env t2') % 2 ^ (m - 1))
    (hz1 : wordVal env rz1' =
      (wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
        wordVal env rt12') % 2 ^ (m - 1)) :
    wordVal env ((GF2ConstMulQ.sliceWord plo 0 m (by omega) ++ rz1').cast (by omega) :
        Word (2 * m - 1)) =
      ((wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1)) %
        2 ^ (2 * m - 1) := by
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hrsa' hrsb
  set M := 2 ^ (m - 1)
  set M2 := 2 ^ (2 * m - 1)
  have hMpos : 0 < M := Nat.two_pow_pos _
  have hM2pos : 0 < M2 := Nat.two_pow_pos _
  let sa := wordVal env rsa'.1
  let ca := (rsa'.2.eval env).val
  let sb := wordVal env rsb.1
  let cb := (rsb.2.eval env).val
  have hA : wordVal env a0 + wordVal env a1 = sa + 2 ^ m * ca := by
    simpa only [sa, ca] using hrsa'
  have hB : wordVal env b0 + wordVal env b1 = sb + 2 ^ m * cb := by
    simpa only [sb, cb] using hrsb
  -- plo split modulo M2
  have hsp := wordVal_slice_split env plo 0 m m (by omega)
  have hfull : wordVal env (GF2ConstMulQ.sliceWord plo 0 (m + m) (by omega)) =
      wordVal env plo := by
    have heq : m + m = 2 * m := by omega
    calc wordVal env (GF2ConstMulQ.sliceWord plo 0 (m + m) (by omega))
        = wordVal env ((GF2ConstMulQ.sliceWord plo 0 (m + m) (by omega)).cast heq) := by
          rw [wordVal_cast]
      _ = wordVal env plo := by
          apply wordVal_ext; intro i hi; simp [GF2ConstMulQ.sliceWord]
  have hlo_hi : wordVal env plo =
      wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
        2 ^ m * wordVal env (GF2ConstMulQ.sliceWord plo m m (by omega)) := by
    simpa [hfull] using hsp
  have hsp2 := wordVal_slice_split env plo m (m - 1) 1 (by omega)
  have hsp2' : wordVal env (GF2ConstMulQ.sliceWord plo m m (by omega)) =
      wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
        2 ^ (m - 1) *
          wordVal env (GF2ConstMulQ.sliceWord plo (m + (m - 1)) 1 (by omega)) := by
    have hcast : GF2ConstMulQ.sliceWord plo m (m - 1 + 1) (by omega) =
        (GF2ConstMulQ.sliceWord plo m m (by omega)).cast (by omega) := by
      ext i hi; simp [GF2ConstMulQ.sliceWord]
    rw [hcast, wordVal_cast] at hsp2
    exact hsp2
  have hplo_mod : wordVal env plo ≡
      wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
        2 ^ m * wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) [MOD M2] := by
    rw [hlo_hi, hsp2']
    unfold Nat.ModEq
    have hpow : 2 ^ m * (2 ^ (m - 1) *
        wordVal env (GF2ConstMulQ.sliceWord plo (m + (m - 1)) 1 (by omega))) =
        2 ^ (2 * m - 1) *
          wordVal env (GF2ConstMulQ.sliceWord plo (m + (m - 1)) 1 (by omega)) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [Nat.mul_add, hpow]
    have hrearr : wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
        (2 ^ m * wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
          2 ^ (2 * m - 1) *
            wordVal env (GF2ConstMulQ.sliceWord plo (m + (m - 1)) 1 (by omega))) =
        (wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
          2 ^ m * wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega))) +
          wordVal env (GF2ConstMulQ.sliceWord plo (m + (m - 1)) 1 (by omega)) * M2 := by
      dsimp only [M2]; ring
    rw [hrearr, Nat.add_mul_mod_self_right]
  -- mask congruences modulo M
  have hslice_sb : wordVal env (GF2ConstMulQ.sliceWord rsb.1 0 (m - 1) (by omega)) ≡
      sb [MOD M] := sliceC_mod env rsb.1 (by omega)
  have hslice_sa : wordVal env (GF2ConstMulQ.sliceWord rsa'.1 0 (m - 1) (by omega)) ≡
      sa [MOD M] := sliceC_mod env rsa'.1 (by omega)
  have hca : ca * sb ≡ wordVal env t1' [MOD M] := by
    have h := Nat.ModEq.mul_left ca hslice_sb
    rw [← ht1] at h
    exact h.symm
  have hcb : cb * sa ≡ wordVal env t2' [MOD M] := by
    have h := Nat.ModEq.mul_left cb hslice_sa
    rw [← ht2] at h
    exact h.symm
  have hmasks : ca * sb + cb * sa ≡ wordVal env t1' + wordVal env t2' [MOD M] :=
    hca.add hcb
  have h12_mod : wordVal env t1' + wordVal env t2' ≡ wordVal env rt12' [MOD M] := by
    unfold Nat.ModEq
    rw [← h12, Nat.mod_eq_of_lt (wordVal_lt env rt12')]
  have hmask_rt : ca * sb + cb * sa ≡ wordVal env rt12' [MOD M] := hmasks.trans h12_mod
  have hmask2 := mul_pow_modEq (m := m) (by omega) hmask_rt
  -- product expansion
  have hAB_exp : (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) =
      wordVal env plo + 2 ^ m * (ca * sb + cb * sa) + 2 ^ (2 * m) * (ca * cb) := by
    rw [hA, hB, hplo]
    dsimp only [sa, sb, ca, cb]
    ring
  have hAB_mod : (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) ≡
      wordVal env plo + 2 ^ m * (ca * sb + cb * sa) [MOD M2] := by
    rw [hAB_exp]
    unfold Nat.ModEq
    have hpow2 : 2 ^ (2 * m) = M2 * 2 := by
      have h2m : 2 * m = (2 * m - 1) + 1 := by omega
      calc 2 ^ (2 * m) = 2 ^ ((2 * m - 1) + 1) := by conv_lhs => rw [h2m]
        _ = 2 ^ (2 * m - 1) * 2 := by rw [pow_succ]
        _ = M2 * 2 := rfl
    have harr : (wordVal env plo + 2 ^ m * (ca * sb + cb * sa)) +
        2 ^ (2 * m) * (ca * cb) =
        (wordVal env plo + 2 ^ m * (ca * sb + cb * sa)) + (2 * (ca * cb)) * M2 := by
      rw [hpow2]; ring
    rw [harr, Nat.add_mul_mod_self_right]
  -- final combination
  have hplo_masks : wordVal env plo + 2 ^ m * (ca * sb + cb * sa) ≡
      (wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
        2 ^ m * wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega))) +
        2 ^ m * wordVal env rt12' [MOD M2] :=
    hplo_mod.add hmask2
  have hz1_mod : wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
      wordVal env rt12' ≡ wordVal env rz1' [MOD M] := by
    unfold Nat.ModEq
    rw [← hz1, Nat.mod_eq_of_lt (wordVal_lt env rz1')]
  have hz1_2 := mul_pow_modEq (m := m) (by omega) hz1_mod
  have hfinal_mod : wordVal env plo + 2 ^ m * (ca * sb + cb * sa) ≡
      wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
        2 ^ m * wordVal env rz1' [MOD M2] := by
    refine hplo_masks.trans ?_
    -- replace middle sum using hz1_2
    have hleft : (wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
        2 ^ m * wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega))) +
        2 ^ m * wordVal env rt12' =
        wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
          2 ^ m * (wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
            wordVal env rt12') := by ring
    have hright : wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
        2 ^ m * wordVal env rz1' =
        wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
          2 ^ m * wordVal env rz1' := rfl
    rw [hleft]
    -- add constant to hz1_2
    have h := Nat.ModEq.add_left
      (wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega))) hz1_2
    exact h
  have hlhs_val : wordVal env ((GF2ConstMulQ.sliceWord plo 0 m (by omega) ++ rz1').cast
      (by omega) : Word (2 * m - 1)) =
      wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) + 2 ^ m * wordVal env rz1' := by
    rw [wordVal_cast, wordVal_append]
  have hprod_mod : (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) ≡
      wordVal env ((GF2ConstMulQ.sliceWord plo 0 m (by omega) ++ rz1').cast (by omega) :
        Word (2 * m - 1)) [MOD M2] := by
    rw [hlhs_val]
    exact hAB_mod.trans hfinal_mod
  have hmod_eq := hprod_mod
  unfold Nat.ModEq at hmod_eq
  rw [Nat.mod_eq_of_lt (wordVal_lt env _)] at hmod_eq
  exact hmod_eq.symm


private theorem z0_split (env : Environment K) (m : ℕ) (z0 : Word (2 * m)) :
    wordVal env z0 =
      wordVal env (GF2ConstMulQ.sliceWord z0 0 m (by omega)) +
        2 ^ m * wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) := by
  have hsp := wordVal_slice_split env z0 0 m m (by omega)
  have hfull : wordVal env (GF2ConstMulQ.sliceWord z0 0 (m + m) (by omega)) =
      wordVal env z0 := by
    have heq : m + m = 2 * m := by omega
    calc wordVal env (GF2ConstMulQ.sliceWord z0 0 (m + m) (by omega))
        = wordVal env ((GF2ConstMulQ.sliceWord z0 0 (m + m) (by omega)).cast heq) := by
          rw [wordVal_cast]
      _ = wordVal env z0 := by
          apply wordVal_ext; intro i hi; simp [GF2ConstMulQ.sliceWord]
  simpa [hfull] using hsp

private theorem out_lt_of_prod {m target A B z0lo out : ℕ}
    (hprod : A * B = z0lo + 2 ^ m * out) (hAB : A * B < 2 ^ (m + target)) :
    out < 2 ^ target := by
  by_contra hge
  have hge' : 2 ^ target ≤ out := by omega
  have hmul := Nat.mul_le_mul_left (2 ^ m) hge'
  have hpow : 2 ^ m * 2 ^ target = 2 ^ (m + target) := by rw [← pow_add]
  rw [hpow] at hmul
  have := Nat.zero_le z0lo
  omega

private theorem prod_lt_U {m A B : ℕ} (hm : 8 ≤ m) (hA : A < 2 ^ (2 * m)) (hB : B < 2 ^ (2 * m - 2)) :
    A * B < 2 ^ (4 * m - 2) := by
  have h := Nat.mul_lt_mul'' hA hB
  have hpow : 2 ^ (2 * m) * 2 ^ (2 * m - 2) = 2 ^ (4 * m - 2) := by
    rw [← pow_add]; congr 1; omega
  rwa [hpow] at h

private theorem prod_lt_P {m A B : ℕ} (hm : 8 ≤ m) (hA : A < 2 ^ (2 * m - 5)) (hB : B < 2 ^ (2 * m - 2)) :
    A * B < 2 ^ (4 * m - 7) := by
  have h := Nat.mul_lt_mul'' hA hB
  have hpow : 2 ^ (2 * m - 5) * 2 ^ (2 * m - 2) = 2 ^ (4 * m - 7) := by
    rw [← pow_add]; congr 1; omega
  rwa [hpow] at h

private theorem bound_A_U (env : Environment K) (m : ℕ) (hm : 8 ≤ m) (a0 a1 : Word m) :
    wordVal env a0 + 2 ^ m * wordVal env a1 < 2 ^ (2 * m) := by
  have h0 := wordVal_lt env a0
  have h1 := wordVal_lt env a1
  have h0le : wordVal env a0 ≤ 2 ^ m - 1 := by omega
  have h1le : wordVal env a1 ≤ 2 ^ m - 1 := by omega
  have hpow : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← pow_add]; congr 1; omega
  have hmul2 : 2 ^ m * wordVal env a1 ≤ 2 ^ m * (2 ^ m - 1) :=
    Nat.mul_le_mul_left (2 ^ m) h1le
  have hmul3 : 2 ^ m * (2 ^ m - 1) = 2 ^ (2 * m) - 2 ^ m := by
    rw [Nat.mul_sub_left_distrib, hpow, Nat.mul_one]
  have hpowpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpowle : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem bound_B (env : Environment K) (m : ℕ) (hm : 8 ≤ m) (b0 b1 : Word m)
    (hb1 : wordVal env b1 < 2 ^ (m - 2)) :
    wordVal env b0 + 2 ^ m * wordVal env b1 < 2 ^ (2 * m - 2) := by
  have h0 := wordVal_lt env b0
  have h1 : wordVal env b1 ≤ 2 ^ (m - 2) - 1 := by omega
  have hpow : 2 ^ m * 2 ^ (m - 2) = 2 ^ (2 * m - 2) := by rw [← pow_add]; congr 1; omega
  have hmul := Nat.mul_le_mul_left (2 ^ m) h1
  rw [Nat.mul_sub_left_distrib, hpow, Nat.mul_one] at hmul
  have h1le : 2 ^ m ≤ 2 ^ (2 * m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem bound_A_P (env : Environment K) (m : ℕ) (hm : 8 ≤ m) (a0 a1 : Word m)
    (ha1 : wordVal env a1 < 2 ^ (m - 5)) :
    wordVal env a0 + 2 ^ m * wordVal env a1 < 2 ^ (2 * m - 5) := by
  have h0 := wordVal_lt env a0
  have h1 : wordVal env a1 ≤ 2 ^ (m - 5) - 1 := by omega
  have hpow : 2 ^ m * 2 ^ (m - 5) = 2 ^ (2 * m - 5) := by rw [← pow_add]; congr 1; omega
  have hmul := Nat.mul_le_mul_left (2 ^ m) h1
  rw [Nat.mul_sub_left_distrib, hpow, Nat.mul_one] at hmul
  have h1le : 2 ^ m ≤ 2 ^ (2 * m - 5) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem combine_product_soundTightU (env : Environment K) (d : ℕ)
    (a0 a1 b0 b1 : Word (wLen8 d))
    (z0 z2 : Word (2 * wLen8 d)) (z1 : Word (2 * wLen8 d + 1)) (mid : ℕ)
    (hz0 : wordVal env z0 = wordVal env a0 * wordVal env b0)
    (hz2 : wordVal env z2 = wordVal env a1 * wordVal env b1)
    (hmid : mid = wordVal env a0 * wordVal env b1 + wordVal env a1 * wordVal env b0)
    (hmod : wordVal env z1 =
      (wordVal env z0 + wordVal env z2 + mid) % 2 ^ (2 * wLen8 d + 1))
    (hb1 : wordVal env b1 < 2 ^ (wLen8 d - 2)) :
    soundJudge env (karatsubaCombineTightU (wLen8 d)
        (by have := wLen8_ge_8 d; omega) z0 z2 z1)
      (fun res => wordVal env res =
        (wordVal env a0 + 2 ^ wLen8 d * wordVal env a1) *
        (wordVal env b0 + 2 ^ wLen8 d * wordVal env b1)) := by
  let m := wLen8 d
  have hm : 8 ≤ m := wLen8_ge_8 d
  have hz2b : wordVal env z2 < 2 ^ (2 * m - 2) := by
    rw [hz2]
    have h1 := wordVal_lt env a1
    have hp := Nat.mul_lt_mul'' h1 hb1
    have hpow : 2 ^ m * 2 ^ (m - 2) = 2 ^ (2 * m - 2) := by rw [← pow_add]; congr 1; omega
    rwa [hpow] at hp
  have hmid_lt : mid < 2 ^ (2 * m + 1) := by
    rw [hmid]; exact cross_bound env m a0 a1 b0 b1
  let A := wordVal env a0 + 2 ^ m * wordVal env a1
  let B := wordVal env b0 + 2 ^ m * wordVal env b1
  have hA : A < 2 ^ (2 * m) := bound_A_U env m hm a0 a1
  have hB : B < 2 ^ (2 * m - 2) := bound_B env m hm b0 b1 hb1
  have hABlt : A * B < 2 ^ (4 * m - 2) := prod_lt_U hm hA hB
  have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hprod_eq : A * B = wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 := by
    rw [hz0, hz2, hmid]; dsimp only [A, B]; rw [hpow2]; ring
  have hz0s := z0_split env m z0
  have hEq : A * B = wordVal env (GF2ConstMulQ.sliceWord z0 0 m (by omega)) +
      2 ^ m * (wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
        2 ^ m * wordVal env z2 + mid) := by
    rw [hprod_eq, hz0s, hpow2]; ring
  have hout : wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
      2 ^ m * wordVal env z2 + mid < 2 ^ (3 * m - 2) :=
    out_lt_of_prod (m := m) (target := 3 * m - 2) (A := A) (B := B)
      (z0lo := wordVal env (GF2ConstMulQ.sliceWord z0 0 m (by omega))) (out := _)
      (by simpa [Nat.add_sub_cancel] using hEq) (by simpa [show m + (3 * m - 2) = 4 * m - 2 by omega] using hABlt)
  refine soundJudge.weaken
    (karatsubaCombineTightU_sound env m hm z0 z2 z1 mid hz2b hmid_lt hmod hout) ?_
  intro res hres
  rw [hres, hprod_eq]

theorem combine_product_completeTightU (env : ProverEnvironment K) (d : ℕ)
    (a0 a1 b0 b1 : Word (wLen8 d))
    (z0 z2 : Word (2 * wLen8 d)) (z1 : Word (2 * wLen8 d + 1)) (mid : ℕ)
    (hz0 : wordVal env.toEnvironment z0 = wordVal env.toEnvironment a0 * wordVal env.toEnvironment b0)
    (hz2 : wordVal env.toEnvironment z2 = wordVal env.toEnvironment a1 * wordVal env.toEnvironment b1)
    (hmid : mid = wordVal env.toEnvironment a0 * wordVal env.toEnvironment b1 +
      wordVal env.toEnvironment a1 * wordVal env.toEnvironment b0)
    (hmod : wordVal env.toEnvironment z1 =
      (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 + mid) %
        2 ^ (2 * wLen8 d + 1))
    (hb1 : wordVal env.toEnvironment b1 < 2 ^ (wLen8 d - 2)) :
    completeJudge env (karatsubaCombineTightU (wLen8 d)
        (by have := wLen8_ge_8 d; omega) z0 z2 z1)
      (fun res => wordVal env.toEnvironment res =
        (wordVal env.toEnvironment a0 + 2 ^ wLen8 d * wordVal env.toEnvironment a1) *
        (wordVal env.toEnvironment b0 + 2 ^ wLen8 d * wordVal env.toEnvironment b1)) := by
  let m := wLen8 d
  have hm : 8 ≤ m := wLen8_ge_8 d
  have hz2b : wordVal env.toEnvironment z2 < 2 ^ (2 * m - 2) := by
    rw [hz2]
    have h1 := wordVal_lt env.toEnvironment a1
    have hp := Nat.mul_lt_mul'' h1 hb1
    have hpow : 2 ^ m * 2 ^ (m - 2) = 2 ^ (2 * m - 2) := by rw [← pow_add]; congr 1; omega
    rwa [hpow] at hp
  have hmid_lt : mid < 2 ^ (2 * m + 1) := by
    rw [hmid]; exact cross_bound env.toEnvironment m a0 a1 b0 b1
  let A := wordVal env.toEnvironment a0 + 2 ^ m * wordVal env.toEnvironment a1
  let B := wordVal env.toEnvironment b0 + 2 ^ m * wordVal env.toEnvironment b1
  have hA : A < 2 ^ (2 * m) := bound_A_U env.toEnvironment m hm a0 a1
  have hB : B < 2 ^ (2 * m - 2) := bound_B env.toEnvironment m hm b0 b1 hb1
  have hABlt : A * B < 2 ^ (4 * m - 2) := prod_lt_U hm hA hB
  have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hprod_eq : A * B = wordVal env.toEnvironment z0 + 2 ^ m * mid +
      2 ^ (2 * m) * wordVal env.toEnvironment z2 := by
    rw [hz0, hz2, hmid]; dsimp only [A, B]; rw [hpow2]; ring
  have hz0s := z0_split env.toEnvironment m z0
  have hEq : A * B = wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 0 m (by omega)) +
      2 ^ m * (wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
        2 ^ m * wordVal env.toEnvironment z2 + mid) := by
    rw [hprod_eq, hz0s, hpow2]; ring
  have hout : wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
      2 ^ m * wordVal env.toEnvironment z2 + mid < 2 ^ (3 * m - 2) :=
    out_lt_of_prod (m := m) (target := 3 * m - 2) (A := A) (B := B)
      (z0lo := wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 0 m (by omega))) (out := _)
      (by simpa [Nat.add_sub_cancel] using hEq) (by simpa [show m + (3 * m - 2) = 4 * m - 2 by omega] using hABlt)
  refine completeJudge.weaken
    (karatsubaCombineTightU_complete env m hm z0 z2 z1 mid hz2b hmid_lt hmod hout) ?_
  intro res hres
  rw [hres, hprod_eq]

theorem combine_product_soundTightP (env : Environment K) (d : ℕ)
    (a0 a1 b0 b1 : Word (wLen8 d))
    (z0 z2 : Word (2 * wLen8 d)) (z1low : Word (2 * wLen8 d - 1)) (mid : ℕ)
    (hz0 : wordVal env z0 = wordVal env a0 * wordVal env b0)
    (hz2 : wordVal env z2 = wordVal env a1 * wordVal env b1)
    (hmid : mid = wordVal env a0 * wordVal env b1 + wordVal env a1 * wordVal env b0)
    (hmod : wordVal env z1low =
      (wordVal env z0 + wordVal env z2 + mid) % 2 ^ (2 * wLen8 d - 1))
    (ha1 : wordVal env a1 < 2 ^ (wLen8 d - 5))
    (hb1 : wordVal env b1 < 2 ^ (wLen8 d - 2)) :
    soundJudge env (karatsubaCombineTightP (wLen8 d)
        (by have := wLen8_ge_8 d; omega) z0 z2 z1low)
      (fun res => wordVal env res =
        (wordVal env a0 + 2 ^ wLen8 d * wordVal env a1) *
        (wordVal env b0 + 2 ^ wLen8 d * wordVal env b1)) := by
  let m := wLen8 d
  have hm : 8 ≤ m := wLen8_ge_8 d
  have hz2b : wordVal env z2 < 2 ^ (2 * m - 7) := by
    rw [hz2]
    have hp := Nat.mul_lt_mul'' ha1 hb1
    have hpow : 2 ^ (m - 5) * 2 ^ (m - 2) = 2 ^ (2 * m - 7) := by
      rw [← pow_add]; congr 1; omega
    rwa [hpow] at hp
  have hmid_lt : mid < 2 ^ (2 * m - 1) := by
    rw [hmid]
    have hprod1 := Nat.mul_lt_mul'' (wordVal_lt env a0) hb1
    have hpow1 : 2 ^ m * 2 ^ (m - 2) = 2 ^ (2 * m - 2) := by rw [← pow_add]; congr 1; omega
    rw [hpow1] at hprod1
    have hprod2 := Nat.mul_lt_mul'' ha1 (wordVal_lt env b0)
    have hpow2 : 2 ^ (m - 5) * 2 ^ m = 2 ^ (2 * m - 5) := by rw [← pow_add]; congr 1; omega
    rw [hpow2] at hprod2
    have hsum := Nat.add_lt_add hprod1 hprod2
    have hle : 2 ^ (2 * m - 2) + 2 ^ (2 * m - 5) ≤ 2 ^ (2 * m - 1) := by
      have hp2 : 2 ^ (2 * m - 5) ≤ 2 ^ (2 * m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdouble : 2 ^ (2 * m - 1) = 2 ^ (2 * m - 2) + 2 ^ (2 * m - 2) := by
        rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ]; ring
      omega
    omega
  let A := wordVal env a0 + 2 ^ m * wordVal env a1
  let B := wordVal env b0 + 2 ^ m * wordVal env b1
  have hA : A < 2 ^ (2 * m - 5) := bound_A_P env m hm a0 a1 ha1
  have hB : B < 2 ^ (2 * m - 2) := bound_B env m hm b0 b1 hb1
  have hABlt : A * B < 2 ^ (4 * m - 7) := prod_lt_P hm hA hB
  have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hprod_eq : A * B = wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 := by
    rw [hz0, hz2, hmid]; dsimp only [A, B]; rw [hpow2]; ring
  have hz0s := z0_split env m z0
  have hEq : A * B = wordVal env (GF2ConstMulQ.sliceWord z0 0 m (by omega)) +
      2 ^ m * (wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
        2 ^ m * wordVal env z2 + mid) := by
    rw [hprod_eq, hz0s, hpow2]; ring
  have hout : wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
      2 ^ m * wordVal env z2 + mid < 2 ^ (3 * m - 7) :=
    out_lt_of_prod (m := m) (target := 3 * m - 7) (A := A) (B := B)
      (z0lo := wordVal env (GF2ConstMulQ.sliceWord z0 0 m (by omega))) (out := _)
      (by simpa [Nat.add_sub_cancel] using hEq) (by simpa [show m + (3 * m - 7) = 4 * m - 7 by omega] using hABlt)
  refine soundJudge.weaken
    (karatsubaCombineTightP_sound env m hm z0 z2 z1low mid hz2b hmid_lt hmod hout) ?_
  intro res hres
  rw [hres, hprod_eq]

theorem combine_product_completeTightP (env : ProverEnvironment K) (d : ℕ)
    (a0 a1 b0 b1 : Word (wLen8 d))
    (z0 z2 : Word (2 * wLen8 d)) (z1low : Word (2 * wLen8 d - 1)) (mid : ℕ)
    (hz0 : wordVal env.toEnvironment z0 = wordVal env.toEnvironment a0 * wordVal env.toEnvironment b0)
    (hz2 : wordVal env.toEnvironment z2 = wordVal env.toEnvironment a1 * wordVal env.toEnvironment b1)
    (hmid : mid = wordVal env.toEnvironment a0 * wordVal env.toEnvironment b1 +
      wordVal env.toEnvironment a1 * wordVal env.toEnvironment b0)
    (hmod : wordVal env.toEnvironment z1low =
      (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 + mid) %
        2 ^ (2 * wLen8 d - 1))
    (ha1 : wordVal env.toEnvironment a1 < 2 ^ (wLen8 d - 5))
    (hb1 : wordVal env.toEnvironment b1 < 2 ^ (wLen8 d - 2)) :
    completeJudge env (karatsubaCombineTightP (wLen8 d)
        (by have := wLen8_ge_8 d; omega) z0 z2 z1low)
      (fun res => wordVal env.toEnvironment res =
        (wordVal env.toEnvironment a0 + 2 ^ wLen8 d * wordVal env.toEnvironment a1) *
        (wordVal env.toEnvironment b0 + 2 ^ wLen8 d * wordVal env.toEnvironment b1)) := by
  let m := wLen8 d
  have hm : 8 ≤ m := wLen8_ge_8 d
  have hz2b : wordVal env.toEnvironment z2 < 2 ^ (2 * m - 7) := by
    rw [hz2]
    have hp := Nat.mul_lt_mul'' ha1 hb1
    have hpow : 2 ^ (m - 5) * 2 ^ (m - 2) = 2 ^ (2 * m - 7) := by
      rw [← pow_add]; congr 1; omega
    rwa [hpow] at hp
  have hmid_lt : mid < 2 ^ (2 * m - 1) := by
    rw [hmid]
    have hprod1 := Nat.mul_lt_mul'' (wordVal_lt env.toEnvironment a0) hb1
    have hpow1 : 2 ^ m * 2 ^ (m - 2) = 2 ^ (2 * m - 2) := by rw [← pow_add]; congr 1; omega
    rw [hpow1] at hprod1
    have hprod2 := Nat.mul_lt_mul'' ha1 (wordVal_lt env.toEnvironment b0)
    have hpow2 : 2 ^ (m - 5) * 2 ^ m = 2 ^ (2 * m - 5) := by rw [← pow_add]; congr 1; omega
    rw [hpow2] at hprod2
    have hsum := Nat.add_lt_add hprod1 hprod2
    have hle : 2 ^ (2 * m - 2) + 2 ^ (2 * m - 5) ≤ 2 ^ (2 * m - 1) := by
      have hp2 : 2 ^ (2 * m - 5) ≤ 2 ^ (2 * m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdouble : 2 ^ (2 * m - 1) = 2 ^ (2 * m - 2) + 2 ^ (2 * m - 2) := by
        rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, pow_succ]; ring
      omega
    omega
  let A := wordVal env.toEnvironment a0 + 2 ^ m * wordVal env.toEnvironment a1
  let B := wordVal env.toEnvironment b0 + 2 ^ m * wordVal env.toEnvironment b1
  have hA : A < 2 ^ (2 * m - 5) := bound_A_P env.toEnvironment m hm a0 a1 ha1
  have hB : B < 2 ^ (2 * m - 2) := bound_B env.toEnvironment m hm b0 b1 hb1
  have hABlt : A * B < 2 ^ (4 * m - 7) := prod_lt_P hm hA hB
  have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hprod_eq : A * B = wordVal env.toEnvironment z0 + 2 ^ m * mid +
      2 ^ (2 * m) * wordVal env.toEnvironment z2 := by
    rw [hz0, hz2, hmid]; dsimp only [A, B]; rw [hpow2]; ring
  have hz0s := z0_split env.toEnvironment m z0
  have hEq : A * B = wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 0 m (by omega)) +
      2 ^ m * (wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
        2 ^ m * wordVal env.toEnvironment z2 + mid) := by
    rw [hprod_eq, hz0s, hpow2]; ring
  have hout : wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
      2 ^ m * wordVal env.toEnvironment z2 + mid < 2 ^ (3 * m - 7) :=
    out_lt_of_prod (m := m) (target := 3 * m - 7) (A := A) (B := B)
      (z0lo := wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 0 m (by omega))) (out := _)
      (by simpa [Nat.add_sub_cancel] using hEq) (by simpa [show m + (3 * m - 7) = 4 * m - 7 by omega] using hABlt)
  refine completeJudge.weaken
    (karatsubaCombineTightP_complete env m hm z0 z2 z1low mid hz2b hmid_lt hmod hout) ?_
  intro res hres
  rw [hres, hprod_eq]


/-- Modular version of `z1_low_val` for a truncated middle product
    `plo = (a0+a1)*(b0+b1) mod 2^(2m-1)`. -/
theorem z1_low_val_trunc (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (a0 a1 b0 b1 : Word m)
    (rsa' rsb : Word m × Wire) (plo : Word (2 * m - 1))
    (t1' t2' : Word (m - 1)) (rt12' rz1' : Word (m - 1))
    (hrsa' : wordVal env a0 + wordVal env a1 + ((0 : Wire).eval env).val =
      wordVal env rsa'.1 + 2 ^ m * (rsa'.2.eval env).val)
    (hrsb : wordVal env b0 + wordVal env b1 + ((0 : Wire).eval env).val =
      wordVal env rsb.1 + 2 ^ m * (rsb.2.eval env).val)
    (hplo : wordVal env plo =
      (wordVal env rsa'.1 * wordVal env rsb.1) % 2 ^ (2 * m - 1))
    (ht1 : wordVal env t1' = (rsa'.2.eval env).val *
      wordVal env (GF2ConstMulQ.sliceWord rsb.1 0 (m - 1) (by omega)))
    (ht2 : wordVal env t2' = (rsb.2.eval env).val *
      wordVal env (GF2ConstMulQ.sliceWord rsa'.1 0 (m - 1) (by omega)))
    (h12 : wordVal env rt12' = (wordVal env t1' + wordVal env t2') % 2 ^ (m - 1))
    (hz1 : wordVal env rz1' =
      (wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
        wordVal env rt12') % 2 ^ (m - 1)) :
    wordVal env ((GF2ConstMulQ.sliceWord plo 0 m (by omega) ++ rz1').cast (by omega) :
        Word (2 * m - 1)) =
      ((wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1)) %
        2 ^ (2 * m - 1) := by
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hrsa' hrsb
  set P := 2 ^ m
  set M := 2 ^ (m - 1)
  set M2 := 2 ^ (2 * m - 1)
  have hPM : P * M = M2 := by
    dsimp only [P, M, M2]; rw [← pow_add]; congr 1; omega
  let sa := wordVal env rsa'.1
  let ca := (rsa'.2.eval env).val
  let sb := wordVal env rsb.1
  let cb := (rsb.2.eval env).val
  have hA : wordVal env a0 + wordVal env a1 = sa + P * ca := by
    simpa only [sa, ca, P] using hrsa'
  have hB : wordVal env b0 + wordVal env b1 = sb + P * cb := by
    simpa only [sb, cb, P] using hrsb
  -- split the truncated middle word
  have hsp := wordVal_slice_split env plo 0 m (m - 1) (by omega)
  have hfull : wordVal env (GF2ConstMulQ.sliceWord plo 0 (m + (m - 1)) (by omega)) =
      wordVal env plo := by
    have heq : m + (m - 1) = 2 * m - 1 := by omega
    calc wordVal env (GF2ConstMulQ.sliceWord plo 0 (m + (m - 1)) (by omega))
        = wordVal env ((GF2ConstMulQ.sliceWord plo 0 (m + (m - 1)) (by omega)).cast heq) := by
          rw [wordVal_cast]
      _ = wordVal env plo := by
          apply wordVal_ext; intro i hi; simp [GF2ConstMulQ.sliceWord]
  have hlo_hi : wordVal env plo =
      wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
        P * wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) := by
    have h := hsp
    rw [hfull] at h
    simpa only [Nat.zero_add, P] using h
  -- mask congruences modulo M
  have hs_b : wordVal env (GF2ConstMulQ.sliceWord rsb.1 0 (m - 1) (by omega)) ≡
      sb [MOD M] := sliceC_mod env rsb.1 (by omega)
  have hs_a : wordVal env (GF2ConstMulQ.sliceWord rsa'.1 0 (m - 1) (by omega)) ≡
      sa [MOD M] := sliceC_mod env rsa'.1 (by omega)
  have hca : ca * sb ≡ wordVal env t1' [MOD M] := by
    have h := Nat.ModEq.mul_left ca hs_b
    rw [← ht1] at h
    exact h.symm
  have hcb : cb * sa ≡ wordVal env t2' [MOD M] := by
    have h := Nat.ModEq.mul_left cb hs_a
    rw [← ht2] at h
    exact h.symm
  have h12_mod : wordVal env t1' + wordVal env t2' ≡ wordVal env rt12' [MOD M] := by
    unfold Nat.ModEq
    rw [h12, Nat.mod_mod]
  have hrt12_mod : ca * sb + cb * sa ≡ wordVal env rt12' [MOD M] :=
    (hca.add hcb).trans h12_mod
  have hP_rt12 : P * (ca * sb + cb * sa) ≡ P * wordVal env rt12' [MOD M2] :=
    mul_pow_modEq (m := m) (by omega) hrt12_mod
  have hz1_mod : wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
      wordVal env rt12' ≡ wordVal env rz1' [MOD M] := by
    unfold Nat.ModEq
    rw [hz1, Nat.mod_mod]
  have hP_rz1 : P * (wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
      wordVal env rt12') ≡ P * wordVal env rz1' [MOD M2] :=
    mul_pow_modEq (m := m) (by omega) hz1_mod
  -- output congruence
  have hout_val : wordVal env ((GF2ConstMulQ.sliceWord plo 0 m (by omega) ++ rz1').cast
      (by omega) : Word (2 * m - 1)) =
      wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) + P * wordVal env rz1' := by
    rw [wordVal_cast, wordVal_append]
  have hplo_mod : wordVal env plo ≡ sa * sb [MOD M2] := by
    unfold Nat.ModEq
    rw [hplo, Nat.mod_mod]
  have hprod_exp : (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) =
      sa * sb + P * (ca * sb + cb * sa) + P * P * (ca * cb) := by
    rw [hA, hB]; ring
  have hP2 : P * P = 2 * M2 := by
    have hpow : P * P = 2 ^ (2 * m) := by
      dsimp only [P]; rw [← pow_add]; congr 1; omega
    rw [hpow]
    have h2 : 2 ^ (2 * m) = M2 * 2 := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
    rw [h2, Nat.mul_comm]
  have hprod_mod : (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) ≡
      wordVal env plo + P * (ca * sb + cb * sa) [MOD M2] := by
    rw [hprod_exp]
    have hzero : P * P * (ca * cb) ≡ 0 [MOD M2] := by
      rw [hP2]
      have : 2 * M2 * (ca * cb) = M2 * (2 * (ca * cb)) := by ring
      rw [this]
      exact Nat.modEq_zero_iff_dvd.mpr ⟨2 * (ca * cb), rfl⟩
    have h1 : sa * sb + P * (ca * sb + cb * sa) + P * P * (ca * cb) ≡
        sa * sb + P * (ca * sb + cb * sa) + 0 [MOD M2] :=
      Nat.ModEq.add_left (sa * sb + P * (ca * sb + cb * sa)) hzero
    rw [Nat.add_zero] at h1
    exact h1.trans (Nat.ModEq.add_right (P * (ca * sb + cb * sa)) hplo_mod.symm)
  have hout_mod : wordVal env ((GF2ConstMulQ.sliceWord plo 0 m (by omega) ++ rz1').cast
      (by omega) : Word (2 * m - 1)) ≡
      wordVal env plo + P * (ca * sb + cb * sa) [MOD M2] := by
    rw [hout_val]
    have h1 : wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) + P * wordVal env rz1' ≡
        wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
          P * (wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
            wordVal env rt12') [MOD M2] :=
      Nat.ModEq.add_left _ hP_rz1.symm
    have h2 : wordVal env (GF2ConstMulQ.sliceWord plo 0 m (by omega)) +
        P * (wordVal env (GF2ConstMulQ.sliceWord plo m (m - 1) (by omega)) +
          wordVal env rt12') =
        wordVal env plo + P * wordVal env rt12' := by
      rw [hlo_hi]; ring
    have h3 : wordVal env plo + P * wordVal env rt12' ≡
        wordVal env plo + P * (ca * sb + cb * sa) [MOD M2] :=
      Nat.ModEq.add_left _ hP_rt12.symm
    exact h1.trans (by rw [h2]; exact h3)
  have hlt := wordVal_lt env ((GF2ConstMulQ.sliceWord plo 0 m (by omega) ++ rz1').cast
    (by omega) : Word (2 * m - 1))
  have hmodlt := Nat.mod_lt ((wordVal env a0 + wordVal env a1) *
    (wordVal env b0 + wordVal env b1)) (Nat.two_pow_pos (2 * m - 1))
  have hfinal : wordVal env ((GF2ConstMulQ.sliceWord plo 0 m (by omega) ++ rz1').cast
      (by omega) : Word (2 * m - 1)) ≡
      (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) % 2 ^ (2 * m - 1)
      [MOD M2] := by
    have h := hout_mod.trans hprod_mod.symm
    have hm := (Nat.mod_modEq ((wordVal env a0 + wordVal env a1) *
      (wordVal env b0 + wordVal env b1)) M2).symm
    exact h.trans hm
  exact Nat.ModEq.eq_of_lt_of_lt hfinal hlt hmodlt

end OptKaratsuba8
