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
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncSub

/-!
# Modular word-arithmetic lemmas for truncated adders

The existing truncated adders `OptOrderWindow7BTrunc.addWordTrunc` and
`OptOrderWindow7BTrunc.subWordTrunc` have exact-value soundness theorems under
a no-overflow / ordering hypothesis.  For the truncated Karatsuba node we also
need the unconditional modular statement: the returned word is always the low
`n` bits of the integer sum/difference.  These lemmas supply that statement.
-/

namespace OptKaratsuba8
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderWindow7 OptOrderWindow7B OptOrderWindow7BTrunc

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem add_pow_mod (r S m : ℕ) (hr : r < 2^m) :
    (r + 2^m * S) % 2^(m+1) = r + 2^m * (S % 2) := by
  have hpow : 2^(m+1) = 2^m * 2 := by rw [pow_succ']; ring
  have hS : S = 2 * (S / 2) + S % 2 := by omega
  have hT : r + 2^m * S = (r + 2^m * (S % 2)) + 2^(m+1) * (S / 2) := by
    rw [hpow]
    conv_lhs => rw [hS]
    ring
  rw [hT, mul_comm (2^(m+1)) (S / 2), Nat.add_mul_mod_self_right]
  rw [Nat.mod_eq_of_lt]
  have hmod2 : S % 2 < 2 := Nat.mod_lt S (by decide)
  have hle : 2^m * (S % 2) ≤ 2^m := by
    have := Nat.mul_le_mul_left (2^m) (show S % 2 ≤ 1 by omega)
    simpa using this
  rw [hpow]; omega

theorem f2_sum3_val_mod (x y z : K) :
    (x + y + z).val = (x.val + y.val + z.val) % 2 := by
  rcases f2_cases x with rfl | rfl <;>
  rcases f2_cases y with rfl | rfl <;>
  rcases f2_cases z with rfl | rfl <;> decide

private theorem subWordTrunc_mod_arith (env : Environment K) {m : ℕ} (a b : Word (m + 1))
    (r : Word m × Wire)
    (hr : wordVal env a.pop + wordVal env (notWord b.pop) + 1 =
      wordVal env r.1 + 2^m * (r.2.eval env).val) :
    wordVal env (r.1.push (a[m] + (notWord b)[m] + r.2)) =
      (wordVal env a + 2^(m+1) - wordVal env b) % 2^(m+1) := by
  have hNB0 := wordVal_notWord env b.pop
  have hA := wordVal_pop env a
  have hB := wordVal_pop env b
  have htop : ((notWord b)[m].eval env).val + (b[m].eval env).val = 1 := by
    simp only [notWord, Vector.getElem_map, Expression.eval]
    have hv := f2_not_val (b[m].eval env)
    have hlt := f2_val_lt (b[m].eval env)
    omega
  have htopbit : ((a[m] + (notWord b)[m] + r.2).eval env).val =
      ((a[m].eval env).val + ((notWord b)[m].eval env).val +
        (r.2.eval env).val) % 2 := by
    simpa only [Expression.eval] using
      f2_sum3_val_mod (a[m].eval env) ((notWord b)[m].eval env) (r.2.eval env)
  have hR := wordVal_push env r.1 (a[m] + (notWord b)[m] + r.2)
  have hr1_lt := wordVal_lt env r.1
  have hr2_lt := f2_val_lt (r.2.eval env)
  have hAm := f2_val_lt (a[m].eval env)
  have hbm := f2_val_lt (b[m].eval env)
  -- Let S = r2 + am + (1 - bm).
  let S := (r.2.eval env).val + (a[m].eval env).val +
      (1 - (b[m].eval env).val)
  have htopbit' : ((a[m] + (notWord b)[m] + r.2).eval env).val = S % 2 := by
    rw [htopbit]
    have hnb : ((notWord b)[m].eval env).val = 1 - (b[m].eval env).val := by omega
    rw [hnb]
    congr 1
    omega
  have h1' : wordVal env a.pop + 2^m =
      wordVal env r.1 + 2^m * (r.2.eval env).val + wordVal env b.pop := by
    have h := congrArg (fun t => t + wordVal env b.pop) hr
    rw [show (wordVal env a.pop + wordVal env (notWord b.pop) + 1) + wordVal env b.pop =
        wordVal env a.pop + (wordVal env (notWord b.pop) + wordVal env b.pop + 1) by ring,
      hNB0] at h
    exact h
  have hb_le : wordVal env b ≤ wordVal env a + 2^(m+1) := by
    have := wordVal_lt env a; have := wordVal_lt env b; omega
  have hEq : wordVal env a + 2^(m+1) - wordVal env b =
      wordVal env r.1 + 2^m * S := by
    rw [Nat.sub_eq_iff_eq_add hb_le]
    rw [hA, hB]
    have hpow : 2^(m+1) = 2^m * 2 := by rw [pow_succ']; ring
    rw [hpow]
    rcases (show (b[m].eval env).val = 0 ∨ (b[m].eval env).val = 1 by omega) with hb | hb
    · dsimp only [S]; rw [hb]; simp only [Nat.sub_zero, add_zero]; nlinarith [h1']
    · dsimp only [S]; rw [hb]; simp only [Nat.sub_self, add_zero]; nlinarith [h1']
  rw [hR, htopbit']
  rw [hEq, add_pow_mod (wordVal env r.1) S m hr1_lt]

theorem subWordTrunc_mod_sound (env : Environment K) : {n : ℕ} → (a b : Word n) →
    soundJudge env (subWordTrunc a b) (fun out =>
      wordVal env out = (wordVal env a + 2^n - wordVal env b) % 2^n)
  | 0, a, b => soundJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, a, b => by
      apply soundJudge.bind (rippleAddCin_sound env a.pop (notWord b.pop) 1) fun r hr =>
        soundJudge.pure _ ?_
      simp only [Expression.eval] at hr
      have h1 : (1 : K).val = 1 := by decide
      rw [h1] at hr
      exact subWordTrunc_mod_arith env a b r hr

theorem subWordTrunc_mod_complete (env : ProverEnvironment K) : {n : ℕ} → (a b : Word n) →
    completeJudge env (subWordTrunc a b) (fun out =>
      wordVal env.toEnvironment out =
        (wordVal env.toEnvironment a + 2^n - wordVal env.toEnvironment b) % 2^n)
  | 0, a, b => completeJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, a, b => by
      apply completeJudge.bind
        (rippleAddCin_complete env a.pop (notWord b.pop) 1) fun r hr =>
        completeJudge.pure _ ?_
      simp only [Expression.eval] at hr
      have h1 : (1 : K).val = 1 := by decide
      rw [h1] at hr
      exact subWordTrunc_mod_arith env.toEnvironment a b r hr

private theorem addWordTrunc_mod_arith (env : Environment K) {m : ℕ} (a b : Word (m + 1))
    (r : Word m × Wire)
    (hr : wordVal env a.pop + wordVal env b.pop + ((0 : Wire).eval env).val =
      wordVal env r.1 + 2^m * (r.2.eval env).val) :
    wordVal env (r.1.push (a[m] + b[m] + r.2)) =
      (wordVal env a + wordVal env b) % 2^(m+1) := by
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hr
  have hA := wordVal_pop env a
  have hB := wordVal_pop env b
  have htopbit : ((a[m] + b[m] + r.2).eval env).val =
      ((a[m].eval env).val + (b[m].eval env).val + (r.2.eval env).val) % 2 := by
    simpa only [Expression.eval] using
      f2_sum3_val_mod (a[m].eval env) (b[m].eval env) (r.2.eval env)
  let S := (a[m].eval env).val + (b[m].eval env).val + (r.2.eval env).val
  have hout := wordVal_push env r.1 (a[m] + b[m] + r.2)
  rw [hout, htopbit]
  have hr1_lt := wordVal_lt env r.1
  have hEq : wordVal env a + wordVal env b = wordVal env r.1 + 2^m * S := by
    rw [hA, hB]
    have hsplit : wordVal env a.pop + 2^m * (a[m].eval env).val +
        (wordVal env b.pop + 2^m * (b[m].eval env).val) =
        wordVal env a.pop + wordVal env b.pop +
          2^m * ((a[m].eval env).val + (b[m].eval env).val) := by ring
    rw [hsplit, hr]
    dsimp only [S]; ring
  rw [hEq]
  exact (add_pow_mod (wordVal env r.1) S m hr1_lt).symm

theorem addWordTrunc_mod_sound (env : Environment K) : {n : ℕ} → (a b : Word n) →
    soundJudge env (addWordTrunc a b) (fun out =>
      wordVal env out = (wordVal env a + wordVal env b) % 2^n)
  | 0, a, b => soundJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, a, b => by
      apply soundJudge.bind (rippleAddCin_sound env a.pop b.pop 0) fun r hr =>
        soundJudge.pure _ ?_
      exact addWordTrunc_mod_arith env a b r hr

theorem addWordTrunc_mod_complete (env : ProverEnvironment K) : {n : ℕ} → (a b : Word n) →
    completeJudge env (addWordTrunc a b) (fun out =>
      wordVal env.toEnvironment out =
        (wordVal env.toEnvironment a + wordVal env.toEnvironment b) % 2^n)
  | 0, a, b => completeJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, a, b => by
      apply completeJudge.bind (rippleAddCin_complete env a.pop b.pop 0) fun r hr =>
        completeJudge.pure _ ?_
      exact addWordTrunc_mod_arith env.toEnvironment a b r hr

end OptKaratsuba8
