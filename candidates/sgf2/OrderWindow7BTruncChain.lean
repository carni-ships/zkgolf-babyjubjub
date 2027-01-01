import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncBase
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

namespace OptOrderWindow7BTrunc
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderWindow7 OptOrderWindow7B

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000


/-- Truncated chain schedule indexed by the current prefix coefficient `C`. -/
inductive TSchedule : ℕ → ℕ → ℕ → Type
  | done {C : ℕ} (n : ℕ) : TSchedule C n n
  | nextFull {C n s w t : ℕ} (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
      (d : Digit) (hd : digitBits d ≤ w)
      (rest : TSchedule (C + d.val * 2^s) (s + w + 1) t) : TSchedule C n t
  | nextTrunc {C n s w t : ℕ} (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
      (d : Digit) (hd : digitBits d ≤ w)
      (hbound : C + d.val * 2^s < 2 ^ (s + w - 127))
      (rest : TSchedule (C + d.val * 2^s) (s + w) t) : TSchedule C n t

namespace TSchedule

def cost : {C n t : ℕ} → TSchedule C n t → ℕ
  | _, _, _, .done _ => 0
  | _, _, _, .nextFull (w := w) _ _ _ _ _ rest => w + rest.cost
  | _, _, _, .nextTrunc (w := w) _ _ _ _ _ _ rest => (w - 1) + rest.cost

def coeff : {C n t : ℕ} → TSchedule C n t → ℕ
  | _, _, _, .done _ => 0
  | _, _, _, .nextFull (s := s) (d := d) _ _ _ _ rest => d.val * 2^s + rest.coeff
  | _, _, _, .nextTrunc (s := s) (d := d) _ _ _ _ _ rest => d.val * 2^s + rest.coeff

end TSchedule

open TSchedule

def runChainTrunc (a : Digit → Word 134) : {C n t : ℕ} → TSchedule C n t → Word n →
    Circuit K (Word t)
  | _, _, _, .done _, acc => pure acc
  | _, _, _, .nextFull hs hw hw134 d hd rest, acc => do
      let acc' ← stepVar acc (a d) hs hw hw134
      runChainTrunc a rest acc'
  | _, _, _, .nextTrunc hs hw hw134 d hd hb rest, acc => do
      let acc' ← stepVarTrunc acc (a d) hs hw hw134
      runChainTrunc a rest acc'

private theorem trunc_step_bound (env : Environment K) {s w C d c high : ℕ}
    (hC : 0 < C) (hdpos : 0 < d) (hc : c < 2^127)
    (hb : C + d * 2^s < 2 ^ (s + w - 127))
    (hsw : 127 ≤ s + w)
    (hhigh : 2^s * high ≤ C * c) :
    high + d * c < 2^w := by
  have hmul := Nat.mul_lt_mul_of_pos_right hb (show 0 < 2^127 by decide)
  rw [← pow_add] at hmul
  have hsw' : s + w - 127 + 127 = s + w := by omega
  rw [hsw'] at hmul
  have hc_lt : c ≤ 2^127 - 1 := by omega
  have hCmul : C * c ≤ C * 2^127 := Nat.mul_le_mul_left C (by omega)
  have hdc : d * c ≤ d * (2^127 - 1) := Nat.mul_le_mul_left d hc_lt
  have hdc_lt : d * c < d * 2^127 := by
    have : d * (2^127 - 1) < d * 2^127 :=
      Nat.mul_lt_mul_of_pos_left (by omega) hdpos
    omega
  have hstep : 2^s * high + d * 2^s * 2^127 ≤ (C + d * 2^s) * 2^127 := by
    rw [Nat.add_mul]
    have h1 : 2^s * high ≤ C * 2^127 := le_trans hhigh hCmul
    have h2 : d * 2^s * 2^127 = d * 2^127 * 2^s := by ring
    nlinarith
  have hfac : 2^s * high + d * 2^s * 2^127 = 2^s * (high + d * 2^127) := by ring
  rw [hfac] at hstep
  have hlt : 2^s * (high + d * 2^127) < 2^s * 2^w := by
    have hpow : 2^(s + w) = 2^s * 2^w := pow_add 2 s w
    omega
  have hcancel : high + d * 2^127 < 2^w :=
    Nat.lt_of_mul_lt_mul_left hlt
  omega

theorem runChainTrunc_sound {C n t : ℕ} (schedule : TSchedule C n t)
    (a : Digit → Word 134) (env : Environment K) (acc : Word n) (c : Word 127)
    (ha : ∀ d : Digit, wordVal env (a d) = d.val * wordVal env c)
    (hC : 0 < C) (hacc : wordVal env acc = C * wordVal env c) :
    soundJudge env (runChainTrunc a schedule acc) (fun out =>
      wordVal env out = C * wordVal env c + schedule.coeff * wordVal env c) := by
  induction schedule with
  | done n =>
      exact soundJudge.pure acc (by simpa [TSchedule.coeff] using hacc)
  | @nextFull C n s w t hs hw hw134 d hd rest ih =>
      have haBound : wordVal env (a d) < 2^w := by
        rw [ha d]
        exact digit_mul_lt (wordVal_lt env c) hd
      apply soundJudge.bind (stepVar_sound env acc (a d) hs hw hw134 haBound)
      intro next hn
      have hnext : wordVal env next = (C + d.val * 2^s) * wordVal env c := by
        rw [hn, hacc, ha d]
        ring
      have hC' : 0 < C + d.val * 2^s := by omega
      apply soundJudge.weaken (ih next hC' hnext)
      intro out hout
      simp only [TSchedule.coeff] at ⊢
      rw [hout]
      ring
  | @nextTrunc C n s w t hs hw hw134 d hd hb rest ih =>
      have haBound : wordVal env (a d) < 2^w := by
        rw [ha d]
        exact digit_mul_lt (wordVal_lt env c) hd
      have hdpos : 0 < d.val := by cases d <;> decide
      have hsw : 127 ≤ s + w := by
        -- all truncating steps in our schedules have w ≥ 127 and s ≥ 5
        have hw127 : 127 ≤ w := by
          have := hd; cases d <;> simp [digitBits] at this ⊢ <;> omega
        omega
      have hbound : wordVal env (paddedHigh acc hs hw) +
          wordVal env (sliceWord 0 w (a d)) < 2^w := by
        rw [paddedHigh_value, sliceWord_zero_value env (a d) hw134 haBound, ha d]
        have hsplit := congrArg (wordVal env) (sliceSplit acc hs)
        rw [wordVal_append, wordVal_cast] at hsplit
        have hhigh_le : 2^s * wordVal env (sliceWord s (n - s) acc) ≤ C * wordVal env c := by
          rw [← hacc]
          omega
        exact trunc_step_bound env hC hdpos (wordVal_lt env c) hb hsw hhigh_le
      apply soundJudge.bind (stepVarTrunc_sound env acc (a d) hs hw hw134 haBound hbound)
      intro next hn
      have hnext : wordVal env next = (C + d.val * 2^s) * wordVal env c := by
        rw [hn, hacc, ha d]
        ring
      have hC' : 0 < C + d.val * 2^s := by omega
      apply soundJudge.weaken (ih next hC' hnext)
      intro out hout
      simp only [TSchedule.coeff] at ⊢
      rw [hout]
      ring

theorem runChainTrunc_complete {C n t : ℕ} (schedule : TSchedule C n t)
    (a : Digit → Word 134) (env : ProverEnvironment K) (acc : Word n) (c : Word 127)
    (ha : ∀ d : Digit, wordVal env.toEnvironment (a d) = d.val * wordVal env.toEnvironment c)
    (hC : 0 < C) (hacc : wordVal env.toEnvironment acc = C * wordVal env.toEnvironment c) :
    completeJudge env (runChainTrunc a schedule acc) (fun out =>
      wordVal env.toEnvironment out =
        C * wordVal env.toEnvironment c + schedule.coeff * wordVal env.toEnvironment c) := by
  induction schedule with
  | done n =>
      exact completeJudge.pure acc (by simpa [TSchedule.coeff] using hacc)
  | @nextFull C n s w t hs hw hw134 d hd rest ih =>
      have haBound : wordVal env.toEnvironment (a d) < 2^w := by
        rw [ha d]
        exact digit_mul_lt (wordVal_lt env.toEnvironment c) hd
      apply completeJudge.bind (stepVar_complete env acc (a d) hs hw hw134 haBound)
      intro next hn
      have hnext : wordVal env.toEnvironment next =
          (C + d.val * 2^s) * wordVal env.toEnvironment c := by
        rw [hn, hacc, ha d]
        ring
      have hC' : 0 < C + d.val * 2^s := by omega
      apply completeJudge.weaken (ih next hC' hnext)
      intro out hout
      simp only [TSchedule.coeff] at ⊢
      rw [hout]
      ring
  | @nextTrunc C n s w t hs hw hw134 d hd hb rest ih =>
      have haBound : wordVal env.toEnvironment (a d) < 2^w := by
        rw [ha d]
        exact digit_mul_lt (wordVal_lt env.toEnvironment c) hd
      have hdpos : 0 < d.val := by cases d <;> decide
      have hsw : 127 ≤ s + w := by
        have hw127 : 127 ≤ w := by
          have := hd; cases d <;> simp [digitBits] at this ⊢ <;> omega
        omega
      have hbound : wordVal env.toEnvironment (paddedHigh acc hs hw) +
          wordVal env.toEnvironment (sliceWord 0 w (a d)) < 2^w := by
        rw [paddedHigh_value, sliceWord_zero_value env.toEnvironment (a d) hw134 haBound, ha d]
        have hsplit := congrArg (wordVal env.toEnvironment) (sliceSplit acc hs)
        rw [wordVal_append, wordVal_cast] at hsplit
        have hhigh_le : 2^s * wordVal env.toEnvironment (sliceWord s (n - s) acc) ≤
            C * wordVal env.toEnvironment c := by
          rw [← hacc]
          omega
        exact trunc_step_bound env.toEnvironment hC hdpos (wordVal_lt env.toEnvironment c) hb hsw hhigh_le
      apply completeJudge.bind
        (stepVarTrunc_complete env acc (a d) hs hw hw134 haBound hbound)
      intro next hn
      have hnext : wordVal env.toEnvironment next =
          (C + d.val * 2^s) * wordVal env.toEnvironment c := by
        rw [hn, hacc, ha d]
        ring
      have hC' : 0 < C + d.val * 2^s := by omega
      apply completeJudge.weaken (ih next hC' hnext)
      intro out hout
      simp only [TSchedule.coeff] at ⊢
      rw [hout]
      ring

theorem runChainTrunc_cost {C n t : ℕ} (schedule : TSchedule C n t)
    (a : Digit → Word 134) (acc : Word n) :
    CostIs (runChainTrunc a schedule acc) ⟨schedule.cost, schedule.cost⟩ := by
  induction schedule with
  | done n => exact costIs_eq (CostIs.pure acc) (by rfl)
  | @nextFull C n s w t hs hw hw134 d hd rest ih =>
      apply costIs_eq (CostIs.bind (stepVar_cost acc (a d) hs hw hw134) fun next => ih next)
      simp [TSchedule.cost, count_add_mk]
  | @nextTrunc C n s w t hs hw hw134 d hd hb rest ih =>
      apply costIs_eq (CostIs.bind (stepVarTrunc_cost acc (a d) hs hw hw134) fun next => ih next)
      simp [TSchedule.cost, count_add_mk]

theorem runChainTrunc_elab {C n t : ℕ} (schedule : TSchedule C n t)
    (a : Digit → Word 134) (acc : Word n) :
    ElabSpec (runChainTrunc a schedule acc) schedule.cost := by
  induction schedule with
  | done n => simpa [runChainTrunc, TSchedule.cost] using (ElabSpec.pure acc)
  | @nextFull C n s w t hs hw hw134 d hd rest ih =>
      apply ElabSpec.eq (ElabSpec.bind (stepVar_elab acc (a d) hs hw hw134) fun next => ih next)
      simp [TSchedule.cost]
  | @nextTrunc C n s w t hs hw hw134 d hd hb rest ih =>
      apply ElabSpec.eq (ElabSpec.bind (stepVarTrunc_elab acc (a d) hs hw hw134) fun next => ih next)
      simp [TSchedule.cost]

theorem runChainTrunc_checked {C n t : ℕ} (schedule : TSchedule C n t)
    (a : Digit → Word 134) {aff : Prop} (acc : Word n)
    (ha : aff → AffW acc)
    (hd : ∀ d : Digit, aff → AffW (a d)) :
    Checked aff (runChainTrunc a schedule acc) (fun out => AffW out) := by
  induction schedule with
  | done n => exact Checked.pure acc ha
  | @nextFull C n s w t hs hw hw134 d hd' rest ih =>
      apply Checked.bind (stepVar_checked acc (a d) hs hw hw134 ha (hd d))
      intro next hn
      exact ih next hn
  | @nextTrunc C n s w t hs hw hw134 d hd' hb rest ih =>
      apply Checked.bind (stepVarTrunc_checked acc (a d) hs hw hw134 ha (hd d))
      intro next hn
      exact ih next hn

theorem runChainTrunc_safe {C n t : ℕ} (schedule : TSchedule C n t)
    (a : Digit → Word 134) {m : ℕ} (acc : Word n) (ha : ReadsW m acc)
    (hd : ∀ d : Digit, ReadsW m (a d)) :
    Safe m (runChainTrunc a schedule acc) (fun m' out => ReadsW m' out) := by
  induction schedule generalizing m with
  | done n =>
      apply Safe.pure
      intro m' hm'
      exact readsW_mono ha hm'
  | @nextFull C n s w t hs hw hw134 d hd' rest ih =>
      apply Safe.bind (stepVar_safe acc (a d) hs hw hw134 ha (hd d))
      intro m' hm' next hn
      exact ih next hn (fun d' => readsW_mono (hd d') hm')
  | @nextTrunc C n s w t hs hw hw134 d hd' hb rest ih =>
      apply Safe.bind (stepVarTrunc_safe acc (a d) hs hw hw134 ha (hd d))
      intro m' hm' next hn
      exact ih next hn (fun d' => readsW_mono (hd d') hm')

end OptOrderWindow7BTrunc












