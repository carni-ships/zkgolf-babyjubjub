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
import Solution.BabyJubJubScalarMulGF2.OrderWindow7Step
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace OptOrderWindow7B
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderWindow7

set_option maxRecDepth 8192

/-- The odd digit magnitudes used by the width-7B signed-digit expansion. -/
inductive Digit
  | d1 | d17 | d51 | d55 | d69 | d83 | d99 | d119
  deriving DecidableEq

namespace Digit

def val : Digit → ℕ
  | d1 => 1
  | d17 => 17
  | d51 => 51
  | d55 => 55
  | d69 => 69
  | d83 => 83
  | d99 => 99
  | d119 => 119

end Digit

/-- Minimal adder width sufficient for a multiple `d.val * c` with `c < 2^127`. -/
def digitBits : Digit → ℕ
  | .d1 => 127
  | .d17 => 132
  | .d51 => 133
  | .d55 => 133
  | .d69 => 134
  | .d83 => 134
  | .d99 => 134
  | .d119 => 134

theorem digit_mul_lt {d : Digit} {x w : ℕ} (hx : x < 2^127) (hd : digitBits d ≤ w) :
    d.val * x < 2^w := by
  have hpos : 0 < d.val := by cases d <;> decide
  have hmul : d.val * x < d.val * 2^127 := Nat.mul_lt_mul_of_pos_left hx hpos
  have hle : d.val * 2^127 ≤ 2^(digitBits d) := by cases d <;> decide
  have hpow : 2^(digitBits d) ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hd
  exact lt_of_lt_of_le hmul (le_trans hle hpow)

/-- A variable-width chain schedule; each step records its shift, adder width and digit. -/
inductive Schedule : ℕ → ℕ → Type
  | done (n : ℕ) : Schedule n n
  | next {n s w t : ℕ} (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
      (d : Digit) (hd : digitBits d ≤ w) (rest : Schedule (s + w + 1) t) : Schedule n t

namespace Schedule

def cost : {n t : ℕ} → Schedule n t → ℕ
  | _, _, .done _ => 0
  | _, _, .next (w := w) _ _ _ _ _ rest => w + rest.cost

def coeff : {n t : ℕ} → Schedule n t → ℕ
  | _, _, .done _ => 0
  | _, _, .next (s := s) _ _ _ d _ rest => d.val * 2^s + rest.coeff

end Schedule

open Schedule

def runChain (a : Digit → Word 134) : {n t : ℕ} → Schedule n t → Word n → Circuit K (Word t)
  | _, _, .done _, acc => pure acc
  | _, _, .next hs hw hw134 d _ rest, acc => do
      let acc' ← stepVar acc (a d) hs hw hw134
      runChain a rest acc'

theorem runChain_sound {n t : ℕ} (schedule : Schedule n t) (a : Digit → Word 134)
    (env : Environment K) (acc : Word n) (c : Word 127)
    (ha : ∀ d : Digit, wordVal env (a d) = d.val * wordVal env c) :
    soundJudge env (runChain a schedule acc) (fun out =>
      wordVal env out = wordVal env acc + schedule.coeff * wordVal env c) := by
  induction schedule with
  | done n => exact soundJudge.pure _ (by simp [Schedule.coeff])
  | @next n s w t hs hw hw134 d hd rest ih =>
    have haBound : wordVal env (a d) < 2^w := by
      rw [ha d]
      exact digit_mul_lt (wordVal_lt env c) hd
    apply soundJudge.bind (stepVar_sound env acc (a d) hs hw hw134 haBound)
    intro next hn
    apply soundJudge.weaken (ih next)
    intro out hout
    simp only [Schedule.coeff] at ⊢
    rw [hout, hn, ha d]
    ring

theorem runChain_complete {n t : ℕ} (schedule : Schedule n t) (a : Digit → Word 134)
    (env : ProverEnvironment K) (acc : Word n) (c : Word 127)
    (ha : ∀ d : Digit, wordVal env.toEnvironment (a d) = d.val * wordVal env.toEnvironment c) :
    completeJudge env (runChain a schedule acc) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment acc + schedule.coeff * wordVal env.toEnvironment c) := by
  induction schedule with
  | done n => exact completeJudge.pure _ (by simp [Schedule.coeff])
  | @next n s w t hs hw hw134 d hd rest ih =>
    have haBound : wordVal env.toEnvironment (a d) < 2^w := by
      rw [ha d]
      exact digit_mul_lt (wordVal_lt env.toEnvironment c) hd
    apply completeJudge.bind (stepVar_complete env acc (a d) hs hw hw134 haBound)
    intro next hn
    apply completeJudge.weaken (ih next)
    intro out hout
    simp only [Schedule.coeff] at ⊢
    rw [hout, hn, ha d]
    ring

theorem runChain_cost {n t : ℕ} (schedule : Schedule n t) (a : Digit → Word 134) (acc : Word n) :
    CostIs (runChain a schedule acc) ⟨schedule.cost, schedule.cost⟩ := by
  induction schedule with
  | done n => exact costIs_eq (CostIs.pure acc) (by rfl)
  | @next n s w t hs hw hw134 d hd rest ih =>
    apply costIs_eq (CostIs.bind (stepVar_cost acc (a d) hs hw hw134) fun next => ih next)
    simp [Schedule.cost, count_add_mk]

theorem runChain_elab {n t : ℕ} (schedule : Schedule n t) (a : Digit → Word 134) (acc : Word n) :
    ElabSpec (runChain a schedule acc) schedule.cost := by
  induction schedule with
  | done n => simpa [runChain, Schedule.cost] using (ElabSpec.pure acc)
  | @next n s w t hs hw hw134 d hd rest ih =>
    apply ElabSpec.eq (ElabSpec.bind (stepVar_elab acc (a d) hs hw hw134) fun next => ih next)
    simp [Schedule.cost]

theorem runChain_checked {n t : ℕ} (schedule : Schedule n t) (a : Digit → Word 134)
    {aff : Prop} (acc : Word n)
    (ha : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW acc)
    (hd : ∀ d : Digit, aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (a d)) :
    Checked aff (runChain a schedule acc)
      (fun out => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW out) := by
  induction schedule with
  | done n =>
    apply Checked.pure
    exact ha
  | @next n s w t hs hw hw134 d hd' rest ih =>
    apply Checked.bind (stepVar_checked acc (a d) hs hw hw134 ha (hd d))
    intro next hn
    exact ih next hn

theorem runChain_safe {n t : ℕ} (schedule : Schedule n t) (a : Digit → Word 134)
    {m : ℕ} (acc : Word n) (ha : ReadsW m acc)
    (hd : ∀ d : Digit, ReadsW m (a d)) :
    Safe m (runChain a schedule acc) (fun m' out => ReadsW m' out) := by
  induction schedule generalizing m with
  | done n =>
    apply Safe.pure
    intro m' hm'
    exact readsW_mono ha hm'
  | @next n s w t hs hw hw134 d hd' rest ih =>
    apply Safe.bind (stepVar_safe acc (a d) hs hw hw134 ha (hd d))
    intro m' hm' next hn
    exact ih next hn (fun d' => readsW_mono (hd d') hm')

end OptOrderWindow7B







