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
import Solution.BabyJubJubScalarMulGF2.DoubleYHint
import Solution.BabyJubJubScalarMulGF2.DeferredFinalCore
import Solution.BabyJubJubScalarMulGF2.FastRns
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
namespace Solution.BabyJubJubScalarMulGF2.DeferredFinalCore
open Challenge.F2Bits Challenge.WitgenIR Challenge.CostR1CS
open Specs.BabyJubJub (q)
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2MontRnsStep GF2RnsVec GF2RnsExtra GF2MontHelpers GF2MontHelpersRns WeierRnsStep
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
attribute [local irreducible] DeferredFinalAssert.assertion fastToRns rnsSub montY3OutIR finalNoOldKIR allocWord

private theorem final_k_range (E : Environment K) (lam x xd out : Word 254) (kw : Word 256) (y : ℤ)
    (hlam : wordVal E lam < q) (hx : wordVal E x < q) (hxd : wordVal E xd < q)
    (hout : wordVal E out < q)
    (hybound : |y| ≤ (q : ℤ)^2 + q)
    (heq' : (wordVal E lam : ℤ) * ((wordVal E x : ℤ) - wordVal E xd) -
      (y + wordVal E out) - (q : ℤ) * wordVal E kw + (2 * 2^254 * q : ℤ) = 0) :
    2^252 ≤ wordVal E kw ∧ wordVal E kw < 15*2^252 := by
    set Q : ℤ := (q : ℤ)
    set P : ℤ := 2^252
    have hQpos : 0 < Q := by unfold Q; exact_mod_cast q_pos
    have hQle : 2*Q + 2 ≤ 7*P := by unfold Q P; decide
    have hpow : (2 : ℤ) * 2^254 = 8*P := by unfold P; norm_num
    have hl : (wordVal E lam : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hlam
    have hx' : (wordVal E x : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hx
    have hd' : (wordVal E xd : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hxd
    have ho' : (wordVal E out : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hout
    have hl0 : 0 ≤ (wordVal E lam : ℤ) := Int.natCast_nonneg _
    have hx0 : 0 ≤ (wordVal E x : ℤ) := Int.natCast_nonneg _
    have hd0 : 0 ≤ (wordVal E xd : ℤ) := Int.natCast_nonneg _
    have ho0 : 0 ≤ (wordVal E out : ℤ) := Int.natCast_nonneg _
    have hQ0 : 0 ≤ Q := le_of_lt hQpos
    have hp : |(wordVal E lam : ℤ) * ((wordVal E x : ℤ) - wordVal E xd)| ≤ Q^2 := by
      rw [abs_le]; constructor <;> nlinarith
    obtain ⟨hp0,hp1⟩ := abs_le.mp hp
    obtain ⟨hy0,hy1⟩ := abs_le.mp hybound
    have houtle : (wordVal E out : ℤ) ≤ Q - 1 := by linarith
    have hqk : Q * (wordVal E kw : ℤ) = (wordVal E lam : ℤ) * ((wordVal E x : ℤ) - wordVal E xd) - y - (wordVal E out : ℤ) + 2 * 2^254 * Q := by
      unfold Q; linarith only [heq']
    have hmul : Q*(2*Q+2) ≤ Q*(7*P) := mul_le_mul_of_nonneg_left hQle hQ0
    have hmul' : 2*Q^2 + 2*Q ≤ 7*P*Q := by nlinarith [hmul]
    constructor
    · have hlower : Q * P ≤ Q * (wordVal E kw : ℤ) := by
        linarith only [hqk, hp0, hy1, houtle, hpow, hmul']
      have hlowerZ : P ≤ (wordVal E kw : ℤ) := Int.le_of_mul_le_mul_left hlower hQpos
      have hP : P = (2^252 : ℤ) := rfl
      rw [hP] at hlowerZ
      exact Int.ofNat_le.mp hlowerZ
    · have hupper : Q * (wordVal E kw : ℤ) < Q * (15*P) := by
        linarith only [hqk, hp1, hy0, ho0, houtle, hpow, hmul', hQpos]
      have hupperZ : (wordVal E kw : ℤ) < 15*P := Int.lt_of_mul_lt_mul_left hupper (le_of_lt hQpos)
      have hP : P = (2^252 : ℤ) := rfl
      rw [hP] at hupperZ
      have hR : (15 : ℤ) * (2^252 : ℤ) = ((15*2^252 : ℕ) : ℤ) := by norm_num
      rw [hR] at hupperZ
      exact Int.ofNat_lt.mp hupperZ

private theorem final_guard_cond (E : Environment K) (lam x xd out : Word 254) (kw : Word 256) (y : ℤ)
    (hlam : wordVal E lam < q) (hx : wordVal E x < q) (hxd : wordVal E xd < q)
    (hout : wordVal E out < q)
    (hybound : |y| ≤ (q : ℤ)^2 + q)
    (heq' : (wordVal E lam : ℤ) * ((wordVal E x : ℤ) - wordVal E xd) -
      (y + wordVal E out) - (q : ℤ) * wordVal E kw + (2 * 2^254 * q : ℤ) = 0) :
    ¬ ((kw.get ⟨252, by decide⟩).eval E = (kw.get ⟨253, by decide⟩).eval E ∧
      (kw.get ⟨253, by decide⟩).eval E = (kw.get ⟨254, by decide⟩).eval E ∧
      (kw.get ⟨254, by decide⟩).eval E = (kw.get ⟨255, by decide⟩).eval E) :=
  (DeferredGuard.word_guard256_top_iff E kw).mpr
    (final_k_range E lam x xd out kw y hlam hx hxd hout hybound heq')

theorem circuit_complete (env : ProverEnvironment K) (lam x xd : Word 254) (h : DoubleYHint.Hint)
    (lamR xR xdR rawYR : RnsVal) (y : ℤ)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx : wordVal env.toEnvironment x < q)
    (hxd : wordVal env.toEnvironment xd < q)
    (hh : h.LtQ env.toEnvironment)
    (hyp : (DoubleYHint.rawPair h env).1 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hxR : RnsRepresents env.toEnvironment xR (wordVal env.toEnvironment x))
    (hxdR : RnsRepresents env.toEnvironment xdR (wordVal env.toEnvironment xd))
    (hyR : RnsRepresents env.toEnvironment rawYR y)
    (hybound : |y| ≤ (q : ℤ)^2 + q)
    (hraw : y = ((DoubleYHint.rawPair h env).1 : ℤ) + (q : ℤ) *
      (((DoubleYHint.rawPair h env).2 : ℤ) - 2^254)) :
    completeJudge env (circuit lam x xd h lamR xR xdR rawYR) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧ RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold circuit
  set E := env.toEnvironment
  refine completeJudge.bind (rnsSub_complete env hxR hxdR) fun dx hdx => ?_
  have hspec := montY3SubRaw_spec hlam hx hxd hyp
  rcases hraw' : montY3SubRaw (wordVal E lam) (wordVal E x) (wordVal E xd) ((DoubleYHint.rawPair h env).1) with ⟨vy, vk⟩
  rw [hraw'] at hspec
  dsimp only at hspec
  refine completeJudge.bind (allocWord_complete env 254 _) fun out hout_raw => ?_
  have hout_eq : wordVal E out = vy := by
    unfold wordVal
    rw [hout_raw, eval_montY3OutHintIR lam x xd h env hh, montY3OutHintValue, hraw', bits254Value_nat E]
    exact Nat.mod_eq_of_lt (lt_trans hspec.1 q_lt_2_254)
  have hout : wordVal E out < q := by rw [hout_eq]; exact hspec.1
  have hnat : wordVal E lam * wordVal E x + y3Bias =
      wordVal E lam * wordVal E xd + (DoubleYHint.rawPair h env).1 + vk * q + wordVal E out := by
    rw [hout_eq]; exact hspec.2.2
  have heq : (wordVal E lam : ℤ) * ((wordVal E x : ℤ) - wordVal E xd) -
      ((DoubleYHint.rawPair h env).1 + (wordVal E out : ℤ)) - (q : ℤ) * vk + (2^254 * q : ℤ) = 0 := by
    have hgen : ∀ a b c d e f g h : ℕ, a*b+h = a*c+d+f*g+e →
        (a:ℤ)*((b:ℤ)-c)-(d+e)-g*f+h=0 := by
      intro a b c d e f g h ht; zify at ht; linarith only [ht]
    have hz := hgen _ _ _ _ _ _ _ _ hnat
    have hb : (y3Bias : ℤ) = 2^254 * q := by simp only [y3Bias, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [hb] at hz
    exact hz
  refine completeJudge.bind (allocWord_complete env 256 _) fun kw hkw => ?_
  have hval : wordVal E kw = vk + 2 * 2^254 - (DoubleYHint.rawPair h env).2 := by
    unfold wordVal; rw [hkw]
    have hx' := finalNoOldKHint_exact lam x xd h env hlam hx hxd hh
    rw [hraw'] at hx'; exact hx'
  have hsub : (DoubleYHint.rawPair h env).2 ≤ vk + 2 * 2^254 := by
    have hrawSpec := montY3SubRaw_spec hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
    have hh' : (DoubleYHint.rawPair h env).2 < 2 ^ 255 := by
      unfold DoubleYHint.rawPair
      rcases hm : montY3SubRaw (wordVal env.toEnvironment h.lam) (wordVal env.toEnvironment h.x)
        (wordVal env.toEnvironment h.x2) (wordVal env.toEnvironment h.y) with ⟨a, b⟩
      rw [hm] at hrawSpec
      exact hrawSpec.2.1
    have h : 2^255 = 2*2^254 := by norm_num
    rw [h] at hh'
    omega
  have hvalZ : (wordVal E kw : ℤ) = (vk : ℤ) + 2*2^254 - (DoubleYHint.rawPair h env).2 := by
    rw [hval, Nat.cast_sub hsub]; push_cast; rfl
  have heq' : (wordVal E lam : ℤ) * ((wordVal E x : ℤ) - wordVal E xd) -
      (y + wordVal E out) - (q : ℤ) * wordVal E kw + (2 * 2^254 * q : ℤ) = 0 := by
    rw [hraw, hvalZ]; linear_combination heq
  refine completeJudge.bind (DeferredGuard.guard_complete env
    (kw.get ⟨252, by decide⟩) (kw.get ⟨253, by decide⟩) (kw.get ⟨254, by decide⟩) (kw.get ⟨255, by decide⟩)
    (final_guard_cond E lam x xd out kw y hlam hx hxd hout hybound heq')) fun _ _ => ?_
  refine completeJudge.bind (fastToRns_complete env (by simp [pow2W]) out) fun outR houtR => ?_
  refine completeJudge.bind (fastToRns_complete env (by simp [pow2W]) kw) fun kR hkR => ?_
  refine completeJudge.bind (DeferredFinalAssert.assertion_complete env lamR dx rawYR outR kR _ _ _ _ _ hlamR hdx hyR houtR hkR heq') fun _ _ => ?_
  exact completeJudge.pure (out,outR) ⟨hout,houtR⟩
end Solution.BabyJubJubScalarMulGF2.DeferredFinalCore
