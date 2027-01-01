import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.DiscardCarry
import Mathlib.Tactic.LinearCombination
set_option maxHeartbeats 3000000
namespace Solution.BabyJubJubScalarMulGF2.DiscardCarry
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

private theorem sum_math (env : Environment K) {n : ℕ} (a b : Word (n+1)) (cin : Wire)
    (r : Word n × Wire)
    (h : wordVal env (vpop a) + wordVal env (vpop b) + (cin.eval env).val =
      wordVal env r.1 + 2^n * (r.2.eval env).val) :
    ∃ c : ℕ, (c = 0 ∨ c = 1) ∧
      wordVal env a + wordVal env b + (cin.eval env).val =
      wordVal env (r.1.push (a[n] + b[n] + r.2)) + 2^(n+1)*c := by
  let c := ((a[n].eval env + r.2.eval env) * (b[n].eval env + r.2.eval env) + r.2.eval env).val
  refine ⟨c, ?_, ?_⟩
  · have := f2_val_lt ((a[n].eval env + r.2.eval env) * (b[n].eval env + r.2.eval env) + r.2.eval env); omega
  · rw [wordVal_pop env a, wordVal_pop env b, wordVal_push, pow_succ']
    have hh := f2_fullAdder_val (a[n].eval env) (b[n].eval env) (r.2.eval env)
    have hmul := congrArg (fun t => 2^n * t) hh
    simp only [Nat.mul_add, ← Nat.mul_assoc] at hmul
    simp only [Expression.eval] 
    dsimp [c]
    have heq : 2 * 2 ^ n = 2 ^ n * 2 := Nat.mul_comm _ _
    rw [heq]
    change wordVal env a.pop + wordVal env b.pop + (cin.eval env).val = _ at h
    linear_combination h + hmul

theorem rippleSum_sound (env : Environment K) {n : ℕ} (a b : Word (n+1)) (cin : Wire) :
    soundJudge env (rippleSum a b cin) (fun s => ∃ c : ℕ, (c=0 ∨ c=1) ∧
      wordVal env a + wordVal env b + (cin.eval env).val = wordVal env s + 2^(n+1)*c) :=
  soundJudge.bind (rippleAddCin_sound env (vpop a) (vpop b) cin) fun r hr =>
  soundJudge.pure _ (sum_math env a b cin r hr)

theorem rippleSum_complete (env : ProverEnvironment K) {n : ℕ} (a b : Word (n+1)) (cin : Wire) :
    completeJudge env (rippleSum a b cin) (fun s => ∃ c : ℕ, (c=0 ∨ c=1) ∧
      wordVal env.toEnvironment a + wordVal env.toEnvironment b + (cin.eval env.toEnvironment).val = wordVal env.toEnvironment s + 2^(n+1)*c) :=
  completeJudge.bind (rippleAddCin_complete env (vpop a) (vpop b) cin) fun r hr =>
  completeJudge.pure _ (sum_math env.toEnvironment a b cin r hr)

end Solution.BabyJubJubScalarMulGF2.DiscardCarry
