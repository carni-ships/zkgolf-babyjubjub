import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

set_option maxRecDepth 8192

namespace Solution.BabyJubJubScalarMulGF2.CombinedWitness

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat

def digits {n : ℕ} (w : Word n) : List (U64Expr K) := limbsDigits 1 w.toList 8

theorem evalsBig_digits {n : ℕ} {S : Array (Step K)} (w : Word n) :
    EvalsBig S (digits w) (fun env => ofNat (wordVal env.toEnvironment w) 8) :=
  (evalsBig_limbsDigits (by norm_num) w.toList 8).congr fun env => by
    rw [limbsVal_word]

def bits256 (a : List (U64Expr K)) : VExpr K 256 :=
  .lit (Vector.ofFn fun j : Fin 256 => limbF a j.val 1)

def bits256Value (a : ℕ) : Vector K 256 :=
  Vector.ofFn fun j : Fin 256 => ((a / 2 ^ j.val % 2 : ℕ) : K)

theorem evalsV_bits256 {S : Array (Step K)} {a : List (U64Expr K)} {av}
    (ha : EvalsBig S a av) :
    EvalsV S (bits256 a) (fun env => bits256Value (lval (av env))) :=
  EvalsV.lit fun k hk => by
    simpa [bits256Value, pow_one] using evalsF_limbF ha k 1

def program (a : Word 255) (b : Word 256) (bias : ℕ) : M K (VExpr K 256) := do
  let ab ← addP (digits a) (digits b) (uc 0)
  let s ← addP ab (constDigits bias 8) (uc 0)
  return bits256 s

def raw (a : Word 255) (b : Word 256) (bias : ℕ) (env : ProverEnvironment K) : ℕ :=
  lval (addc (addc (ofNat (wordVal env.toEnvironment a) 8)
    (ofNat (wordVal env.toEnvironment b) 8) 0) (ofNat bias 8) 0)

theorem computes_program (a : Word 255) (b : Word 256) (bias : ℕ) :
    ComputesV #[] (program a b bias) (fun env => bits256Value (raw a b bias env)) := by
  unfold program raw
  have ha := evalsBig_digits (S := #[]) a
  have hb := evalsBig_digits (S := #[]) b
  refine Computes.bind (computesBig_addP _ _ (uc 0) ha hb
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S1 ab hS1 hab => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hab
    (evalsBig_constDigits bias 8) (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos))
    fun S2 s hS2 hs => ?_
  exact Computes.pure (evalsV_bits256 hs)

def ir (a : Word 255) (b : Word 256) (bias : ℕ) : Witgen.WitgenIR K 256 := sealIR (program a b bias)
theorem isIR_ir (a : Word 255) (b : Word 256) (bias : ℕ) : Challenge.WitgenIR.IsIR (ir a b bias) :=
  isIR_sealIR _
theorem eval_ir (a : Word 255) (b : Word 256) (bias : ℕ) (env : ProverEnvironment K) :
    (ir a b bias).eval env = bits256Value (raw a b bias env) := by
  rw [ir, sealIR_eq]
  exact (computes_program a b bias).toIR env

end Solution.BabyJubJubScalarMulGF2.CombinedWitness

namespace Solution.BabyJubJubScalarMulGF2.CombinedWitness
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.WitgenNat

theorem bits256Value_nat (env : Environment K) (v : ℕ) : toNat (bits256Value v) = v % 2^256 := by
  have heq : bits256Value v = (constWord 256 v).map (Expression.eval env) := by
    apply Vector.ext
    intro i hi
    simp only [bits256Value, constWord, Vector.getElem_ofFn, Vector.getElem_map]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm : v / 2 ^ i % 2 = 0 ∨ v / 2 ^ i % 2 = 1 := by omega
    rcases hm with h | h <;> simp [h, constBit, Expression.eval]
  rw [heq]
  exact wordVal_constWord env 256 v

theorem raw_mod (a : Word 255) (b : Word 256) (bias : ℕ) (env : ProverEnvironment K) :
    raw a b bias env % 2^256 =
      (wordVal env.toEnvironment a + wordVal env.toEnvironment b + bias) % 2^256 := by
  simp only [raw, lval_addc, lval_ofNat]
  have ha := wordVal_lt env.toEnvironment a
  have hb := wordVal_lt env.toEnvironment b
  have ha' : wordVal env.toEnvironment a < base ^ 8 := by
    norm_num [base, W] at *
    omega
  have hb' : wordVal env.toEnvironment b < base ^ 8 := by
    norm_num [base, W] at *
    omega
  rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
  norm_num [base, W]

theorem toNat_eval_ir (a : Word 255) (b : Word 256) (bias : ℕ) (env : ProverEnvironment K) :
    toNat ((ir a b bias).eval env) =
      (wordVal env.toEnvironment a + wordVal env.toEnvironment b + bias) % 2^256 := by
  rw [eval_ir, bits256Value_nat env.toEnvironment, raw_mod]
end Solution.BabyJubJubScalarMulGF2.CombinedWitness
