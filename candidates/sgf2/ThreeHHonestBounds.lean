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
import Solution.BabyJubJubScalarMulGF2.ThreeHRelationOnly

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (order)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] reduceProgramThreeH reduceBitsThreeH

private theorem wordOfBits (env : Environment K) {n v : ℕ} {w : Word n}
    (hv : v < 2 ^ n)
    (hw : ∀ i (hi : i < n), w[i].eval env = ((v / 2 ^ i % 2 : ℕ) : K)) :
    wordVal env w = v := by
  rw [← Nat.mod_eq_of_lt hv, ← wordVal_constWord env n v]
  apply wordVal_ext
  intro i hi
  simp only [hw i hi,constWord,Vector.getElem_ofFn,constBit,Nat.testBit_eq_decide_div_mod_eq]
  have hmod : v / 2 ^ i % 2 = 0 ∨ v / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

private theorem unpackThreeH_spec (env : Environment K) (k : ℕ) (hk : k < 2^251) (w : Word 380)
    (hw : ∀ i (hi : i < 380), w[i].eval env = (reduceBitsThreeH k)[i]) :
    wordVal env (unpack w).1 = (resultThreeH k).v ∧
    wordVal env (unpack w).2.1 = (resultThreeH k).b ∧
    wordVal env (unpack w).2.2.1 = quotient k (resultThreeH k) ∧
    ((unpack w).2.2.2.eval env).val = sign (resultThreeH k) := by
  refine ⟨wordOfBits env ((resultThreeH_small k).trans (by decide : threeH < 2^126)) ?_, wordOfBits env
    ((resultThreeH_denominator k).trans (by decide : threeH < 2^126)) ?_,wordOfBits env (quotientThreeH_lt k hk) ?_,?_⟩
  · intro i hi
    simp only [unpack,Vector.getElem_ofFn,hw i (by omega),reduceBitsThreeH,bitsVec,hi,if_true]
  · intro i hi
    simp only [unpack,Vector.getElem_ofFn,hw (126+i) (by omega),reduceBitsThreeH,bitsVec,
      if_neg (show ¬126+i < 126 by omega),if_pos (show 126+i < 252 by omega),
      show 126+i-126 = i by omega]
  · intro i hi
    simp only [unpack,Vector.getElem_ofFn,hw (252+i) (by omega),reduceBitsThreeH,bitsVec,
      if_neg (show ¬252+i < 126 by omega),if_neg (show ¬252+i < 252 by omega),
      if_pos (show 252+i < 379 by omega),show 252+i-252 = i by omega]
  · have h : w[379].eval env = (sign (resultThreeH k) : K) := by
      rw [hw 379 (by decide)]
      simp [reduceBitsThreeH,bitsVec]
    change (w[379].eval env).val = _
    rw [h]
    cases hx : (resultThreeH k).neg <;> simp [sign,hx,ZMod.val_one]

theorem reduceWitnessThreeH_complete_values (env : ProverEnvironment K) (k : Word 254)
    (hk : wordVal env.toEnvironment k < 2^251) :
    completeJudge env (reduceWitnessThreeH k) (fun r =>
      wordVal env.toEnvironment r.1 = (resultThreeH (reduceValue k env)).v ∧
      wordVal env.toEnvironment r.2.1 = (resultThreeH (reduceValue k env)).b ∧
      wordVal env.toEnvironment r.2.2.1 = quotient (reduceValue k env) (resultThreeH (reduceValue k env)) ∧
      ((r.2.2.2.eval env.toEnvironment).val) = sign (resultThreeH (reduceValue k env))) := by
  refine completeJudge.bind (allocWord_complete env 380 (sealIR (reduceProgramThreeH k))) fun w hw =>
    completeJudge.pure (unpack w) ?_
  rw [evalSealedReduceProgramThreeH] at hw
  exact unpackThreeH_spec env.toEnvironment (reduceValue k env) hk w (fun i hi => by
    simpa only [Vector.getElem_map] using congrArg (fun v : Vector K 380 => v[i]) hw)





end Solution.BabyJubJubScalarMulGF2.Short
