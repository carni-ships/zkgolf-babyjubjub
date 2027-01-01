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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ReduceProgram

/-! One nondeterministic witness for a short signed scalar relation. This
module proves completeness of the witness generation. The arithmetic
certificate itself is checked independently by the caller. -/
namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (order)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen

private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

def unpack (w : Word 380) : Word 126 × Word 126 × Word 127 × Wire :=
  (Vector.ofFn fun i : Fin 126 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 126 => w[126+i.val]'(by omega),
   Vector.ofFn fun i : Fin 127 => w[252+i.val]'(by omega),
   w[379])

def reduceWitness (k : Word 254) : Circuit K (Word 126 × Word 126 × Word 127 × Wire) := do
  let w ← allocWord 380 (reduceIR k)
  pure (unpack w)

theorem reduceWitness_cost (k : Word 254) :
    CostIs (reduceWitness k) ⟨380,0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost _ _) fun _ => CostIs.pure _) (count_add_zero _)

theorem reduceWitness_elab (k : Word 254) : ElabSpec (reduceWitness k) 380 :=
  ElabSpec.bind (allocWord_elab _ _) fun _ => ElabSpec.pure _

theorem reduceWitness_checked {aff : Prop} (k : Word 254) :
    Checked aff (reduceWitness k) (fun r =>
      GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2.1 ∧ GF2Core.AffineW r.2.2.1 ∧ Affine r.2.2.2) :=
  Checked.bind (allocWord_checked 380 _ (isIR_reduceIR k)) fun w hw =>
    Checked.pure (unpack w) fun h => by
      refine ⟨?_,?_,?_,hw h 379 (by decide)⟩ <;> intro i hi <;>
        simp only [unpack,Vector.getElem_ofFn] <;> exact hw h _ _

theorem reduceWitness_safe {m : ℕ} (k : Word 254) (hk : ReadsW m k) :
    Safe m (reduceWitness k) (fun j r =>
      ReadsW j r.1 ∧ ReadsW j r.2.1 ∧ ReadsW j r.2.2.1 ∧ Reads j r.2.2.2) := by
  have hIR : ∀ j, m ≤ j → ∀ e e' : ProverEnvironment K, e.AgreesBelow j e' →
      (reduceIR k).eval e = (reduceIR k).eval e' := by
    intro j hj e e' he
    rw [eval_reduceIR,eval_reduceIR]
    exact congrArg reduceBits (wordVal_congr k fun i hi => (hk.mono hj i hi) e e' he)
  refine Safe.bind (allocWord_safe (reduceIR k) hIR) fun j _ w hw =>
    Safe.pure (unpack w) fun l hl => ?_
  have h := hw.mono hl
  refine ⟨?_,?_,?_,h 379 (by decide)⟩ <;> intro i hi <;>
    simp only [unpack,Vector.getElem_ofFn] <;> exact h _ _

theorem reduceWitness_sound (env : Environment K) (k : Word 254) :
    soundJudge env (reduceWitness k) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 380 (reduceIR k)) fun w _ =>
    soundJudge.pure (unpack w) trivial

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

private theorem unpack_spec (env : Environment K) (k : ℕ) (hk : k < 2^251) (w : Word 380)
    (hw : ∀ i (hi : i < 380), w[i].eval env = (reduceBits k)[i]) :
    wordVal env (unpack w).1 = (result k).v ∧
    wordVal env (unpack w).2.1 = (result k).b ∧
    wordVal env (unpack w).2.2.1 = quotient k (result k) ∧
    ((unpack w).2.2.2.eval env).val = sign (result k) := by
  refine ⟨wordOfBits env (result_small k) ?_, wordOfBits env
    ((result_valid k).small.trans (by decide)) ?_,wordOfBits env (quotient_lt k hk) ?_,?_⟩
  · intro i hi
    simp only [unpack,Vector.getElem_ofFn,hw i (by omega),reduceBits,bitsVec,hi,if_true]
  · intro i hi
    simp only [unpack,Vector.getElem_ofFn,hw (126+i) (by omega),reduceBits,bitsVec,
      if_neg (show ¬126+i < 126 by omega),if_pos (show 126+i < 252 by omega),
      show 126+i-126 = i by omega]
  · intro i hi
    simp only [unpack,Vector.getElem_ofFn,hw (252+i) (by omega),reduceBits,bitsVec,
      if_neg (show ¬252+i < 126 by omega),if_neg (show ¬252+i < 252 by omega),
      if_pos (show 252+i < 379 by omega),show 252+i-252 = i by omega]
  · have h : w[379].eval env = (sign (result k) : K) := by
      rw [hw 379 (by decide)]
      simp [reduceBits,bitsVec]
    change (w[379].eval env).val = _
    rw [h]
    cases hx : (result k).neg <;> simp [sign,hx,ZMod.val_one]

theorem reduceWitness_complete (env : ProverEnvironment K) (k : Word 254)
    (hk : wordVal env.toEnvironment k < 2^251) :
    completeJudge env (reduceWitness k) (fun r =>
      let d := wordVal env.toEnvironment r.2.1
      let n := wordVal env.toEnvironment r.1
      let c := wordVal env.toEnvironment r.2.2.1
      let s := (r.2.2.2.eval env.toEnvironment).val
      0 < d ∧ wordVal env.toEnvironment k * d + n * s = order * c + n * (1-s)) := by
  refine completeJudge.bind (allocWord_complete env 380 (reduceIR k)) fun w hw =>
    completeJudge.pure (unpack w) ?_
  rw [eval_reduceIR] at hw
  obtain ⟨hn,hd,hc,hs⟩ := unpack_spec env.toEnvironment (reduceValue k env) hk w (fun i hi => by
    simpa only [Vector.getElem_map] using congrArg (fun v : Vector K 380 => v[i]) hw)
  dsimp only
  rw [hn,hd,hc,hs]
  exact ⟨(result_valid _).pos,result_eq _⟩

end Solution.BabyJubJubScalarMulGF2.Short
