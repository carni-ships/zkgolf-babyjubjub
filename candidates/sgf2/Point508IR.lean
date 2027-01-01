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
import Solution.BabyJubJubScalarMulGF2.PointOutput


section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq OnCurve)
open GF2Core WitgenBigNat MontIR MontFermat GF2Witgen GF2WitgenRns
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def output508P (w : ExtIR) : M K (VExpr K 508) := do
  let inv ← quotientP (constant 1) w.Z
  let outX ← productP w.X inv
  let outY ← productP w.Y inv
  return pairBitsOut508 outX.toList outY.toList

def output508Value (w : Ext) : Vector K 508 :=
  pairBitsVec508 (affine w).x.val (affine w).y.val

theorem computesV_output508P {S : Steps} {w : ExtIR} {p : PE → Ext} (h : EvalsExt S w p) :
    ComputesV S (output508P w) (fun env => output508Value (p env)) := by
  obtain ⟨hx, hy, hz, _⟩ := h
  refine Computes.bind (computesRaw_inverse hz) fun _ inv h1 hi => ?_
  refine Computes.bind (computesRaw_scale (hx.mono h1) hi) fun _ x h2 hx' => ?_
  refine Computes.bind (computesRaw_scale (hy.mono (h1.trans h2)) (hi.mono h2)) fun _ y h3 hy' => ?_
  obtain ⟨X, hX, hXv⟩ := hx'.mono h3
  obtain ⟨Y, hY, hYv⟩ := hy'
  apply Computes.pure
  exact (evalsV_pairBitsOut508 (evalsBig_toList hX (fun env => (hXv env).bounded))
    (evalsBig_toList hY (fun env => (hYv env).bounded))).congr fun env => by
      rw [lval_digitsOfLimbs, lval_digitsOfLimbs, (hXv env).val, (hYv env).val]
      rfl

def point508Program (k x y : Word 254) : M K (VExpr K 508) := do
  let base ← prepareP x y
  let out ← foldP k base (List.range 254).reverse identityIR
  output508P out

def point508Value (k x y : Word 254) (env : PE) : Vector K 508 :=
  output508Value (projectiveMul (wordVal env.toEnvironment k) (inputPoint x y env))

theorem computesV_point508Program (k x y : Word 254) :
    ComputesV #[] (point508Program k x y) (point508Value k x y) := by
  refine Computes.bind (computesBase_prepareP (S := #[]) x y) fun _ base _ hb => ?_
  refine Computes.bind (computesExt_foldP k (List.range 254).reverse hb evalsExt_identityIR) fun _ out _ hout => ?_
  exact computesV_output508P hout

def point508IR (k x y : Word 254) : Witgen.WitgenIR K 508 := sealIR (point508Program k x y)
theorem isIR_point508IR (k x y : Word 254) : IsIR (point508IR k x y) := isIR_sealIR _

theorem eval_point508IR_value (k x y : Word 254) (env : ProverEnvironment K) :
    (point508IR k x y).eval env = point508Value k x y env := by
  rw [point508IR, sealIR_eq]
  exact (computesV_point508Program k x y).toIR env

theorem eval_point508IR (k x y : Word 254) (env : ProverEnvironment K)
    (hp : OnCurve ⟨(wordVal env.toEnvironment x : Fq), (wordVal env.toEnvironment y : Fq)⟩) :
    let Q := Specs.BabyJubJub.mul (wordVal env.toEnvironment k) ⟨wordVal env.toEnvironment x, wordVal env.toEnvironment y⟩
    (point508IR k x y).eval env = pairBitsVec508 Q.x.val Q.y.val := by
  have hc : OnCurve (inputPoint x y env) := hp
  rw [eval_point508IR_value, point508Value, output508Value, affine_projectiveMul _ hc]
  rfl

theorem eval_point508IR_congr (k x y : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), k[i].eval env.toEnvironment = k[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x[i].eval env.toEnvironment = x[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), y[i].eval env.toEnvironment = y[i].eval env'.toEnvironment) :
    (point508IR k x y).eval env = (point508IR k x y).eval env' := by
  rw [eval_point508IR_value, eval_point508IR_value]
  simp only [point508Value, inputPoint, wordVal_congr k h1, wordVal_congr x h2, wordVal_congr y h3]
theorem eval_point508IR_prefix (k x y : Word 254) (env : ProverEnvironment K) (i : Fin 508) :
    ((point508IR k x y).eval env)[i.val] = ((pointIR k x y).eval env)[i.val]'(by omega) := by
  rw [eval_point508IR_value, eval_pointIR_value]
  simp only [point508Value, pointValue, output508Value, outputValue, pairBitsVec508,
    pairBitsVec510, Vector.getElem_ofFn]



end Solution.BabyJubJubScalarMulGF2.Short

end

section


namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q Fq OnCurve)
open GF2Core GF2Witgen GF2WitgenRns MontCurve

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

def point508Unpack (w : Word 508) : Word 254 × Word 254 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 254 => w[254+i.val]'(by omega))

def point508Witness (k x y : Word 254) : Circuit K (Word 254 × Word 254) := do
  let w ← allocWord 508 (point508IR k x y)
  pure (point508Unpack w)

theorem point508Witness_cost (k x y : Word 254) :
    CostIs (point508Witness k x y) ⟨508, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost _ _) fun _ => CostIs.pure _) (count_add_zero _)

theorem point508Witness_elab (k x y : Word 254) : ElabSpec (point508Witness k x y) 508 :=
  ElabSpec.bind (allocWord_elab _ _) fun _ => ElabSpec.pure _

theorem point508Witness_checked {aff : Prop} (k x y : Word 254) :
    Checked aff (point508Witness k x y) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 508 _ (isIR_point508IR k x y)) fun w hw =>
    Checked.pure (point508Unpack w) fun h => by
      constructor <;> intro i hi <;> simp only [point508Unpack, Vector.getElem_ofFn] <;> exact hw h _ _

theorem point508Witness_safe {m : ℕ} (k x y : Word 254)
    (hk : ReadsW m k) (hx : ReadsW m x) (hy : ReadsW m y) :
    Safe m (point508Witness k x y) (fun j r => ReadsW j r.1 ∧ ReadsW j r.2) := by
  have hIR : ∀ j, m ≤ j → ∀ e e' : ProverEnvironment K, e.AgreesBelow j e' →
      (point508IR k x y).eval e = (point508IR k x y).eval e' := by
    intro j hj e e' he
    apply eval_point508IR_congr
    · intro i hi; exact (hk.mono hj i hi) e e' he
    · intro i hi; exact (hx.mono hj i hi) e e' he
    · intro i hi; exact (hy.mono hj i hi) e e' he
  refine Safe.bind (allocWord_safe (point508IR k x y) hIR) fun j _ w hw =>
    Safe.pure (point508Unpack w) fun l hl => ?_
  have h := hw.mono hl
  constructor <;> intro i hi <;> simp only [point508Unpack, Vector.getElem_ofFn] <;> exact h _ _

theorem point508Witness_sound (env : Environment K) (k x y : Word 254) :
    soundJudge env (point508Witness k x y) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 508 (point508IR k x y)) fun w _ =>
    soundJudge.pure (point508Unpack w) trivial

private theorem point508WordOfBits (env : Environment K) {n v : ℕ} {w : Word n}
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

private theorem point508Unpack_spec (env : Environment K) (a b : ℕ)
    (ha : a < 2^254) (hb : b < 2^254) (w : Word 508)
    (hbit : ∀ i (hi : i < 508), w[i].eval env = (pairBitsVec508 a b)[i]) :
    wordVal env (point508Unpack w).1 = a ∧ wordVal env (point508Unpack w).2 = b := by
  constructor
  · apply point508WordOfBits env ha
    intro i hi
    simp only [point508Unpack, Vector.getElem_ofFn, hbit i (by omega), pairBitsVec508,
      Vector.getElem_ofFn, if_pos (show i < 254 by omega)]
  · apply point508WordOfBits env hb
    intro i hi
    simp only [point508Unpack, Vector.getElem_ofFn, hbit (254+i) (by omega), pairBitsVec508,
      Vector.getElem_ofFn, if_neg (show ¬254+i < 254 by omega), show 254+i-254 = i by omega]

private theorem point508Alloc_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 508)
    (a b : ℕ) (ha : a < q) (hb : b < q)
    (hbits : ir.eval env = pairBitsVec508 a b) :
    completeJudge env (do let w ← allocWord 508 ir; pure (point508Unpack w)) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧ wordVal env.toEnvironment r.2 < q ∧
      wordVal env.toEnvironment r.1 = a ∧ wordVal env.toEnvironment r.2 = b) := by
  refine completeJudge.bind (allocWord_complete env 508 ir) fun w hw =>
    completeJudge.pure (point508Unpack w) ?_
  have hbits' := hw.trans hbits
  obtain ⟨hvx,hvy⟩ := point508Unpack_spec env.toEnvironment a b
    (ha.trans q_lt_2_254) (hb.trans q_lt_2_254) w (fun i hi => by
      simpa only [Vector.getElem_map] using congrArg (fun v : Vector K 508 => v[i]) hbits')
  exact ⟨by rw [hvx]; exact ha, by rw [hvy]; exact hb, hvx, hvy⟩

theorem point508Witness_complete (env : ProverEnvironment K) (k x y : Word 254)
    (hx : wordVal env.toEnvironment x < q) (hy : wordVal env.toEnvironment y < q)
    (hp : OnCurve ⟨(wordVal env.toEnvironment x : Fq), (wordVal env.toEnvironment y : Fq)⟩) :
    completeJudge env (point508Witness k x y) (fun r =>
      let Q := Specs.BabyJubJub.mul (wordVal env.toEnvironment k)
        ⟨wordVal env.toEnvironment x, wordVal env.toEnvironment y⟩
      wordVal env.toEnvironment r.1 < q ∧ wordVal env.toEnvironment r.2 < q ∧
      wordVal env.toEnvironment r.1 = Q.x.val ∧ wordVal env.toEnvironment r.2 = Q.y.val) := by
  exact point508Alloc_complete env (point508IR k x y) _ _ (ZMod.val_lt _) (ZMod.val_lt _)
    (eval_point508IR k x y env hp)

end Solution.BabyJubJubScalarMulGF2.Short



end
