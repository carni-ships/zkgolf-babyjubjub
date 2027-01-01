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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OddGF2CheapShadow
import Solution.BabyJubJubScalarMulGF2.OddGF2ShadowChoiceWordReads
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Shadow508Complete
import Solution.BabyJubJubScalarMulGF2.WeierWitgen

namespace GF2BatchTileTree.ShadowSelectorReader
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Specs.BabyJubJub (q)
open GF2OddTransfer

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Selector expressions read no witness-IR local registers. -/
theorem chooseBit_context (flags xs : Word 16) (env : ProverEnvironment K)
    (locals : Array (K ⊕ UInt64)) (idx : ℕ) :
    FExpr.eval {env := env, locals := locals, idx := idx} (chooseBit flags xs) =
      FExpr.eval {env := env} (chooseBit flags xs) := by
  have aux : ∀ l : List ℕ,
      FExpr.eval {env := env, locals := locals, idx := idx}
        (l.foldr (fun i acc => .ite (.feq (.expr flags[i]!) (.const 1)) (.expr xs[i]!) acc) (.const 0)) =
      FExpr.eval {env := env}
        (l.foldr (fun i acc => .ite (.feq (.expr flags[i]!) (.const 1)) (.expr xs[i]!) acc) (.const 0)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.foldr_cons, FExpr.eval, BExpr.eval, ih]; rfl
  exact aux _

theorem oddShadowExpr_context (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (j : Fin 508) (env : ProverEnvironment K)
    (locals : Array (K ⊕ UInt64)) (idx : ℕ) :
    FExpr.eval {env := env, locals := locals, idx := idx} (oddShadowExpr flags sign rows j) =
      FExpr.eval {env := env} (oddShadowExpr flags sign rows j) := by
  simp only [oddShadowExpr, FExpr.eval, BExpr.eval]
  simp only [chooseBit_context]; rfl

theorem evalsF_oddShadowExpr {S : Array (Step K)} (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (j : Fin 508) :
    EvalsF S (oddShadowExpr flags sign rows j)
      (fun env => ((shadow508IR flags sign rows).eval env)[j.val]) := by
  intro env steps idx hs
  dsimp only
  unfold shadow508IR
  rw [Witgen.WitgenIR.getElem_eval_ofFExprs]
  simp only [Vector.getElem_ofFn]
  exact oddShadowExpr_context flags sign rows j env _ _

/-- The selected coordinate at a padded bit index; offset 0 is x and 254 is y. -/
def selectedExpr (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset j : ℕ) : FExpr K :=
  if h : j < 254 ∧ offset + j < 508 then oddShadowExpr flags sign rows ⟨offset + j, h.2⟩ else .const 0

def selectedBit (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset j : ℕ) : U64Expr K :=
  .ite (.bit (selectedExpr flags sign rows offset j) 0) (uc 1) (uc 0)

def selectedBitValue (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ)
    (env : ProverEnvironment K) (j : ℕ) : ℕ :=
  if h : j < 254 ∧ offset + j < 508 then
    FiniteField.val (((shadow508IR flags sign rows).eval env)[offset + j]) % 2 else 0

theorem evalsU_selectedBit {S : Array (Step K)} (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset j : ℕ) :
    EvalsU S (selectedBit flags sign rows offset j) (fun env => selectedBitValue flags sign rows offset env j) := by
  intro env steps idx hs
  by_cases hj : j < 254 ∧ offset + j < 508
  · have he := evalsF_oddShadowExpr (S := S) flags sign rows ⟨offset + j, hj.2⟩ env steps idx hs
    simp only [selectedBit, selectedExpr, dif_pos hj, selectedBitValue, U64Expr.eval, BExpr.eval, he]
    have ht : FiniteField.val (((shadow508IR flags sign rows).eval env)[offset + j]) % 2 =
        (((FiniteField.val (((shadow508IR flags sign rows).eval env)[offset + j])).testBit 0).toNat) := by
      simpa using (Nat.toNat_testBit (FiniteField.val (((shadow508IR flags sign rows).eval env)[offset + j])) 0).symm
    rw [ht]
    generalize hb : (FiniteField.val (((shadow508IR flags sign rows).eval env)[offset + j])).testBit 0 = b
    cases b <;> rfl
  · simp [selectedBit, selectedExpr, hj, selectedBitValue, U64Expr.eval, BExpr.eval, FExpr.eval, uc]

def selectedDigits (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) : List (U64Expr K) :=
  ofFnDigits (fun k => bitsToDigit (selectedBit flags sign rows offset) (W * k) W) 8

def selectedDigitValues (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (env : ProverEnvironment K) : List ℕ :=
  (List.range 8).map fun k => bitWindow (selectedBitValue flags sign rows offset env) (W * k) W

theorem evalsBig_selectedDigits {S : Array (Step K)} (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) :
    EvalsBig S (selectedDigits flags sign rows offset) (selectedDigitValues flags sign rows offset) := by
  unfold selectedDigits
  apply evalsBig_ofFnDigits
  · intro env; simp [selectedDigitValues]
  · intro env d hd
    simp only [selectedDigitValues, List.mem_map, List.mem_range] at hd
    obtain ⟨k, hk, rfl⟩ := hd
    apply bitWindow_lt
    intro j
    unfold selectedBitValue
    split <;> simp [Nat.mod_lt _ (by omega : 0 < 2)]
  · intro k hk
    refine (evalsU_bitsToDigit (fun j => evalsU_selectedBit flags sign rows offset j) ?_ W (W * k) (by norm_num [W])).congr ?_
    · intro env j
      unfold selectedBitValue
      split <;> simp [Nat.mod_lt _ (by omega : 0 < 2)]
    · intro env
      simp [selectedDigitValues, List.getD_eq_getElem?_getD, hk]

/-- Selector evaluation remains invariant under the existing wire-read hypotheses. -/
theorem selector_read_invariant {n : ℕ} (flags : Word 8) (sign : Wire)
    (rows : Vector (MontWire × MontWire) 8) (j : Fin 508)
    (hf : ReadsW n flags) (hs : Reads n sign)
    (hr : ∀ k (hk : k < 8), ReadsM n rows[k].1 ∧ ReadsM n rows[k].2)
    (env env' : ProverEnvironment K) (h : ProverEnvironment.AgreesBelow n env env') :
    ((shadow508IR flags sign rows).eval env)[j.val] =
      ((shadow508IR flags sign rows).eval env')[j.val] := by
  unfold shadow508IR
  rw [Witgen.WitgenIR.getElem_eval_ofFExprs, Witgen.WitgenIR.getElem_eval_ofFExprs]
  simp only [Vector.getElem_ofFn]
  exact oddShadowExpr_invariant509 flags sign rows j hf hs hr env env' h

/-- Digit values inherit selector read-invariance, including the zero padding. -/
theorem selectedDigitValues_read_invariant {n : ℕ} (flags : Word 8) (sign : Wire)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ)
    (hf : ReadsW n flags) (hs : Reads n sign)
    (hr : ∀ k (hk : k < 8), ReadsM n rows[k].1 ∧ ReadsM n rows[k].2)
    (env env' : ProverEnvironment K) (h : ProverEnvironment.AgreesBelow n env env') :
    selectedDigitValues flags sign rows offset env = selectedDigitValues flags sign rows offset env' := by
  have hb : selectedBitValue flags sign rows offset env = selectedBitValue flags sign rows offset env' := by
    funext j
    unfold selectedBitValue
    by_cases hj : j < 254 ∧ offset + j < 508
    · simp only [dif_pos hj]
      rw [selector_read_invariant flags sign rows ⟨offset + j, hj.2⟩ hf hs hr env env' h]
    · simp [hj]
  simp only [selectedDigitValues, hb]

/-- On a one-hot selector, each directly read bit agrees with the selected row. -/
theorem selectedBitValue_honest (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (env : ProverEnvironment K)
    (d : Fin 8) (neg : Bool)
    (hf : ∀ j : ℕ, j < 8 → Expression.eval env.toEnvironment flags[j]! = if j = d.val then 1 else 0)
    (hs : Expression.eval env.toEnvironment sign = if neg then 1 else 0)
    (offset j : ℕ) (hj : j < 254) (hindex : offset + j < 508) :
    selectedBitValue flags sign rows offset env j =
      FiniteField.val (Expression.eval env.toEnvironment
        (oddShadowColumns (if neg then rows[d].2 else rows[d].1))[offset + j]) % 2 := by
  unfold selectedBitValue
  rw [dif_pos ⟨hj, hindex⟩]
  rw [shadow508IR_eval flags sign rows env d neg hf hs ⟨offset + j, hindex⟩]
  rfl

def weierX3SelectedProgram508 (lam x1 : Word 254) (flags : Word 8) (sign : Expression K) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) : M K (VExpr K 508) := do
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x2D := selectedDigits flags sign rows offset
  let lam2 ← mulP lamD lamD
  let lhs ← addP lam2 (constDigits (4 * q) 8) (uc 0)
  let s2 ← addP x1D x2D (uc 0)
  let diffB ← subP lhs s2 (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return pairBitsOut508 qr.2 qr.1

def weierX3SelectedValue508 (lam x1 : Word 254) (flags : Word 8) (sign : Expression K) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (env : ProverEnvironment K) : Vector K 508 :=
  pairBitsVec508
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (ofNat (wordVal env.toEnvironment x1) 8) (selectedDigitValues flags sign rows offset env) 0) 0) 16 9 512).2)
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (ofNat (wordVal env.toEnvironment x1) 8) (selectedDigitValues flags sign rows offset env) 0) 0) 16 9 512).1)

theorem computesV_weierX3SelectedProgram508 (lam x1 : Word 254) (flags : Word 8) (sign : Expression K) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) :
    ComputesV #[] (weierX3SelectedProgram508 lam x1 flags sign rows offset) (weierX3SelectedValue508 lam x1 flags sign rows offset) := by
  unfold weierX3SelectedProgram508 weierX3SelectedValue508
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hx2 := evalsBig_selectedDigits (S := #[]) flags sign rows offset
  refine Computes.bind (computesBig_mulP _ _ hlam hlam) fun S1 lam2 hS1 hlam2 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlam2
    (evalsBig_constDigits (4 * q) 8) (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0)
    (hx1.mono (hS1.trans hS2)) (hx2.mono (hS1.trans hS2))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos))
    fun S3 s2 hS3 hs2 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono hS3) hs2 (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S4 diffB hS4 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1)
    fun S5 qr hS5 hqr => ?_
  exact Computes.pure (evalsV_pairBitsOut508 hqr.2 hqr.1)

def weierX3SelectedIR508 (lam x1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) : Witgen.WitgenIR K 508 :=
  sealIR (weierX3SelectedProgram508 lam x1 flags sign rows offset)

theorem isIR_weierX3SelectedIR508 (lam x1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) :
    IsIR (weierX3SelectedIR508 lam x1 flags sign rows offset) := isIR_sealIR _

theorem eval_weierX3SelectedIR508 (lam x1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (env : ProverEnvironment K) :
    (weierX3SelectedIR508 lam x1 flags sign rows offset).eval env =
      weierX3SelectedValue508 lam x1 flags sign rows offset env := by
  rw [weierX3SelectedIR508, sealIR_eq]
  exact (computesV_weierX3SelectedProgram508 lam x1 flags sign rows offset).toIR env

theorem eval_weierX3SelectedIR508_read_invariant {n : ℕ} (lam x1 : Word 254)
    (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ)
    (hlam : ReadsW n lam) (hx1 : ReadsW n x1) (hf : ReadsW n flags) (hs : Reads n sign)
    (hr : ∀ k (hk : k < 8), ReadsM n rows[k].1 ∧ ReadsM n rows[k].2)
    (env env' : ProverEnvironment K) (h : ProverEnvironment.AgreesBelow n env env') :
    (weierX3SelectedIR508 lam x1 flags sign rows offset).eval env =
      (weierX3SelectedIR508 lam x1 flags sign rows offset).eval env' := by
  rw [eval_weierX3SelectedIR508, eval_weierX3SelectedIR508]
  have ha := wordVal_congr lam (fun i hi => hlam i hi env env' h)
  have hb := wordVal_congr x1 (fun i hi => hx1 i hi env env' h)
  have hc := selectedDigitValues_read_invariant flags sign rows offset hf hs hr env env' h
  simp only [weierX3SelectedValue508, ha, hb, hc]

theorem eval_weierX3SelectedIR508_agrees (lam x1 x2 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (env : ProverEnvironment K)
    (h : selectedDigitValues flags sign rows offset env = ofNat (wordVal env.toEnvironment x2) 8) :
    (weierX3SelectedIR508 lam x1 flags sign rows offset).eval env =
      (weierX3IR508 lam x1 x2).eval env := by
  rw [eval_weierX3SelectedIR508, eval_weierX3IR508]
  simp only [weierX3SelectedValue508, weierX3Value508, h]

/-- A selected slice and a word with pointwise-equal field evaluations have
    identical eight 32-bit digits, including the two high padding bits. -/
theorem selectedDigitValues_eq_wordDigits (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (env : ProverEnvironment K)
    (w : Word 254) (hoff : offset + 254 ≤ 508)
    (h : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval env)[offset + i] =
      (w[i].eval env.toEnvironment)) :
    selectedDigitValues flags sign rows offset env = ofNat (wordVal env.toEnvironment w) 8 := by
  have hbits : selectedBitValue flags sign rows offset env =
      fun j => wordVal env.toEnvironment w / 2 ^ j % 2 := by
    funext j
    rw [← limbsVal_word env w, limbsVal_bit 1 (by omega)]
    unfold selectedBitValue limbBitN
    by_cases hj : j < 254
    · have hi : offset + j < 508 := by omega
      simp only [dif_pos (show j < 254 ∧ offset + j < 508 from ⟨hj, hi⟩), Nat.div_one, Nat.mod_one, pow_zero, Nat.div_one]
      rw [h j hj, ← getD_limbVals]
      simp [List.getD_eq_getElem?_getD, Vector.getElem_toList, hj]
    · have hl : w.toList.length ≤ j := by simp; omega
      simp only [dif_neg (by omega : ¬ (j < 254 ∧ offset + j < 508)), Nat.div_one,
        Nat.mod_one, pow_zero, Nat.div_one]
      rw [← getD_limbVals]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl, Expression.eval]
  apply List.ext_getElem
  · simp [selectedDigitValues, length_ofNat]
  · intro k hk hk'
    have hk8 : k < 8 := by simpa [selectedDigitValues] using hk
    have he : (selectedDigitValues flags sign rows offset env).getD k 0 =
        (ofNat (wordVal env.toEnvironment w) 8).getD k 0 := by
      rw [getD_ofNat _ _ _ hk8]
      simp only [selectedDigitValues, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (show k < (List.range 8).length by simpa using hk8)]
      simp only [List.getElem_range, Option.map_some, Option.getD_some]
      rw [hbits, bitWindow_bits]
      rw [base, ← pow_mul]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hk', Option.getD_some] using he

theorem eval_weierX3SelectedIR508_agrees_pointwise (lam x1 x2 : Word 254)
    (flags : Word 8) (sign : Expression K) (rows : Vector (MontWire × MontWire) 8)
    (offset : ℕ) (env : ProverEnvironment K) (hoff : offset + 254 ≤ 508)
    (h : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval env)[offset + i] =
      x2[i].eval env.toEnvironment) :
    (weierX3SelectedIR508 lam x1 flags sign rows offset).eval env =
      (weierX3IR508 lam x1 x2).eval env :=
  eval_weierX3SelectedIR508_agrees lam x1 x2 flags sign rows offset env
    (selectedDigitValues_eq_wordDigits flags sign rows offset env x2 hoff h)














end GF2BatchTileTree.ShadowSelectorReader
