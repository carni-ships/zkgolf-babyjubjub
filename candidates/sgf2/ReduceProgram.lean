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
import Solution.BabyJubJubScalarMulGF2.ReduceStep

/-! Emit the 380 scalar-certificate bits in one witness program. -/
namespace Solution.BabyJubJubScalarMulGF2.Short
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (order)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.GF2Witgen

def orderDigits : List (U64Expr K) := constDigits order 8

def startP (k : Word 254) : M K Registers := do
  let dm ← divmodP orderDigits (wordDigits k) 8 9 256
  pure ⟨orderDigits,resizeDigits dm.2 8,constDigits 0 8,constDigits 1 8,uc 0⟩

def reduceValue (k : Word 254) (env : ProverEnvironment K) := wordVal env.toEnvironment k

theorem fitWord (k : Word 254) (e : ProverEnvironment K) : reduceValue k e < base^8 :=
  (wordVal_lt e.toEnvironment k).trans (by rw [base_pow]; decide)

theorem computesStart (k : Word 254) :
    Computes EvalsRegs #[] (startP k) (fun e => initial (reduceValue k e)) := by
  unfold startP orderDigits
  refine Computes.bind (computesPair_divmodP _ _ 8 9 256 (evalsBig_constDigits order 8)
    (evalsBig_wordDigits k)) fun S dm _ hd => ?_
  refine Computes.pure ⟨evalsBig_constDigits _ _,(evalsBig_resizeDigits hd.2 8).congr ?_,
    evalsBig_constDigits _ _,evalsBig_constDigits _ _,EvalsU.uc 0 (by decide)⟩
  exact fun e => congrArg (fun n => ofNat n 8)
    (div8 (fitWord k e) orderFit (by decide)).2

def finalRegs (k : Word 254) : M K Registers := do
  let r ← startP k
  iterP 250 r

theorem computesFinal (k : Word 254) :
    Computes EvalsRegs #[] (finalRegs k) (fun e => result (reduceValue k e)) := by
  unfold finalRegs result
  refine Computes.bind (computesStart k) fun S r _ hr => ?_
  exact computesIter 250 hr (fun e => initial_valid (reduceValue k e))

def bitsOut (r : Registers) (q : List (U64Expr K)) : VExpr K 380 :=
  .lit (Vector.ofFn fun j : Fin 380 =>
    if j.val < 126 then limbF r.v j.val 1
    else if j.val < 252 then limbF r.b (j.val - 126) 1
    else if j.val < 379 then limbF q (j.val - 252) 1
    else .ofU64 r.neg)

def bitsVec (x : Pair) (q : ℕ) : Vector K 380 :=
  Vector.ofFn fun j : Fin 380 =>
    if j.val < 126 then ((x.v / 2 ^ j.val % 2 : ℕ) : K)
    else if j.val < 252 then ((x.b / 2 ^ (j.val - 126) % 2 : ℕ) : K)
    else if j.val < 379 then ((q / 2 ^ (j.val - 252) % 2 : ℕ) : K)
    else (sign x : K)

def reduceBits (k : ℕ) : Vector K 380 := bitsVec (result k) (quotient k (result k))

def tailP (k : Word 254) (r : Registers) : M K (VExpr K 380) := do
  let plus ← selectP r.neg r.v (constDigits 0 8)
  let product ← mulP (wordDigits k) r.b
  let num ← addP product plus (uc 0)
  let dm ← divmodP orderDigits num 16 9 512
  pure (bitsOut r dm.1)

def reduceProgram (k : Word 254) : M K (VExpr K 380) := do
  let r ← finalRegs k
  tailP k r

private theorem quotientDigits (k : ℕ) (x : Pair) (hk : k < 2^254)
    (h : Valid k x) (hxsmall : x.v < limit) :
    let plus := if sign x = 0 then ofNat 0 8 else ofNat x.v 8
    let product := WitgenNat.mul (ofNat k 8) (ofNat x.b 8)
    let num := addc product plus 0
    lval (divmod (ofNat order 8) num 16 9 512).1 = quotient k x := by
  intro plus product num
  obtain ⟨_,hv,_,hb⟩ := regFit h
  have hk8 : k < base^8 := hk.trans (by rw [base_pow]; decide)
  have hplus : Bounded plus := by unfold plus; split <;> exact bounded_ofNat _ _
  have hnum : Bounded num := bounded_addc _ _ _
    (bounded_mul _ _ (bounded_ofNat _ _) (bounded_ofNat _ _)) hplus GF2Witgen.base_pos
  have eq : lval num = numerator k x := by
    unfold num product plus numerator
    rw [lval_addc,lval_mul,lval_ofNat_of_lt hk8,lval_ofNat_of_lt hb]
    cases he : x.neg <;> simp [sign,he,lval_ofNat_of_lt hv,
      lval_ofNat_of_lt (show 0 < base ^ 8 by rw [base_pow]; decide)]
  have hnumLt : lval num < 2^512 := by
    rw [eq]
    have hm := Nat.mul_lt_mul'' hk h.small
    have hl := hxsmall
    norm_num [limit] at hm hl ⊢
    unfold numerator
    split <;> omega
  have hd := divmod_spec (ofNat order 8) num 512 16 9 (bounded_ofNat _ _) hnum
    (by rw [lval_ofNat_of_lt orderFit]; decide) (by simp) hnumLt
    (by rw [base_pow]; decide)
  rw [hd.2.2.2.2.1,lval_ofNat_of_lt orderFit,eq]
  rfl

private theorem evalsBits {S : Array (Step K)} {r : Registers} {k : ProverEnvironment K → ℕ}
    {x : ProverEnvironment K → Pair}
    {ds : List (U64Expr K)} {dv}
    (hr : EvalsRegs S r x) (hvalid : ∀ e, Valid (k e) (x e)) (hq : EvalsBig S ds dv)
    (hv : ∀ e, lval (dv e) = quotient (k e) (x e)) :
    EvalsV S (bitsOut r ds) (fun e => bitsVec (x e) (quotient (k e) (x e))) :=
  EvalsV.lit fun j hj => by
    simp only [bitsVec,Vector.getElem_ofFn]
    split_ifs with h1 h2 h3
    · exact (evalsF_limbF hr.v j 1).congr fun e => by
        rw [lval_ofNat_of_lt (regFit (hvalid e)).2.1,pow_one]
    · exact (evalsF_limbF hr.b (j-126) 1).congr fun e => by
        rw [lval_ofNat_of_lt (regFit (hvalid e)).2.2.2,pow_one]
    · exact (evalsF_limbF hq (j-252) 1).congr fun e => by rw [hv e,pow_one]
    · simpa only [FiniteField.fromNat_F] using EvalsF.ofU64 hr.neg

attribute [local irreducible] finalRegs bitsOut reduceBits divmod ofNat lval WitgenNat.mul selectP mulP divmodP wordDigits
set_option maxHeartbeats 300000 in
theorem computesTail (k : Word 254) {S1 : Array (Step K)} {r : Registers}
    {x : ProverEnvironment K → Pair}
    (h : EvalsRegs S1 r x) (hvalid : ∀ e, Valid (reduceValue k e) (x e))
    (hsmall : ∀ e, (x e).v < limit) :
    ComputesV S1 (tailP k r) (fun e => bitsVec (x e) (quotient (reduceValue k e) (x e))) := by
  unfold tailP
  refine Computes.bind (computesBig_selectP _ _ _ h.v (evalsBig_constDigits 0 8) h.neg
    (by rw [h.v.length_ofNat,(evalsBig_constDigits (K := K) (S := S1) 0 8).length_ofNat]))
    fun S2 plus h2 hp => ?_
  have hw : EvalsBig S2 (wordDigits k) (fun e => ofNat (reduceValue k e) 8) :=
    (evalsBig_wordDigits k).congr (fun _ => rfl)
  refine Computes.bind (computesBig_mulP _ _ hw (h.b.mono h2))
    fun S3 product h3 hm => ?_
  refine Computes.bind (computesBig_addP _ _ _ hm (hp.mono h3)
    (EvalsU.uc 0 (by decide)) (fun _ => GF2Witgen.base_pos)) fun S4 num h4 hn => ?_
  refine Computes.bind (computesPair_divmodP _ _ 16 9 512
    (evalsBig_constDigits order 8) hn) fun S5 dm h5 hd => ?_
  have ext := ((h2.trans h3).trans h4).trans h5
  refine Computes.pure (evalsBits (k := reduceValue k)
    ⟨h.u.mono ext,h.v.mono ext,h.a.mono ext,h.b.mono ext,h.neg.mono ext⟩ hvalid hd.1 ?_)
  intro e
  exact quotientDigits (reduceValue k e) (x e) (wordVal_lt e.toEnvironment k) (hvalid e) (hsmall e)

set_option maxHeartbeats 1000000 in
theorem computesProgram (k : Word 254) :
    ComputesV #[] (reduceProgram k) (fun e => reduceBits (reduceValue k e)) := by
  unfold reduceProgram
  refine Computes.bind (computesFinal k) fun _ _ _ h => ?_
  unfold reduceBits
  refine computesTail k (x := fun e => result (reduceValue k e)) h
    (fun e => result_valid _) (fun e => result_small _)

def reduceIR (k : Word 254) : Witgen.WitgenIR K 380 := sealIR (reduceProgram k)

theorem isIR_reduceIR (k : Word 254) : IsIR (reduceIR k) := isIR_sealIR _

theorem eval_reduceIR (k : Word 254) (e : ProverEnvironment K) :
    (reduceIR k).eval e = reduceBits (reduceValue k e) := by
  rw [reduceIR,sealIR_eq]
  exact (computesProgram k).toIR e

end Solution.BabyJubJubScalarMulGF2.Short
