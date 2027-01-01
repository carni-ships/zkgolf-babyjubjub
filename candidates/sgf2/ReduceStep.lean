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
import Solution.BabyJubJubScalarMulGF2.ReduceMath

/-! Compile one conditional Euclidean transition to the scalar witness IR.
Registers have fixed widths. The subtraction borrow freezes completed pairs.
Division can have a zero denominator only on a frozen branch, where neither
result is selected. -/
namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (order)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.GF2Witgen

structure Registers where
  u : List (U64Expr K)
  v : List (U64Expr K)
  a : List (U64Expr K)
  b : List (U64Expr K)
  neg : U64Expr K

structure EvalsRegs (S : Array (Step K)) (r : Registers) (p : ProverEnvironment K → Pair) : Prop where
  u : EvalsBig S r.u (fun env => ofNat (p env).u 8)
  v : EvalsBig S r.v (fun env => ofNat (p env).v 8)
  a : EvalsBig S r.a (fun env => ofNat (p env).a 8)
  b : EvalsBig S r.b (fun env => ofNat (p env).b 8)
  neg : EvalsU S r.neg (fun env => sign (p env))

def stepP (r : Registers) : M K Registers := do
  let test ← subP r.v (constDigits limit 8) (uc 0)
  let div ← divmodP r.v r.u 8 9 256
  let product ← mulP div.1 r.b
  let coefficient ← addP r.a product (uc 0)
  let u ← selectP test.2 r.u r.v
  let v ← selectP test.2 r.v (resizeDigits div.2 8)
  let a ← selectP test.2 r.a r.b
  let b ← selectP test.2 r.b (resizeDigits coefficient 8)
  let neg ← letU (.ite (.neq test.2 (uc 0)) (usub (uc 1) r.neg) r.neg)
  pure ⟨u,v,a,b,neg⟩

def iterP : ℕ → Registers → M K Registers
  | 0, r => pure r
  | n+1, r => do
    let r' ← stepP r
    iterP n r'

theorem orderFit : order < base ^ 8 := by rw [base_pow]; decide

theorem regFit {x : Pair} {k : ℕ} (h : Valid k x) :
    x.u < base^8 ∧ x.v < base^8 ∧ x.a < base^8 ∧ x.b < base^8 := by
  have hu := h.bound.trans_lt orderFit
  have hb : x.b < base^8 := h.small.trans (by rw [base_pow]; decide)
  exact ⟨hu,h.lt.trans hu,h.mono.trans_lt hb,hb⟩

private theorem borrow_zero {x : Pair} {k : ℕ} (h : Valid k x) :
    subbOut (ofNat x.v 8) (ofNat limit 8) 0 = 0 ↔ limit ≤ x.v := by
  rw [subbOut_eq_zero_iff (bounded_ofNat _ _) (bounded_ofNat _ _) (by simp),
    lval_ofNat_of_lt (regFit h).2.1,
    lval_ofNat_of_lt (show limit < base ^ 8 by rw [base_pow]; decide)]

theorem div8 {x y : ℕ} (hx : x < base^8) (hy : y < base^8) (hp : 0 < y) :
    let dm := divmod (ofNat y 8) (ofNat x 8) 8 9 256
    lval dm.1 = x / y ∧ lval dm.2 = x % y := by
  have h := divmod_spec (ofNat y 8) (ofNat x 8) 256 8 9
    (bounded_ofNat _ _) (bounded_ofNat _ _)
    (by rwa [lval_ofNat_of_lt hy]) (by simp)
    (by rw [lval_ofNat_of_lt hx]; rwa [base_pow] at hx)
    (by rw [base_pow]; decide)
  simpa only [lval_ofNat_of_lt hx,lval_ofNat_of_lt hy] using h.2.2.2.2

private theorem select_when {x : Pair} {k : ℕ} (h : Valid k x) :
    let t := subbOut (ofNat x.v 8) (ofNat limit 8) 0
    let qr := divmod (ofNat x.v 8) (ofNat x.u 8) 8 9 256
    let ab := addc (ofNat x.a 8) (WitgenNat.mul qr.1 (ofNat x.b 8)) 0
    (if t = 0 then ofNat x.v 8 else ofNat x.u 8) = ofNat (advance x).u 8 ∧
    (if t = 0 then ofNat (lval qr.2) 8 else ofNat x.v 8) = ofNat (advance x).v 8 ∧
    (if t = 0 then ofNat x.b 8 else ofNat x.a 8) = ofNat (advance x).a 8 ∧
    (if t = 0 then ofNat (lval ab) 8 else ofNat x.b 8) = ofNat (advance x).b 8 ∧
    (if t = 0 then 1 - sign x else sign x) = sign (advance x) := by
  simp only [borrow_zero h]
  by_cases hv : limit ≤ x.v
  · obtain ⟨hu,hv',ha,hb⟩ := regFit h
    obtain ⟨hq,hr⟩ := div8 hu hv' ((by decide : 0 < limit).trans_le hv)
    cases he : x.neg <;> simp only [advance,hv,hr,lval_addc,lval_mul,
      hq,lval_ofNat_of_lt ha,lval_ofNat_of_lt hb,Nat.add_zero,sign,he] <;> simp
  · simp [advance,hv]


attribute [local irreducible] subbOut ofNat divmod WitgenNat.mul lval advance
set_option maxHeartbeats 190000 in
set_option maxRecDepth 8192 in
theorem computesStep {S : Array (Step K)} {r : Registers} {x : ProverEnvironment K → Pair}
    (h : EvalsRegs S r x) {k : ProverEnvironment K → ℕ} (hv : ∀ e, Valid (k e) (x e)) :
    Computes EvalsRegs S (stepP r) (fun e => advance (x e)) := by
  unfold stepP
  refine Computes.bind (computesBigU_subP _ _ _ h.v (evalsBig_constDigits limit 8)
    (EvalsU.uc 0 (by decide)) (fun _ => by decide)) fun S1 test h1 ht => ?_
  refine Computes.bind (computesPair_divmodP _ _ 8 9 256 (h.v.mono h1) (h.u.mono h1))
    fun S2 dm h2 hd => ?_
  have e2 := h1.trans h2
  refine Computes.bind (computesBig_mulP _ _ hd.1 (h.b.mono e2))
    fun S3 product h3 hp => ?_
  have e3 := e2.trans h3
  refine Computes.bind (computesBig_addP _ _ _ (h.a.mono e3) hp (EvalsU.uc 0 (by decide))
    (fun _ => by decide)) fun S4 coef h4 hc => ?_
  have e4 := e3.trans h4
  have t4 := ht.2.mono ((h2.trans h3).trans h4)
  refine Computes.bind (computesBig_selectP _ _ _ (h.u.mono e4) (h.v.mono e4) t4
    (by rw [h.u.length_ofNat, h.v.length_ofNat])) fun S5 u h5 hu => ?_
  have e5 := e4.trans h5
  have t5 := t4.mono h5
  refine Computes.bind (computesBig_selectP _ _ _ (h.v.mono e5)
    (evalsBig_resizeDigits (hd.2.mono ((h3.trans h4).trans h5)) 8) t5
    (by rw [h.v.length_ofNat,length_resizeDigits])) fun S6 v h6 hv' => ?_
  have e6 := e5.trans h6
  have t6 := t5.mono h6
  refine Computes.bind (computesBig_selectP _ _ _ (h.a.mono e6) (h.b.mono e6) t6
    (by rw [h.a.length_ofNat, h.b.length_ofNat])) fun S7 a h7 ha => ?_
  have e7 := e6.trans h7
  have t7 := t6.mono h7
  refine Computes.bind (computesBig_selectP _ _ _ (h.b.mono e7)
    (evalsBig_resizeDigits (hc.mono ((h5.trans h6).trans h7)) 8) t7
    (by rw [h.b.length_ofNat,length_resizeDigits])) fun S8 b h8 hb => ?_
  have hs := h.neg.mono (e7.trans h8)
  refine Computes.bind (ComputesU.letU (EvalsU.iteEq (t7.mono h8) (EvalsU.uc 0 (by decide))
    (EvalsU.usub (EvalsU.uc 1 (by decide)) hs (fun e => by simp [sign]; split <;> decide))
    hs)) fun S9 neg h9 hn => ?_

  refine Computes.pure ⟨((hu.mono (((h6.trans h7).trans h8).trans h9)).congr ?_),
    ((hv'.mono ((h7.trans h8).trans h9)).congr ?_), ((ha.mono (h8.trans h9)).congr ?_),
    ((hb.mono h9).congr ?_), hn.congr ?_⟩
  · exact fun e => (select_when (hv e)).1
  · exact fun e => (select_when (hv e)).2.1
  · exact fun e => (select_when (hv e)).2.2.1
  · exact fun e => (select_when (hv e)).2.2.2.1
  · exact fun e => (select_when (hv e)).2.2.2.2

attribute [local irreducible] stepP
set_option maxRecDepth 8192 in

theorem computesIter (n : ℕ) {S : Array (Step K)} {r : Registers} {x : ProverEnvironment K → Pair}
    (h : EvalsRegs S r x) {k : ProverEnvironment K → ℕ} (hv : ∀ e, Valid (k e) (x e)) :
    Computes EvalsRegs S (iterP n r) (fun e => runSteps n (x e)) := by
  induction n generalizing S r x with
  | zero => exact Computes.pure h
  | succ n ih =>
    change Computes EvalsRegs S (do let r' ← stepP r; iterP n r') (fun e => runSteps n (advance (x e)))
    refine Computes.bind (computesStep h hv) fun _ _ _ h1 => ?_
    exact ih h1 fun e => (hv e).advance

end Solution.BabyJubJubScalarMulGF2.Short
