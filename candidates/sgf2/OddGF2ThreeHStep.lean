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
import Solution.BabyJubJubScalarMulGF2.OddGF2ThreeHStop
import Solution.BabyJubJubScalarMulGF2.ReduceProgram
import Solution.BabyJubJubScalarMulGF2.ReduceStep


section



namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (order)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
def stepThreeHP (r : Registers) : M K Registers := do
  let test ← subP r.v (constDigits threeH 8) (uc 0)
  let div ← divmodP r.v r.u 8 9 256
  let product ← mulP div.1 r.b
  let coefficient ← addP r.a product (uc 0)
  let u ← selectP test.2 r.u r.v
  let v ← selectP test.2 r.v (resizeDigits div.2 8)
  let a ← selectP test.2 r.a r.b
  let b ← selectP test.2 r.b (resizeDigits coefficient 8)
  let neg ← letU (.ite (.neq test.2 (uc 0)) (usub (uc 1) r.neg) r.neg)
  pure ⟨u,v,a,b,neg⟩

theorem regFitThree {x : Pair} {k : ℕ} (h : ValidThreeH k x) :
    x.u < base^8 ∧ x.v < base^8 ∧ x.a < base^8 ∧ x.b < base^8 := by
  have hu := h.bound.trans_lt orderFit
  have hu0 : 1 ≤ x.u := (show 1 ≤ threeH by decide).trans h.large
  have hb0 : x.b ≤ order := by nlinarith [h.det]
  have hb := hb0.trans_lt orderFit
  exact ⟨hu,h.lt.trans hu,h.mono.trans_lt hb,hb⟩

private theorem borrow_three_zero {x : Pair} {k : ℕ} (h : ValidThreeH k x) :
    subbOut (ofNat x.v 8) (ofNat threeH 8) 0 = 0 ↔ threeH ≤ x.v := by
  rw [subbOut_eq_zero_iff (bounded_ofNat _ _) (bounded_ofNat _ _) (by simp),
    lval_ofNat_of_lt (regFitThree h).2.1,
    lval_ofNat_of_lt (show threeH < base ^ 8 by rw [base_pow]; decide)]

private theorem select_three_when {x : Pair} {k : ℕ} (h : ValidThreeH k x) :
    let t := subbOut (ofNat x.v 8) (ofNat threeH 8) 0
    let qr := divmod (ofNat x.v 8) (ofNat x.u 8) 8 9 256
    let ab := addc (ofNat x.a 8) (WitgenNat.mul qr.1 (ofNat x.b 8)) 0
    (if t = 0 then ofNat x.v 8 else ofNat x.u 8) = ofNat (advanceThreeH x).u 8 ∧
    (if t = 0 then ofNat (lval qr.2) 8 else ofNat x.v 8) = ofNat (advanceThreeH x).v 8 ∧
    (if t = 0 then ofNat x.b 8 else ofNat x.a 8) = ofNat (advanceThreeH x).a 8 ∧
    (if t = 0 then ofNat (lval ab) 8 else ofNat x.b 8) = ofNat (advanceThreeH x).b 8 ∧
    (if t = 0 then 1 - sign x else sign x) = sign (advanceThreeH x) := by
  simp only [borrow_three_zero h]
  by_cases hv : threeH ≤ x.v
  · obtain ⟨hu,hv',ha,hb⟩ := regFitThree h
    obtain ⟨hq,hr⟩ := div8 hu hv' ((by decide : 0 < threeH).trans_le hv)
    cases he : x.neg <;> simp only [advanceThreeH,hv,hr,lval_addc,lval_mul,
      hq,lval_ofNat_of_lt ha,lval_ofNat_of_lt hb,Nat.add_zero,sign,he] <;> simp
  · simp [advanceThreeH,hv]


attribute [local irreducible] subbOut ofNat divmod WitgenNat.mul lval advanceThreeH
set_option maxHeartbeats 190000 in
set_option maxRecDepth 8192 in
theorem computesThreeHStep {S : Array (Step K)} {r : Registers} {x : ProverEnvironment K → Pair}
    (h : EvalsRegs S r x) {k : ProverEnvironment K → ℕ} (hv : ∀ e, ValidThreeH (k e) (x e)) :
    Computes EvalsRegs S (stepThreeHP r) (fun e => advanceThreeH (x e)) := by
  unfold stepThreeHP
  refine Computes.bind (computesBigU_subP _ _ _ h.v (evalsBig_constDigits threeH 8)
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
  · exact fun e => (select_three_when (hv e)).1
  · exact fun e => (select_three_when (hv e)).2.1
  · exact fun e => (select_three_when (hv e)).2.2.1
  · exact fun e => (select_three_when (hv e)).2.2.2.1
  · exact fun e => (select_three_when (hv e)).2.2.2.2

def finalRegsThreeH (k : Word 254) : M K Registers := do
  let r ← finalRegs k
  let r ← stepThreeHP r
  stepThreeHP r

theorem computesFinalThreeH (k : Word 254) :
    Computes EvalsRegs #[] (finalRegsThreeH k)
      (fun e => resultThreeH (reduceValue k e)) := by
  unfold finalRegsThreeH resultThreeH
  refine Computes.bind (computesFinal k) fun _ _ _ hr => ?_
  refine Computes.bind (computesThreeHStep hr (fun e => (result_valid _).toThreeH))
    fun _ _ _ hr' => ?_
  exact computesThreeHStep hr' (fun e => (result_valid _).toThreeH.advance)

end Solution.BabyJubJubScalarMulGF2.Short

end

section

namespace Solution.BabyJubJubScalarMulGF2.Short
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (order)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.GF2Witgen

def reduceBitsThreeH (k : ℕ) : Vector K 380 := bitsVec (resultThreeH k) (quotient k (resultThreeH k))
def reduceProgramThreeH (k : Word 254) : M K (VExpr K 380) := do
  let r ← finalRegsThreeH k
  tailP k r

theorem quotientThreeHDigits (k : ℕ) (x : Pair) (hk : k < 2^254)
    (h : ValidThreeH k x) (hxsmall : x.v < threeH) :
    let plus := if sign x = 0 then ofNat 0 8 else ofNat x.v 8
    let product := WitgenNat.mul (ofNat k 8) (ofNat x.b 8)
    let num := addc product plus 0
    lval (divmod (ofNat order 8) num 16 9 512).1 = quotient k x := by
  intro plus product num
  obtain ⟨_,hv,_,hb⟩ := regFitThree h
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
    have hm := Nat.mul_lt_mul'' hk h.denominator
    have hl := hxsmall
    norm_num [threeH] at hm hl ⊢
    unfold numerator
    split <;> omega
  have hd := divmod_spec (ofNat order 8) num 512 16 9 (bounded_ofNat _ _) hnum
    (by rw [lval_ofNat_of_lt orderFit]; decide) (by simp) hnumLt
    (by rw [base_pow]; decide)
  rw [hd.2.2.2.2.1,lval_ofNat_of_lt orderFit,eq]
  rfl

theorem evalsThreeHBits {S : Array (Step K)} {r : Registers} {k : ProverEnvironment K → ℕ}
    {x : ProverEnvironment K → Pair}
    {ds : List (U64Expr K)} {dv}
    (hr : EvalsRegs S r x) (hvalid : ∀ e, ValidThreeH (k e) (x e)) (hq : EvalsBig S ds dv)
    (hv : ∀ e, lval (dv e) = quotient (k e) (x e)) :
    EvalsV S (bitsOut r ds) (fun e => bitsVec (x e) (quotient (k e) (x e))) :=
  EvalsV.lit fun j hj => by
    simp only [bitsVec,Vector.getElem_ofFn]
    split_ifs with h1 h2 h3
    · exact (evalsF_limbF hr.v j 1).congr fun e => by
        rw [lval_ofNat_of_lt (regFitThree (hvalid e)).2.1,pow_one]
    · exact (evalsF_limbF hr.b (j-126) 1).congr fun e => by
        rw [lval_ofNat_of_lt (regFitThree (hvalid e)).2.2.2,pow_one]
    · exact (evalsF_limbF hq (j-252) 1).congr fun e => by rw [hv e,pow_one]
    · simpa only [FiniteField.fromNat_F] using EvalsF.ofU64 hr.neg


end Solution.BabyJubJubScalarMulGF2.Short

end
