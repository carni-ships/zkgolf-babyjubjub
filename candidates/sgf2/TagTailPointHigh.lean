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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.TagTail
import Solution.BabyJubJubScalarMulGF2.TagTailHigh
import Solution.BabyJubJubScalarMulGF2.WeierDblRnsHighRet

namespace OptOther10
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd
open Solution.BabyJubJubScalarMulGF2.WeierTable17
open Solution.BabyJubJubScalarMulGF2.WeierTable17.PairTree
open Solution.BabyJubJubScalarMulGF2.Short
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem tagTailPointHigh._proof_1 : ¬(2 : Nat) < 254 → False := by decide
theorem tagTailPointHigh._proof_2 : ¬(1 : Nat) < 254 → False := by decide
theorem tagTailPointHigh._proof_3 : ¬(0 : Nat) < 254 → False := by decide
theorem tagTailPointHigh._proof_4 : (2 : Nat) < 254 := by decide
theorem tagTailPointHigh._proof_5 : (1 : Nat) < 254 := by decide
theorem tagTailPointHigh._proof_6 : (0 : Nat) < 254 := by decide





attribute [local irreducible] toMontRns OptOther11.tagTailAddHigh OptOther11.tagTailAddNoLtXHigh













def tagTailPointHighRns (p : MontRnsWire) (q2 : MontRnsWire) (k : Word 254) : Circuit K MontRnsWire := do
  let a ← OptOther11.tagTailAddNoLtXHigh q2 p k[2]
  let d ← OptOther18.weierDblRnsHighRet a
  let a ← OptOther11.tagTailAddNoLtXHigh d p k[1]
  let d ← OptOther18.weierDblRnsHighRet a
  OptOther11.tagTailAddHigh d p k[0]

def tagTailPointHighRnsA := OptOther11.tagTailAddNoLtXHighA + OptOther18.weierDblRnsHighRetElab + OptOther11.tagTailAddNoLtXHighA + OptOther18.weierDblRnsHighRetElab + OptOther11.tagTailAddHighA
def tagTailPointHighRnsC := OptOther11.tagTailAddNoLtXHighC + OptOther18.weierDblRnsHighRetCost.constraints + OptOther11.tagTailAddNoLtXHighC + OptOther18.weierDblRnsHighRetCost.constraints + OptOther11.tagTailAddHighC

theorem tagTailPointHighRns_cost (p : MontRnsWire) (q2 : MontRnsWire) (k : Word 254) :
    CostIs (tagTailPointHighRns p q2 k) ⟨tagTailPointHighRnsA, tagTailPointHighRnsC⟩ :=
  costIs_eq
    (CostIs.bind (OptOther11.tagTailAddNoLtXHigh_cost q2 p k[2]) fun a =>
     CostIs.bind (OptOther18.weierDblRnsHighRet_cost a) fun d =>
     CostIs.bind (OptOther11.tagTailAddNoLtXHigh_cost d p k[1]) fun a =>
     CostIs.bind (OptOther18.weierDblRnsHighRet_cost a) fun d => OptOther11.tagTailAddHigh_cost d p k[0]) (by
       rw [countParts OptOther18.weierDblRnsHighRetCost]
       simp only [tagTailPointHighRnsA, tagTailPointHighRnsC, ← OptOther18.weierDblRnsHighRetCost_alloc,
         count_add_mk, Nat.add_assoc])

theorem tagTailPointHighRns_elab (p : MontRnsWire) (q2 : MontRnsWire) (k : Word 254) :
    ElabSpec (tagTailPointHighRns p q2 k) tagTailPointHighRnsA :=
  ElabSpec.eq
    (ElabSpec.bind (OptOther11.tagTailAddNoLtXHigh_elab q2 p k[2]) fun a =>
     ElabSpec.bind (OptOther18.weierDblRnsHighRet_elab a) fun d =>
     ElabSpec.bind (OptOther11.tagTailAddNoLtXHigh_elab d p k[1]) fun a =>
     ElabSpec.bind (OptOther18.weierDblRnsHighRet_elab a) fun d => OptOther11.tagTailAddHigh_elab d p k[0]) (by simp [tagTailPointHighRnsA, Nat.add_assoc])

theorem tagTailPointHighRns_checked {aff : Prop} (p : MontRnsWire) (q2 : MontRnsWire) (k : Word 254)
    (hp : aff → AffineMR p) (hq : aff → AffineMR q2) (hk : aff → GF2Core.AffineW k) :
    Checked aff (tagTailPointHighRns p q2 k) AffineMR :=
  Checked.bind (OptOther11.tagTailAddNoLtXHigh_checked q2 p k[2] hq hp (fun h => hk h 2 (by decide))) fun a ha =>
  Checked.bind (OptOther18.weierDblRnsHighRet_checked a ha) fun d hd =>
  Checked.bind (OptOther11.tagTailAddNoLtXHigh_checked d p k[1] hd hp (fun h => hk h 1 (by decide))) fun a ha =>
  Checked.bind (OptOther18.weierDblRnsHighRet_checked a ha) fun d hd =>
  OptOther11.tagTailAddHigh_checked d p k[0] hd hp (fun h => hk h 0 (by decide))

theorem tagTailPointHighRns_safe {n : ℕ} (p : MontRnsWire) (q2 : MontRnsWire) (k : Word 254)
    (hp : ReadsMR n p) (hq : ReadsMR n q2) (hk : ReadsW n k) : Safe n (tagTailPointHighRns p q2 k) ReadsMR := by
  refine Safe.bind (OptOther11.tagTailAddNoLtXHigh_safe q2 p k[2] hq hp (hk 2 (by decide))) fun n2 h2 a ha => ?_
  refine Safe.bind (OptOther18.weierDblRnsHighRet_safe a ha) fun n3 h3 d hd => ?_
  refine Safe.bind (OptOther11.tagTailAddNoLtXHigh_safe d p k[1] hd (readsMR_mono hp (by omega)) ((hk 1 (by decide)).mono (by omega))) fun n4 h4 a ha => ?_
  refine Safe.bind (OptOther18.weierDblRnsHighRet_safe a ha) fun n5 h5 d hd => ?_
  exact OptOther11.tagTailAddHigh_safe d p k[0] hd (readsMR_mono hp (by omega)) ((hk 0 (by decide)).mono (by omega))

theorem tagTailPointHighRns_sound (e : Environment K) {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (p : MontRnsWire) (q2 : MontRnsWire) (k : Word 254)
    (hp : WeierRnsWireValid e P p) (hq2 : WeierRnsWireValid e (smul 2 Q) q2)
    (hq : smul 8 Q = smul 8 (smul (wordVal e k / 8) P)) :
    soundJudge e (tagTailPointHighRns p q2 k) (WeierRnsWireValid e (smul (wordVal e k) P)) := by
  have hstart : WeierRnsWireValid e (joint P Q 0 2) q2 := by simpa [joint, smul, GroupLaw.zero_add] using hq2
  refine soundJudge.bind (OptOther11.tagTailAddNoLtXHigh_sound e hP hQ q2 p k[2] 0 2 hstart hp) fun a ha => ?_
  refine soundJudge.bind (OptOther18.weierDblRnsHighRet_sound_of_noLtX e _ a (joint_on hP hQ _ _) ha) fun d hd => ?_
  rw [joint_double hP hQ] at hd
  refine soundJudge.bind (OptOther11.tagTailAddNoLtXHigh_sound e hP hQ d p k[1] _ _ hd hp) fun a ha => ?_
  refine soundJudge.bind (OptOther18.weierDblRnsHighRet_sound_of_noLtX e _ a (joint_on hP hQ _ _) ha) fun d hd => ?_
  rw [joint_double hP hQ] at hd
  refine soundJudge.weaken (OptOther11.tagTailAddHigh_sound e hP hQ d p k[0] _ _ hd hp) fun r hr => ?_
  have hl := low_val e k
  rw [two_bits, two_bits] at hl
  simp only [lowPair, lowBit, Vector.getElem_ofFn, if_true, if_neg (by decide : (1:ℕ) ≠ 0),
    show (0 : Wire).eval e = 0 by rfl, ZMod.val_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.reduceAdd] at hl
  have he : 2 * (2 * (0 + (k[2].eval e).val) + (k[1].eval e).val) + (k[0].eval e).val = wordVal e k % 8 := by omega
  rw [he, show 2 * (2 * 2) = 8 by rfl, joint, GroupLaw.add_comm, finish hP _ hq] at hr
  exact hr

theorem tagTailPointHighRns_complete (e : ProverEnvironment K) {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (p : MontRnsWire) (q2 : MontRnsWire) (k : Word 254)
    (hp : WeierRnsWireValid e.toEnvironment P p) (hq2 : WeierRnsWireValid e.toEnvironment (smul 2 Q) q2)
    (hq : smul 8 Q = smul 8 (smul (wordVal e.toEnvironment k / 8) P)) :
    completeJudge e (tagTailPointHighRns p q2 k) (WeierRnsWireValid e.toEnvironment (smul (wordVal e.toEnvironment k) P)) := by
  have hstart : WeierRnsWireValid e.toEnvironment (joint P Q 0 2) q2 := by simpa [joint, smul, GroupLaw.zero_add] using hq2
  refine completeJudge.bind (OptOther11.tagTailAddNoLtXHigh_complete e hP hQ q2 p k[2] 0 2 hstart hp) fun a ha => ?_
  refine completeJudge.bind (OptOther18.weierDblRnsHighRet_complete e _ a (joint_on hP hQ _ _) ha) fun d hd => ?_
  rw [joint_double hP hQ] at hd
  refine completeJudge.bind (OptOther11.tagTailAddNoLtXHigh_complete e hP hQ d p k[1] _ _ hd hp) fun a ha => ?_
  refine completeJudge.bind (OptOther18.weierDblRnsHighRet_complete e _ a (joint_on hP hQ _ _) ha) fun d hd => ?_
  rw [joint_double hP hQ] at hd
  refine completeJudge.weaken (OptOther11.tagTailAddHigh_complete e hP hQ d p k[0] _ _ hd hp) fun r hr => ?_
  have hl := low_val e.toEnvironment k
  rw [two_bits, two_bits] at hl
  simp only [lowPair, lowBit, Vector.getElem_ofFn, if_true, if_neg (by decide : (1:ℕ) ≠ 0),
    show (0 : Wire).eval e.toEnvironment = 0 by rfl, ZMod.val_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.reduceAdd] at hl
  have he : 2 * (2 * (0 + (k[2].eval e.toEnvironment).val) + (k[1].eval e.toEnvironment).val) + (k[0].eval e.toEnvironment).val = wordVal e.toEnvironment k % 8 := by omega
  rw [he, show 2 * (2 * 2) = 8 by rfl, joint, GroupLaw.add_comm, finish hP _ hq] at hr
  exact hr








end OptOther10
