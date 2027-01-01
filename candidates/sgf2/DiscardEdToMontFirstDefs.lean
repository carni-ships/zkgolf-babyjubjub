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
import Solution.BabyJubJubScalarMulGF2.AssertMulRnsABC
import Solution.BabyJubJubScalarMulGF2.ConstMuxOpt
import Solution.BabyJubJubScalarMulGF2.ConstSkip
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace Solution.BabyJubJubScalarMulGF2.GF2MontComplete

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba254
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.DiscardCarry

attribute [local irreducible] constWord toRns 

private theorem count_eta_f (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl
private theorem count_add_mk_f (a b c d : ℕ) : Count.mk a b + Count.mk c d = Count.mk (a + c) (b + d) := rfl
private theorem count_add_zero_f (c : Count) : c + Count.zero = c := by cases c; rfl

def edToMontDiscardFirstCostA : ℕ :=
  toRnsElab 254 + 253 + 253 + 505 + OptSelector1.rnsModSubQConstQ1Elab + rnsSubElab +
  254 + 508 + toRnsElab 254 + OptOther15.assertMulModEqRnsABC254Elab + 253 +
  254 + 508 + toRnsElab 254 + OptOther15.assertMulModEqRnsAC254Elab + 253

def edToMontDiscardFirstCostC : ℕ :=
  (toRnsCost 254).constraints + 253 + 253 + 505 + OptSelector1.rnsModSubQConstQ1Cost.constraints +
  rnsSubCost.constraints + 254 + 0 +
  (toRnsCost 254).constraints + OptOther15.assertMulModEqRnsABC254Cost.constraints + 254 +
  254 + 0 + (toRnsCost 254).constraints + OptOther15.assertMulModEqRnsAC254Cost.constraints + 254

/-- First-call discard conversion: convert `y` once and derive the U-path RNS operands,
keeping the V path unchanged. -/
def edToMontCircuitDiscardRnsFirst (x y : Word 254) : Circuit K (MontWire × RnsVal × RnsVal) := do
  let yR ← toRns y
  let isY1 ← isEqWordFast y (constWord 254 1)
  let isX0 ← isZeroWordFast x
  let om ← OptSelector1.modSubQDiscardBorrowConstLeftOne y
  let op ← OptSelector1.rnsModSubQConstQ1 y yR
  let denUR ← rnsSub (OptOther15.muxRnsConst3 om.2 isY1 ((q : ℤ) + 1) 2 1) yR
  let denU ← muxWord isY1 (constWord 254 1) om.1
  let (u, ku) ← witnessPair508 (divModQIR508 op.1 denU)
  let uR ← toRns u
  OptOther15.assertMulModEqRnsABC254 uR denUR op.2.2 ku
  assertLtQ u
  let denV ← muxWord isX0 (constWord 254 1) x
  let (v, kv) ← witnessPair508 (divModQIR508 u denV)
  let vR ← toRns v
  OptOther15.assertMulModEqRnsAC254 vR denV uR kv
  assertLtQ v
  pure ((u, v, isY1), uR, vR)

theorem edToMontCircuitDiscardRnsFirst_cost (x y : Word 254) :
    CostIs (edToMontCircuitDiscardRnsFirst x y)
      ⟨edToMontDiscardFirstCostA, edToMontDiscardFirstCostC⟩ :=
  costIs_eq
    (CostIs.bind (toRns_cost y) fun yR =>
     CostIs.bind (isEqWordFast_cost y _) fun isY1 =>
     CostIs.bind (isZeroWordFast_cost x) fun isX0 =>
     CostIs.bind (OptSelector1.modSubQDiscardBorrowConstLeftOne_cost y) fun om =>
     CostIs.bind (OptSelector1.rnsModSubQConstQ1_cost y yR) fun op =>
     CostIs.bind (rnsSub_cost (OptOther15.muxRnsConst3 om.2 isY1 ((q : ℤ) + 1) 2 1) yR) fun denUR =>
     CostIs.bind (muxWord_cost isY1 _ om.1) fun denU =>
     CostIs.bind (witnessPair508_cost _) fun pu =>
     CostIs.bind (toRns_cost pu.1) fun uR =>
     CostIs.bind (OptOther15.assertMulModEqRnsABC254_cost uR denUR op.2.2 pu.2) fun _ =>
     CostIs.bind (assertLtQ_cost pu.1) fun _ =>
     CostIs.bind (muxWord_cost isX0 _ x) fun denV =>
     CostIs.bind (witnessPair508_cost _) fun pv =>
     CostIs.bind (toRns_cost pv.1) fun vR =>
     CostIs.bind (OptOther15.assertMulModEqRnsAC254_cost vR denV uR pv.2) fun _ =>
     CostIs.bind (assertLtQ_cost pv.1) fun _ =>
     CostIs.pure _)
    (by
      have h1 : (toRnsCost 254).allocations = toRnsElab 254 := rfl
      have h2 : (OptSelector1.rnsModSubQConstQ1Cost).allocations = OptSelector1.rnsModSubQConstQ1Elab := rfl
      have h6 : (OptSelector1.modSubQDiscardBorrowConstLeftOneCost).allocations = 505 := rfl
      have h3 : rnsSubCost.allocations = rnsSubElab := rfl
      have h4 : (OptOther15.assertMulModEqRnsABC254Cost).allocations = OptOther15.assertMulModEqRnsABC254Elab := rfl
      have h5 : (OptOther15.assertMulModEqRnsAC254Cost).allocations = OptOther15.assertMulModEqRnsAC254Elab := rfl
      rw [count_eta_f (toRnsCost 254), count_eta_f OptSelector1.rnsModSubQConstQ1Cost,
        count_eta_f OptSelector1.modSubQDiscardBorrowConstLeftOneCost,
        count_eta_f rnsSubCost, count_eta_f (OptOther15.assertMulModEqRnsABC254Cost),
        count_eta_f (OptOther15.assertMulModEqRnsAC254Cost)]
      simp only [edToMontDiscardFirstCostA, edToMontDiscardFirstCostC, count_add_mk_f, Count.zero,
        h1, h2, h3, h4, h5, h6, muxRnsWidth, OptSelector1.modSubQDiscardBorrowConstLeftOneCost,
        OptSelector1.rnsModSubQConstQ1Elab,
        OptOther15.assertMulModEqRnsABC254Elab, OptOther15.assertMulModEqRnsAC254Elab,
        toRnsElab, rnsSubElab]
      congr 1 <;> omega)

theorem edToMontCircuitDiscardRnsFirst_elab (x y : Word 254) :
    ElabSpec (edToMontCircuitDiscardRnsFirst x y) edToMontDiscardFirstCostA :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab y) fun yR =>
     ElabSpec.bind (isEqWordFast_elab y _) fun isY1 =>
     ElabSpec.bind (isZeroWordFast_elab x) fun isX0 =>
     ElabSpec.bind (OptSelector1.modSubQDiscardBorrowConstLeftOne_elab y) fun om =>
     ElabSpec.bind (OptSelector1.rnsModSubQConstQ1_elab y yR) fun op =>
     ElabSpec.bind (rnsSub_elab (OptOther15.muxRnsConst3 om.2 isY1 ((q : ℤ) + 1) 2 1) yR) fun denUR =>
     ElabSpec.bind (muxWord_elab isY1 _ om.1) fun denU =>
     ElabSpec.bind (witnessPair508_elab _) fun pu =>
     ElabSpec.bind (toRns_elab pu.1) fun uR =>
     ElabSpec.bind (OptOther15.assertMulModEqRnsABC254_elab uR denUR op.2.2 pu.2) fun _ =>
     ElabSpec.bind (assertLtQ_elab pu.1) fun _ =>
     ElabSpec.bind (muxWord_elab isX0 _ x) fun denV =>
     ElabSpec.bind (witnessPair508_elab _) fun pv =>
     ElabSpec.bind (toRns_elab pv.1) fun vR =>
     ElabSpec.bind (OptOther15.assertMulModEqRnsAC254_elab vR denV uR pv.2) fun _ =>
     ElabSpec.bind (assertLtQ_elab pv.1) fun _ =>
     ElabSpec.pure _)
    (by
      simp only [edToMontDiscardFirstCostA, toRnsElab, OptSelector1.rnsModSubQConstQ1Elab,
        rnsSubElab, muxRnsWidth, OptOther15.assertMulModEqRnsABC254Elab,
        OptOther15.assertMulModEqRnsAC254Elab]; omega)

theorem edToMontCircuitDiscardRnsFirst_checked {aff : Prop} (x y : Word 254)
    (hx : aff → GF2Core.AffineW x) (hy : aff → GF2Core.AffineW y) :
    Checked aff (edToMontCircuitDiscardRnsFirst x y)
      (fun r => AffineM r.1 ∧ RnsAffine r.2.1 ∧ RnsAffine r.2.2) :=
  Checked.bind (toRns_checked hy) fun yR hyR =>
  Checked.bind (isEqWordFast_checked y _ hy (fun _ => affine_constWord 254 1)) fun isY1 hisY1 =>
  Checked.bind (isZeroWordFast_checked x hx) fun isX0 hisX0 =>
  Checked.bind (OptSelector1.modSubQDiscardBorrowConstLeftOne_checked y hy) fun om hom =>
  Checked.bind (OptSelector1.rnsModSubQConstQ1_checked y yR hy hyR) fun op hop =>
  Checked.bind (rnsSub_checked (a := OptOther15.muxRnsConst3 om.2 isY1 ((q : ℤ) + 1) 2 1) (b := yR)
    (fun h => OptOther15.muxRnsConst3_affine om.2 isY1 _ _ _ (hom h).2 (hisY1 h)) hyR) fun denUR hdenUR =>
  Checked.bind (muxWord_checked isY1 _ om.1 hisY1 (fun _ => affine_constWord 254 1) (fun h => (hom h).1)) fun denU hdenU =>
  Checked.bind (witnessPair508_checked _ (isIR_divModQIR508 op.1 denU)) fun pu hpu =>
  Checked.bind (toRns_checked (fun h => (hpu h).1)) fun uR huR =>
  Checked.bind (OptOther15.assertMulModEqRnsABC254_checked uR denUR op.2.2 pu.2
    huR hdenUR (fun h => (hop h).2.2) (fun h => (hpu h).2)) fun _ _ =>
  Checked.bind (assertLtQ_checked pu.1 (fun h => (hpu h).1)) fun _ _ =>
  Checked.bind (muxWord_checked isX0 _ x hisX0 (fun _ => affine_constWord 254 1) hx) fun denV hdenV =>
  Checked.bind (witnessPair508_checked _ (isIR_divModQIR508 pu.1 denV)) fun pv hpv =>
  Checked.bind (toRns_checked (fun h => (hpv h).1)) fun vR hvR =>
  Checked.bind (OptOther15.assertMulModEqRnsAC254_checked vR denV uR pv.2
    hvR hdenV huR (fun h => (hpv h).2)) fun _ _ =>
  Checked.bind (assertLtQ_checked pv.1 (fun h => (hpv h).1)) fun _ _ =>
  Checked.pure ((pu.1, pv.1, isY1), uR, vR) fun h =>
    ⟨⟨(hpu h).1, (hpv h).1, hisY1 h⟩, huR h, hvR h⟩

theorem edToMontCircuitDiscardRnsFirst_safe {m : ℕ} (x y : Word 254)
    (hx : ReadsW m x) (hy : ReadsW m y) :
    Safe m (edToMontCircuitDiscardRnsFirst x y)
      (fun k r => ReadsM k r.1 ∧ RnsReads k r.2.1 ∧ RnsReads k r.2.2) :=
  Safe.bind (toRns_safe hy) fun m0 hm0 yR hyR =>
  Safe.bind (isEqWordFast_safe y _ (readsW_mono hy (by omega)) (reads_constWord m0 254 1)) fun m1 hm1 isY1 hisY1 =>
  Safe.bind (isZeroWordFast_safe x (readsW_mono hx (le_trans hm0 hm1))) fun m2 hm2 isX0 hisX0 =>
  Safe.bind (OptSelector1.modSubQDiscardBorrowConstLeftOne_safe y
    (readsW_mono hy (by omega))) fun m3 hm3 om hom =>
  Safe.bind (OptSelector1.rnsModSubQConstQ1_safe y yR
    (readsW_mono hy (by omega)) (rnsReads_mono (by omega) hyR)) fun m4 hm4 op hop =>
  Safe.bind (rnsSub_safe (a := OptOther15.muxRnsConst3 om.2 isY1 ((q : ℤ) + 1) 2 1) (b := yR)
    (OptOther15.muxRnsConst3_reads om.2 isY1 ((q : ℤ) + 1) 2 1
      (hom.2.mono (by omega)) (hisY1.mono (by omega)))
    (rnsReads_mono (by omega) hyR)) fun m6 hm6 denUR hdenUR =>
  Safe.bind (muxWord_safe isY1 _ om.1 (hisY1.mono (by omega)) (reads_constWord m6 254 1)
    (readsW_mono hom.1 (by omega))) fun m7 hm7 denU hdenU =>
  Safe.bind (witnessPair508_safe (divModQIR508 op.1 denU) (fun _ hk _ _ hag =>
    eval_divModQIR508_congr op.1 denU
      (fun i hi => (hop.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hdenU i hi).mono (by omega) _ _ hag))) fun m9 hm9 pu hpu =>
  Safe.bind (toRns_safe hpu.1) fun m9a hm9a uR huR =>
  Safe.bind (OptOther15.assertMulModEqRnsABC254_safe uR denUR op.2.2 pu.2
    (rnsReads_mono (by omega) huR)
    (rnsReads_mono (by omega) hdenUR)
    (rnsReads_mono (by omega) hop.2.2)
    (readsW_mono hpu.2 hm9a)) fun m10 hm10 _ _ =>
  Safe.bind (assertLtQ_safe pu.1 (readsW_mono hpu.1 (by omega))) fun m11 hm11 _ _ =>
  Safe.bind (muxWord_safe isX0 _ x (hisX0.mono (by omega)) (reads_constWord m11 254 1)
    (readsW_mono hx (by omega))) fun m12 hm12 denV hdenV =>
  Safe.bind (witnessPair508_safe (divModQIR508 pu.1 denV) (fun _ hk _ _ hag =>
    eval_divModQIR508_congr pu.1 denV
      (fun i hi => (hpu.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hdenV i hi).mono (by omega) _ _ hag))) fun m13 hm13 pv hpv =>
  Safe.bind (toRns_safe hpv.1) fun m13a hm13a vR hvR =>
  Safe.bind (OptOther15.assertMulModEqRnsAC254_safe vR denV uR pv.2
    (rnsReads_mono (by omega) hvR)
    (readsW_mono hdenV (by omega))
    (rnsReads_mono (by omega) huR)
    (readsW_mono hpv.2 hm13a)) fun m14 hm14 _ _ =>
  Safe.bind (assertLtQ_safe pv.1 (readsW_mono hpv.1 (by omega))) fun m15 hm15 _ _ =>
  Safe.pure ((pu.1, pv.1, isY1), uR, vR) fun _ hk =>
    ⟨⟨readsW_mono hpu.1 (by omega), readsW_mono hpv.1 (by omega), hisY1.mono (by omega)⟩,
     rnsReads_mono (by omega) huR, rnsReads_mono (by omega) hvR⟩


end Solution.BabyJubJubScalarMulGF2.GF2MontComplete
