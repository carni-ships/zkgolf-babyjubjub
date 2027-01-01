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
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.DoubleYHint
import Solution.BabyJubJubScalarMulGF2.DeferredDoubleY
import Solution.BabyJubJubScalarMulGF2.FastRns
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TangentBase
import Solution.BabyJubJubScalarMulGF2.TangentFastSkip
import Solution.BabyJubJubScalarMulGF2.TangentPow2Shift
import Solution.BabyJubJubScalarMulGF2.TangentSelectiveProd
import Solution.BabyJubJubScalarMulGF2.TangentSquareSame
import Solution.BabyJubJubScalarMulGF2.TangentWindowFused
import Solution.BabyJubJubScalarMulGF2.TangentWindowMeta
import Solution.BabyJubJubScalarMulGF2.TangentWindowNZ
import Solution.BabyJubJubScalarMulGF2.TangentWindowOne

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.DeferredSelected
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.DeferredDoubleY
open Solution.BabyJubJubScalarMulGF2.Short
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

def doubleRetained (m : MontRnsWire) := do
  let u2R ← rnsSqrSkip 31 m.2.2.2.1
  let twoVR ← thinDoubleShift m.2.2.2.2
  let (lam, klam) ← witnessPair510 (weierDblLamIR m.1 m.2.1 0)
  let lamR ← toRns lam
  let klamR ← fastToRnsSkip31 klam
  let _ ← tangentWindowCheckedNZ1F (tangentHi34 lam).toList (tangentHi34 m.2.1).toList
    (tangentHi34 m.1).toList (tangentKHi klam).toList 34
  rnsAssertQuadLinNeg2CZeroP2SkipShift32C1 31 lamR twoVR klamR u2R m.2.2.2.1
    (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
  let (x3, x3R) ← OptTangent.doubleX3Same lam m.1 lamR m.2.2.2.1
  let y ← Solution.BabyJubJubScalarMulGF2.DeferredDoubleY.circuit lam m.1 x3 m.2.1 lamR m.2.2.2.1 x3R m.2.2.2.2
  pure ((x3,x3R), y)

def doubleRetainedCost : Count := rnsSqrSkipCost 31 + thinDoubleShiftCost + ⟨510,0⟩ + toRnsCost 254 + fastToRnsSkip31Cost 256 +
  tangentWindowCheckedNZ1FCostConst +
  rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Cost 31 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) +
  GF2BatchTileTree.HighWindow.highX3SameCost + Solution.BabyJubJubScalarMulGF2.DeferredDoubleY.cost

private theorem assocR (a b c : Count) : (a+b)+c = a+(b+c) := by cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem addZeroR (a : Count) : a + Count.zero = a := by cases a; rfl

private theorem tangentHi34_len (w : Word 254) : (tangentHi34 w).toList.length = 34 := by
  simp [tangentHi34]
private theorem tangentKHi_len (w : Word 256) : (tangentKHi w).toList.length = 36 := by
  simp [tangentKHi]
private theorem tangentBias_len : tangentPublicBias.toList.length = 42 := by
  simp [tangentPublicBias]

private theorem affineList_of_affineW' {n : ℕ} {w : Word n}
    (h : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW w) : AffineList w.toList := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact h i (by simpa using hi)

private theorem readsList_of_readsW' {n m : ℕ} {w : Word m} (h : ReadsW n w) : ReadsList n w.toList := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact h i (by simpa using hi)

private theorem readsW_mono' {m m' n : ℕ} {w : Word n} (h : ReadsW m w) (hm : m ≤ m') :
    ReadsW m' w := fun i hi => (h i hi).mono hm

private theorem tangentHi34_affine {w : Word 254}
    (h : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW w) :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (tangentHi34 w) :=
  affine_sliceWord h 220 34 (by omega)

private theorem tangentKHi_affine {w : Word 256}
    (h : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW w) :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (tangentKHi w) :=
  affine_sliceWord h 220 36 (by omega)

private theorem readsW_of_tangentHi34 {k : ℕ} {w : Word 254} (h : ReadsW k w) :
    ReadsW k (tangentHi34 w) := reads_sliceWord h 220 34 (by omega)

private theorem readsW_of_tangentKHi {k : ℕ} {w : Word 256} (h : ReadsW k w) :
    ReadsW k (tangentKHi w) := reads_sliceWord h 220 36 (by omega)

private theorem tangentPublicBias_affine :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW tangentPublicBias := by
  simpa [tangentPublicBias] using affine_constWord 42 4289518856646

private theorem tangentPublicBias_reads (k : ℕ) : ReadsW k tangentPublicBias := by
  simpa [tangentPublicBias] using ReadsW.constWord k 42 4289518856646

theorem doubleRetained_cost (m : MontRnsWire) : CostIs (doubleRetained m) doubleRetainedCost := by
  unfold doubleRetained
  refine costIs_eq
    (CostIs.bind (rnsSqrSkip_cost 31 m.2.2.2.1) fun u2R =>
     CostIs.bind (thinDoubleShift_cost m.2.2.2.2) fun twoVR =>
     CostIs.bind (witnessPair510_cost _) fun plam =>
     CostIs.bind (toRns_cost plam.1) fun lamR =>
     CostIs.bind (fastToRnsSkip31_cost plam.2) fun klamR =>
     CostIs.bind (costIs_eq (c₂ := tangentWindowCheckedNZ1FCostConst)
       (tangentWindowCheckedNZ1F_cost_generic _ _ _ _
         (tangentHi34_len plam.1) (tangentHi34_len m.2.1) (tangentHi34_len m.1)
         (tangentKHi_len plam.2))
       (tangentWindowCheckedNZ1FCost_shape _ _ _ _
         (tangentHi34_len plam.1) (tangentHi34_len m.2.1) (tangentHi34_len m.1)
         (tangentKHi_len plam.2))) fun _ =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Cost 31 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))))
       (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_cost 31 lamR twoVR klamR u2R m.2.2.2.1 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) rfl) fun _ =>
     CostIs.bind (OptTangent.doubleX3Same_cost plam.1 m.1 lamR m.2.2.2.1) fun px3 =>
     CostIs.bind (Solution.BabyJubJubScalarMulGF2.DeferredDoubleY.circuit_cost plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun y =>
     CostIs.pure (px3,y))
    (by simp only [doubleRetainedCost, assocR, addZeroR])

def doubleRetainedElab : ℕ := rnsSqrSkipElab 31 + thinDoubleShiftElab + 510 + toRnsElab 254 + fastToRnsSkip31Elab 256 +
  tangentWindowCheckedNZ1FCostConst.allocations +
  rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Elab 31 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) +
  GF2BatchTileTree.HighWindow.highX3SameElab + Solution.BabyJubJubScalarMulGF2.DeferredDoubleY.elabCount

theorem doubleRetained_elab (m : MontRnsWire) : ElabSpec (doubleRetained m) doubleRetainedElab := by
  unfold doubleRetained
  refine ElabSpec.eq
    (ElabSpec.bind (rnsSqrSkip_elab 31 m.2.2.2.1) fun u2R =>
     ElabSpec.bind (thinDoubleShift_elab m.2.2.2.2) fun twoVR =>
     ElabSpec.bind (witnessPair510_elab _) fun plam =>
     ElabSpec.bind (toRns_elab plam.1) fun lamR =>
     ElabSpec.bind (fastToRnsSkip31_elab plam.2) fun klamR =>
     ElabSpec.bind (tangentWindowCheckedNZ1F_elab _ _ _ _
       (tangentHi34_len plam.1) (tangentHi34_len m.2.1) (tangentHi34_len m.1)
       (tangentKHi_len plam.2)) fun _ =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Elab 31 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))))
       (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_elab 31 lamR twoVR klamR u2R m.2.2.2.1 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) rfl) fun _ =>
     ElabSpec.bind (OptTangent.doubleX3Same_elab plam.1 m.1 lamR m.2.2.2.1) fun px3 =>
     ElabSpec.bind (Solution.BabyJubJubScalarMulGF2.DeferredDoubleY.circuit_elab plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun _ =>
     ElabSpec.pure _)
    (by dsimp only [doubleRetainedElab]; omega)

theorem doubleRetained_checked {aff : Prop} (m : MontRnsWire) (hm : aff → AffineMR m) :
    Checked aff (doubleRetained m) (fun p => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW p.1.1 ∧ RnsAffine p.1.2 ∧ (aff → p.2.1.Affine) ∧ RnsAffine p.2.2) :=
  Checked.bind (rnsSqrSkip_checked (fun h => (hm h).2.2.2.1)) fun u2R hu2R =>
  Checked.bind (thinDoubleShift_checked (fun h => (hm h).2.2.2.2)) fun twoVR htwoVR =>
  Checked.bind (witnessPair510_checked _ (isIR_weierDblLamIR m.1 m.2.1 0)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (fastToRnsSkip31_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (tangentWindowCheckedNZ1F_checked _ _ _ _ 34
    (fun h => affineList_of_affineW' (tangentHi34_affine (hplam h).1))
    (fun h => affineList_of_affineW' (tangentHi34_affine (hm h).2.1))
    (fun h => affineList_of_affineW' (tangentHi34_affine (hm h).1))
    (fun h => affineList_of_affineW' (tangentKHi_affine (hplam h).2))) fun _ _ =>
  Checked.bind (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_checked 31 lamR twoVR klamR u2R m.2.2.2.1
    (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
    hlamR htwoVR hklamR hu2R (fun h => (hm h).2.2.2.1)) fun _ _ =>
  Checked.bind (OptTangent.doubleX3Same_checked plam.1 m.1 lamR m.2.2.2.1
    (fun h => (hplam h).1) (fun h => (hm h).1) hlamR (fun h => (hm h).2.2.2.1)) fun px3 hpx3 =>
  Checked.bind (Solution.BabyJubJubScalarMulGF2.DeferredDoubleY.circuit_checked plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    (fun h => (hplam h).1) (fun h => (hm h).1) (fun h => (hpx3 h).1) (fun h => (hm h).2.1)
    hlamR (fun h => (hm h).2.2.2.1) (fun h => (hpx3 h).2) (fun h => (hm h).2.2.2.2)) fun py3 hpy3 =>
  Checked.pure ((px3.1, px3.2), py3) fun h =>
    ⟨(hpx3 h).1, (hpx3 h).2, (hpy3 h).1, (hpy3 h).2⟩

theorem doubleRetained_safe {k : ℕ} (m : MontRnsWire) (hm : ReadsMR k m) :
    Safe k (doubleRetained m) (fun n p => ReadsW n p.1.1 ∧ RnsReads n p.1.2 ∧ p.2.1.Reads n ∧ RnsReads n p.2.2) := by
  refine Safe.bind (rnsSqrSkip_safe hm.2.2.2.1) fun m3 h3 u2R hu2R => ?_
  have hm3 := readsMR_mono hm h3
  refine Safe.bind (thinDoubleShift_safe hm3.2.2.2.2) fun m7 h7 twoVR htwoVR => ?_
  have hm7 := readsMR_mono hm3 h7
  have hu2_6 := rnsReads_mono h7 hu2R
  refine Safe.bind (witnessPair510_safe (weierDblLamIR m.1 m.2.1 0) (fun k' hk _ _ hag =>
    eval_weierDblLamIR_congr m.1 m.2.1 0
      (fun i hi => (hm7.1 i hi).mono hk _ _ hag)
      (fun i hi => (hm7.2.1 i hi).mono hk _ _ hag)
      ((Reads.const _ 0).mono hk _ _ hag))) fun m8 h8 plam hplam => ?_
  have hm8 := readsMR_mono hm7 h8
  have hden8 := rnsReads_mono h8 htwoVR
  refine Safe.bind (toRns_safe hplam.1) fun m9 h9 lamR hlamR => ?_
  have hm9 := readsMR_mono hm8 h9
  have hden9 := rnsReads_mono h9 hden8; have hplam9 := And.intro (readsW_mono hplam.1 h9) (readsW_mono hplam.2 h9)
  refine Safe.bind (fastToRnsSkip31_safe hplam9.2) fun m10 h10 klamR hklamR => ?_
  have hm10 := readsMR_mono hm9 h10
  have hden10 := rnsReads_mono h10 hden9; have hlamR10 := rnsReads_mono h10 hlamR
  have hplam10 := readsW_mono' hplam9.1 h10
  have hplam2_10 := readsW_mono' hplam9.2 h10
  have hu2_10 : RnsReads m10 u2R := rnsReads_mono (by omega) hu2_6
  have hwin : Safe m10 (tangentWindowCheckedNZ1F (tangentHi34 plam.1).toList (tangentHi34 m.2.1).toList
      (tangentHi34 m.1).toList (tangentKHi plam.2).toList 34)
      (fun n out => ReadsList n out.1 ∧ ReadsList n out.2) :=
    tangentWindowCheckedNZ1F_safe _ _ _ _ 34
      (readsList_of_readsW' (readsW_of_tangentHi34 hplam10))
      (readsList_of_readsW' (readsW_of_tangentHi34 hm10.2.1))
      (readsList_of_readsW' (readsW_of_tangentHi34 hm10.1))
      (readsList_of_readsW' (readsW_of_tangentKHi hplam2_10))
  refine Safe.bind hwin fun m11 h11 _ _ => ?_
  have hm12 := readsMR_mono hm10 h11
  have hlamR12 := rnsReads_mono h11 hlamR10; have hplam12 := readsW_mono hplam10 h11
  have hu2_12 := rnsReads_mono h11 hu2_10
  refine Safe.bind (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_safe 31 lamR twoVR klamR u2R m.2.2.2.1
    (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
    hlamR12 (rnsReads_mono h11 hden10) (rnsReads_mono h11 hklamR) hu2_12 hm12.2.2.2.1) fun m13 h13 _ _ => ?_
  have hm13 := readsMR_mono hm12 h13
  have hlamR13 := rnsReads_mono h13 hlamR12; have hplam13 := readsW_mono hplam12 h13
  refine Safe.bind (OptTangent.doubleX3Same_safe plam.1 m.1 lamR m.2.2.2.1
    hplam13 hm13.1 hlamR13 hm13.2.2.2.1) fun m14 h14 px3 hpx3 => ?_
  have hm14 := readsMR_mono hm13 h14
  have hlamR14 := rnsReads_mono h14 hlamR13; have hplam14 := readsW_mono hplam13 h14
  refine Safe.bind (Solution.BabyJubJubScalarMulGF2.DeferredDoubleY.circuit_safe plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hplam14 hm14.1 hpx3.1 hm14.2.1 hlamR14 hm14.2.2.2.1 hpx3.2 hm14.2.2.2.2) fun m15 h15 py3 hpy3 => ?_
  exact Safe.pure ((px3.1, px3.2), py3) fun _ hk =>
    ⟨readsW_mono hpx3.1 (le_trans h15 hk), rnsReads_mono (le_trans h15 hk) hpx3.2,
     hpy3.1.mono hk, rnsReads_mono hk hpy3.2⟩

end GF2BatchTileTree.HighWindow
