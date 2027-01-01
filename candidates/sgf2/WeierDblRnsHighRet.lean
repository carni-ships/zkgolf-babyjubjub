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
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.RetAux18
import Solution.BabyJubJubScalarMulGF2.TangentWindowFused

namespace OptOther18

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open GF2BatchTileTree.HighWindow

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024

/-! ## Selective retained tangent doubling circuit -/

def weierDblRnsHighRet (m : MontRnsWire) : Circuit K MontRnsWire := do
  let isV0 ← isZeroWordFast m.2.1
  let outInf ← orGate m.2.2.1 isV0
  let u2R ← rnsSqrSkip 31 m.2.2.2.1
  let twoVR ← thinDouble m.2.2.2.2
  let denR ← maskRns isV0 twoVR
  let (lam, klam) ← witnessPair510 (weierDblLamIR m.1 m.2.1 isV0)
  let lamR ← toRns lam
  let klamR ← fastToRnsSkip31 klam
  let _ ← tangentWindowCheckedNZ1F (tangentHi34 lam).toList (tangentHi34 m.2.1).toList
    (tangentHi34 m.1).toList (tangentKHi klam).toList 34
  rnsAssertQuadLinNeg2CZeroP2SkipC1 31 32 (by decide) (by simp [pow2W])
    lamR denR klamR u2R m.2.2.2.1 (slopeD * q)
    ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
  let (x3, x3R) ← OptTangent.doubleX3Same lam m.1 lamR m.2.2.2.1
  let _ ← assertLtQ x3
  let (y3, y3R) ← montY3StepRnsSubRet lam m.1 x3 m.2.1 lamR m.2.2.2.1 x3R m.2.2.2.2
  pure (x3, y3, outInf, x3R, y3R)

def weierDblRnsHighRetCost : Count :=
  ⟨253, 253⟩ + ⟨1, 1⟩ +
  rnsSqrSkipCost 31 +
  thinDoubleCost + ⟨maskRnsWidth, maskRnsWidth⟩ +
  ⟨510, 0⟩ + toRnsCost 254 + fastToRnsSkip31Cost 256 +
  tangentWindowCheckedNZ1FCostConst +
  rnsAssertQuadLinNeg2CZeroP2SkipC1Cost 31 32 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) +
  GF2BatchTileTree.HighWindow.highX3SameCost + ⟨253, 254⟩ +
  montY3StepRnsSubRetCost

def weierDblRnsHighRetElab : ℕ :=
  253 + 1 +
  rnsSqrSkipElab 31 +
  thinDoubleElab + maskRnsWidth +
  510 + toRnsElab 254 + fastToRnsSkip31Elab 256 +
  tangentWindowCheckedNZ1FCostConst.allocations +
  rnsAssertQuadLinNeg2CZeroP2SkipC1Elab 31 32 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) +
  GF2BatchTileTree.HighWindow.highX3SameElab + 253 +
  montY3StepRnsSubRetElab

theorem weierDblRnsHighRetCost_alloc : weierDblRnsHighRetCost.allocations = weierDblRnsHighRetElab := by rfl

theorem weierDblRnsHighRet_cost (m : MontRnsWire) :
    CostIs (weierDblRnsHighRet m) weierDblRnsHighRetCost :=
  costIs_eq
    (CostIs.bind (isZeroWordFast_cost m.2.1) fun isV0 =>
     CostIs.bind (orGate_cost m.2.2.1 isV0) fun outInf =>
     CostIs.bind (rnsSqrSkip_cost 31 m.2.2.2.1) fun u2R =>
     CostIs.bind (thinDouble_cost m.2.2.2.2) fun twoVR =>
     CostIs.bind (maskRns_cost isV0 twoVR) fun denR =>
     CostIs.bind (witnessPair510_cost _) fun plam =>
     CostIs.bind (toRns_cost plam.1) fun lamR =>
     CostIs.bind (fastToRnsSkip31_cost plam.2) fun klamR =>
     CostIs.bind (costIs_eq (c₂ := tangentWindowCheckedNZ1FCostConst)
       (tangentWindowCheckedNZ1F_cost_generic _ _ _ _
         (tangentHi34_len' plam.1) (tangentHi34_len' m.2.1) (tangentHi34_len' m.1)
         (tangentKHi_len' plam.2))
       (tangentWindowCheckedNZ1FCost_shape _ _ _ _
         (tangentHi34_len' plam.1) (tangentHi34_len' m.2.1) (tangentHi34_len' m.1)
         (tangentKHi_len' plam.2))) fun _ =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinNeg2CZeroP2SkipC1Cost 31 32 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))))
       (rnsAssertQuadLinNeg2CZeroP2SkipC1_cost (skip := 31) (pw := 32) (by decide) (by simp [pow2W])
         lamR denR klamR u2R m.2.2.2.1 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) rfl) fun _ =>
     CostIs.bind (OptTangent.doubleX3Same_cost plam.1 m.1 lamR m.2.2.2.1) fun px3 =>
     CostIs.bind (assertLtQ_cost px3.1) fun _ =>
     CostIs.bind (montY3StepRnsSubRet_cost plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun _ =>
     CostIs.pure _)
    (by
      dsimp only [weierDblRnsHighRetCost]
      rw [count_eta (rnsSqrSkipCost 31), count_eta thinDoubleCost,
        count_eta (toRnsCost 254), count_eta (fastToRnsSkip31Cost 256),
        count_eta tangentWindowCheckedNZ1FCostConst,
        count_eta (rnsAssertQuadLinNeg2CZeroP2SkipC1Cost 31 32 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))),
        count_eta GF2BatchTileTree.HighWindow.highX3SameCost,
        count_eta montY3StepRnsSubRetCost]
      simp only [count_add_assoc, count_add_zero])

theorem weierDblRnsHighRet_elab (m : MontRnsWire) :
    ElabSpec (weierDblRnsHighRet m) weierDblRnsHighRetElab :=
  ElabSpec.eq
    (ElabSpec.bind (isZeroWordFast_elab m.2.1) fun isV0 =>
     ElabSpec.bind (orGate_elab m.2.2.1 isV0) fun outInf =>
     ElabSpec.bind (rnsSqrSkip_elab 31 m.2.2.2.1) fun u2R =>
     ElabSpec.bind (thinDouble_elab m.2.2.2.2) fun twoVR =>
     ElabSpec.bind (maskRns_elab isV0 twoVR) fun denR =>
     ElabSpec.bind (witnessPair510_elab _) fun plam =>
     ElabSpec.bind (toRns_elab plam.1) fun lamR =>
     ElabSpec.bind (fastToRnsSkip31_elab plam.2) fun klamR =>
     ElabSpec.bind (tangentWindowCheckedNZ1F_elab _ _ _ _
       (tangentHi34_len' plam.1) (tangentHi34_len' m.2.1) (tangentHi34_len' m.1)
       (tangentKHi_len' plam.2)) fun _ =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinNeg2CZeroP2SkipC1Elab 31 32 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))))
       (rnsAssertQuadLinNeg2CZeroP2SkipC1_elab (skip := 31) (pw := 32) (by decide) (by simp [pow2W])
         lamR denR klamR u2R m.2.2.2.1 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) rfl) fun _ =>
     ElabSpec.bind (OptTangent.doubleX3Same_elab plam.1 m.1 lamR m.2.2.2.1) fun px3 =>
     ElabSpec.bind (assertLtQ_elab px3.1) fun _ =>
     ElabSpec.bind (montY3StepRnsSubRet_elab plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2) fun _ =>
     ElabSpec.pure _)
    (by dsimp only [weierDblRnsHighRetElab]; omega)

theorem weierDblRnsHighRet_checked {aff : Prop} (m : MontRnsWire) (hm : aff → AffineMR m) :
    Checked aff (weierDblRnsHighRet m) AffineMR :=
  Checked.bind (isZeroWordFast_checked m.2.1 (fun h => (hm h).2.1)) fun isV0 hisV0 =>
  Checked.bind (orGate_checked m.2.2.1 isV0 (fun h => (hm h).2.2.1) hisV0) fun outInf houtInf =>
  Checked.bind (rnsSqrSkip_checked (fun h => (hm h).2.2.2.1)) fun u2R hu2R =>
  Checked.bind (thinDouble_checked (fun h => (hm h).2.2.2.2)) fun twoVR htwoVR =>
  Checked.bind (maskRns_checked isV0 twoVR hisV0 htwoVR) fun denR hdenR =>
  Checked.bind (witnessPair510_checked _ (isIR_weierDblLamIR m.1 m.2.1 isV0)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (fastToRnsSkip31_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (tangentWindowCheckedNZ1F_checked _ _ _ _ 34
    (fun h => affineList_of_affineW'' (tangentHi34_affine' (hplam h).1))
    (fun h => affineList_of_affineW'' (tangentHi34_affine' (hm h).2.1))
    (fun h => affineList_of_affineW'' (tangentHi34_affine' (hm h).1))
    (fun h => affineList_of_affineW'' (tangentKHi_affine' (hplam h).2))) fun _ _ =>
  Checked.bind (rnsAssertQuadLinNeg2CZeroP2SkipC1_checked (skip := 31) (pw := 32) (by decide) (by simp [pow2W])
    lamR denR klamR u2R m.2.2.2.1 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
    hlamR hdenR hklamR hu2R (fun h => (hm h).2.2.2.1)) fun _ _ =>
  Checked.bind (OptTangent.doubleX3Same_checked plam.1 m.1 lamR m.2.2.2.1
    (fun h => (hplam h).1) (fun h => (hm h).1) hlamR (fun h => (hm h).2.2.2.1)) fun px3 hpx3 =>
  Checked.bind (assertLtQ_checked px3.1 (fun h => (hpx3 h).1)) fun _ _ =>
  Checked.bind (montY3StepRnsSubRet_checked plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hlamR (fun h => (hm h).2.2.2.1) (fun h => (hpx3 h).2) (fun h => (hm h).2.2.2.2)) fun py3 hpy3 =>
  Checked.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun h =>
    ⟨(hpx3 h).1, (hpy3 h).1, houtInf h, (hpx3 h).2, (hpy3 h).2⟩

theorem weierDblRnsHighRet_safe {k : ℕ} (m : MontRnsWire) (hm : ReadsMR k m) :
    Safe k (weierDblRnsHighRet m) ReadsMR := by
  refine Safe.bind (isZeroWordFast_safe m.2.1 hm.2.1) fun m1 h1 isV0 hisV0 => ?_
  have hm1 := readsMR_mono hm h1
  refine Safe.bind (orGate_safe m.2.2.1 isV0 hm1.2.2.1 hisV0) fun m2 h2 outInf houtInf => ?_
  have hm2 := readsMR_mono hm1 h2
  refine Safe.bind (rnsSqrSkip_safe hm2.2.2.2.1) fun m3 h3 u2R hu2R => ?_
  have hm3 := readsMR_mono hm2 h3; have hout3 := houtInf.mono h3
  refine Safe.bind (thinDouble_safe hm3.2.2.2.2) fun m6 h6 twoVR htwoVR => ?_
  have hm6 := readsMR_mono hm3 h6; have hout6 := hout3.mono h6
  have hzero6 := hisV0.mono (le_trans h2 (le_trans h3 h6))
  have hu2_6 := rnsReads_mono h6 hu2R
  refine Safe.bind (maskRns_safe isV0 twoVR hzero6 htwoVR) fun m7 h7 denR hdenR => ?_
  have hm7 := readsMR_mono hm6 h7; have hout7 := hout6.mono h7
  refine Safe.bind (witnessPair510_safe (weierDblLamIR m.1 m.2.1 isV0) (fun k' hk _ _ hag =>
    eval_weierDblLamIR_congr m.1 m.2.1 isV0
      (fun i hi => (hm7.1 i hi).mono hk _ _ hag)
      (fun i hi => (hm7.2.1 i hi).mono hk _ _ hag)
      ((hzero6.mono h7).mono hk _ _ hag))) fun m8 h8 plam hplam => ?_
  have hm8 := readsMR_mono hm7 h8; have hout8 := hout7.mono h8
  have hden8 := rnsReads_mono h8 hdenR
  refine Safe.bind (toRns_safe hplam.1) fun m9 h9 lamR hlamR => ?_
  have hm9 := readsMR_mono hm8 h9; have hout9 := hout8.mono h9
  have hden9 := rnsReads_mono h9 hden8; have hplam9 := And.intro (readsW_mono hplam.1 h9) (readsW_mono hplam.2 h9)
  refine Safe.bind (fastToRnsSkip31_safe hplam9.2) fun m10 h10 klamR hklamR => ?_
  have hm10 := readsMR_mono hm9 h10; have hout10 := hout9.mono h10
  have hden10 := rnsReads_mono h10 hden9; have hlamR10 := rnsReads_mono h10 hlamR
  have hplam10 := readsW_mono hplam9.1 h10
  have hplam2_10 := readsW_mono hplam9.2 h10
  have hu2_10 : RnsReads m10 u2R := rnsReads_mono (by omega) hu2_6
  have hwin : Safe m10 (tangentWindowCheckedNZ1F (tangentHi34 plam.1).toList (tangentHi34 m.2.1).toList
      (tangentHi34 m.1).toList (tangentKHi plam.2).toList 34)
      (fun n out => ReadsList n out.1 ∧ ReadsList n out.2) :=
    tangentWindowCheckedNZ1F_safe _ _ _ _ 34
      (readsList_of_readsW'' (readsW_of_tangentHi34' hplam10))
      (readsList_of_readsW'' (readsW_of_tangentHi34' hm10.2.1))
      (readsList_of_readsW'' (readsW_of_tangentHi34' hm10.1))
      (readsList_of_readsW'' (readsW_of_tangentKHi' hplam2_10))
  refine Safe.bind hwin fun m11 h11 _ _ => ?_
  have hm12 := readsMR_mono hm10 h11
  have hout12 := hout10.mono h11
  have hlamR12 := rnsReads_mono h11 hlamR10; have hplam12 := readsW_mono hplam10 h11
  have hu2_12 := rnsReads_mono h11 hu2_10
  refine Safe.bind (rnsAssertQuadLinNeg2CZeroP2SkipC1_safe (skip := 31) (pw := 32) (by decide) (by simp [pow2W])
    lamR denR klamR u2R m.2.2.2.1 (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
    hlamR12 (rnsReads_mono h11 hden10) (rnsReads_mono h11 hklamR) hu2_12 hm12.2.2.2.1) fun m13 h13 _ _ => ?_
  have hm13 := readsMR_mono hm12 h13
  have hout13 := hout12.mono h13
  have hlamR13 := rnsReads_mono h13 hlamR12; have hplam13 := readsW_mono hplam12 h13
  refine Safe.bind (OptTangent.doubleX3Same_safe plam.1 m.1 lamR m.2.2.2.1
    hplam13 hm13.1 hlamR13 hm13.2.2.2.1) fun m14 h14 px3 hpx3 => ?_
  have hm14 := readsMR_mono hm13 h14
  have hout14 := hout13.mono h14
  have hlamR14 := rnsReads_mono h14 hlamR13; have hplam14 := readsW_mono hplam13 h14
  refine Safe.bind (assertLtQ_safe px3.1 hpx3.1) fun m15 h15 _ _ => ?_
  have hm15 := readsMR_mono hm14 h15
  have hout15 := hout14.mono h15
  have hlamR15 := rnsReads_mono h15 hlamR14; have hplam15 := readsW_mono hplam14 h15
  have hpx3_1 := readsW_mono hpx3.1 h15; have hpx3_2 := rnsReads_mono h15 hpx3.2
  refine Safe.bind (montY3StepRnsSubRet_safe plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
    hplam15 hm15.1 hpx3_1 hm15.2.1 hlamR15 hm15.2.2.2.1 hpx3_2 hm15.2.2.2.2) fun m16 h16 py3 hpy3 => ?_
  exact Safe.pure (px3.1, py3.1, outInf, px3.2, py3.2) fun _ hk =>
    ⟨readsW_mono hpx3_1 (le_trans h16 hk), readsW_mono hpy3.1 hk,
     hout15.mono (le_trans h16 hk),
     rnsReads_mono (le_trans h16 hk) hpx3_2, rnsReads_mono hk hpy3.2⟩

private theorem weierDblRnsHighRet_sound_core (env : Environment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P)
    (hvq : wordVal env m.2.1 < q)
    (hrep : WeierRepValid P (montRepOfEnv env (m.1, m.2.1, m.2.2.1)))
    (huR : RnsRepresents env m.2.2.2.1 (wordVal env m.1))
    (hvR : RnsRepresents env m.2.2.2.2 (wordVal env m.2.1)) :
    soundJudge env (weierDblRnsHighRet m) (fun r => WeierRnsWireValid env (add P P) r) :=
  soundJudge.bind (isZeroWordFast_sound env m.2.1) fun isV0 hisV0 =>
  soundJudge.bind (orGate_sound env m.2.2.1 isV0) fun outInf houtInf =>
  soundJudge.bind (rnsSqrSkip_sound env (skip := 31) huR) fun u2R hu2R =>
  soundJudge.bind (thinDouble_sound env hvR) fun twoVR htwoVR =>
  soundJudge.bind (maskRns_sound env isV0 twoVR htwoVR (by intro hz; rw [hisV0.mp hz]; simp)) fun denR hdenR =>
  soundJudge.bind (witnessPair510_sound env _) fun plam _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 plam.1) fun lamR hlamR =>
  soundJudge.bind (fastToRnsSkip31_sound env pow2W_le_256 plam.2) fun klamR hklamR =>
  soundJudge.bind (tangentWindowCheckedNZ1F_sound_word env plam.1 m.2.1 m.1 plam.2) fun _ hj => by
    have hden_eq : RnsRepresents env denR
        ((slopeD : ℤ) * (if isV0.eval env = 1 then (1 : ℤ) else 2 * (wordVal env m.2.1 : ℤ))) := by
      simpa only [mul_ite, mul_one, mul_assoc] using hdenR
    have hqSkip : RnsQuadRepresentsSkip 31 env (.mul lamR denR)
        ((slopeD : ℤ) * ((wordVal env plam.1 : ℤ) *
          (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)))) :=
      ⟨(wordVal env plam.1 : ℤ),
       (slopeD : ℤ) * (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)),
       rnsRepresents_skip 31 env hlamR, rnsRepresents_skip 31 env hden_eq, by ring⟩
    have hlamSkip : RnsRepresentsSkip 31 env lamR (wordVal env plam.1 : ℤ) :=
      rnsRepresents_skip 31 env hlamR
    have hdenSkip : RnsRepresentsSkip 31 env denR
        ((slopeD : ℤ) * (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ))) :=
      rnsRepresents_skip 31 env hden_eq
    have huRSkip : RnsRepresentsSkip 31 env m.2.2.2.1 (wordVal env m.1 : ℤ) :=
      rnsRepresents_skip 31 env huR
    refine soundJudge.bind (rnsAssertQuadLinNeg2CZeroP2SkipC1_sound env (skip := 31) (pw := 32)
      (by decide) (by simp [pow2W]) lamR denR klamR u2R m.2.2.2.1
      (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
      (wordVal env plam.1 : ℤ)
      ((slopeD : ℤ) * (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)))
      (wordVal env plam.2 : ℤ)
      ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ))
      (wordVal env m.1 : ℤ)
      hlamSkip hdenSkip hklamR hu2R huRSkip) fun _ hdiv => ?_
    have hdivR : ∀ m' ∈ retainedModList, (m' : ℤ) ∣
        ((slopeD : ℤ) * ((wordVal env plam.1 : ℤ) *
            (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)))) -
          ((slopeD * q : ℕ) : ℤ) * (wordVal env plam.2 : ℤ) -
          ((slopeD * 3 : ℕ) : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) -
          ((slopeD * 0 : ℕ) : ℤ) * (wordVal env m.1 : ℤ) +
          ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) := by
      intro m' hm'
      have hm'' : m' ∈ (2^32 :: (pairModListSkip 31 pairWs ++ fermModList fermWs)) := by
        rw [← retainedModList_eq_skip]; exact hm'
      have hexpr : ((slopeD : ℤ) * ((wordVal env plam.1 : ℤ) *
            (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)))) -
          ((slopeD * q : ℕ) : ℤ) * (wordVal env plam.2 : ℤ) -
          ((slopeD * 3 : ℕ) : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) -
          ((slopeD * 0 : ℕ) : ℤ) * (wordVal env m.1 : ℤ) +
          ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) =
          (wordVal env plam.1 : ℤ) *
            ((slopeD : ℤ) * (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ))) -
          ((slopeD * q : ℕ) : ℤ) * (wordVal env plam.2 : ℤ) -
          ((slopeD * 3 : ℕ) : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) +
          ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) := by
        push_cast; ring
      rw [hexpr]
      exact hdiv m' hm''
    have hz_assert : (wordVal env plam.1 : ℤ) *
        (if isV0.eval env = 1 then (1 : ℤ) else 2 * (wordVal env m.2.1 : ℤ)) -
        3 * (wordVal env m.1 : ℤ)^2 - (q : ℤ) * (wordVal env plam.2 : ℤ) +
        ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0 :=
      sound_skip_arith env isV0 plam.1 m.2.1 m.1 plam.2 hisV0 hj hdivR
    have hmul_eq : ((wordVal env plam.1 : ℤ) *
        ((if isV0.eval env = 1 then (1 : ℕ) else 2 * wordVal env m.2.1 : ℕ) : ℤ)) =
        (wordVal env plam.1 : ℤ) *
          (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env m.2.1 : ℤ)) := by
      split_ifs <;> push_cast <;> rfl
    have heqLam' : (wordVal env plam.1 : ℤ) *
        ((if isV0.eval env = 1 then (1 : ℕ) else 2 * wordVal env m.2.1 : ℕ) : ℤ) -
        (3 : ℤ) * ((wordVal env m.1 : ℤ) * (wordVal env m.1 : ℤ)) -
        (q : ℤ) * (wordVal env plam.2 : ℤ) + ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0 := by
      have h := hz_assert
      rw [pow_two] at h
      rw [← hmul_eq] at h
      exact h
    have hlam_fq := weier_dblLam_fq_of_Z' (lam := wordVal env plam.1)
      (den := if isV0.eval env = 1 then 1 else 2 * wordVal env m.2.1)
      (u := wordVal env m.1) (klam := wordVal env plam.2) heqLam'
    refine soundJudge.bind (OptTangent.doubleX3Same_sound env plam.1 m.1 lamR m.2.2.2.1 hlamR huR) fun px3 ⟨hx3eq, hx3R⟩ => ?_
    refine soundJudge.bind (assertLtQ_sound env px3.1) fun _ hx3lt => ?_
    refine soundJudge.bind (montY3StepRnsSubRet_sound env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2 hlamR huR hx3R hvR) fun py3 ⟨hy3lt, hy3eq, hy3R⟩ => ?_
    refine soundJudge.pure (px3.1, py3.1, outInf, px3.2, py3.2) ⟨hx3lt, hy3lt, ?_, hx3R, hy3R⟩
    set mr := montRepOfEnv env (m.1, m.2.1, m.2.2.1)
    have hout_iff : outInf.eval env = 1 ↔ (mr.isInf = true ∨ mr.v = 0) := by
      rw [houtInf, hisV0]; unfold mr montRepOfEnv
      simp only [decide_eq_true_eq, zmod_eq_zero_iff_nat' hvq]
    have hzero_iff : isV0.eval env = 1 ↔ mr.v = 0 := by
      rw [hisV0]; unfold mr montRepOfEnv
      simp only [zmod_eq_zero_iff_nat' hvq]
    have hlam_eq : (if mr.v = 0 then (1 : Fq) else 2 * mr.v) * (wordVal env plam.1 : Fq) =
        3 * mr.u ^ 2 + aW := by
      have hmu : (wordVal env m.1 : Fq) = mr.u := rfl
      have hmv : (wordVal env m.2.1 : Fq) = mr.v := rfl
      rw [hmu] at hlam_fq
      by_cases hi : mr.v = 0
      · have he := hzero_iff.mpr hi
        rw [if_pos hi]; rw [if_pos he, Nat.cast_one] at hlam_fq; exact hlam_fq
      · have he : isV0.eval env ≠ 1 := fun h => hi (hzero_iff.mp h)
        rw [if_neg hi]; rw [if_neg he, Nat.cast_mul, Nat.cast_ofNat, hmv] at hlam_fq; exact hlam_fq
    have hu3_eq : (wordVal env px3.1 : Fq) = (wordVal env plam.1 : Fq) ^ 2 - 2 * mr.u := by
      have hmu : (wordVal env m.1 : Fq) = mr.u := rfl
      rw [hx3eq, hmu]; ring
    have hv3_eq : (wordVal env py3.1 : Fq) = (wordVal env plam.1 : Fq) * (mr.u - (wordVal env px3.1 : Fq)) - mr.v := hy3eq
    have hspec := weierDblGuard_spec' hP hrep hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env ≠ 1 := fun h => hi (hout_iff.mp h)
        simp [hi, hne]
    unfold montRepOfEnv
    rw [hdec]; exact hspec

theorem weierDblRnsHighRet_sound (env : Environment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : WeierRnsWireValid env P m) :
    soundJudge env (weierDblRnsHighRet m) (fun r => WeierRnsWireValid env (add P P) r) :=
  weierDblRnsHighRet_sound_core env P m hP hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2

theorem weierDblRnsHighRet_sound_of_noLtX (env : Environment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : WeierRnsWireValidNoLtX env P m) :
    soundJudge env (weierDblRnsHighRet m) (fun r => WeierRnsWireValid env (add P P) r) :=
  weierDblRnsHighRet_sound_core env P m hP hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2

theorem weierDblRnsHighRet_complete (env : ProverEnvironment K) (P : Point) (m : MontRnsWire)
    (hP : OnCurve P) (hm : WeierRnsWireValid env.toEnvironment P m) :
    completeJudge env (weierDblRnsHighRet m) (fun r => WeierRnsWireValid env.toEnvironment (add P P) r) :=
  completeJudge.bind (isZeroWordFast_complete env m.2.1) fun isV0 hisV0 =>
  completeJudge.bind (orGate_complete env m.2.2.1 isV0) fun outInf houtInf =>
  completeJudge.bind (rnsSqrSkip_complete env (skip := 31) hm.2.2.2.1) fun u2R hu2R =>
  completeJudge.bind (thinDouble_complete env hm.2.2.2.2) fun twoVR htwoVR =>
  completeJudge.bind (maskRns_complete env isV0 twoVR htwoVR (by intro hz; rw [hisV0.mp hz]; simp)) fun denR hdenR => by
    have hv_ne : (isV0.eval env.toEnvironment).val = 0 → wordVal env.toEnvironment m.2.1 ≠ 0 := by
      intro h0 hv0
      have h1 : isV0.eval env.toEnvironment = 1 := hisV0.mpr hv0
      rw [h1] at h0; exact (by decide : ZMod.val (1 : K) ≠ 0) h0
    have hspec := weierDblLamRaw_spec hm.1 hm.2.1 hv_ne
    have heval := eval_weierDblLamIR m.1 m.2.1 isV0 env
    unfold weierDblLamValue at heval
    rcases hraw : weierDblLamRaw (wordVal env.toEnvironment m.1) (wordVal env.toEnvironment m.2.1)
      (isV0.eval env.toEnvironment).val with ⟨vlam, vklam⟩
    rw [hraw] at hspec heval
    dsimp only at hspec heval
    refine completeJudge.bind (witnessPair510_complete env _
      (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun plam hplam => ?_
    have hlamLt : wordVal env.toEnvironment plam.1 < q := by rw [hplam.1]; exact hspec.1
    refine completeJudge.bind (toRns_complete env pow2W_le_254 plam.1) fun lamR hlamR => ?_
    refine completeJudge.bind (fastToRnsSkip31_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
    have hden_eq_Z : (if isV0.eval env.toEnvironment = 1 then (1 : ℤ)
        else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) =
        ((if (isV0.eval env.toEnvironment).val = 0 then 2 * wordVal env.toEnvironment m.2.1 else 1 : ℕ) : ℤ) := by
      rcases f2_cases (isV0.eval env.toEnvironment) with h0 | h1
      · have hne : isV0.eval env.toEnvironment ≠ 1 := by rw [h0]; decide
        have hv0 : (isV0.eval env.toEnvironment).val = 0 := by rw [h0]; decide
        rw [if_neg hne, if_pos hv0]; push_cast; rfl
      · have hv1 : (isV0.eval env.toEnvironment).val ≠ 0 := by rw [h1]; decide
        rw [if_pos h1, if_neg hv1]; rfl
    have heqZ : (wordVal env.toEnvironment plam.1 : ℤ) *
        (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) -
        (q : ℤ) * (wordVal env.toEnvironment plam.2 : ℤ) -
        (3 : ℤ) * ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ)) +
        ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0 := by
      rw [hden_eq_Z]
      have hnat := hspec.2.2
      rw [← hplam.1, ← hplam.2] at hnat
      have h0 := nat_weier_dbl_lam_to_int' hnat
      exact h0
    have hden_eq : RnsRepresents env.toEnvironment denR
        ((slopeD : ℤ) * (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else 2 * (wordVal env.toEnvironment m.2.1 : ℤ))) := by
      simpa only [mul_ite, mul_one, mul_assoc] using hdenR
    refine completeJudge.bind (tangentWindowCheckedNZ1F_complete_masked env plam.1 m.2.1 m.1 plam.2 isV0 hisV0 heqZ) fun _ _ => ?_
    refine completeJudge.bind (rnsAssertQuadLinNeg2CZeroP2SkipC1_complete env (skip := 31) (pw := 32)
      (by decide) (by simp [pow2W]) lamR denR klamR u2R m.2.2.2.1
      (slopeD * q) ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))
      (wordVal env.toEnvironment plam.1 : ℤ)
      ((slopeD : ℤ) * (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)))
      (wordVal env.toEnvironment plam.2 : ℤ)
      ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ))
      (wordVal env.toEnvironment m.1 : ℤ)
      (rnsRepresents_skip 31 env.toEnvironment hlamR)
      (rnsRepresents_skip 31 env.toEnvironment hden_eq)
      hklamR hu2R (rnsRepresents_skip 31 env.toEnvironment hm.2.2.2.1)
      (by
        have hEq : ((wordVal env.toEnvironment plam.1 : ℤ) *
            ((slopeD : ℤ) * (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)))) -
            ((slopeD * q : ℕ) : ℤ) * (wordVal env.toEnvironment plam.2 : ℤ) -
            ((slopeD * 3 : ℕ) : ℤ) * ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ)) +
            ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) = (slopeD : ℤ) *
            ((wordVal env.toEnvironment plam.1 : ℤ) *
              (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment m.2.1 : ℤ)) -
             (q : ℤ) * (wordVal env.toEnvironment plam.2 : ℤ) -
             (3 : ℤ) * ((wordVal env.toEnvironment m.1 : ℤ) * (wordVal env.toEnvironment m.1 : ℤ)) +
             ((dblBiasQ : ℤ) - (aW_nat : ℤ))) := by push_cast; ring
        rw [hEq, heqZ, mul_zero])) fun _ _ => ?_
    refine completeJudge.bind (OptTangent.doubleX3Same_complete env plam.1 m.1 lamR m.2.2.2.1
      hlamLt hm.1 hlamR hm.2.2.2.1) fun px3 ⟨hx3lt, hx3eq, hx3R⟩ => ?_
    refine completeJudge.bind (assertLtQ_complete env px3.1 hx3lt) fun _ _ => ?_
    refine completeJudge.bind (montY3StepRnsSubRet_complete env plam.1 m.1 px3.1 m.2.1 lamR m.2.2.2.1 px3.2 m.2.2.2.2
      hlamLt hm.1 hx3lt hm.2.1 hlamR hm.2.2.2.1 hx3R hm.2.2.2.2) fun py3 ⟨hy3lt, hy3eq, hy3R⟩ => ?_
    refine completeJudge.pure (px3.1, py3.1, outInf, px3.2, py3.2) ⟨hx3lt, hy3lt, ?_, hx3R, hy3R⟩
    set mr := montRepOfEnv env.toEnvironment (m.1, m.2.1, m.2.2.1)
    have hout_iff : outInf.eval env.toEnvironment = 1 ↔ (mr.isInf = true ∨ mr.v = 0) := by
      rw [houtInf, hisV0]; unfold mr montRepOfEnv
      simp only [decide_eq_true_eq, zmod_eq_zero_iff_nat' hm.2.1]
    have hzero_iff : isV0.eval env.toEnvironment = 1 ↔ mr.v = 0 := by
      rw [hisV0]; unfold mr montRepOfEnv
      simp only [zmod_eq_zero_iff_nat' hm.2.1]
    have hlam_fq := weier_dblLam_fq_of_Z' (lam := wordVal env.toEnvironment plam.1)
      (den := if isV0.eval env.toEnvironment = 1 then 1 else 2 * wordVal env.toEnvironment m.2.1)
      (u := wordVal env.toEnvironment m.1) (klam := wordVal env.toEnvironment plam.2)
      (by
        have heqZ' := heqZ
        by_cases h1 : isV0.eval env.toEnvironment = 1
        · rw [if_pos h1] at heqZ' ⊢
          simp only [Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero] at heqZ' ⊢
          linarith only [heqZ']
        · rw [if_neg h1] at heqZ' ⊢
          simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, zero_mul, sub_zero] at heqZ' ⊢
          linarith only [heqZ'])
    have hlam_eq : (if mr.v = 0 then (1 : Fq) else 2 * mr.v) *
        (wordVal env.toEnvironment plam.1 : Fq) =
        3 * mr.u ^ 2 + aW := by
      have hmu : (wordVal env.toEnvironment m.1 : Fq) = mr.u := rfl
      have hmv : (wordVal env.toEnvironment m.2.1 : Fq) = mr.v := rfl
      rw [hmu] at hlam_fq
      by_cases hi : mr.v = 0
      · have he := hzero_iff.mpr hi
        rw [if_pos hi]; rw [if_pos he, Nat.cast_one] at hlam_fq; exact hlam_fq
      · have he : isV0.eval env.toEnvironment ≠ 1 := fun h => hi (hzero_iff.mp h)
        rw [if_neg hi]; rw [if_neg he, Nat.cast_mul, Nat.cast_ofNat, hmv] at hlam_fq; exact hlam_fq
    have hu3_eq : (wordVal env.toEnvironment px3.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) ^ 2 - 2 * mr.u := by
      have hmu : (wordVal env.toEnvironment m.1 : Fq) = mr.u := rfl
      rw [hx3eq, hmu]; ring
    have hv3_eq : (wordVal env.toEnvironment py3.1 : Fq) =
        (wordVal env.toEnvironment plam.1 : Fq) * (mr.u - (wordVal env.toEnvironment px3.1 : Fq)) - mr.v := hy3eq
    have hspec2 := weierDblGuard_spec' hP hm.2.2.1 hlam_eq hu3_eq hv3_eq
    have hdec : decide (outInf.eval env.toEnvironment = 1) = decide (mr.isInf = true ∨ mr.v = 0) := by
      by_cases hi : mr.isInf = true ∨ mr.v = 0
      · rw [decide_eq_true (hout_iff.mpr hi), decide_eq_true hi]
      · have hne : outInf.eval env.toEnvironment ≠ 1 := fun h => hi (hout_iff.mp h)
        rw [decide_eq_false hne, decide_eq_false hi]
    unfold montRepOfEnv
    rw [hdec]; exact hspec2









end OptOther18
