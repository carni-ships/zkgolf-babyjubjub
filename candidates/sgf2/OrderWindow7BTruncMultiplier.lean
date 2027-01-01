import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncMultiples
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncSchedule
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncSub

namespace OptOrderWindow7BTrunc
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2
open OptOrderWindow7 OptOrderWindow7B

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def window7bTruncOrderMul (c : Word 127) : Circuit K (Word 378) := do
  let ms ← makeMultiplesTrunc c
  let posAcc ← runChainTrunc (getMultiple ms) positiveScheduleTrunc ms.m17
  let negAcc ← runChainTrunc (getMultiple ms) negativeScheduleTrunc ms.m119
  let negShift := shlWord 13 negAcc
  let negPad := zextWord negShift 21
  subWordTrunc posAcc negPad

theorem window7bTruncOrderMul_sound (env : Environment K) (c : Word 127) :
    soundJudge env (window7bTruncOrderMul c) (fun out =>
      wordVal env out = l_order * wordVal env c) := by
  apply soundJudge.bind (makeMultiplesTrunc_sound env c); intro ms hm
  have h17 : wordVal env ms.m17 = 17 * wordVal env c := hm.2.1
  have h119 : wordVal env ms.m119 = 119 * wordVal env c := hm.2.2.2.2.2.2.2
  apply soundJudge.bind (runChainTrunc_sound positiveScheduleTrunc (getMultiple ms) env
    ms.m17 c (getMultiple_value env c ms hm) (by decide) h17); intro posAcc hpos
  apply soundJudge.bind (runChainTrunc_sound negativeScheduleTrunc (getMultiple ms) env
    ms.m119 c (getMultiple_value env c ms hm) (by decide) h119); intro negAcc hneg
  change soundJudge env (subWordTrunc posAcc (zextWord (shlWord 13 negAcc) 21))
    (fun out => wordVal env out = l_order * wordVal env c)
  have hposv : wordVal env posAcc = positiveCoeff * wordVal env c := by
    rw [hpos, ← Nat.add_mul, ← positiveScheduleTrunc_coeff]
  have hnegv : wordVal env negAcc = negativeRelCoeff * wordVal env c := by
    rw [hneg, ← Nat.add_mul, ← negativeScheduleTrunc_coeff]
  have hnegPad : wordVal env (zextWord (shlWord 13 negAcc) 21) =
      negativeCoeff * wordVal env c := by
    rw [wordVal_zextWord, wordVal_shlWord, hnegv, ← negativeCoeff_eq]
    ring
  have hge : wordVal env (zextWord (shlWord 13 negAcc) 21) ≤ wordVal env posAcc := by
    rw [hposv, hnegPad, coefficient_identity, Nat.add_mul]
    exact Nat.le_add_left _ _
  have hsub := subWordTrunc_sound env posAcc (zextWord (shlWord 13 negAcc) 21) hge
  have hfinal : ∀ out : Word 378, (wordVal env out = wordVal env posAcc -
        wordVal env (zextWord (shlWord 13 negAcc) 21)) →
      wordVal env out = l_order * wordVal env c := by
    intro out hout
    rw [hout, hposv, hnegPad, coefficient_identity, Nat.add_mul]
    exact Nat.add_sub_cancel _ _
  exact soundJudge.weaken (env := env)
    (c := subWordTrunc posAcc (zextWord (shlWord 13 negAcc) 21))
    (p := fun out => wordVal env out = wordVal env posAcc -
      wordVal env (zextWord (shlWord 13 negAcc) 21))
    (q := fun out => wordVal env out = l_order * wordVal env c) hsub hfinal

theorem window7bTruncOrderMul_complete (env : ProverEnvironment K) (c : Word 127) :
    completeJudge env (window7bTruncOrderMul c) (fun out =>
      wordVal env.toEnvironment out = l_order * wordVal env.toEnvironment c) := by
  apply completeJudge.bind (makeMultiplesTrunc_complete env c); intro ms hm
  have h17 : wordVal env.toEnvironment ms.m17 = 17 * wordVal env.toEnvironment c := hm.2.1
  have h119 : wordVal env.toEnvironment ms.m119 = 119 * wordVal env.toEnvironment c := hm.2.2.2.2.2.2.2
  apply completeJudge.bind (runChainTrunc_complete positiveScheduleTrunc (getMultiple ms) env
    ms.m17 c (getMultiple_value env.toEnvironment c ms hm) (by decide) h17); intro posAcc hpos
  apply completeJudge.bind (runChainTrunc_complete negativeScheduleTrunc (getMultiple ms) env
    ms.m119 c (getMultiple_value env.toEnvironment c ms hm) (by decide) h119); intro negAcc hneg
  change completeJudge env (subWordTrunc posAcc (zextWord (shlWord 13 negAcc) 21))
    (fun out => wordVal env.toEnvironment out = l_order * wordVal env.toEnvironment c)
  have hposv : wordVal env.toEnvironment posAcc =
      positiveCoeff * wordVal env.toEnvironment c := by
    rw [hpos, ← Nat.add_mul, ← positiveScheduleTrunc_coeff]
  have hnegv : wordVal env.toEnvironment negAcc =
      negativeRelCoeff * wordVal env.toEnvironment c := by
    rw [hneg, ← Nat.add_mul, ← negativeScheduleTrunc_coeff]
  have hnegPad : wordVal env.toEnvironment (zextWord (shlWord 13 negAcc) 21) =
      negativeCoeff * wordVal env.toEnvironment c := by
    rw [wordVal_zextWord, wordVal_shlWord, hnegv, ← negativeCoeff_eq]
    ring
  have hge : wordVal env.toEnvironment (zextWord (shlWord 13 negAcc) 21) ≤
      wordVal env.toEnvironment posAcc := by
    rw [hposv, hnegPad, coefficient_identity, Nat.add_mul]
    exact Nat.le_add_left _ _
  have hsub := subWordTrunc_complete env posAcc (zextWord (shlWord 13 negAcc) 21) hge
  have hfinal : ∀ out : Word 378, (wordVal env.toEnvironment out =
        wordVal env.toEnvironment posAcc -
          wordVal env.toEnvironment (zextWord (shlWord 13 negAcc) 21)) →
      wordVal env.toEnvironment out = l_order * wordVal env.toEnvironment c := by
    intro out hout
    rw [hout, hposv, hnegPad, coefficient_identity, Nat.add_mul]
    exact Nat.add_sub_cancel _ _
  exact completeJudge.weaken (env := env)
    (c := subWordTrunc posAcc (zextWord (shlWord 13 negAcc) 21))
    (p := fun out => wordVal env.toEnvironment out =
      wordVal env.toEnvironment posAcc -
        wordVal env.toEnvironment (zextWord (shlWord 13 negAcc) 21))
    (q := fun out => wordVal env.toEnvironment out =
      l_order * wordVal env.toEnvironment c) hsub hfinal

theorem window7bTruncOrderMul_cost (c : Word 127) :
    CostIs (window7bTruncOrderMul c) ⟨5398, 5398⟩ := by
  apply costIs_eq
    (CostIs.bind (makeMultiplesTrunc_cost c) fun ms =>
     CostIs.bind (runChainTrunc_cost positiveScheduleTrunc (getMultiple ms) ms.m17) fun posAcc =>
     CostIs.bind (runChainTrunc_cost negativeScheduleTrunc (getMultiple ms) ms.m119) fun negAcc =>
     subWordTrunc_cost posAcc (zextWord (shlWord 13 negAcc) 21))
  simp only [positiveScheduleTrunc_cost, negativeScheduleTrunc_cost]
  decide

theorem window7bTruncOrderMul_elab (c : Word 127) :
    ElabSpec (window7bTruncOrderMul c) 5398 := by
  apply ElabSpec.eq
    (ElabSpec.bind (makeMultiplesTrunc_elab c) fun ms =>
     ElabSpec.bind (runChainTrunc_elab positiveScheduleTrunc (getMultiple ms) ms.m17) fun posAcc =>
     ElabSpec.bind (runChainTrunc_elab negativeScheduleTrunc (getMultiple ms) ms.m119) fun negAcc =>
     subWordTrunc_elab posAcc (zextWord (shlWord 13 negAcc) 21))
  simp only [positiveScheduleTrunc_cost, negativeScheduleTrunc_cost]

theorem window7bTruncOrderMul_checked {aff : Prop} (c : Word 127)
    (hc : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW c) :
    Checked aff (window7bTruncOrderMul c)
      (fun out => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW out) := by
  apply Checked.bind (makeMultiplesTrunc_checked c hc); intro ms hms
  let hd := getMultiple_affine ms hms
  apply Checked.bind (runChainTrunc_checked positiveScheduleTrunc (getMultiple ms)
    ms.m17 (hd .d17) hd); intro posAcc hpos
  apply Checked.bind (runChainTrunc_checked negativeScheduleTrunc (getMultiple ms)
    ms.m119 (hd .d119) hd); intro negAcc hneg
  change Checked aff (subWordTrunc posAcc (zextWord (shlWord 13 negAcc) 21)) (fun out => AffW out)
  exact subWordTrunc_checked posAcc (zextWord (shlWord 13 negAcc) 21)
    hpos (fun h => affine_zextWord (affine_shlWord 13 (hneg h)) 21)

theorem window7bTruncOrderMul_safe {m : ℕ} (c : Word 127) (hc : ReadsW m c) :
    Safe m (window7bTruncOrderMul c) (fun m' out => ReadsW m' out) := by
  apply Safe.bind (makeMultiplesTrunc_safe c hc); intro m1 hm1 ms hms
  let hd := getMultiple_reads ms hms
  apply Safe.bind (runChainTrunc_safe positiveScheduleTrunc (getMultiple ms) ms.m17
    (hd .d17) hd); intro m2 hm2 posAcc hpos
  have hd2 : ∀ d : Digit, ReadsW m2 (getMultiple ms d) :=
    fun d => readsW_mono (hd d) hm2
  apply Safe.bind (runChainTrunc_safe negativeScheduleTrunc (getMultiple ms) ms.m119
    (hd2 .d119) hd2); intro m3 hm3 negAcc hneg
  change Safe m3 (subWordTrunc posAcc (zextWord (shlWord 13 negAcc) 21))
    (fun m' out => ReadsW m' out)
  exact subWordTrunc_safe posAcc (zextWord (shlWord 13 negAcc) 21)
    (readsW_mono hpos hm3) (reads_zextWord (reads_shlWord 13 hneg) 21)

end OptOrderWindow7BTrunc







