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
import Solution.BabyJubJubScalarMulGF2.DiscardMontToEdDefs
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
namespace OptOther15
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.DiscardCarry
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem montToEdCircuitWithDiscardOpt_complete (env : ProverEnvironment K) (P : Point) (m : MontWire) (uR vR : RnsVal)
    (hP : OnCurve P) (hm : MontWireValid env.toEnvironment P m)
    (huR : RnsRepresents env.toEnvironment uR (wordVal env.toEnvironment m.1))
    (hvR : RnsRepresents env.toEnvironment vR (wordVal env.toEnvironment m.2.1)) :
    completeJudge env (montToEdCircuitWithDiscardOpt m uR vR) (fun _ => True) :=
  completeJudge.bind (isZeroWordFast_complete env m.2.1) fun isV0 hisV0 =>
  completeJudge.bind (orGate_complete env m.2.2 isV0) fun badV hbadV =>
  completeJudge.bind (muxWord_complete env badV _ m.2.1) fun denX hdenX => by
    have hdenX_lt : wordVal env.toEnvironment denX < q := by
      rw [hdenX]; split_ifs
      · rw [wordVal_const1]; exact one_lt_q
      · exact hm.2.1
    have hdenX_ne : wordVal env.toEnvironment denX ≠ 0 := by
      rw [hdenX]; split_ifs with hb
      · rw [wordVal_const1]; omega
      · exact fun hv0 => hb (hbadV.mpr (Or.inr (hisV0.mpr hv0)))
    have hdivX := divModQRaw_spec' hm.1 hdenX_lt hdenX_ne
    refine completeJudge.bind (muxRns_complete env badV (constRns 1) vR (constRns_represents env.toEnvironment 1) hvR) fun denXR hdenXRraw => ?_
    have hdenXR : RnsRepresents env.toEnvironment denXR (wordVal env.toEnvironment denX) := by
      rw [hdenX, wordVal_const1]
      by_cases hb : badV.eval env.toEnvironment = 1
      · rw [if_pos hb] at hdenXRraw ⊢; exact hdenXRraw
      · rw [if_neg hb] at hdenXRraw ⊢; exact hdenXRraw
    refine completeJudge.bind (witnessPair508_complete env (divModQIR508 m.1 denX)
      (lt_trans hdivX.1 q_lt_2_254) (divModQRaw_quotient_lt254 hm.1 hdenX_lt hdenX_ne) (eval_divModQIR508_raw m.1 denX env)) fun px hpx => ?_
    have hxlt : wordVal env.toEnvironment px.1 < q := by rw [hpx.1]; exact hdivX.1
    have hmulX : wordVal env.toEnvironment px.1 * wordVal env.toEnvironment denX =
        wordVal env.toEnvironment px.2 * q + wordVal env.toEnvironment m.1 := by
      rw [hpx.1, hpx.2]; exact hdivX.2.2
    refine completeJudge.bind (assertMulModEqRnsBC254_complete env px.1 denX m.1 denXR uR px.2 hdenXR huR hmulX) fun _ _ => ?_
    refine completeJudge.bind (assertLtQ_complete env px.1 hxlt) fun _ _ => ?_
    refine completeJudge.bind (OptSelector1.rnsModSubQConstQ1_complete env m.1 uR hm.1 huR) fun up hup => ?_
    have hup1_fq : (wordVal env.toEnvironment up.1 : Fq) = (wordVal env.toEnvironment m.1 : Fq) + 1 := by
      have h := fq_of_modSubQ_const env.toEnvironment hm.1 q_sub_one_lt hup.2.1
      rw [h, q_sub_one_fq]; ring
    refine completeJudge.bind (muxWord_complete env m.2.2 _ up.1) fun denY hdenY => ?_
    have hdenY_lt : wordVal env.toEnvironment denY < q := by
      rw [hdenY]; split_ifs
      · rw [wordVal_const1]; exact one_lt_q
      · exact hup.1
    have hdenY_ne : wordVal env.toEnvironment denY ≠ 0 := by
      rw [hdenY]; split_ifs with hi
      · rw [wordVal_const1]; omega
      · have hinfF : (montRepOfEnv env.toEnvironment m).isInf = false := by
          unfold montRepOfEnv; exact decide_eq_false hi
        have hne := montRepValid_u_add_one_ne_zero hP hm.2.2 hinfF
        intro h0
        apply hne
        have h1 := hup1_fq; rw [h0, Nat.cast_zero] at h1
        exact h1.symm
    refine completeJudge.bind (muxRns_complete env m.2.2 (constRns 1) up.2.2 (constRns_represents env.toEnvironment 1) hup.2.2.2) fun denYR hdenYRraw => ?_
    have hdenYR : RnsRepresents env.toEnvironment denYR (wordVal env.toEnvironment denY) := by
      rw [hdenY, wordVal_const1]
      by_cases hb : m.2.2.eval env.toEnvironment = 1
      · rw [if_pos hb] at hdenYRraw ⊢; exact hdenYRraw
      · rw [if_neg hb] at hdenYRraw ⊢; exact hdenYRraw
    have hdivY := OptOther21.divModQShift2Raw_spec hup.1 hdenY_lt hdenY_ne
    dsimp only at hdivY
    refine completeJudge.bind (witnessPair508_complete env (OptOther21.divModQShift2IR508 up.1 denY)
      (lt_trans hdivY.1 q_lt_2_254) hdivY.2.1 (OptOther21.eval_divModQShift2IR508_raw up.1 denY env)) fun py hpy => ?_
    have hylt : wordVal env.toEnvironment py.1 < q := by rw [hpy.1]; exact hdivY.1
    have hmulY : wordVal env.toEnvironment py.1 * wordVal env.toEnvironment denY + 2 =
        wordVal env.toEnvironment py.2 * q + wordVal env.toEnvironment up.1 := by
      rw [hpy.1, hpy.2]; exact hdivY.2.2
    refine completeJudge.bind (assertMulModEqRnsBC254Bias2_complete env py.1 denY up.1 denYR up.2.2 py.2 hdenYR hup.2.2.2 hmulY) fun _ _ => ?_
    refine completeJudge.bind (assertLtQ_complete env py.1 hylt) fun _ _ => ?_
    refine completeJudge.bind (muxWord_complete env m.2.2 _ px.1) fun xOut _ => ?_
    refine completeJudge.bind (muxWord_complete env m.2.2 _ py.1) fun yOut _ => ?_
    exact completeJudge.pure (xOut, yOut) trivial


end OptOther15
