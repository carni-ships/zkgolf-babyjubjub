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

theorem montToEdCircuitWithDiscardOpt_sound (env : Environment K) (P : Point) (m : MontWire) (uR vR : RnsVal)
    (hP : OnCurve P) (hm : MontWireValid env P m)
    (huR : RnsRepresents env uR (wordVal env m.1))
    (hvR : RnsRepresents env vR (wordVal env m.2.1)) :
    soundJudge env (montToEdCircuitWithDiscardOpt m uR vR) (fun r =>
      wordVal env r.1 = P.x.val ∧ wordVal env r.2 = P.y.val) :=
  soundJudge.bind (isZeroWordFast_sound env m.2.1) fun isV0 hisV0 =>
  soundJudge.bind (orGate_sound env m.2.2 isV0) fun badV hbadV =>
  soundJudge.bind (muxWord_sound env badV _ m.2.1) fun denX hdenX =>
  soundJudge.bind (muxRns_sound env badV (constRns 1) vR (constRns_represents env 1) hvR) fun denXR hdenXRraw =>
  have hdenXR : RnsRepresents env denXR (wordVal env denX) := by
    rw [hdenX, wordVal_const1]
    by_cases hb : badV.eval env = 1
    · rw [if_pos hb] at hdenXRraw ⊢; exact hdenXRraw
    · rw [if_neg hb] at hdenXRraw ⊢; exact hdenXRraw
  have hdenX_lt : wordVal env denX < q := by
    rw [hdenX]; split_ifs
    · rw [wordVal_const1]; exact one_lt_q
    · exact hm.2.1
  soundJudge.bind (witnessPair508_sound env _) fun px _ =>
  soundJudge.bind (assertMulModEqRnsBC254_sound env px.1 denX m.1 denXR uR px.2 hdenXR huR hdenX_lt) fun _ hmulX =>
  soundJudge.bind (assertLtQ_sound env px.1) fun _ hxlt =>
  soundJudge.bind (OptSelector1.rnsModSubQConstQ1_sound env m.1 uR hm.1 huR) fun up hup =>
  soundJudge.bind (muxWord_sound env m.2.2 _ up.1) fun denY hdenY =>
  soundJudge.bind (muxRns_sound env m.2.2 (constRns 1) up.2.2 (constRns_represents env 1) hup.2.2.2) fun denYR hdenYRraw =>
  have hdenYR : RnsRepresents env denYR (wordVal env denY) := by
    rw [hdenY, wordVal_const1]
    by_cases hb : m.2.2.eval env = 1
    · rw [if_pos hb] at hdenYRraw ⊢; exact hdenYRraw
    · rw [if_neg hb] at hdenYRraw ⊢; exact hdenYRraw
  have hdenY_lt : wordVal env denY < q := by
    rw [hdenY]; split_ifs
    · rw [wordVal_const1]; exact one_lt_q
    · exact hup.1
  soundJudge.bind (witnessPair508_sound env _) fun py _ =>
  soundJudge.bind (assertMulModEqRnsBC254Bias2_sound env py.1 denY up.1 denYR up.2.2 py.2 hdenYR hup.2.2.2 hdenY_lt) fun _ hmulY =>
  soundJudge.bind (assertLtQ_sound env py.1) fun _ hylt =>
  soundJudge.bind (muxWord_sound env m.2.2 _ px.1) fun xOut hxOut =>
  soundJudge.bind (muxWord_sound env m.2.2 _ py.1) fun yOut hyOut =>
  soundJudge.pure (xOut, yOut) (by
    set mr := montRepOfEnv env m
    have hbad_iff : badV.eval env = 1 ↔ (mr.isInf = true ∨ mr.v = 0) := by
      rw [hbadV, hisV0]; unfold mr montRepOfEnv
      simp only [decide_eq_true_eq, zmod_eq_zero_iff_nat hm.2.1]
    have hx_eq : (if mr.isInf = true ∨ mr.v = 0 then (1 : Fq) else mr.v) * (wordVal env px.1 : Fq) = mr.u := by
      have hz := zmod_eq_of_nat_mul_eq hmulX; rw [mul_comm] at hz
      by_cases hb : mr.isInf = true ∨ mr.v = 0
      · have he := hbad_iff.mpr hb
        rw [if_pos hb]
        rw [if_pos he, wordVal_const1] at hdenX
        rw [hdenX, Nat.cast_one] at hz; exact hz
      · have he : badV.eval env ≠ 1 := fun h => hb (hbad_iff.mp h)
        rw [if_neg hb]
        rw [if_neg he] at hdenX
        rw [hdenX] at hz; exact hz
    have hup1_fq : (wordVal env up.1 : Fq) = mr.u + 1 := by
      have h := fq_of_modSubQ_const env hm.1 q_sub_one_lt hup.2.1
      change (wordVal env up.1 : Fq) = (wordVal env m.1 : Fq) + 1
      rw [h, q_sub_one_fq]; ring
    have hy_eq : (if mr.isInf = true then (1 : Fq) else mr.u + 1) * (wordVal env py.1 : Fq) = mr.u - 1 := by
      have hmulY_fq : (wordVal env py.1 : Fq) * (wordVal env denY : Fq) + 2 = (wordVal env up.1 : Fq) := by
        have h := congrArg (Nat.cast : ℕ → Fq) hmulY
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, q_cast_zero, mul_zero, zero_add] at h
        exact h
      by_cases hi : mr.isInf = true
      · have he : m.2.2.eval env = 1 := of_decide_eq_true hi
        rw [if_pos hi]
        rw [if_pos he, wordVal_const1] at hdenY
        rw [hdenY, Nat.cast_one, hup1_fq] at hmulY_fq
        rw [one_mul]
        linear_combination hmulY_fq
      · have he : m.2.2.eval env ≠ 1 := fun h => hi (decide_eq_true h)
        rw [if_neg hi]
        rw [if_neg he] at hdenY
        rw [hdenY, hup1_fq] at hmulY_fq
        linear_combination hmulY_fq
    have hspec := montToEd_circuit_spec hP hm.2.2 hx_eq hy_eq
    have hxOut_lt : wordVal env xOut < q := by
      rw [hxOut]; split_ifs
      · rw [wordVal_const0]; exact q_pos
      · exact hxlt
    have hyOut_lt : wordVal env yOut < q := by
      rw [hyOut]; split_ifs
      · rw [wordVal_const1]; exact one_lt_q
      · exact hylt
    have hxOut_fq : (wordVal env xOut : Fq) = P.x := by
      rw [← hspec.1, hxOut]
      by_cases hi : mr.isInf = true
      · have he : m.2.2.eval env = 1 := of_decide_eq_true hi
        rw [if_pos hi, if_pos he, wordVal_const0, Nat.cast_zero]
      · have he : m.2.2.eval env ≠ 1 := fun h => hi (decide_eq_true h)
        rw [if_neg hi, if_neg he]
    have hyOut_fq : (wordVal env yOut : Fq) = P.y := by
      rw [← hspec.2, hyOut]
      by_cases hi : mr.isInf = true
      · have he : m.2.2.eval env = 1 := of_decide_eq_true hi
        rw [if_pos hi, if_pos he, wordVal_const1, Nat.cast_one]
      · have he : m.2.2.eval env ≠ 1 := fun h => hi (decide_eq_true h)
        rw [if_neg hi, if_neg he]
    exact ⟨by rw [← ZMod.val_natCast_of_lt hxOut_lt, hxOut_fq],
           by rw [← ZMod.val_natCast_of_lt hyOut_lt, hyOut_fq]⟩)



end OptOther15
