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
import Solution.BabyJubJubScalarMulGF2.DiscardEdToMontDenU
import Solution.BabyJubJubScalarMulGF2.DiscardEdToMontReuseDefs
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace Solution.BabyJubJubScalarMulGF2.GF2MontComplete

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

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

private theorem pow2W_le_254_rc : pow2W ≤ 254 := by simp [pow2W]
private theorem one_lt_q_rc : 1 < q := by decide
private theorem one_lt_254_rc : 1 < 2 ^ 254 := by decide
private theorem wordVal_const1_rc (env : Environment K) : wordVal env (constWord 254 1) = 1 := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt one_lt_254_rc]
private theorem zmod_val_eq_iff_rc {a b : ℕ} (ha : a < q) (hb : b < q) :
    (a : Fq) = (b : Fq) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    exact h1
  · intro h; rw [h]
private theorem zmod_eq_zero_iff_nat_rc {a : ℕ} (ha : a < q) : (a : Fq) = 0 ↔ a = 0 := by
  simpa using zmod_val_eq_iff_rc ha q_pos
private theorem zmod_eq_one_iff_nat_rc {a : ℕ} (ha : a < q) : (a : Fq) = 1 ↔ a = 1 := by
  simpa using zmod_val_eq_iff_rc ha one_lt_q_rc
private theorem int_cast_one_add_q_sub_rc {v qv : ℕ} (hv : v < qv) :
    ((1 + qv - v : ℕ) : ℤ) = (1 : ℤ) + (qv : ℤ) - (v : ℤ) := by
  have h1 : v ≤ 1 + qv := by omega
  rw [Nat.cast_sub h1]; push_cast; ring
private theorem q_sub_one_fq_rc : ((q - 1 : ℕ) : Fq) = -1 := by
  have hqcast : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  have hqpos : 0 < q := by decide
  have hsum : q - 1 + 1 = q := by omega
  have hcast := congrArg (fun n : ℕ => (n : Fq)) hsum
  rw [Nat.cast_add, Nat.cast_one, hqcast] at hcast
  linear_combination hcast

theorem edToMontCircuitDiscardRnsReuse_complete (env : ProverEnvironment K) (x y : Word 254)
    (xR yR : RnsVal) (P : Point)
    (hx : wordVal env.toEnvironment x < q) (hy : wordVal env.toEnvironment y < q)
    (hxP : (wordVal env.toEnvironment x : Fq) = P.x) (hyP : (wordVal env.toEnvironment y : Fq) = P.y)
    (hxR : RnsRepresents env.toEnvironment xR (wordVal env.toEnvironment x))
    (hyR : RnsRepresents env.toEnvironment yR (wordVal env.toEnvironment y))
    (hon : OnCurve P) :
    completeJudge env (edToMontCircuitDiscardRnsReuse x y xR yR) (fun r =>
      MontWireValid env.toEnvironment P r.1 ∧
      RnsRepresents env.toEnvironment r.2.1 (wordVal env.toEnvironment r.1.1) ∧
      RnsRepresents env.toEnvironment r.2.2 (wordVal env.toEnvironment r.1.2.1)) := by
  unfold edToMontCircuitDiscardRnsReuse
  refine completeJudge.bind (isEqWordFast_complete env y (constWord 254 1)) fun isY1 hisY1 => ?_
  refine completeJudge.bind (isZeroWordFast_complete env x) fun isX0 hisX0 => ?_
  refine completeJudge.bind (OptSelector1.modSubQDiscardBorrowConstLeftOne_complete env y hy) fun om hom => ?_
  unfold OptOther15.ModSubQDiscardBorrowSpec at hom
  rw [wordVal_const1_rc] at hom
  obtain ⟨homlt, homval, homwrap⟩ := hom
  refine completeJudge.bind (OptSelector1.rnsModSubQConstQ1_complete env y yR hy hyR) fun op hop => ?_
  obtain ⟨hoplt, hopval, hopwrap, hopR⟩ := hop
  have hisY1' : isY1.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment y = 1 := by
    rwa [wordVal_const1_rc] at hisY1
  have hdisj := denU_selectors_disjoint (env := env.toEnvironment) (y := y) (om2 := om.2) (isY1 := isY1)
    hy homwrap hisY1'
  refine completeJudge.bind (rnsSub_complete env
    (OptOther15.muxRnsConst3_represents env.toEnvironment om.2 isY1 ((q : ℤ) + 1) 2 1 hdisj) hyR)
    fun denUR hdenUR => ?_
  refine completeJudge.bind (muxWord_complete env isY1 (constWord 254 1) om.1) fun denU hdenU => ?_
  rw [wordVal_const1_rc] at hdenU
  have hdenUR' : RnsRepresents env.toEnvironment denUR (wordVal env.toEnvironment denU) := by
    rw [hdenU]
    rw [← denU_rep_of_components (env := env.toEnvironment) (y := y) (om1 := om.1) (om2 := om.2)
      (isY1 := isY1) hy homval homwrap hisY1']
    exact hdenUR
  have hdenU_lt : wordVal env.toEnvironment denU < q := by
    rw [hdenU]; split_ifs
    · exact one_lt_q_rc
    · exact homlt
  have hdenU_ne : wordVal env.toEnvironment denU ≠ 0 := by
    rw [hdenU]; split_ifs with h1
    · omega
    · have hne1 : wordVal env.toEnvironment y ≠ 1 := fun heq => h1 (hisY1.mpr (by rw [wordVal_const1_rc]; exact heq))
      have h1my := modSubQ_fq (a := 1) (b := wordVal env.toEnvironment y) (r := wordVal env.toEnvironment om.1)
        one_lt_q_rc hy homval
      rw [Nat.cast_one] at h1my
      intro h0
      have hfq : (wordVal env.toEnvironment om.1 : Fq) = 0 := by rw [h0]; rfl
      rw [h1my] at hfq
      have hy1 : (wordVal env.toEnvironment y : Fq) = 1 := (sub_eq_zero.mp hfq).symm
      exact hne1 ((zmod_eq_one_iff_nat_rc hy).mp hy1)
  have hdivU := divModQRaw_spec' hoplt hdenU_lt hdenU_ne
  refine completeJudge.bind (witnessPair508_complete env (divModQIR508 op.1 denU)
    (lt_trans hdivU.1 q_lt_2_254) (divModQRaw_quotient_lt254 hoplt hdenU_lt hdenU_ne)
    (eval_divModQIR508_raw op.1 denU env)) fun pu hpu => ?_
  have hult : wordVal env.toEnvironment pu.1 < q := by rw [hpu.1]; exact hdivU.1
  have hmulU : wordVal env.toEnvironment pu.1 * wordVal env.toEnvironment denU =
      wordVal env.toEnvironment pu.2 * q + wordVal env.toEnvironment op.1 := by
    rw [hpu.1, hpu.2]; exact hdivU.2.2
  refine completeJudge.bind (toRns_complete env pow2W_le_254_rc pu.1) fun uR huR => ?_
  refine completeJudge.bind (OptOther15.assertMulModEqRnsABC254_complete env pu.1 denU op.1
    uR denUR op.2.2 pu.2 huR hdenUR' hopR hmulU) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env pu.1 hult) fun _ _ => ?_
  refine completeJudge.bind (muxWord_complete env isX0 (constWord 254 1) x) fun denV hdenV => ?_
  rw [wordVal_const1_rc] at hdenV
  refine completeJudge.bind (muxRns_complete env isX0 (constRns 1) xR
    (constRns_represents env.toEnvironment 1) hxR) fun denVR hdenVR => ?_
  have hdenVR' : RnsRepresents env.toEnvironment denVR (wordVal env.toEnvironment denV) := by
    rw [hdenV]
    by_cases h : isX0.eval env.toEnvironment = 1
    · rw [if_pos h]; rw [if_pos h] at hdenVR; exact hdenVR
    · rw [if_neg h]; rw [if_neg h] at hdenVR; exact hdenVR
  have hdenV_lt : wordVal env.toEnvironment denV < q := by
    rw [hdenV]; split_ifs
    · exact one_lt_q_rc
    · exact hx
  have hdenV_ne : wordVal env.toEnvironment denV ≠ 0 := by
    rw [hdenV]; split_ifs with h0
    · omega
    · exact fun hx0 => h0 (hisX0.mpr hx0)
  have hdivV := divModQRaw_spec' hult hdenV_lt hdenV_ne
  refine completeJudge.bind (witnessPair508_complete env (divModQIR508 pu.1 denV)
    (lt_trans hdivV.1 q_lt_2_254) (divModQRaw_quotient_lt254 hult hdenV_lt hdenV_ne)
    (eval_divModQIR508_raw pu.1 denV env)) fun pv hpv => ?_
  have hvlt : wordVal env.toEnvironment pv.1 < q := by rw [hpv.1]; exact hdivV.1
  have hmulV : wordVal env.toEnvironment pv.1 * wordVal env.toEnvironment denV =
      wordVal env.toEnvironment pv.2 * q + wordVal env.toEnvironment pu.1 := by
    rw [hpv.1, hpv.2]; exact hdivV.2.2
  refine completeJudge.bind (toRns_complete env pow2W_le_254_rc pv.1) fun vR hvR => ?_
  refine completeJudge.bind (OptOther15.assertMulModEqRnsABC254_complete env pv.1 denV pu.1
    vR denVR uR pv.2 hvR hdenVR' huR hmulV) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env pv.1 hvlt) fun _ _ => ?_
  refine completeJudge.pure ((pu.1, pv.1, isY1), uR, vR) ⟨⟨hult, hvlt, ?_⟩, huR, hvR⟩
  have hY1_iff : isY1.eval env.toEnvironment = 1 ↔ P.y = 1 := by
    rw [hisY1, wordVal_const1_rc, ← hyP]; exact (zmod_eq_one_iff_nat_rc hy).symm
  have hX0_iff : isX0.eval env.toEnvironment = 1 ↔ P.x = 0 := by
    rw [hisX0, ← hxP]; exact (zmod_eq_zero_iff_nat_rc hx).symm
  have h1my : (wordVal env.toEnvironment om.1 : Fq) = 1 - P.y := by
    have h := modSubQ_fq (a := 1) (b := wordVal env.toEnvironment y) (r := wordVal env.toEnvironment om.1)
      one_lt_q_rc hy homval
    rw [Nat.cast_one, hyP] at h; exact h
  have h1py : (wordVal env.toEnvironment op.1 : Fq) = 1 + P.y := by
    have hq1 : q - 1 < q := by have := one_lt_q_rc; omega
    have h := modSubQ_fq (a := wordVal env.toEnvironment y) (b := q - 1)
      (r := wordVal env.toEnvironment op.1) hy hq1 hopval
    rw [h, q_sub_one_fq_rc, sub_neg_eq_add, hyP, add_comm]
  have hu_eq : (if P.y = 1 then (1 : Fq) else 1 - P.y) * (wordVal env.toEnvironment pu.1 : Fq) = 1 + P.y := by
    have hz := zmod_eq_of_nat_mul_eq hmulU
    rw [mul_comm, h1py] at hz
    by_cases h1 : P.y = 1
    · have he : isY1.eval env.toEnvironment = 1 := hY1_iff.mpr h1
      rw [if_pos h1]
      rw [if_pos he] at hdenU
      rw [hdenU, Nat.cast_one] at hz; exact hz
    · have he : isY1.eval env.toEnvironment ≠ 1 := fun h => h1 (hY1_iff.mp h)
      rw [if_neg h1]
      rw [if_neg he] at hdenU
      rw [hdenU, h1my] at hz; exact hz
  have hv_eq : (if P.x = 0 then (1 : Fq) else P.x) * (wordVal env.toEnvironment pv.1 : Fq) = (wordVal env.toEnvironment pu.1 : Fq) := by
    have hz := zmod_eq_of_nat_mul_eq hmulV
    rw [mul_comm] at hz
    by_cases h0 : P.x = 0
    · have he : isX0.eval env.toEnvironment = 1 := hX0_iff.mpr h0
      rw [if_pos h0]
      rw [if_pos he] at hdenV
      rw [hdenV, Nat.cast_one] at hz; exact hz
    · have he : isX0.eval env.toEnvironment ≠ 1 := fun h => h0 (hX0_iff.mp h)
      rw [if_neg h0]
      rw [if_neg he] at hdenV
      rw [hdenV, hxP] at hz; exact hz
  have hspec := edToMont_circuit_spec hon hu_eq hv_eq
  have hdec : decide (isY1.eval env.toEnvironment = 1) = decide (P.y = 1) := by
    by_cases h1 : P.y = 1
    · rw [decide_eq_true (hY1_iff.mpr h1), decide_eq_true h1]
    · have hne : isY1.eval env.toEnvironment ≠ 1 := fun h => h1 (hY1_iff.mp h)
      rw [decide_eq_false hne, decide_eq_false h1]
  unfold montRepOfEnv
  rw [hdec]; exact hspec

end Solution.BabyJubJubScalarMulGF2.GF2MontComplete
