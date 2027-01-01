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

private theorem pow2W_le_254_re : pow2W ≤ 254 := by simp [pow2W]
private theorem one_lt_q_re2 : 1 < q := by decide
private theorem one_lt_254_re2 : 1 < 2 ^ 254 := by decide
private theorem wordVal_const1_re (env : Environment K) : wordVal env (constWord 254 1) = 1 := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt one_lt_254_re2]
private theorem zmod_val_eq_iff_re {a b : ℕ} (ha : a < q) (hb : b < q) :
    (a : Fq) = (b : Fq) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    exact h1
  · intro h; rw [h]
private theorem zmod_eq_zero_iff_nat_re {a : ℕ} (ha : a < q) : (a : Fq) = 0 ↔ a = 0 := by
  simpa using zmod_val_eq_iff_re ha q_pos
private theorem zmod_eq_one_iff_nat_re {a : ℕ} (ha : a < q) : (a : Fq) = 1 ↔ a = 1 := by
  simpa using zmod_val_eq_iff_re ha one_lt_q_re2


private theorem int_cast_one_add_q_sub_re {v qv : ℕ} (hv : v < qv) :
    ((1 + qv - v : ℕ) : ℤ) = (1 : ℤ) + (qv : ℤ) - (v : ℤ) := by
  have h1 : v ≤ 1 + qv := by omega
  rw [Nat.cast_sub h1]; push_cast; ring

private theorem q_sub_one_fq_re : ((q - 1 : ℕ) : Fq) = -1 := by
  have hqcast : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  have hqpos : 0 < q := by decide
  have hsum : q - 1 + 1 = q := by omega
  have hcast := congrArg (fun n : ℕ => (n : Fq)) hsum
  rw [Nat.cast_add, Nat.cast_one, hqcast] at hcast
  linear_combination hcast

theorem edToMontCircuitDiscardRnsReuse_sound (env : Environment K) (x y : Word 254)
    (xR yR : RnsVal) (P : Point)
    (hx : wordVal env x < q) (hy : wordVal env y < q)
    (hxP : (wordVal env x : Fq) = P.x) (hyP : (wordVal env y : Fq) = P.y)
    (hxR : RnsRepresents env xR (wordVal env x))
    (hyR : RnsRepresents env yR (wordVal env y))
    (hon : OnCurve P) :
    soundJudge env (edToMontCircuitDiscardRnsReuse x y xR yR) (fun r =>
      MontWireValid env P r.1 ∧
      RnsRepresents env r.2.1 (wordVal env r.1.1) ∧
      RnsRepresents env r.2.2 (wordVal env r.1.2.1)) := by
  unfold edToMontCircuitDiscardRnsReuse
  refine soundJudge.bind (isEqWordFast_sound env y (constWord 254 1)) fun isY1 hisY1 => ?_
  refine soundJudge.bind (isZeroWordFast_sound env x) fun isX0 hisX0 => ?_
  refine soundJudge.bind (OptSelector1.modSubQDiscardBorrowConstLeftOne_sound env y hy) fun om hom => ?_
  unfold OptOther15.ModSubQDiscardBorrowSpec at hom
  rw [wordVal_const1_re] at hom
  obtain ⟨homlt, homval, homwrap⟩ := hom
  refine soundJudge.bind (OptSelector1.rnsModSubQConstQ1_sound env y yR hy hyR) fun op hop => ?_
  obtain ⟨hoplt, hopval, hopwrap, hopR⟩ := hop
  have hisY1' : isY1.eval env = 1 ↔ wordVal env y = 1 := by
    rwa [wordVal_const1_re] at hisY1
  have hdisj := denU_selectors_disjoint (env := env) (y := y) (om2 := om.2) (isY1 := isY1)
    hy homwrap hisY1'
  refine soundJudge.bind (rnsSub_sound env
    (OptOther15.muxRnsConst3_represents env om.2 isY1 ((q : ℤ) + 1) 2 1 hdisj) hyR)
    fun denUR hdenUR => ?_
  refine soundJudge.bind (muxWord_sound env isY1 (constWord 254 1) om.1) fun denU hdenU => ?_
  rw [wordVal_const1_re] at hdenU
  have hdenUR' : RnsRepresents env denUR (wordVal env denU) := by
    rw [hdenU]
    rw [← denU_rep_of_components (env := env) (y := y) (om1 := om.1) (om2 := om.2)
      (isY1 := isY1) hy homval homwrap hisY1']
    exact hdenUR
  have hdenUlt : wordVal env denU < q := by
    rw [hdenU]; split_ifs
    · exact one_lt_q_re2
    · exact homlt
  refine soundJudge.bind (witnessPair508_sound env _) fun pu _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254_re pu.1) fun uR huR => ?_
  refine soundJudge.bind (OptOther15.assertMulModEqRnsABC254_sound env pu.1 denU op.1
    uR denUR op.2.2 pu.2 huR hdenUR' hopR hdenUlt) fun _ hmulU => ?_
  refine soundJudge.bind (assertLtQ_sound env pu.1) fun _ hult => ?_
  refine soundJudge.bind (muxWord_sound env isX0 (constWord 254 1) x) fun denV hdenV => ?_
  rw [wordVal_const1_re] at hdenV
  refine soundJudge.bind (muxRns_sound env isX0 (constRns 1) xR
    (constRns_represents env 1) hxR) fun denVR hdenVR => ?_
  have hdenVR' : RnsRepresents env denVR (wordVal env denV) := by
    rw [hdenV]
    by_cases h : isX0.eval env = 1
    · rw [if_pos h]; rw [if_pos h] at hdenVR; exact hdenVR
    · rw [if_neg h]; rw [if_neg h] at hdenVR; exact hdenVR
  have hdenVlt : wordVal env denV < q := by
    rw [hdenV]; split_ifs
    · exact one_lt_q_re2
    · exact hx
  refine soundJudge.bind (witnessPair508_sound env _) fun pv _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254_re pv.1) fun vR hvR => ?_
  refine soundJudge.bind (OptOther15.assertMulModEqRnsABC254_sound env pv.1 denV pu.1
    vR denVR uR pv.2 hvR hdenVR' huR hdenVlt) fun _ hmulV => ?_
  refine soundJudge.bind (assertLtQ_sound env pv.1) fun _ hvlt => ?_
  refine soundJudge.pure ((pu.1, pv.1, isY1), uR, vR) ⟨⟨hult, hvlt, ?_⟩, huR, hvR⟩
  have hY1_iff : isY1.eval env = 1 ↔ P.y = 1 := by
    rw [hisY1, wordVal_const1_re, ← hyP]; exact (zmod_eq_one_iff_nat_re hy).symm
  have hX0_iff : isX0.eval env = 1 ↔ P.x = 0 := by
    rw [hisX0, ← hxP]; exact (zmod_eq_zero_iff_nat_re hx).symm
  have h1my : (wordVal env om.1 : Fq) = 1 - P.y := by
    have h := modSubQ_fq (a := 1) (b := wordVal env y) (r := wordVal env om.1)
      one_lt_q_re2 hy homval
    rw [Nat.cast_one, hyP] at h; exact h
  have h1py : (wordVal env op.1 : Fq) = 1 + P.y := by
    have hq1 : q - 1 < q := by have := one_lt_q_re2; omega
    have h := modSubQ_fq (a := wordVal env y) (b := q - 1) (r := wordVal env op.1) hy hq1 hopval
    rw [h, q_sub_one_fq_re, sub_neg_eq_add, hyP, add_comm]
  have hu_eq : (if P.y = 1 then (1 : Fq) else 1 - P.y) * (wordVal env pu.1 : Fq) = 1 + P.y := by
    have hz := zmod_eq_of_nat_mul_eq hmulU
    rw [mul_comm, h1py] at hz
    by_cases h1 : P.y = 1
    · have he : isY1.eval env = 1 := hY1_iff.mpr h1
      rw [if_pos h1]
      rw [if_pos he] at hdenU
      rw [hdenU, Nat.cast_one] at hz; exact hz
    · have he : isY1.eval env ≠ 1 := fun h => h1 (hY1_iff.mp h)
      rw [if_neg h1]
      rw [if_neg he] at hdenU
      rw [hdenU, h1my] at hz; exact hz
  have hv_eq : (if P.x = 0 then (1 : Fq) else P.x) * (wordVal env pv.1 : Fq) = (wordVal env pu.1 : Fq) := by
    have hz := zmod_eq_of_nat_mul_eq hmulV
    rw [mul_comm] at hz
    by_cases h0 : P.x = 0
    · have he : isX0.eval env = 1 := hX0_iff.mpr h0
      rw [if_pos h0]
      rw [if_pos he] at hdenV
      rw [hdenV, Nat.cast_one] at hz; exact hz
    · have he : isX0.eval env ≠ 1 := fun h => h0 (hX0_iff.mp h)
      rw [if_neg h0]
      rw [if_neg he] at hdenV
      rw [hdenV, hxP] at hz; exact hz
  have hspec := edToMont_circuit_spec hon hu_eq hv_eq
  have hdec : decide (isY1.eval env = 1) = decide (P.y = 1) := by
    by_cases h1 : P.y = 1
    · rw [decide_eq_true (hY1_iff.mpr h1), decide_eq_true h1]
    · have hne : isY1.eval env ≠ 1 := fun h => h1 (hY1_iff.mp h)
      rw [decide_eq_false hne, decide_eq_false h1]
  unfold montRepOfEnv
  rw [hdec]; exact hspec

end Solution.BabyJubJubScalarMulGF2.GF2MontComplete
