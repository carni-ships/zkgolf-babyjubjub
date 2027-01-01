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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ConstSkip
import Solution.BabyJubJubScalarMulGF2.DiscardEdToMontFirstComplete
import Solution.BabyJubJubScalarMulGF2.DiscardEdToMontFirstDefs
import Solution.BabyJubJubScalarMulGF2.DiscardEdToMontFirstSound
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep

namespace Solution.BabyJubJubScalarMulGF2.WeierWindow5Signed

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits)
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
open Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Signed5Recode
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd
open Solution.BabyJubJubScalarMulGF2.WeierTable17
open Solution.BabyJubJubScalarMulGF2.DiscardCarry

private theorem q_sub_A3_lt_fw : q - A3_nat < q := by decide
private theorem q_sub_A3_mod_fw : (q - A3_nat) % 2 ^ 254 = q - A3_nat := by decide

private theorem modSubQ_q_sub_A3_fq_fw (env : Environment K) {a b uW : Word 254}
    (ha : wordVal env a < q) (hb : wordVal env b = q - A3_nat)
    (hspec : wordVal env a ≥ wordVal env b → wordVal env uW = wordVal env a - wordVal env b)
    (hspec2 : ¬(wordVal env a ≥ wordVal env b) → wordVal env uW = wordVal env a + q - wordVal env b) :
    (wordVal env uW : Fq) = (wordVal env a : Fq) + A3 := by
  have hle_a : wordVal env a ≤ q := le_of_lt ha
  have hq_cast : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
  have hA3_le : A3_nat ≤ q := le_of_lt A3_nat_lt_q
  by_cases hge : wordVal env a ≥ wordVal env b
  · rw [hspec hge, hb]
    have hge' : q - A3_nat ≤ wordVal env a := by omega
    rw [Nat.cast_sub hge', Nat.cast_sub hA3_le, hq_cast, zero_sub, sub_neg_eq_add]; rfl
  · rw [hspec2 hge, hb]
    have hge' : q - A3_nat ≤ wordVal env a + q := by omega
    rw [Nat.cast_sub hge', Nat.cast_add, Nat.cast_sub hA3_le, hq_cast, _root_.add_zero, zero_sub, sub_neg_eq_add]; rfl

def edToWeierDiscardRnsFirstCostA : ℕ := edToMontDiscardFirstCostA + OptSelector1.rnsModSubQConstQA3Elab
def edToWeierDiscardRnsFirstCostC : ℕ := edToMontDiscardFirstCostC + OptSelector1.rnsModSubQConstQA3Cost.constraints

def edToWeierCircuitDiscardRnsFirst (x y : Word 254) : Circuit K MontRnsWire := do
  let (m, uR, vR) ← edToMontCircuitDiscardRnsFirst x y
  let (uW, _, uWR) ← OptSelector1.rnsModSubQConstQA3 m.1 uR
  pure (uW, m.2.1, m.2.2, uWR, vR)

theorem edToWeierCircuitDiscardRnsFirst_cost (x y : Word 254) :
    CostIs (edToWeierCircuitDiscardRnsFirst x y)
      ⟨edToWeierDiscardRnsFirstCostA, edToWeierDiscardRnsFirstCostC⟩ :=
  costIs_eq
    (CostIs.bind (edToMontCircuitDiscardRnsFirst_cost x y) fun r =>
     CostIs.bind (OptSelector1.rnsModSubQConstQA3_cost r.1.1 r.2.1) fun _ =>
     CostIs.pure _)
    (by simp only [edToWeierDiscardRnsFirstCostA, edToWeierDiscardRnsFirstCostC,
      OptSelector1.rnsModSubQConstQA3Elab, OptSelector1.rnsModSubQConstQA3Cost]; rfl)

theorem edToWeierCircuitDiscardRnsFirst_elab (x y : Word 254) :
    ElabSpec (edToWeierCircuitDiscardRnsFirst x y) edToWeierDiscardRnsFirstCostA :=
  ElabSpec.eq
    (ElabSpec.bind (edToMontCircuitDiscardRnsFirst_elab x y) fun r =>
     ElabSpec.bind (OptSelector1.rnsModSubQConstQA3_elab r.1.1 r.2.1) fun _ =>
     ElabSpec.pure _)
    (by simp only [edToWeierDiscardRnsFirstCostA, OptSelector1.rnsModSubQConstQA3Elab]; omega)

theorem edToWeierCircuitDiscardRnsFirst_checked {aff : Prop} (x y : Word 254)
    (hx : aff → GF2Core.AffineW x) (hy : aff → GF2Core.AffineW y) :
    Checked aff (edToWeierCircuitDiscardRnsFirst x y) AffineMR :=
  Checked.bind (edToMontCircuitDiscardRnsFirst_checked x y hx hy) fun r hr =>
  Checked.bind (OptSelector1.rnsModSubQConstQA3_checked r.1.1 r.2.1
    (fun h => (hr h).1.1) (fun h => (hr h).2.1)) fun uw huw =>
  Checked.pure (uw.1, r.1.2.1, r.1.2.2, uw.2.2, r.2.2) fun h =>
    ⟨(huw h).1, (hr h).1.2.1, (hr h).1.2.2, (huw h).2.2, (hr h).2.2⟩

theorem edToWeierCircuitDiscardRnsFirst_safe {n : ℕ} (x y : Word 254)
    (hx : ReadsW n x) (hy : ReadsW n y) :
    Safe n (edToWeierCircuitDiscardRnsFirst x y) ReadsMR :=
  Safe.bind (edToMontCircuitDiscardRnsFirst_safe x y hx hy) fun _ h1 r hr =>
  Safe.bind (OptSelector1.rnsModSubQConstQA3_safe r.1.1 r.2.1
    hr.1.1 hr.2.1) fun _ h2 uw huw =>
  Safe.pure (uw.1, r.1.2.1, r.1.2.2, uw.2.2, r.2.2) fun _ h3 =>
    ⟨huw.1.mono h3, readsW_mono hr.1.2.1 (le_trans h2 h3),
      hr.1.2.2.mono (le_trans h2 h3),
      rnsReads_mono h3 huw.2.2,
      rnsReads_mono (le_trans h2 h3) hr.2.2⟩

theorem edToWeierCircuitDiscardRnsFirst_sound (env : Environment K) (x y : Word 254) (P : Point)
    (hx : wordVal env x < q) (hy : wordVal env y < q)
    (hxP : (wordVal env x : Fq) = P.x) (hyP : (wordVal env y : Fq) = P.y)
    (hP : OnCurve P) :
    soundJudge env (edToWeierCircuitDiscardRnsFirst x y) (fun r => WeierRnsWireValid env P r) :=
  soundJudge.bind (edToMontCircuitDiscardRnsFirst_sound env x y P hx hy hxP hyP hP) fun r hr =>
  soundJudge.bind (OptSelector1.rnsModSubQConstQA3_sound env r.1.1 r.2.1 hr.1.1 hr.2.1) fun uw huw => by
    have hb : wordVal env (constWord 254 (q - A3_nat)) = q - A3_nat := by
      rw [wordVal_constWord, q_sub_A3_mod_fw]
    have hu_fq : (wordVal env uw.1 : Fq) = (wordVal env r.1.1 : Fq) + A3 := by
      have hs1 : wordVal env r.1.1 ≥ wordVal env (constWord 254 (q - A3_nat)) →
          wordVal env uw.1 = wordVal env r.1.1 - wordVal env (constWord 254 (q - A3_nat)) := by
        intro h
        have h' : wordVal env r.1.1 ≥ q - A3_nat := by rwa [hb] at h
        rw [huw.2.1, if_pos h', hb]
      have hs2 : ¬(wordVal env r.1.1 ≥ wordVal env (constWord 254 (q - A3_nat))) →
          wordVal env uw.1 = wordVal env r.1.1 + q - wordVal env (constWord 254 (q - A3_nat)) := by
        intro h
        have h' : ¬(wordVal env r.1.1 ≥ q - A3_nat) := by rwa [hb] at h
        rw [huw.2.1, if_neg h', hb]
      exact modSubQ_q_sub_A3_fq_fw env hr.1.1 hb hs1 hs2
    refine soundJudge.pure (uw.1, r.1.2.1, r.1.2.2, uw.2.2, r.2.2) ⟨huw.1, hr.1.2.1, ?_, huw.2.2.2, hr.2.2⟩
    rw [weierRepValid_iff]
    have hrep : ({ u := (montRepOfEnv env (uw.1, r.1.2.1, r.1.2.2)).u - A3,
                   v := (montRepOfEnv env (uw.1, r.1.2.1, r.1.2.2)).v,
                   isInf := (montRepOfEnv env (uw.1, r.1.2.1, r.1.2.2)).isInf } : MontRep) =
        montRepOfEnv env r.1 := by
      unfold montRepOfEnv; rw [hu_fq, add_sub_cancel_right]
    rw [hrep]; exact hr.1.2.2

theorem edToWeierCircuitDiscardRnsFirst_complete (env : ProverEnvironment K) (x y : Word 254) (P : Point)
    (hx : wordVal env.toEnvironment x < q) (hy : wordVal env.toEnvironment y < q)
    (hxP : (wordVal env.toEnvironment x : Fq) = P.x)
    (hyP : (wordVal env.toEnvironment y : Fq) = P.y)
    (hP : OnCurve P) :
    completeJudge env (edToWeierCircuitDiscardRnsFirst x y) (fun r => WeierRnsWireValid env.toEnvironment P r) :=
  completeJudge.bind (edToMontCircuitDiscardRnsFirst_complete env x y P hx hy hxP hyP hP) fun r hr =>
  completeJudge.bind (OptSelector1.rnsModSubQConstQA3_complete env r.1.1 r.2.1 hr.1.1 hr.2.1) fun uw huw => by
    have hb : wordVal env.toEnvironment (constWord 254 (q - A3_nat)) = q - A3_nat := by
      rw [wordVal_constWord, q_sub_A3_mod_fw]
    have hu_fq : (wordVal env.toEnvironment uw.1 : Fq) = (wordVal env.toEnvironment r.1.1 : Fq) + A3 := by
      have hs1 : wordVal env.toEnvironment r.1.1 ≥ wordVal env.toEnvironment (constWord 254 (q - A3_nat)) →
          wordVal env.toEnvironment uw.1 = wordVal env.toEnvironment r.1.1 - wordVal env.toEnvironment (constWord 254 (q - A3_nat)) := by
        intro h
        have h' : wordVal env r.1.1 ≥ q - A3_nat := by rwa [hb] at h
        rw [huw.2.1, if_pos h', hb]
      have hs2 : ¬(wordVal env.toEnvironment r.1.1 ≥ wordVal env.toEnvironment (constWord 254 (q - A3_nat))) →
          wordVal env.toEnvironment uw.1 = wordVal env.toEnvironment r.1.1 + q - wordVal env.toEnvironment (constWord 254 (q - A3_nat)) := by
        intro h
        have h' : ¬(wordVal env r.1.1 ≥ q - A3_nat) := by rwa [hb] at h
        rw [huw.2.1, if_neg h', hb]
      exact modSubQ_q_sub_A3_fq_fw env.toEnvironment hr.1.1 hb hs1 hs2
    refine completeJudge.pure (uw.1, r.1.2.1, r.1.2.2, uw.2.2, r.2.2) ⟨huw.1, hr.1.2.1, ?_, huw.2.2.2, hr.2.2⟩
    rw [weierRepValid_iff]
    have hrep : ({ u := (montRepOfEnv env.toEnvironment (uw.1, r.1.2.1, r.1.2.2)).u - A3,
                   v := (montRepOfEnv env.toEnvironment (uw.1, r.1.2.1, r.1.2.2)).v,
                   isInf := (montRepOfEnv env.toEnvironment (uw.1, r.1.2.1, r.1.2.2)).isInf } : MontRep) =
        montRepOfEnv env.toEnvironment r.1 := by
      unfold montRepOfEnv; rw [hu_fq, add_sub_cancel_right]
    rw [hrep]; exact hr.1.2.2










end Solution.BabyJubJubScalarMulGF2.WeierWindow5Signed
