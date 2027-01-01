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
import Solution.BabyJubJubScalarMulGF2.MontToEdOpt
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortSign
import Solution.BabyJubJubScalarMulGF2.WeierTable17

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2RnsExtra GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Signed5Witgen
open Solution.BabyJubJubScalarMulGF2.DiscardCarry

private theorem condNegWeierDiscard_valid (env : Environment K) (sign : Wire) (Q : Point) (m : MontWire)
    (hq : WeierWireValid env Q m) {vNeg vOut : Word 254}
    (hvNeg : wordVal env vNeg < q ∧
      wordVal env vNeg = if 0 ≥ wordVal env m.2.1 then 0 - wordVal env m.2.1 else 0 + q - wordVal env m.2.1)
    (hvOut : wordVal env vOut = if sign.eval env = 1 then wordVal env vNeg else wordVal env m.2.1) :
    WeierWireValid env (if sign.eval env = 1 then edNeg Q else Q) (m.1, vOut, m.2.2) := by
  by_cases hs : sign.eval env = 1
  · rw [if_pos hs]; rw [if_pos hs] at hvOut
    refine ⟨hq.1, by rw [hvOut]; exact hvNeg.1, ?_⟩
    have hv_fq : (wordVal env vOut : Fq) = -(wordVal env m.2.1 : Fq) := by
      rw [hvOut, hvNeg.2]
      split_ifs with h0
      · have hm0 : wordVal env m.2.1 = 0 := by omega
        rw [hm0]; simp
      · have hle : wordVal env m.2.1 ≤ q := le_of_lt hq.2.1
        rw [Nat.zero_add, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    have hrep : montRepOfEnv env (m.1, vOut, m.2.2) =
        ⟨(montRepOfEnv env m).u, -(montRepOfEnv env m).v, (montRepOfEnv env m).isInf⟩ := by
      unfold montRepOfEnv; rw [hv_fq]
    rw [hrep]; exact weierRepValid_neg hq.2.2
  · rw [if_neg hs]; rw [if_neg hs] at hvOut
    refine ⟨hq.1, by rw [hvOut]; exact hq.2.1, ?_⟩
    have hrep : montRepOfEnv env (m.1, vOut, m.2.2) = montRepOfEnv env m := by
      unfold montRepOfEnv; rw [hvOut]
    rw [hrep]; exact hq.2.2























/-! ## RNS-exposing variant `signPointDiscardRns` -/

def signPointDiscardRnsCostA : ℕ := 506 + 254 + rnsSubElab + muxRnsWidth
def signPointDiscardRnsCostC : ℕ := 506 + 254 + rnsSubCost.constraints + muxRnsWidth

def signPointDiscardRns (s : Wire) (m : MontRnsWire) : Circuit K MontRnsWire := do
  let (vNeg, wrap) ← OptOther15.modSubQDiscardBorrowConstLeft 0 m.2.1
  let sign := (1 : Wire) + s
  let vOut ← muxWord sign vNeg m.2.1
  let kR := OptOther15.muxRnsConst wrap (q : ℤ) 0
  let vNegR ← rnsSub kR m.2.2.2.2
  let vOutR ← muxRns sign vNegR m.2.2.2.2
  pure (m.1, vOut, m.2.2.1, m.2.2.2.1, vOutR)

theorem signPointDiscardRns_cost (s : Wire) (m : MontRnsWire) :
    CostIs (signPointDiscardRns s m) ⟨signPointDiscardRnsCostA, signPointDiscardRnsCostC⟩ :=
  costIs_eq
    (CostIs.bind (OptOther15.modSubQDiscardBorrowConstLeft_cost 0 m.2.1) fun vw =>
     CostIs.bind (muxWord_cost (1 + s) vw.1 m.2.1) fun vOut =>
     CostIs.bind (rnsSub_cost (OptOther15.muxRnsConst vw.2 (q : ℤ) 0) m.2.2.2.2) fun vNegR =>
     CostIs.bind (muxRns_cost (1 + s) vNegR m.2.2.2.2) fun vOutR =>
     CostIs.pure _)
    (by
      have hsub : rnsSubCost.constraints = rnsSubElab := rfl
      simp only [signPointDiscardRnsCostA, signPointDiscardRnsCostC, OptOther15.modSubQDiscardBorrowConstLeftCost,
        muxRnsWidth, rnsSubCost, rnsSubElab, count_add_mk, hsub]
      rfl)

theorem signPointDiscardRns_elab (s : Wire) (m : MontRnsWire) :
    ElabSpec (signPointDiscardRns s m) signPointDiscardRnsCostA :=
  ElabSpec.eq
    (ElabSpec.bind (OptOther15.modSubQDiscardBorrowConstLeft_elab 0 m.2.1) fun vw =>
     ElabSpec.bind (muxWord_elab (1 + s) vw.1 m.2.1) fun vOut =>
     ElabSpec.bind (rnsSub_elab (OptOther15.muxRnsConst vw.2 (q : ℤ) 0) m.2.2.2.2) fun vNegR =>
     ElabSpec.bind (muxRns_elab (1 + s) vNegR m.2.2.2.2) fun vOutR =>
     ElabSpec.pure _)
    (by simp only [signPointDiscardRnsCostA, OptOther15.modSubQDiscardBorrowConstLeft_elab, muxRnsWidth,
      rnsSubElab]; omega)

theorem signPointDiscardRns_checked {aff : Prop} (s : Wire) (m : MontRnsWire)
    (hs : aff → Affine s) (hm : aff → AffineMR m) :
    Checked aff (signPointDiscardRns s m) AffineMR :=
  Checked.bind (OptOther15.modSubQDiscardBorrowConstLeft_checked 0 m.2.1
    (fun h => (hm h).2.1)) fun vw hvw =>
  Checked.bind (muxWord_checked (1 + s) vw.1 m.2.1 (fun h => affine_add (affine_const 1) (hs h))
    (fun h => (hvw h).1) (fun h => (hm h).2.1)) fun vOut hvOut =>
  Checked.bind (rnsSub_checked
    (fun h => OptOther15.muxRnsConst_affine vw.2 (q : ℤ) 0 (hvw h).2)
    (fun h => (hm h).2.2.2.2)) fun vNegR hvNegR =>
  Checked.bind (muxRns_checked (1 + s) vNegR m.2.2.2.2 (fun h => affine_add (affine_const 1) (hs h))
    hvNegR (fun h => (hm h).2.2.2.2)) fun vOutR hvOutR =>
  Checked.pure (m.1, vOut, m.2.2.1, m.2.2.2.1, vOutR) fun h =>
    ⟨(hm h).1, hvOut h, (hm h).2.2.1, (hm h).2.2.2.1, hvOutR h⟩

theorem signPointDiscardRns_safe {k : ℕ} (s : Wire) (m : MontRnsWire)
    (hs : Reads k s) (hm : ReadsMR k m) : Safe k (signPointDiscardRns s m) ReadsMR :=
  Safe.bind (OptOther15.modSubQDiscardBorrowConstLeft_safe 0 m.2.1
    hm.2.1) fun _ h1 vw hvw =>
  Safe.bind (muxWord_safe (1 + s) vw.1 m.2.1 (Reads.add (Reads.const _ 1) (hs.mono h1))
    hvw.1 (readsW_mono hm.2.1 h1)) fun _ h2 vOut hvOut =>
  Safe.bind (rnsSub_safe
    (OptOther15.muxRnsConst_reads vw.2 (q : ℤ) 0 (hvw.2.mono h2))
    (rnsReads_mono (le_trans h1 h2) hm.2.2.2.2)) fun _ h3 vNegR hvNegR =>
  Safe.bind (muxRns_safe (1 + s) vNegR m.2.2.2.2
    (Reads.add (Reads.const _ 1) (hs.mono (le_trans h1 (le_trans h2 h3))))
    (hvNegR)
    (rnsReads_mono (le_trans h1 (le_trans h2 h3)) hm.2.2.2.2)) fun _ h4 vOutR hvOutR =>
  Safe.pure (m.1, vOut, m.2.2.1, m.2.2.2.1, vOutR) fun _ h5 =>
    ⟨readsW_mono hm.1 (le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 h5)))),
     readsW_mono hvOut (le_trans h3 (le_trans h4 h5)),
     (hm.2.2.1).mono (le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 h5)))),
     rnsReads_mono (le_trans h1 (le_trans h2 (le_trans h3 (le_trans h4 h5)))) hm.2.2.2.1,
     rnsReads_mono h5 hvOutR⟩


private theorem rnsNeg_math (env : Environment K) {v vNeg : Word 254} {wrap : Wire}
    (hv : wordVal env v < q)
    (hvn : wordVal env vNeg = if 0 ≥ wordVal env v then 0 - wordVal env v else 0 + q - wordVal env v)
    (hw : (wrap.eval env).val = if 0 ≥ wordVal env v then 0 else 1) :
    (wordVal env vNeg : ℤ) =
      (if wrap.eval env = 1 then (q : ℤ) else 0) - (wordVal env v : ℤ) := by
  by_cases h0 : 0 ≥ wordVal env v
  · have hv0 : wordVal env v = 0 := by omega
    have hw0 : (wrap.eval env).val = 0 := by rw [hw, if_pos h0]
    have hne : wrap.eval env ≠ 1 := by
      intro he
      have hv1 : (wrap.eval env).val = 1 := by rw [he]; decide
      omega
    have hvn0 : wordVal env vNeg = 0 := by rw [hvn, if_pos h0, hv0]
    rw [if_neg hne, hvn0, hv0]; simp
  · have hw1 : (wrap.eval env).val = 1 := by rw [hw, if_neg h0]
    have he : wrap.eval env = 1 := (f2_eval_eq_one_iff _).mpr hw1
    have hvn1 : wordVal env vNeg = q - wordVal env v := by rw [hvn, if_neg h0]; omega
    have hle : wordVal env v ≤ q := le_of_lt hv
    rw [if_pos he, hvn1, Nat.cast_sub hle]

theorem signPointDiscardRns_sound (e : Environment K) (s : Wire) (P : Point) (m : MontRnsWire)
    (hm : WeierRnsWireValid e P m) :
    soundJudge e (signPointDiscardRns s m) (fun r => WeierRnsWireValid e (signedBase (s.eval e).val P) r) := by
  rw [← signedValue e s P]
  unfold signPointDiscardRns
  refine soundJudge.bind (OptOther15.modSubQDiscardBorrowConstLeft_sound e 0 m.2.1
    (by decide : 0 < q) hm.2.1) fun vw hvw => ?_
  unfold OptOther15.ModSubQDiscardBorrowSpec at hvw
  rw [wordVal_constWord, Nat.zero_mod] at hvw
  refine soundJudge.bind (muxWord_sound e (1 + s) vw.1 m.2.1) fun vOut hvOut => ?_
  have hkR : RnsRepresents e (OptOther15.muxRnsConst vw.2 (q : ℤ) 0)
      (if vw.2.eval e = 1 then (q : ℤ) else 0) :=
    OptOther15.muxRnsConst_represents e vw.2 (q : ℤ) 0
  refine soundJudge.bind (rnsSub_sound e hkR hm.2.2.2.2) fun vNegR hvNegR => ?_
  have hvn : (wordVal e vw.1 : ℤ) =
      (if vw.2.eval e = 1 then (q : ℤ) else 0) - (wordVal e m.2.1 : ℤ) :=
    rnsNeg_math e hm.2.1 hvw.2.1 hvw.2.2
  have hvNegR' : RnsRepresents e vNegR (wordVal e vw.1) := by
    rw [hvn]; exact hvNegR
  refine soundJudge.bind (muxRns_sound e (1 + s) vNegR m.2.2.2.2 hvNegR' hm.2.2.2.2) fun vOutR hvOutR => ?_
  have hvOutR' : RnsRepresents e vOutR (wordVal e vOut) := by
    have hcast : (((if (1 + s).eval e = 1 then wordVal e vw.1 else wordVal e m.2.1 : ℕ) : ℤ)
        = (if (1 + s).eval e = 1 then (wordVal e vw.1 : ℤ) else (wordVal e m.2.1 : ℤ))) := by
      split <;> rfl
    rw [hvOut, hcast]; exact hvOutR
  have hW := condNegWeierDiscard_valid e (1 + s) P (m.1, m.2.1, m.2.2.1) ⟨hm.1, hm.2.1, hm.2.2.1⟩
    ⟨hvw.1, hvw.2.1⟩ hvOut
  refine soundJudge.pure (m.1, vOut, m.2.2.1, m.2.2.2.1, vOutR) ⟨hW.1, hW.2.1, hW.2.2, hm.2.2.2.1, hvOutR'⟩

theorem signPointDiscardRns_complete (e : ProverEnvironment K) (s : Wire) (P : Point) (m : MontRnsWire)
    (hm : WeierRnsWireValid e.toEnvironment P m) :
    completeJudge e (signPointDiscardRns s m) (fun r => WeierRnsWireValid e.toEnvironment (signedBase (s.eval e.toEnvironment).val P) r) := by
  rw [← signedValue e.toEnvironment s P]
  unfold signPointDiscardRns
  refine completeJudge.bind (OptOther15.modSubQDiscardBorrowConstLeft_complete e 0 m.2.1
    (by decide : 0 < q) hm.2.1) fun vw hvw => ?_
  unfold OptOther15.ModSubQDiscardBorrowSpec at hvw
  rw [wordVal_constWord, Nat.zero_mod] at hvw
  refine completeJudge.bind (muxWord_complete e (1 + s) vw.1 m.2.1) fun vOut hvOut => ?_
  have hkR : RnsRepresents e.toEnvironment (OptOther15.muxRnsConst vw.2 (q : ℤ) 0)
      (if vw.2.eval e.toEnvironment = 1 then (q : ℤ) else 0) :=
    OptOther15.muxRnsConst_represents e.toEnvironment vw.2 (q : ℤ) 0
  refine completeJudge.bind (rnsSub_complete e hkR hm.2.2.2.2) fun vNegR hvNegR => ?_
  have hvn : (wordVal e.toEnvironment vw.1 : ℤ) =
      (if vw.2.eval e.toEnvironment = 1 then (q : ℤ) else 0) - (wordVal e.toEnvironment m.2.1 : ℤ) :=
    rnsNeg_math e.toEnvironment hm.2.1 hvw.2.1 hvw.2.2
  have hvNegR' : RnsRepresents e.toEnvironment vNegR (wordVal e.toEnvironment vw.1) := by
    rw [hvn]; exact hvNegR
  refine completeJudge.bind (muxRns_complete e (1 + s) vNegR m.2.2.2.2 hvNegR' hm.2.2.2.2) fun vOutR hvOutR => ?_
  have hvOutR' : RnsRepresents e.toEnvironment vOutR (wordVal e.toEnvironment vOut) := by
    have hcast : (((if (1 + s).eval e.toEnvironment = 1 then wordVal e.toEnvironment vw.1 else wordVal e.toEnvironment m.2.1 : ℕ) : ℤ)
        = (if (1 + s).eval e.toEnvironment = 1 then (wordVal e.toEnvironment vw.1 : ℤ) else (wordVal e.toEnvironment m.2.1 : ℤ))) := by
      split <;> rfl
    rw [hvOut, hcast]; exact hvOutR
  have hW := condNegWeierDiscard_valid e.toEnvironment (1 + s) P (m.1, m.2.1, m.2.2.1) ⟨hm.1, hm.2.1, hm.2.2.1⟩
    ⟨hvw.1, hvw.2.1⟩ hvOut
  refine completeJudge.pure (m.1, vOut, m.2.2.1, m.2.2.2.1, vOutR) ⟨hW.1, hW.2.1, hW.2.2, hm.2.2.2.1, hvOutR'⟩







end Solution.BabyJubJubScalarMulGF2.Short
