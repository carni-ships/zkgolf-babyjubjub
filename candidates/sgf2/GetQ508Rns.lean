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
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Solution.BabyJubJubScalarMulGF2.Point508IR
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ReuseCheckCurve
import Solution.BabyJubJubScalarMulGF2.ShortBits
import Solution.BabyJubJubScalarMulGF2.ShortWitness

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open GF2Witgen

private theorem count_add_zero_q (c : Count) : c + Count.zero = c := by cases c; rfl

def getQ508Rns (k x y : Word 254) : Circuit K ((Word 254 × Word 254) × RnsVal × RnsVal) := do
  let w ← point508Witness (upper k) x y
  let (xR, yR) ← Direct.checkCurveReuseRns w.1 w.2
  pure (w, xR, yR)

def getQ508RnsCost : Count := ⟨508,0⟩ + (Direct.checkCurveReuseRnsCost + Count.zero)
def getQ508RnsA : ℕ := 508 + (Direct.checkCurveReuseRnsElab + 0)

theorem getQ508Rns_cost (k x y : Word 254) :
    CostIs (getQ508Rns k x y) getQ508RnsCost :=
  costIs_eq
    (CostIs.bind (point508Witness_cost _ _ _) fun w =>
     CostIs.bind (Direct.checkCurveReuseRns_cost w.1 w.2) fun r =>
     CostIs.pure _)
    (by simp only [getQ508RnsCost, count_add_zero_q])

theorem getQ508Rns_elab (k x y : Word 254) :
    ElabSpec (getQ508Rns k x y) getQ508RnsA :=
  ElabSpec.eq
    (ElabSpec.bind (point508Witness_elab _ _ _) fun w =>
     ElabSpec.bind (Direct.checkCurveReuseRns_elab w.1 w.2) fun r =>
     ElabSpec.pure _)
    (by simp only [getQ508RnsA])

theorem getQ508Rns_checked {aff : Prop} (k x y : Word 254) :
    Checked aff (getQ508Rns k x y)
      (fun r => GF2Core.AffineW r.1.1 ∧ GF2Core.AffineW r.1.2 ∧ RnsAffine r.2.1 ∧ RnsAffine r.2.2) :=
  Checked.bind (point508Witness_checked _ _ _) fun w hw =>
  Checked.bind (Direct.checkCurveReuseRns_checked w.1 w.2 (fun h => (hw h).1) (fun h => (hw h).2)) fun r hr =>
  Checked.pure _ fun h => ⟨(hw h).1, (hw h).2, (hr h).1, (hr h).2⟩

theorem getQ508Rns_safe {m : ℕ} (k x y : Word 254)
    (hk : ReadsW m k) (hx : ReadsW m x) (hy : ReadsW m y) :
    Safe m (getQ508Rns k x y)
      (fun j r => ReadsW j r.1.1 ∧ ReadsW j r.1.2 ∧ RnsReads j r.2.1 ∧ RnsReads j r.2.2) :=
  Safe.bind (point508Witness_safe (upper k) x y (upper_ok hk (reads_constWord _ _ _)) hx hy)
    fun j hj w hw =>
  Safe.bind (Direct.checkCurveReuseRns_safe w.1 w.2 hw.1 hw.2)
    fun l hl r hr =>
  Safe.pure (w, r.1, r.2) fun _ h' =>
    ⟨readsW_mono hw.1 (le_trans hl h'), readsW_mono hw.2 (le_trans hl h'),
     rnsReads_mono h' hr.1, rnsReads_mono h' hr.2⟩

theorem getQ508Rns_sound (e : Environment K) (k x y : Word 254) :
    soundJudge e (getQ508Rns k x y) (fun r =>
      CurveValid e r.1.1 r.1.2 ∧
      RnsRepresents e r.2.1 (wordVal e r.1.1) ∧
      RnsRepresents e r.2.2 (wordVal e r.1.2)) :=
  soundJudge.bind (point508Witness_sound e _ _ _) fun w _ =>
  soundJudge.bind (Direct.checkCurveReuseRns_sound e w.1 w.2) fun r hr =>
  soundJudge.pure (w, r.1, r.2) hr

private theorem word_match508_q (e : Environment K) (x y : Word 254) (R : Point)
    (ex : wordVal e x = R.x.val) (ey : wordVal e y = R.y.val) :
    pointOf e x y = R := by
  unfold pointOf
  rw [ex,ey,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

private theorem witness_spec508_q (e : Environment K) (k : Word 254) (P : Point) (hp : OnCurve P) :
    Specs.BabyJubJub.mul (wordVal e (upper k)) P = smul (wordVal e k / 8) P :=
  (mul_eq_smul hp (wordVal_lt e (upper k))).trans (congrArg (fun a => smul a P) (upper_val e k))

theorem getQ508Rns_complete (e : ProverEnvironment K) (k x y : Word 254)
    (hp : CurveValid e.toEnvironment x y) :
    completeJudge e (getQ508Rns k x y) (fun r =>
      CurveValid e.toEnvironment r.1.1 r.1.2 ∧
      pointOf e.toEnvironment r.1.1 r.1.2 =
        smul (wordVal e.toEnvironment k / 8) (pointOf e.toEnvironment x y) ∧
      RnsRepresents e.toEnvironment r.2.1 (wordVal e.toEnvironment r.1.1) ∧
      RnsRepresents e.toEnvironment r.2.2 (wordVal e.toEnvironment r.1.2)) := by
  refine completeJudge.bind (point508Witness_complete e (upper k) x y hp.1 hp.2.1 hp.2.2)
    fun w hw => ?_
  obtain ⟨hx,hy,ex,ey⟩ := hw
  have he : pointOf e.toEnvironment w.1 w.2 =
      smul (wordVal e.toEnvironment k / 8) (pointOf e.toEnvironment x y) := by
    exact (word_match508_q e.toEnvironment w.1 w.2 _ ex ey).trans
      (witness_spec508_q e.toEnvironment k (pointOf e.toEnvironment x y) hp.2.2)
  have hq : CurveValid e.toEnvironment w.1 w.2 := by
    refine ⟨hx,hy,?_⟩
    change OnCurve (pointOf e.toEnvironment w.1 w.2)
    rw [he]
    exact smul_onCurve hp.2.2 _
  refine completeJudge.bind (Direct.checkCurveReuseRns_complete e w.1 w.2 hq) fun r hr => ?_
  exact completeJudge.pure (w, r.1, r.2) ⟨hq, he, hr.1, hr.2⟩

end Solution.BabyJubJubScalarMulGF2.Short
