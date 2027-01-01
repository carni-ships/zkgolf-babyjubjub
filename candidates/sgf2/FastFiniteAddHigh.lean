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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SignedFallbackMath
import Solution.BabyJubJubScalarMulGF2.TagAddPreHigh
import Solution.BabyJubJubScalarMulGF2.TagGridFastAdd

namespace OptOther10
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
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
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd
open Solution.BabyJubJubScalarMulGF2.WeierTable17
open Solution.BabyJubJubScalarMulGF2.WeierTable17.PairTree
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.Short
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
private theorem count_add_zero' (c : Count) : c + Count.zero = c := by cases c; rfl

def fastFiniteAddHigh (p q : MontRnsWire) : Circuit K MontRnsWire := do
  let r ← tagAddPreHigh p (project q) q.2.2.2.1 q.2.2.2.2
  assertLtQ r.1
  pure r

def fastFiniteAddHighA := tagAddPreHighCost.allocations + 253
def fastFiniteAddHighC := tagAddPreHighCost.constraints + 254

theorem fastFiniteAddHigh_cost (p q : MontRnsWire) : CostIs (fastFiniteAddHigh p q) ⟨fastFiniteAddHighA, fastFiniteAddHighC⟩ := by
  apply costIs_eq (CostIs.bind (tagAddPreHigh_cost p (project q) q.2.2.2.1 q.2.2.2.2) fun r =>
    CostIs.bind (assertLtQ_cost r.1) fun _ => CostIs.pure r)
  rw [countParts tagAddPreHighCost]
  simp only [fastFiniteAddHighA, fastFiniteAddHighC, count_add_mk, count_add_zero']

theorem fastFiniteAddHigh_elab (p q : MontRnsWire) : ElabSpec (fastFiniteAddHigh p q) fastFiniteAddHighA := by
  exact ElabSpec.eq (ElabSpec.bind (tagAddPreHigh_elab p (project q) q.2.2.2.1 q.2.2.2.2) fun r =>
    ElabSpec.bind (assertLtQ_elab r.1) fun _ => ElabSpec.pure r) (by decide)

theorem fastFiniteAddHigh_checked {aff : Prop} (p q : MontRnsWire) (hp : aff → AffineMR p) (hq : aff → AffineMR q) :
    Checked aff (fastFiniteAddHigh p q) AffineMR :=
  Checked.bind (tagAddPreHigh_checked p (project q) q.2.2.2.1 q.2.2.2.2 hp
    (fun h => project_affine (hq h)) (fun h => (hq h).2.2.2.1) (fun h => (hq h).2.2.2.2)) fun r hr =>
  Checked.bind (assertLtQ_checked r.1 (fun h => (hr h).1)) fun _ _ => Checked.pure r hr

theorem fastFiniteAddHigh_safe {n : ℕ} (p q : MontRnsWire) (hp : ReadsMR n p) (hq : ReadsMR n q) :
    Safe n (fastFiniteAddHigh p q) ReadsMR :=
  Safe.bind (tagAddPreHigh_safe p (project q) q.2.2.2.1 q.2.2.2.2 hp
    (project_reads hq) hq.2.2.2.1 hq.2.2.2.2) fun k _ r hr =>
  Safe.bind (assertLtQ_safe r.1 hr.1) fun _ hk _ _ =>
  Safe.pure r fun _ hj => readsMR_mono hr (le_trans hk hj)

theorem fastFiniteAddHigh_sound (e : Environment K) (P Q : Point) (p q : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q) (hp : WeierRnsWireValid e P p) (hq : WeierRnsWireValid e Q q)
    (hi : (montRepOfEnv e (project p)).isInf = false) (hj : (montRepOfEnv e (project q)).isInf = false)
    (hne : (montRepOfEnv e (project p)).u ≠ (montRepOfEnv e (project q)).u) :
    soundJudge e (fastFiniteAddHigh p q) (fun r => WeierRnsWireValid e (add P Q) r) :=
  soundJudge.bind (tagAddPreHigh_sound e P Q p (project q) q.2.2.2.1 q.2.2.2.2 hP hQ
    (weierRnsWireValid_to_noLtX hp) (project_valid hq) hq.2.2.2.1 hq.2.2.2.2 hi hj hne) fun r hr =>
  soundJudge.bind (assertLtQ_sound e r.1) fun _ hlt => soundJudge.pure r ⟨hlt, hr.2⟩

theorem fastFiniteAddHigh_complete (e : ProverEnvironment K) (P Q : Point) (p q : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q) (hp : WeierRnsWireValid e.toEnvironment P p) (hq : WeierRnsWireValid e.toEnvironment Q q)
    (hi : (montRepOfEnv e.toEnvironment (project p)).isInf = false) (hj : (montRepOfEnv e.toEnvironment (project q)).isInf = false)
    (hne : (montRepOfEnv e.toEnvironment (project p)).u ≠ (montRepOfEnv e.toEnvironment (project q)).u) :
    completeJudge e (fastFiniteAddHigh p q) (fun r => WeierRnsWireValid e.toEnvironment (add P Q) r) :=
  completeJudge.bind (tagAddPreHigh_complete e P Q p (project q) q.2.2.2.1 q.2.2.2.2 hP hQ
    hp (project_valid hq) hq.2.2.2.1 hq.2.2.2.2 hi hj hne) fun r hr =>
  completeJudge.bind (assertLtQ_complete e r.1 hr.1) fun _ _ => completeJudge.pure r hr


theorem signedGridAddHigh_sound (e : Environment K) (P Q S : Point)
    (a s : MontRnsWire) (hP : OnCurve P) (hQ : OnCurve Q) (hS : OnCurve S)
    (ann : TagAnn) (i j : ℕ) (hs : smul 2 S ≠ zero)
    (ha : WeierRnsWireValid e (tagAt P Q i j) a)
    (hw : WeierRnsWireValid e (smul 2 S) s) :
    soundJudge e (fastFiniteAddHigh a s)
      (WeierRnsWireValid e (add (tagAt P Q i j) (smul 2 S))) := by
  have hsep := fastGrid_separate hP hQ hS ann i j hs (project_valid hw).2.2 (project_valid ha).2.2
  exact fastFiniteAddHigh_sound e _ _ a s (tagAt_on hP hQ i j) (smul_onCurve hS 2)
    ha hw hsep.2.1 hsep.1 (Ne.symm hsep.2.2)

theorem signedGridAddHigh_complete (e : ProverEnvironment K) (P Q S : Point)
    (a s : MontRnsWire) (hP : OnCurve P) (hQ : OnCurve Q) (hS : OnCurve S)
    (ann : TagAnn) (i j : ℕ) (hs : smul 2 S ≠ zero)
    (ha : WeierRnsWireValid e.toEnvironment (tagAt P Q i j) a)
    (hw : WeierRnsWireValid e.toEnvironment (smul 2 S) s) :
    completeJudge e (fastFiniteAddHigh a s)
      (WeierRnsWireValid e.toEnvironment (add (tagAt P Q i j) (smul 2 S))) := by
  have hsep := fastGrid_separate hP hQ hS ann i j hs (project_valid hw).2.2 (project_valid ha).2.2
  exact fastFiniteAddHigh_complete e _ _ a s (tagAt_on hP hQ i j) (smul_onCurve hS 2)
    ha hw hsep.2.1 hsep.1 (Ne.symm hsep.2.2)










end OptOther10
attribute [irreducible] OptOther10.fastFiniteAddHigh
