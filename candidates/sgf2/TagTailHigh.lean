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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagTail
import Solution.BabyJubJubScalarMulGF2.WeierRnsAddHigh

namespace OptOther11

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open Solution.BabyJubJubScalarMulGF2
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
open Solution.BabyJubJubScalarMulGF2.Short

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def tagTailAddHigh (acc p : MontRnsWire) (b : Wire) : Circuit K MontRnsWire := do
  let x ← tagCond b p
  let isV0 ← isZeroWordFast acc.2.1
  weierAddRnsPre acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0

def tagTailAddHighA := 1 + 253 + weierAddRnsPreElab
def tagTailAddHighC := 1 + 253 + weierAddRnsPreCost.constraints

theorem tagTailAddHigh_cost (acc p : MontRnsWire) (b : Wire) :
    CostIs (tagTailAddHigh acc p b) ⟨tagTailAddHighA, tagTailAddHighC⟩ :=
  costIs_eq (CostIs.bind (tagCond_cost b p) fun x =>
    CostIs.bind (isZeroWordFast_cost acc.2.1) fun isV0 =>
    weierAddRnsPre_cost acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0) (by
    rw [countParts weierAddRnsPreCost]
    simp only [tagTailAddHighA, tagTailAddHighC, ← weierAddRnsPreCost_alloc, count_add_mk]
    congr 1 <;> omega)

theorem tagTailAddHigh_elab (acc p : MontRnsWire) (b : Wire) :
    ElabSpec (tagTailAddHigh acc p b) tagTailAddHighA :=
  ElabSpec.eq (ElabSpec.bind (tagCond_elab b p) fun x =>
    ElabSpec.bind (isZeroWordFast_elab acc.2.1) fun isV0 =>
    weierAddRnsPre_elab acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0) (by simp [tagTailAddHighA]; omega)

theorem tagTailAddHigh_checked {aff : Prop} (acc p : MontRnsWire) (b : Wire)
    (ha : aff → AffineMR acc) (hp : aff → AffineMR p) (hb : aff → Affine b) :
    Checked aff (tagTailAddHigh acc p b) AffineMR :=
  Checked.bind (tagCond_checked b p hb hp) fun x hx =>
  Checked.bind (isZeroWordFast_checked acc.2.1 (fun h => (ha h).2.1)) fun isV0 hisV0 =>
  weierAddRnsPre_checked acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0 ha
    (fun h => ⟨(hx h).1, (hx h).2.1, (hx h).2.2.1⟩) (fun h => (hx h).2.2.2.1) (fun h => (hx h).2.2.2.2) hisV0

theorem tagTailAddHigh_safe {n : ℕ} (acc p : MontRnsWire) (b : Wire)
    (ha : ReadsMR n acc) (hp : ReadsMR n p) (hb : Reads n b) :
    Safe n (tagTailAddHigh acc p b) ReadsMR :=
  Safe.bind (tagCond_safe b p hb hp) fun _ h x hx =>
  Safe.bind (isZeroWordFast_safe acc.2.1 (readsMR_mono ha h).2.1) fun _ h2 isV0 hisV0 =>
  have hx2 := readsMR_mono hx h2
  weierAddRnsPre_safe acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0
    (readsMR_mono ha (le_trans h h2)) ⟨hx2.1, hx2.2.1, hx2.2.2.1⟩ hx2.2.2.2.1 hx2.2.2.2.2 hisV0

theorem tagTailAddHigh_sound (e : Environment K) {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (acc p : MontRnsWire) (b : Wire) (i j : ℕ)
    (ha : WeierRnsWireValid e (joint P Q i j) acc) (hp : WeierRnsWireValid e P p) :
    soundJudge e (tagTailAddHigh acc p b) (WeierRnsWireValid e (joint P Q (i + (b.eval e).val) j)) := by
  refine soundJudge.bind (tagCond_sound e P b p hp) fun x hx => ?_
  refine soundJudge.bind (isZeroWordFast_sound e acc.2.1) fun isV0 hisV0 => ?_
  refine soundJudge.weaken (weierAddRnsPre_sound e _ _ acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0
    (joint_on hP hQ _ _) (smul_onCurve hP _) ha ⟨hx.1, hx.2.1, hx.2.2.1⟩ hx.2.2.2.1 hx.2.2.2.2 hisV0) fun r hr => ?_
  rwa [joint_plus hP hQ] at hr

theorem tagTailAddHigh_complete (e : ProverEnvironment K) {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (acc p : MontRnsWire) (b : Wire) (i j : ℕ)
    (ha : WeierRnsWireValid e.toEnvironment (joint P Q i j) acc) (hp : WeierRnsWireValid e.toEnvironment P p) :
    completeJudge e (tagTailAddHigh acc p b) (WeierRnsWireValid e.toEnvironment (joint P Q (i + (b.eval e.toEnvironment).val) j)) := by
  refine completeJudge.bind (tagCond_complete e P b p hp) fun x hx => ?_
  refine completeJudge.bind (isZeroWordFast_complete e acc.2.1) fun isV0 hisV0 => ?_
  refine completeJudge.weaken (weierAddRnsPre_complete e _ _ acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0
    (joint_on hP hQ _ _) (smul_onCurve hP _) ha ⟨hx.1, hx.2.1, hx.2.2.1⟩ hx.2.2.2.1 hx.2.2.2.2 hisV0) fun r hr => ?_
  rwa [joint_plus hP hQ] at hr

def tagTailAddNoLtXHigh (acc p : MontRnsWire) (b : Wire) : Circuit K MontRnsWire := do
  let x ← tagCond b p
  let isV0 ← isZeroWordFast acc.2.1
  weierAddRnsPreNoLtX acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0

private theorem weierAddRnsPreNoLtXCost_alloc : weierAddRnsPreNoLtXCost.allocations = weierAddRnsPreNoLtXElab := rfl

def tagTailAddNoLtXHighA := 1 + 253 + weierAddRnsPreNoLtXElab
def tagTailAddNoLtXHighC := 1 + 253 + weierAddRnsPreNoLtXCost.constraints

theorem tagTailAddNoLtXHigh_cost (acc p : MontRnsWire) (b : Wire) :
    CostIs (tagTailAddNoLtXHigh acc p b) ⟨tagTailAddNoLtXHighA, tagTailAddNoLtXHighC⟩ :=
  costIs_eq (CostIs.bind (tagCond_cost b p) fun x =>
    CostIs.bind (isZeroWordFast_cost acc.2.1) fun isV0 =>
    weierAddRnsPreNoLtX_cost acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0) (by
    rw [countParts weierAddRnsPreNoLtXCost]
    simp only [tagTailAddNoLtXHighA, tagTailAddNoLtXHighC, ← weierAddRnsPreNoLtXCost_alloc, count_add_mk]
    congr 1 <;> omega)

theorem tagTailAddNoLtXHigh_elab (acc p : MontRnsWire) (b : Wire) :
    ElabSpec (tagTailAddNoLtXHigh acc p b) tagTailAddNoLtXHighA :=
  ElabSpec.eq (ElabSpec.bind (tagCond_elab b p) fun x =>
    ElabSpec.bind (isZeroWordFast_elab acc.2.1) fun isV0 =>
    weierAddRnsPreNoLtX_elab acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0) (by simp [tagTailAddNoLtXHighA]; omega)

theorem tagTailAddNoLtXHigh_checked {aff : Prop} (acc p : MontRnsWire) (b : Wire)
    (ha : aff → AffineMR acc) (hp : aff → AffineMR p) (hb : aff → Affine b) :
    Checked aff (tagTailAddNoLtXHigh acc p b) AffineMR :=
  Checked.bind (tagCond_checked b p hb hp) fun x hx =>
  Checked.bind (isZeroWordFast_checked acc.2.1 (fun h => (ha h).2.1)) fun isV0 hisV0 =>
  weierAddRnsPreNoLtX_checked acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0 ha
    (fun h => ⟨(hx h).1, (hx h).2.1, (hx h).2.2.1⟩) (fun h => (hx h).2.2.2.1) (fun h => (hx h).2.2.2.2) hisV0

theorem tagTailAddNoLtXHigh_safe {n : ℕ} (acc p : MontRnsWire) (b : Wire)
    (ha : ReadsMR n acc) (hp : ReadsMR n p) (hb : Reads n b) :
    Safe n (tagTailAddNoLtXHigh acc p b) ReadsMR :=
  Safe.bind (tagCond_safe b p hb hp) fun _ h x hx =>
  Safe.bind (isZeroWordFast_safe acc.2.1 (readsMR_mono ha h).2.1) fun _ h2 isV0 hisV0 =>
  have hx2 := readsMR_mono hx h2
  weierAddRnsPreNoLtX_safe acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0
    (readsMR_mono ha (le_trans h h2)) ⟨hx2.1, hx2.2.1, hx2.2.2.1⟩ hx2.2.2.2.1 hx2.2.2.2.2 hisV0

theorem tagTailAddNoLtXHigh_sound (e : Environment K) {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (acc p : MontRnsWire) (b : Wire) (i j : ℕ)
    (ha : WeierRnsWireValid e (joint P Q i j) acc) (hp : WeierRnsWireValid e P p) :
    soundJudge e (tagTailAddNoLtXHigh acc p b) (WeierRnsWireValidNoLtX e (joint P Q (i + (b.eval e).val) j)) := by
  refine soundJudge.bind (tagCond_sound e P b p hp) fun x hx => ?_
  refine soundJudge.bind (isZeroWordFast_sound e acc.2.1) fun isV0 hisV0 => ?_
  have hq : WeierWireValid e (smul (b.eval e).val P) (x.1, x.2.1, x.2.2.1) := ⟨hx.1, hx.2.1, hx.2.2.1⟩
  refine soundJudge.weaken (weierAddRnsPreNoLtX_sound e _ _ acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0
    (joint_on hP hQ _ _) (smul_onCurve hP _) ha hq hx.2.2.2.1 hx.2.2.2.2 hisV0) fun r hr => ?_
  rwa [joint_plus hP hQ] at hr

theorem tagTailAddNoLtXHigh_complete (e : ProverEnvironment K) {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (acc p : MontRnsWire) (b : Wire) (i j : ℕ)
    (ha : WeierRnsWireValid e.toEnvironment (joint P Q i j) acc) (hp : WeierRnsWireValid e.toEnvironment P p) :
    completeJudge e (tagTailAddNoLtXHigh acc p b) (WeierRnsWireValid e.toEnvironment (joint P Q (i + (b.eval e.toEnvironment).val) j)) := by
  refine completeJudge.bind (tagCond_complete e P b p hp) fun x hx => ?_
  refine completeJudge.bind (isZeroWordFast_complete e acc.2.1) fun isV0 hisV0 => ?_
  have hq : WeierWireValid e.toEnvironment (smul (b.eval e.toEnvironment).val P) (x.1, x.2.1, x.2.2.1) := ⟨hx.1, hx.2.1, hx.2.2.1⟩
  refine completeJudge.weaken (weierAddRnsPreNoLtX_complete e _ _ acc (x.1, x.2.1, x.2.2.1) x.2.2.2.1 x.2.2.2.2 isV0
    (joint_on hP hQ _ _) (smul_onCurve hP _) ha hq hx.2.2.2.1 hx.2.2.2.2 hisV0) fun r hr => ?_
  rwa [joint_plus hP hQ] at hr













end OptOther11
