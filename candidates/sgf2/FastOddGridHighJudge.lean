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
import Solution.BabyJubJubScalarMulGF2.FastOddGridHigh
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridJudge
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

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
open Solution.BabyJubJubScalarMulGF2.Short
open GF2BatchTileTree
open GF2BatchTileTree.HighWindow
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
attribute [local irreducible] toMontRns fastGridFallback







theorem oddGridBothHighRnsFast_sound (e : Environment K) (P Q : Point) (p q1 : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hp : WeierRnsWireValid e P p) (hq : WeierRnsWireValid e Q q1) :
    soundJudge e (oddGridBothHighRnsFast p q1) (fun r => OddGridValid e (signedFallback P) (signedFallback Q) Q r.1 ∧ WeierRnsWireValid e (smul 2 P) r.2) :=
  soundJudge.bind (OptOther18.weierDblRnsHighRet_sound e P p hP hp) fun p2 hp2 =>
  soundJudge.bind (OptOther18.weierDblRnsHighRet_sound e Q q1 hQ hq) fun q2 hq2 =>
  let hp2' : WeierRnsWireValid e (smul 2 P) p2 := by simpa only [tag_two] using hp2
  let hq2' : WeierRnsWireValid e (smul 2 Q) q2 := by simpa only [tag_two] using hq2
  soundJudge.bind (signedFallback_wire e P p2 hP hp2') fun pf hpf =>
  soundJudge.bind (signedFallback_wire e Q q2 hQ hq2') fun qf hqf =>
  let hr0 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 0 0) tagOrigin := by simpa only [tagAt_zero] using tagOrigin_valid e
  soundJudge.bind (GF2BatchTileTree.signedGridAddHighOrigin_sound e (signedFallback P) (signedFallback Q) (signedFallback P) pf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hP) ann 0 0 (signedFallback_double_ne_zero hP) hr0 hpf) fun a10 ha10 =>
  let h10 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 1 0) a10 := by
    simpa only [tagAt_right (signedFallback_on hP) (signedFallback_on hQ)] using ha10
  soundJudge.bind (signedGridAddHigh_sound e (signedFallback P) (signedFallback Q) (signedFallback P) a10 pf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hP) ann 1 0 (signedFallback_double_ne_zero hP) h10 hpf) fun a20 ha20 =>
  let h20 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 2 0) a20 := by
    simpa only [tagAt_right (signedFallback_on hP) (signedFallback_on hQ)] using ha20
  soundJudge.bind (signedGridAddHigh_sound e (signedFallback P) (signedFallback Q) (signedFallback P) a20 pf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hP) ann 2 0 (signedFallback_double_ne_zero hP) h20 hpf) fun a30 ha30 =>
  let h30 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 3 0) a30 := by
    simpa only [tagAt_right (signedFallback_on hP) (signedFallback_on hQ)] using ha30
  soundJudge.bind (signedGridAddHigh_sound e (signedFallback P) (signedFallback Q) (signedFallback Q) a10 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 1 0 (signedFallback_double_ne_zero hQ) h10 hqf) fun a11 ha11 =>
  let h11 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 1 1) a11 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha11
  soundJudge.bind (signedGridAddHigh_sound e (signedFallback P) (signedFallback Q) (signedFallback Q) a11 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 1 1 (signedFallback_double_ne_zero hQ) h11 hqf) fun a12 ha12 =>
  let h12 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 1 2) a12 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha12
  soundJudge.bind (signedGridAddHigh_sound e (signedFallback P) (signedFallback Q) (signedFallback Q) a12 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 1 2 (signedFallback_double_ne_zero hQ) h12 hqf) fun a13 ha13 =>
  let h13 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 1 3) a13 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha13
  soundJudge.bind (signedGridAddHigh_sound e (signedFallback P) (signedFallback Q) (signedFallback Q) a30 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 3 0 (signedFallback_double_ne_zero hQ) h30 hqf) fun a31 ha31 =>
  let h31 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 3 1) a31 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha31
  soundJudge.bind (signedGridAddHigh_sound e (signedFallback P) (signedFallback Q) (signedFallback Q) a31 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 3 1 (signedFallback_double_ne_zero hQ) h31 hqf) fun a32 ha32 =>
  let h32 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 3 2) a32 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha32
  soundJudge.bind (signedGridAddHigh_sound e (signedFallback P) (signedFallback Q) (signedFallback Q) a32 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 3 2 (signedFallback_double_ne_zero hQ) h32 hqf) fun a33 ha33 =>
  let h33 : WeierRnsWireValid e (tagAt (signedFallback P) (signedFallback Q) 3 3) a33 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha33
  soundJudge.pure _ ⟨⟨h10, h30, h11, h31, h12, h32, h13, h33, hpf, hq2'⟩, hp2'⟩


theorem oddGridBothHighRnsFast_complete (e : ProverEnvironment K) (P Q : Point) (p q1 : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hp : WeierRnsWireValid e.toEnvironment P p) (hq : WeierRnsWireValid e.toEnvironment Q q1) :
    completeJudge e (oddGridBothHighRnsFast p q1) (fun r => OddGridValid e.toEnvironment (signedFallback P) (signedFallback Q) Q r.1 ∧ WeierRnsWireValid e.toEnvironment (smul 2 P) r.2) :=
  completeJudge.bind (OptOther18.weierDblRnsHighRet_complete e P p hP hp) fun p2 hp2 =>
  completeJudge.bind (OptOther18.weierDblRnsHighRet_complete e Q q1 hQ hq) fun q2 hq2 =>
  let hp2' : WeierRnsWireValid e.toEnvironment (smul 2 P) p2 := by simpa only [tag_two] using hp2
  let hq2' : WeierRnsWireValid e.toEnvironment (smul 2 Q) q2 := by simpa only [tag_two] using hq2
  completeJudge.bind (signedFallback_wire_complete e P p2 hP hp2') fun pf hpf =>
  completeJudge.bind (signedFallback_wire_complete e Q q2 hQ hq2') fun qf hqf =>
  let hr0 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 0 0) tagOrigin := by simpa only [tagAt_zero] using tagOrigin_valid e.toEnvironment
  completeJudge.bind (GF2BatchTileTree.signedGridAddHighOrigin_complete e (signedFallback P) (signedFallback Q) (signedFallback P) pf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hP) ann 0 0 (signedFallback_double_ne_zero hP) hr0 hpf) fun a10 ha10 =>
  let h10 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 1 0) a10 := by
    simpa only [tagAt_right (signedFallback_on hP) (signedFallback_on hQ)] using ha10
  completeJudge.bind (signedGridAddHigh_complete e (signedFallback P) (signedFallback Q) (signedFallback P) a10 pf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hP) ann 1 0 (signedFallback_double_ne_zero hP) h10 hpf) fun a20 ha20 =>
  let h20 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 2 0) a20 := by
    simpa only [tagAt_right (signedFallback_on hP) (signedFallback_on hQ)] using ha20
  completeJudge.bind (signedGridAddHigh_complete e (signedFallback P) (signedFallback Q) (signedFallback P) a20 pf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hP) ann 2 0 (signedFallback_double_ne_zero hP) h20 hpf) fun a30 ha30 =>
  let h30 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 3 0) a30 := by
    simpa only [tagAt_right (signedFallback_on hP) (signedFallback_on hQ)] using ha30
  completeJudge.bind (signedGridAddHigh_complete e (signedFallback P) (signedFallback Q) (signedFallback Q) a10 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 1 0 (signedFallback_double_ne_zero hQ) h10 hqf) fun a11 ha11 =>
  let h11 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 1 1) a11 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha11
  completeJudge.bind (signedGridAddHigh_complete e (signedFallback P) (signedFallback Q) (signedFallback Q) a11 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 1 1 (signedFallback_double_ne_zero hQ) h11 hqf) fun a12 ha12 =>
  let h12 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 1 2) a12 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha12
  completeJudge.bind (signedGridAddHigh_complete e (signedFallback P) (signedFallback Q) (signedFallback Q) a12 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 1 2 (signedFallback_double_ne_zero hQ) h12 hqf) fun a13 ha13 =>
  let h13 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 1 3) a13 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha13
  completeJudge.bind (signedGridAddHigh_complete e (signedFallback P) (signedFallback Q) (signedFallback Q) a30 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 3 0 (signedFallback_double_ne_zero hQ) h30 hqf) fun a31 ha31 =>
  let h31 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 3 1) a31 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha31
  completeJudge.bind (signedGridAddHigh_complete e (signedFallback P) (signedFallback Q) (signedFallback Q) a31 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 3 1 (signedFallback_double_ne_zero hQ) h31 hqf) fun a32 ha32 =>
  let h32 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 3 2) a32 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha32
  completeJudge.bind (signedGridAddHigh_complete e (signedFallback P) (signedFallback Q) (signedFallback Q) a32 qf (signedFallback_on hP) (signedFallback_on hQ) (signedFallback_on hQ) ann 3 2 (signedFallback_double_ne_zero hQ) h32 hqf) fun a33 ha33 =>
  let h33 : WeierRnsWireValid e.toEnvironment (tagAt (signedFallback P) (signedFallback Q) 3 3) a33 := by
    simpa only [tagAt_down (signedFallback_on hP) (signedFallback_on hQ)] using ha33
  completeJudge.pure _ ⟨⟨h10, h30, h11, h31, h12, h32, h13, h33, hpf, hq2'⟩, hp2'⟩




end OptOther10
