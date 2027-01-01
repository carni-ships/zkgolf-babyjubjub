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
import Solution.BabyJubJubScalarMulGF2.DeferredField
import Solution.BabyJubJubScalarMulGF2.DeferredFinalComplete
import Solution.BabyJubJubScalarMulGF2.DeferredFinalCore
import Solution.BabyJubJubScalarMulGF2.DeferredJudge
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeCoreFast
import Solution.BabyJubJubScalarMulGF2.HighWindowBothLoop
import Solution.BabyJubJubScalarMulGF2.HighWindowBothStep
import Solution.BabyJubJubScalarMulGF2.HighWindowFirst
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SelectedCore
import Solution.BabyJubJubScalarMulGF2.ShadowHighWindowFirstSelected
import Solution.BabyJubJubScalarMulGF2.SignedTaggedAdvance
import Solution.BabyJubJubScalarMulGF2.TagFuseMath
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.TangentReplacementComplete
import Solution.BabyJubJubScalarMulGF2.TangentReplacementSound

namespace GF2BatchTileTree.HighWindowBothStepSelected
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open Solution.BabyJubJubScalarMulGF2
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree Short DeferredSelected HighWindowBothStep
open GF2BatchTileTree.HighWindow
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
attribute [local irreducible] shadow508IR doubleRetained toRns DeferredSlopeCoreFast.circuit
  DeferredFinalCore.circuit highX3NZ GF2BatchTileTree.HighWindowFirstSelected.circuit

def step (acc : MontRnsWire) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (xBR yBR : RnsVal) : Circuit K MontRnsWire := do
  let p ← doubleRetained acc
  let r ← GF2BatchTileTree.HighWindowFirstSelected.circuit p.1.1 flags sign rows p.2.1 p.1.2 p.2.2 xBR yBR
  let n ← DeferredSlopeCoreFast.circuit r.1.1 p.1.1 r.2.1 p.2.1 r.1.2 p.1.2 r.2.2 p.2.2
  let x ← highX3NZ n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2
  let y ← DeferredFinalCore.circuit n.1 p.1.1 x.1 p.2.1 n.2 p.1.2 x.2 p.2.2
  pure (x.1,y.1,0,x.2,y.2)

private theorem assoc (a b c : Count) : (a+b)+c = a+(b+c) := by cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem add_zero (a : Count) : a + Count.zero = a := by cases a; rfl

theorem step_cost (acc : MontRnsWire) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (xBR yBR : RnsVal) : CostIs (step acc flags sign rows xBR yBR) HighWindowBothStep.stepCost := by
  unfold step
  refine costIs_eq (CostIs.bind (doubleRetained_cost acc) fun p =>
    CostIs.bind (GF2BatchTileTree.HighWindowFirstSelected.circuit_cost p.1.1 flags sign rows p.2.1 p.1.2 p.2.2 xBR yBR) fun r =>
    CostIs.bind (DeferredSlopeCoreFast.circuit_cost r.1.1 p.1.1 r.2.1 p.2.1 r.1.2 p.1.2 r.2.2 p.2.2) fun n =>
    CostIs.bind (highX3NZ_cost n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2) fun x =>
    CostIs.bind (DeferredFinalCore.circuit_cost n.1 p.1.1 x.1 p.2.1 n.2 p.1.2 x.2 p.2.2) fun y =>
    CostIs.pure (x.1,y.1,0,x.2,y.2)) (by simp only [HighWindowBothStep.stepCost, assoc, add_zero])

theorem step_elab (acc : MontRnsWire) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (xBR yBR : RnsVal) :
    ElabSpec (step acc flags sign rows xBR yBR) GF2OddAxisIntegrate.stepLength := by
  unfold step
  refine ElabSpec.eq (ElabSpec.bind (doubleRetained_elab acc) fun p =>
    ElabSpec.bind (GF2BatchTileTree.HighWindowFirstSelected.circuit_elab _ _ _ _ _ _ _ _ _) fun r =>
    ElabSpec.bind (DeferredSlopeCoreFast.circuit_elab _ _ _ _ _ _ _ _) fun n =>
    ElabSpec.bind (highX3NZ_elab n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2) fun x =>
    ElabSpec.bind (DeferredFinalCore.circuit_elab _ _ _ _ _ _ _ _) fun y =>
    ElabSpec.pure (x.1,y.1,0,x.2,y.2)) (by simp only [GF2OddAxisIntegrate.stepLength, Nat.add_assoc, Nat.add_zero])

theorem step_checked {aff : Prop} (acc : MontRnsWire) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8)
    (xBR yBR : RnsVal) (hacc : aff → AffineMR acc) (hxBR : aff → RnsAffine xBR) (hyBR : aff → RnsAffine yBR) : Checked aff (step acc flags sign rows xBR yBR) AffineMR := by
  unfold step
  refine Checked.bind (doubleRetained_checked acc hacc) fun p hp => ?_
  refine Checked.bind (GF2BatchTileTree.HighWindowFirstSelected.circuit_checked _ _ _ _ _ _ _ _ _ (fun h => (hp h).2.1) (fun h => (hp h).2.2.2.2) hxBR hyBR) fun r hr => ?_
  refine Checked.bind (DeferredSlopeCoreFast.circuit_checked _ _ _ _ _ _ _ _ (fun h => (hr h).2.1) (fun h => (hp h).2.1) (fun h => (hr h).2.2.2) (fun h => (hp h).2.2.2.2)) fun n hn => ?_
  refine Checked.bind (highX3NZ_checked n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2 (fun h => (hn h).1) (fun h => (hn h).2) (fun h => (hp h).2.1) (fun h => (hr h).2.2.2)) fun x hx => ?_
  refine Checked.bind (DeferredFinalCore.circuit_checked _ _ _ _ _ _ _ _ (fun h => (hn h).2) (fun h => (hp h).2.1) (fun h => (hx h).2) (fun h => (hp h).2.2.2.2)) fun y hy => ?_
  exact Checked.pure (x.1, y.1, 0, x.2, y.2) fun h => ⟨(hx h).1, (hy h).1, affine_const 0, (hx h).2, (hy h).2⟩

theorem step_safe {k : ℕ} (acc : MontRnsWire) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8)
    (xBR yBR : RnsVal) (hacc : ReadsMR k acc) (hf : ReadsW k flags) (hs : Reads k sign)
    (hrows : ∀ j (hj : j < 8), ReadsM k rows[j].1 ∧ ReadsM k rows[j].2)
    (hxBR : RnsReads k xBR) (hyBR : RnsReads k yBR) : Safe k (step acc flags sign rows xBR yBR) ReadsMR := by
  unfold step
  refine Safe.bind (doubleRetained_safe acc hacc) fun _ h1 p hp => ?_
  have hf := readsW_mono hf h1
  have hs := hs.mono h1
  have hrows : ∀ j (hj : j < 8), ReadsM _ rows[j].1 ∧ ReadsM _ rows[j].2 :=
    fun j hj => ⟨readsM_mono (hrows j hj).1 h1, readsM_mono (hrows j hj).2 h1⟩
  have hxBR := rnsReads_mono h1 hxBR
  have hyBR := rnsReads_mono h1 hyBR
  refine Safe.bind (GF2BatchTileTree.HighWindowFirstSelected.circuit_safe _ _ _ _ _ _ _ _ _ hp.1 hf hs hrows hp.2.2.1 hp.2.1 hp.2.2.2 hxBR hyBR) fun _ h5 r hr => ?_
  have hp := And.intro (readsW_mono hp.1 h5) (And.intro (rnsReads_mono h5 hp.2.1) (And.intro (DoubleYHint.Hint.Reads.mono hp.2.2.1 h5) (rnsReads_mono h5 hp.2.2.2)))
  refine Safe.bind (DeferredSlopeCoreFast.circuit_safe _ _ _ _ _ _ _ _ hr.1 hp.1 hr.2.2.1 hp.2.2.1 hr.2.1 hp.2.1 hr.2.2.2 hp.2.2.2) fun _ h6 n hn => ?_
  have hp := And.intro (readsW_mono hp.1 h6) (And.intro (rnsReads_mono h6 hp.2.1) (And.intro (DoubleYHint.Hint.Reads.mono hp.2.2.1 h6) (rnsReads_mono h6 hp.2.2.2)))
  have hr1 := readsW_mono hr.2.2.1 h6; have hr2 := rnsReads_mono h6 hr.2.2.2
  refine Safe.bind (highX3NZ_safe n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2 hn.1 hp.1 hr1 hn.2 hp.2.1 hr2) fun _ h7 x hx => ?_
  have hp := And.intro (readsW_mono hp.1 h7) (And.intro (rnsReads_mono h7 hp.2.1) (And.intro (readsW_mono hp.2.2.1 h7) (And.intro (readsW_mono hp.2.2.2.1 h7) (rnsReads_mono h7 hp.2.2.2.2))))
  have hn1 := readsW_mono hn.1 h7; have hn2 := rnsReads_mono h7 hn.2
  refine Safe.bind (DeferredFinalCore.circuit_safe _ _ _ _ _ _ _ _ hn1 hp.1 hx.1 hp.2.2.1 hp.2.2.2.1 hn2 hp.2.1 hx.2 hp.2.2.2.2) fun _ h8 y hy => ?_
  exact Safe.pure (x.1, y.1, 0, x.2, y.2) fun _ hk =>
    ⟨readsW_mono hx.1 (le_trans h8 hk), readsW_mono hy.1 hk, Reads.const _ 0,
     rnsReads_mono (le_trans h8 hk) hx.2, rnsReads_mono hk hy.2⟩


theorem step_sound (e : Environment K) {Z D B : Point} (hZ : OnCurve Z) (hD : OnCurve D)
    (hc : Tagged D B) (ann : TagAnn) (acc : MontRnsWire) (t : MontWire)
    (hacc : ∃ A, Tagged Z A ∧ WeierLoose e A acc)
    (ht : WeierWireValid e B t)
    (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (xBR yBR : RnsVal)
    (hxBR : RnsRepresents e xBR (wordVal e t.1))
    (hyBR : RnsRepresents e yBR ((wordVal e t.2.1 : ℤ) + (NineRow.offset : ℤ))) :
    soundJudge e (step acc flags sign rows xBR yBR) (fun r =>
      ∃ A, Tagged (add (smul 4 Z) D) A ∧ WeierLoose e A r) := by
  unfold step
  obtain ⟨A, ha, hm⟩ := hacc
  have h2 := add_onCurve ha.on ha.on
  obtain ⟨hi0, hv0⟩ := tag_regular ha.on hm.2.2.1 (ha.nonzero2 hZ ann)
  refine soundJudge.bind (Solution.BabyJubJubScalarMulGF2.TangentReplacementSound.doubleRetained_sound e _ acc ha.on hm hi0 hv0) fun p hp => ?_
  obtain ⟨yr, hyr, hp, hxp, hybound⟩ := hp
  have hybound' : |yr| ≤ DeferredBounds.B + DeferredBounds.T :=
    le_trans hybound (by unfold DeferredBounds.B DeferredBounds.T; linarith)
  obtain ⟨hi, hj, hne⟩ := tagFuse_first hZ hD ha hc ann hp ht.2.2
  refine soundJudge.bind (GF2BatchTileTree.HighWindowFirstSelected.circuit_semantic_sound e p.1.1 p.2.1.1 flags sign rows p.2.1.2 p.1.2 p.2.2 xBR yBR yr (wordVal e t.1) (wordVal e t.2.1) (wordVal_lt e t.1) (wordVal_lt e t.2.1) hxp hyr hxBR hyBR hybound) fun r hr => ?_
  obtain ⟨⟨k, hk⟩, hxD, hmR, hxDR⟩ := hr
  have hm := DeferredField.first hk
  have hInt := tagFuse_intermediate h2 hc.on hp ht.2.2 hi hj hne hm hxD
  have hneD := (tagFuse_den hZ hD ha hc ann hp hInt).2.2
  refine soundJudge.bind (DeferredSlopeCoreFast.circuit_sound e r.1.1 p.1.1 r.2.1 p.2.1.1 p.2.1.2 r.1.2 p.1.2 r.2.2 p.2.2 yr hmR hxp hxDR hyr hybound') fun n hn => ?_
  obtain ⟨⟨kn, hkn⟩, hnR⟩ := hn
  have hns := DeferredField.slope hkn
  refine soundJudge.bind (highX3NZ_sound e n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2 hnR hxp hxDR) fun x hx => ?_
  refine soundJudge.bind (DeferredFinalCore.circuit_sound e n.1 p.1.1 x.1 p.2.1.1 p.2.1.2 n.2 p.1.2 x.2 p.2.2 yr hnR hxp hx.2 hyr hybound') fun y hy => ?_
  obtain ⟨⟨ky, hky⟩, hyR⟩ := hy
  have hys := DeferredField.final hky
  refine soundJudge.pure (x.1, y.1, 0, x.2, y.2) ⟨_, (by simpa only [tag_four A ha.on] using ha.advance_general hZ hD hc), rfl, wordVal_lt e y.1, ?_, hx.2, hyR⟩
  change WeierRepValid _ ⟨(wordVal e x.1 : Fq), (wordVal e y.1 : Fq), false⟩
  simpa only [GroupLaw.add_assoc h2 h2 hc.on] using tagFuse_field h2 hc.on hp ht.2.2 hi hj hne hneD hm hxD hns hx.1 hys

theorem step_complete (e : ProverEnvironment K) {Z D B : Point} (hZ : OnCurve Z) (hD : OnCurve D)
    (hc : Tagged D B) (ann : TagAnn) (acc : MontRnsWire) (t : MontWire)
    (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8)
    (hpointU : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval e)[i]'(by omega) = t.1[i].eval e.toEnvironment)
    (hpointV : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval e)[254+i]'(by omega) = t.2.1[i].eval e.toEnvironment)
    (hacc : ∃ A, Tagged Z A ∧ WeierRnsWireValid e.toEnvironment A acc)
    (ht : WeierWireValid e.toEnvironment B t)
    (xBR yBR : RnsVal) (hxBR : RnsRepresents e.toEnvironment xBR (wordVal e.toEnvironment t.1))
    (hyBR : RnsRepresents e.toEnvironment yBR ((wordVal e.toEnvironment t.2.1 : ℤ) + (NineRow.offset : ℤ))) :
    completeJudge e (step acc flags sign rows xBR yBR) (fun r =>
      ∃ A, Tagged (add (smul 4 Z) D) A ∧ WeierRnsWireValid e.toEnvironment A r) := by
  unfold step
  obtain ⟨A, ha, hm⟩ := hacc
  have h2 := add_onCurve ha.on ha.on
  obtain ⟨hi0, hv0⟩ := tag_regular ha.on hm.2.2.1 (ha.nonzero2 hZ ann)
  refine completeJudge.bind (Solution.BabyJubJubScalarMulGF2.TangentReplacementComplete.doubleRetained_complete e _ acc ha.on hm hi0 hv0) fun p hp => ?_
  obtain ⟨hxlt, hpyLt, hylt, hp, hxp, y, hyr, hraw, hybound⟩ := hp
  have hyboundB : |y| ≤ DeferredBounds.B := by
    have hh : (q : ℤ)^2 + q ≤ DeferredBounds.B := by unfold DeferredBounds.B; decide
    exact le_trans hybound hh
  have hybound' : |y| ≤ DeferredBounds.B + DeferredBounds.T :=
    le_trans hyboundB (by unfold DeferredBounds.B DeferredBounds.T; linarith)
  have hyfq : (y : Fq) = ((DoubleYHint.rawPair p.2.1 e).1 : Fq) := by
    rw [hraw]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    rw [ZMod.natCast_self q]
    simp only [zero_mul]
    exact _root_.add_zero _
  obtain ⟨hi, hj, hne⟩ := tagFuse_first hZ hD ha hc ann hp ht.2.2
  refine completeJudge.bind (DeferredJudge.complete_sound (GF2BatchTileTree.HighWindowFirstSelected.circuit_elab _ _ _ _ _ _ _ _ _)
    (GF2BatchTileTree.HighWindowFirstSelected.circuit_complete e p.1.1 t.1 t.2.1 flags sign rows p.2.1 p.1.2 p.2.2 xBR yBR y hxlt hpyLt hylt ht.1 hpointU hpointV ht.2.1 hne hxp hyr hxBR hyBR hybound hraw)
    (GF2BatchTileTree.HighWindowFirstSelected.circuit_semantic_sound e.toEnvironment p.1.1 flags sign rows p.2.1 p.1.2 p.2.2 xBR yBR y (wordVal e.toEnvironment t.1) (wordVal e.toEnvironment t.2.1) (wordVal_lt _ t.1) (wordVal_lt _ t.2.1) hxp hyr hxBR hyBR hyboundB)) fun r hr => ?_
  obtain ⟨⟨hmlt, hdlt, hmR, hdR⟩, ⟨⟨k, hk⟩, hdx, _, _⟩⟩ := hr
  have hme := DeferredField.first hk
  rw [hyfq] at hme
  have hInt := tagFuse_intermediate h2 hc.on hp ht.2.2 hi hj hne hme hdx
  have hneD := (tagFuse_den hZ hD ha hc ann hp hInt).2.2
  refine completeJudge.bind (DeferredJudge.complete_sound (DeferredSlopeCoreFast.circuit_elab _ _ _ _ _ _ _ _)
    (DeferredSlopeCoreFast.circuit_complete e r.1.1 p.1.1 r.2.1 p.2.1 r.1.2 p.1.2 r.2.2 p.2.2 y hmlt hxlt hdlt hpyLt hylt hneD hmR hxp hdR hyr hybound hraw)
    (DeferredSlopeCoreFast.circuit_sound e.toEnvironment r.1.1 p.1.1 r.2.1 p.2.1 r.1.2 p.1.2 r.2.2 p.2.2 y hmR hxp hdR hyr hybound')) fun n hn => ?_
  obtain ⟨⟨hnlt, hnR⟩, ⟨⟨kn, hkn⟩, _⟩⟩ := hn
  have hns := DeferredField.slope hkn
  rw [hyfq] at hns
  refine completeJudge.bind (highX3NZ_complete e n.1 p.1.1 r.2.1 n.2 p.1.2 r.2.2 hnlt hxlt hdlt hnR hxp hdR) fun x hx => ?_
  refine completeJudge.bind (DeferredJudge.complete_sound (DeferredFinalCore.circuit_elab _ _ _ _ _ _ _ _)
    (DeferredFinalCore.circuit_complete e n.1 p.1.1 x.1 p.2.1 n.2 p.1.2 x.2 p.2.2 y hnlt hxlt hx.1 hpyLt hylt hnR hxp hx.2.2 hyr hybound hraw)
    (DeferredFinalCore.circuit_sound e.toEnvironment n.1 p.1.1 x.1 p.2.1 n.2 p.1.2 x.2 p.2.2 y hnR hxp hx.2.2 hyr hybound')) fun z hz => ?_
  obtain ⟨⟨hzlt, hzR⟩, ⟨⟨kz, hkz⟩, _⟩⟩ := hz
  have hys := DeferredField.final hkz
  rw [hyfq] at hys
  refine completeJudge.pure (x.1, z.1, 0, x.2, z.2) ⟨_, (by simpa only [tag_four A ha.on] using ha.advance_general hZ hD hc), hx.1, hzlt, ?_, hx.2.2, hzR⟩
  change WeierRepValid _ ⟨(wordVal e.toEnvironment x.1 : Fq), (wordVal e.toEnvironment z.1 : Fq), false⟩
  simpa only [GroupLaw.add_assoc h2 h2 hc.on] using tagFuse_field h2 hc.on hp ht.2.2 hi hj hne hneD hme hdx hns hx.2.1 hys







end GF2BatchTileTree.HighWindowBothStepSelected
