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
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.MontComplete
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwapSound
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.WeierCurve
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem weierWireValid_of_values (e : Environment K) (P : Point) (p q : MontWire)
    (hx : wordVal e p.1 = wordVal e q.1) (hy : wordVal e p.2.1 = wordVal e q.2.1)
    (hi : p.2.2.eval e = q.2.2.eval e) (hq : WeierWireValid e P q) :
    WeierWireValid e P p := by
  unfold WeierWireValid at *
  refine ⟨?_, ?_, ?_⟩
  · rw [hx]; exact hq.1
  · rw [hy]; exact hq.2.1
  ·
    have hm : montRepOfEnv e p = montRepOfEnv e q := by
      simp only [montRepOfEnv, hx, hy, hi]
    rw [hm]
    exact hq.2.2


def OddSwapPointRnsOut (e : Environment K) (s : Wire) (p q : MontRnsWire)
    (r : MontRnsWire × MontRnsWire) : Prop :=
  OddSwapPointValues e s (montOfRns p) (montOfRns q) (montOfRns r.1, montOfRns r.2) ∧
  RnsRepresents e r.1.2.2.2.1 (wordVal e r.1.1) ∧
  RnsRepresents e r.1.2.2.2.2 (wordVal e r.1.2.1) ∧
  RnsRepresents e r.2.2.2.2.1 (wordVal e r.2.1) ∧
  RnsRepresents e r.2.2.2.2.2 (wordVal e r.2.2.1)

theorem oddSwapPointsRns_sound (e : Environment K) (s : Wire) (P Q : Point) (p q : MontRnsWire)
    (hp : WeierRnsWireValid e P p) (hq : WeierRnsWireValid e Q q) :
    soundJudge e (oddSwapPointsRns s p q) (OddSwapPointRnsOut e s p q) := by
  unfold oddSwapPointsRns
  refine soundJudge.bind (muxMont_sound e s (montOfRns p) (montOfRns q)) fun a ha => ?_
  refine soundJudge.bind (muxRnsPair_sound e s p.2.2.2.1 q.2.2.2.1 (wordVal e p.1) (wordVal e q.1) hp.2.2.2.1 hq.2.2.2.1) fun pu hpu => ?_
  refine soundJudge.bind (muxRnsPair_sound e s p.2.2.2.2 q.2.2.2.2 (wordVal e p.2.1) (wordVal e q.2.1) hp.2.2.2.2 hq.2.2.2.2) fun pv hpv => ?_
  have hvals := oddSwapPointValues_of_mux e s (montOfRns p) (montOfRns q) a ha
  simp only [OddSwapPointValues, montOfRns] at hvals
  refine soundJudge.pure _ ⟨hvals, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [ha.1]
    simpa only [montOfRns, apply_ite (fun n : ℕ => (n : ℤ))] using hpu.1
  · dsimp only; rw [ha.2.1]
    simpa only [montOfRns, apply_ite (fun n : ℕ => (n : ℤ))] using hpv.1
  · dsimp only; rw [hvals.2.2.2.1]
    simpa only [apply_ite (fun n : ℕ => (n : ℤ))] using hpu.2
  · dsimp only; rw [hvals.2.2.2.2.1]
    simpa only [apply_ite (fun n : ℕ => (n : ℤ))] using hpv.2

theorem oddSwapPointsRns_complete (e : ProverEnvironment K) (s : Wire) (P Q : Point) (p q : MontRnsWire)
    (hp : WeierRnsWireValid e.toEnvironment P p) (hq : WeierRnsWireValid e.toEnvironment Q q) :
    completeJudge e (oddSwapPointsRns s p q) (OddSwapPointRnsOut e.toEnvironment s p q) := by
  unfold oddSwapPointsRns
  refine completeJudge.bind (muxMont_complete e s (montOfRns p) (montOfRns q)) fun a ha => ?_
  refine completeJudge.bind (muxRnsPair_complete e s p.2.2.2.1 q.2.2.2.1 (wordVal e.toEnvironment p.1) (wordVal e.toEnvironment q.1) hp.2.2.2.1 hq.2.2.2.1) fun pu hpu => ?_
  refine completeJudge.bind (muxRnsPair_complete e s p.2.2.2.2 q.2.2.2.2 (wordVal e.toEnvironment p.2.1) (wordVal e.toEnvironment q.2.1) hp.2.2.2.2 hq.2.2.2.2) fun pv hpv => ?_
  have hvals := oddSwapPointValues_of_mux e.toEnvironment s (montOfRns p) (montOfRns q) a ha
  simp only [OddSwapPointValues, montOfRns] at hvals
  refine completeJudge.pure _ ⟨hvals, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [ha.1]
    simpa only [montOfRns, apply_ite (fun n : ℕ => (n : ℤ))] using hpu.1
  · dsimp only; rw [ha.2.1]
    simpa only [montOfRns, apply_ite (fun n : ℕ => (n : ℤ))] using hpv.1
  · dsimp only; rw [hvals.2.2.2.1]
    simpa only [apply_ite (fun n : ℕ => (n : ℤ))] using hpu.2
  · dsimp only; rw [hvals.2.2.2.2.1]
    simpa only [apply_ite (fun n : ℕ => (n : ℤ))] using hpv.2

theorem oddSwapPointsRns_valid (e : Environment K) (s : Wire) (P Q : Point) (p q : MontRnsWire)
    (r : MontRnsWire × MontRnsWire)
    (hp : WeierRnsWireValid e P p) (hq : WeierRnsWireValid e Q q)
    (hr : OddSwapPointRnsOut e s p q r) :
    WeierRnsWireValid e (if s.eval e = 1 then P else Q) r.1 ∧
    WeierRnsWireValid e (if s.eval e = 1 then Q else P) r.2 := by
  rcases hr with ⟨hvals, hu1, hv1, hu2, hv2⟩
  have hp' : WeierWireValid e P (montOfRns p) := ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hq' : WeierWireValid e Q (montOfRns q) := ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hw1 : WeierWireValid e (if s.eval e = 1 then P else Q) (montOfRns r.1) := by
    by_cases hs : s.eval e = 1
    · rw [if_pos hs]
      refine weierWireValid_of_values e P (montOfRns r.1) (montOfRns p) ?_ ?_ ?_ hp'
      · simpa [hs] using hvals.1
      · simpa [hs] using hvals.2.1
      · simpa [hs] using hvals.2.2.1
    · rw [if_neg hs]
      refine weierWireValid_of_values e Q (montOfRns r.1) (montOfRns q) ?_ ?_ ?_ hq'
      · simpa [hs] using hvals.1
      · simpa [hs] using hvals.2.1
      · simpa [hs] using hvals.2.2.1
  have hw2 : WeierWireValid e (if s.eval e = 1 then Q else P) (montOfRns r.2) := by
    by_cases hs : s.eval e = 1
    · rw [if_pos hs]
      refine weierWireValid_of_values e Q (montOfRns r.2) (montOfRns q) ?_ ?_ ?_ hq'
      · simpa [hs] using hvals.2.2.2.1
      · simpa [hs] using hvals.2.2.2.2.1
      · simpa [hs] using hvals.2.2.2.2.2
    · rw [if_neg hs]
      refine weierWireValid_of_values e P (montOfRns r.2) (montOfRns p) ?_ ?_ ?_ hp'
      · simpa [hs] using hvals.2.2.2.1
      · simpa [hs] using hvals.2.2.2.2.1
      · simpa [hs] using hvals.2.2.2.2.2
  exact ⟨⟨hw1.1, hw1.2.1, hw1.2.2, hu1, hv1⟩, ⟨hw2.1, hw2.2.1, hw2.2.2, hu2, hv2⟩⟩


end GF2BatchTileTree
