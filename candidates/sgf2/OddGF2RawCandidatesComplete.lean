import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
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
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidate
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidateJudgments
import Solution.BabyJubJubScalarMulGF2.TagMath

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem oddRawCandidates_complete (e : ProverEnvironment K) (P Q Qorig : Point)
    (g : OddGridOutput) (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hg : OddGridValid e.toEnvironment P Q Qorig g) :
    completeJudge e (oddRawCandidates g) (fun rows =>
      ∀ d : Fin 8, OddRawCandidateFacts e.toEnvironment P Q g d rows[d]) := by
  unfold oddRawCandidates
  refine completeJudge.bind (oddRawCandidate_tagged_complete e P Q Qorig g ⟨0, by omega⟩ hP hQ ann hg) fun r0 h0 => ?_
  refine completeJudge.bind (oddRawCandidate_tagged_complete e P Q Qorig g ⟨1, by omega⟩ hP hQ ann hg) fun r1 h1 => ?_
  refine completeJudge.bind (oddRawCandidate_tagged_complete e P Q Qorig g ⟨2, by omega⟩ hP hQ ann hg) fun r2 h2 => ?_
  refine completeJudge.bind (oddRawCandidate_tagged_complete e P Q Qorig g ⟨3, by omega⟩ hP hQ ann hg) fun r3 h3 => ?_
  refine completeJudge.bind (oddRawCandidate_tagged_complete e P Q Qorig g ⟨4, by omega⟩ hP hQ ann hg) fun r4 h4 => ?_
  refine completeJudge.bind (oddRawCandidate_tagged_complete e P Q Qorig g ⟨5, by omega⟩ hP hQ ann hg) fun r5 h5 => ?_
  refine completeJudge.bind (oddRawCandidate_tagged_complete e P Q Qorig g ⟨6, by omega⟩ hP hQ ann hg) fun r6 h6 => ?_
  refine completeJudge.bind (oddRawCandidate_tagged_complete e P Q Qorig g ⟨7, by omega⟩ hP hQ ann hg) fun r7 h7 => ?_
  apply completeJudge.pure
  intro d
  fin_cases d
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
end GF2BatchTileTree
