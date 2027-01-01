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
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidateComplete
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidatePositive
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidateSound
import Solution.BabyJubJubScalarMulGF2.TagMath

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem oddRawCandidate_tagged_sound (e : Environment K) (P Q Qorig : Point)
    (g : OddGridOutput) (d : Fin 8) (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hg : OddGridValid e P Q Qorig g) :
    soundJudge e (oddRawCandidate g d) (OddRawCandidateFacts e P Q g d) :=
  oddRawCandidate_sound e P Q Qorig g d hg (oddGridCells_y_pos e P Q Qorig g hP hQ ann hg d)

theorem oddRawCandidate_tagged_complete (e : ProverEnvironment K) (P Q Qorig : Point)
    (g : OddGridOutput) (d : Fin 8) (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hg : OddGridValid e.toEnvironment P Q Qorig g) :
    completeJudge e (oddRawCandidate g d) (OddRawCandidateFacts e.toEnvironment P Q g d) :=
  oddRawCandidate_complete e P Q Qorig g d hg
    (oddGridCells_y_pos e.toEnvironment P Q Qorig g hP hQ ann hg d)
end GF2BatchTileTree
