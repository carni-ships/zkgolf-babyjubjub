import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GroupLaw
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
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.WeierCurve
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point q)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddRawCandidate_complete (e : ProverEnvironment K) (P Q Qorig : Point)
    (g : OddGridOutput) (d : Fin 8) (hg : OddGridValid e.toEnvironment P Q Qorig g)
    (hpos : 0 < wordVal e.toEnvironment (oddGridCells g)[d].2.1) :
    completeJudge e (oddRawCandidate g d) (OddRawCandidateFacts e.toEnvironment P Q g d) := by
  have hv := project_valid (oddGridCells_valid e.toEnvironment P Q Qorig g hg d)
  unfold oddRawCandidate
  refine completeJudge.bind (positive_sub_word_complete e _ hpos hv.2.1) fun y hy => ?_
  refine completeJudge.pure _ ⟨hv, positiveNeg_valid e.toEnvironment _ _ y.1 hv hy.1 hy.2.2, rfl, rfl, ?_⟩
  have hy' : wordVal e.toEnvironment y.1 + wordVal e.toEnvironment (oddGridCells g)[d].2.1 = q := by
    simp only [project] at hy
    omega
  have h : (wordVal e.toEnvironment y.1 : ℤ) + (wordVal e.toEnvironment (oddGridCells g)[d].2.1 : ℤ) = (q : ℤ) := by exact_mod_cast hy'
  change (wordVal e.toEnvironment y.1 : ℤ) = (q : ℤ) - (wordVal e.toEnvironment (oddGridCells g)[d].2.1 : ℤ)
  omega
end GF2BatchTileTree
