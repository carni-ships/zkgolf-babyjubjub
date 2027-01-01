import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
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
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidate
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.RawCandidateMetadata
import Solution.BabyJubJubScalarMulGF2.SeedAffine
import Solution.BabyJubJubScalarMulGF2.ShortTable


section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd GF2Batch GF2RnsVec WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddRawCandidate_checked_of_project_affine {aff : Prop} (g : OddGridOutput) (d : Fin 8)
    (hp : aff → AffineM (project (oddGridCells g)[d])) :
    Checked aff (oddRawCandidate g d) (fun r => AffineM r.1 ∧ AffineM r.2) := by
  unfold oddRawCandidate
  refine Checked.bind (subConstLeft_checked q _ (fun h => (hp h).2.1)) fun y hy => ?_
  apply Checked.pure
  intro h
  exact ⟨hp h, (hp h).1, (hy h).1, (hp h).2.2⟩


end GF2BatchTileTree

end

section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd GF2Batch GF2RnsVec WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddRawCandidates_checked_of_project_affine {aff : Prop} (g : OddGridOutput)
    (hp : aff → ∀ d : Fin 8, AffineM (project (oddGridCells g)[d])) :
    Checked aff (oddRawCandidates g) (fun rows =>
      ∀ d : Fin 8, AffineM rows[d].1 ∧ AffineM rows[d].2) := by
  unfold oddRawCandidates
  refine Checked.bind (oddRawCandidate_checked_of_project_affine g ⟨0, by decide⟩ (fun h => hp h _)) fun r0 hr0 => ?_
  refine Checked.bind (oddRawCandidate_checked_of_project_affine g ⟨1, by decide⟩ (fun h => hp h _)) fun r1 hr1 => ?_
  refine Checked.bind (oddRawCandidate_checked_of_project_affine g ⟨2, by decide⟩ (fun h => hp h _)) fun r2 hr2 => ?_
  refine Checked.bind (oddRawCandidate_checked_of_project_affine g ⟨3, by decide⟩ (fun h => hp h _)) fun r3 hr3 => ?_
  refine Checked.bind (oddRawCandidate_checked_of_project_affine g ⟨4, by decide⟩ (fun h => hp h _)) fun r4 hr4 => ?_
  refine Checked.bind (oddRawCandidate_checked_of_project_affine g ⟨5, by decide⟩ (fun h => hp h _)) fun r5 hr5 => ?_
  refine Checked.bind (oddRawCandidate_checked_of_project_affine g ⟨6, by decide⟩ (fun h => hp h _)) fun r6 hr6 => ?_
  refine Checked.bind (oddRawCandidate_checked_of_project_affine g ⟨7, by decide⟩ (fun h => hp h _)) fun r7 hr7 => ?_
  apply Checked.pure
  intro h d
  fin_cases d <;>
    first | exact hr0 h | exact hr1 h | exact hr2 h | exact hr3 h
          | exact hr4 h | exact hr5 h | exact hr6 h | exact hr7 h


end GF2BatchTileTree

end
