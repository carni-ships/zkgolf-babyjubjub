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
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.OddGF2SetupMetadata
import Solution.BabyJubJubScalarMulGF2.RawCandidateMetadata
import Solution.BabyJubJubScalarMulGF2.ShortTable


section


namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd GF2Batch GF2BatchTileTree GF2RnsVec WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddGridCells_project_reads {n : ℕ} (g : OddGridOutput) (hg : OddSetupReads n g) :
    ∀ d : Fin 8, ReadsM n (project (oddGridCells g)[d]) := by
  intro d
  fin_cases d <;> simp only [oddGridCells] <;> apply project_reads <;>
    first | exact hg.1 | exact hg.2.1 | exact hg.2.2.1 | exact hg.2.2.2.1 |
      exact hg.2.2.2.2.1 | exact hg.2.2.2.2.2.1 | exact hg.2.2.2.2.2.2.1 | exact hg.2.2.2.2.2.2.2





end GF2OddAxisIntegrate

end

section


namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd GF2Batch GF2BatchTileTree GF2RnsVec WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000







end GF2OddAxisIntegrate

end
