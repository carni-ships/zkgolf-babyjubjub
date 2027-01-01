import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.LoopSelectedReads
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
import Solution.BabyJubJubScalarMulGF2.ShortTable


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd GF2Batch GF2RnsVec WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Read safety of the actual positive and negative candidate producer. -/
theorem oddRawCandidate_safe_of_project_reads {n : ℕ} (g : OddGridOutput) (d : Fin 8)
    (hp : ReadsM n (project (oddGridCells g)[d])) :
    Safe n (oddRawCandidate g d) (fun m r => ReadsM m r.1 ∧ ReadsM m r.2) := by
  unfold oddRawCandidate
  refine Safe.bind (subConstLeft_safe q _ hp.2.1) fun k hk y hy => ?_
  apply Safe.pure
  intro m hm
  have hp' := readsM_mono hp (by omega : n ≤ m)
  exact ⟨hp', hp'.1, readsW_mono hy.1 hm, hp'.2.2⟩


end GF2BatchTileTree

end

section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd GF2Batch GF2RnsVec WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddRawCandidates_safe_of_project_reads {n : ℕ} (g : OddGridOutput)
    (hp : ∀ d : Fin 8, ReadsM n (project (oddGridCells g)[d])) :
    Safe n (oddRawCandidates g) (fun m rows =>
      ∀ d : Fin 8, ReadsM m rows[d].1 ∧ ReadsM m rows[d].2) := by
  unfold oddRawCandidates
  refine Safe.bind (oddRawCandidate_safe_of_project_reads g ⟨0, by decide⟩ (hp _)) fun n0 h0 r0 hr0 => ?_
  refine Safe.bind (oddRawCandidate_safe_of_project_reads g ⟨1, by decide⟩ (readsM_mono (hp _) (by omega))) fun n1 h1 r1 hr1 => ?_
  refine Safe.bind (oddRawCandidate_safe_of_project_reads g ⟨2, by decide⟩ (readsM_mono (hp _) (by omega))) fun n2 h2 r2 hr2 => ?_
  refine Safe.bind (oddRawCandidate_safe_of_project_reads g ⟨3, by decide⟩ (readsM_mono (hp _) (by omega))) fun n3 h3 r3 hr3 => ?_
  refine Safe.bind (oddRawCandidate_safe_of_project_reads g ⟨4, by decide⟩ (readsM_mono (hp _) (by omega))) fun n4 h4 r4 hr4 => ?_
  refine Safe.bind (oddRawCandidate_safe_of_project_reads g ⟨5, by decide⟩ (readsM_mono (hp _) (by omega))) fun n5 h5 r5 hr5 => ?_
  refine Safe.bind (oddRawCandidate_safe_of_project_reads g ⟨6, by decide⟩ (readsM_mono (hp _) (by omega))) fun n6 h6 r6 hr6 => ?_
  refine Safe.bind (oddRawCandidate_safe_of_project_reads g ⟨7, by decide⟩ (readsM_mono (hp _) (by omega))) fun n7 h7 r7 hr7 => ?_
  apply Safe.pure
  intro m hm d
  fin_cases d <;>
    first | exact ⟨readsM_mono hr0.1 (by omega), readsM_mono hr0.2 (by omega)⟩
          | exact ⟨readsM_mono hr1.1 (by omega), readsM_mono hr1.2 (by omega)⟩
          | exact ⟨readsM_mono hr2.1 (by omega), readsM_mono hr2.2 (by omega)⟩
          | exact ⟨readsM_mono hr3.1 (by omega), readsM_mono hr3.2 (by omega)⟩
          | exact ⟨readsM_mono hr4.1 (by omega), readsM_mono hr4.2 (by omega)⟩
          | exact ⟨readsM_mono hr5.1 (by omega), readsM_mono hr5.2 (by omega)⟩
          | exact ⟨readsM_mono hr6.1 (by omega), readsM_mono hr6.2 (by omega)⟩
          | exact ⟨readsM_mono hr7.1 (by omega), readsM_mono hr7.2 (by omega)⟩


end GF2BatchTileTree

end
