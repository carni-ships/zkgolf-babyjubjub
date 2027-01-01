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
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidate
import Solution.BabyJubJubScalarMulGF2.ShortTable

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2BatchTileTree GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem raw_candidate_elab (g : OddGridOutput) (d : Fin 8) :
    ElabSpec (oddRawCandidate g d) 253 := by
  unfold oddRawCandidate
  exact ElabSpec.eq (ElabSpec.bind (subConstLeft_elab q _) fun y => ElabSpec.pure _) (by decide)

theorem raw_candidates_elab (g : OddGridOutput) :
    ElabSpec (oddRawCandidates g) 2024 := by
  unfold oddRawCandidates
  exact ElabSpec.eq
    (ElabSpec.bind (raw_candidate_elab g ⟨0, by omega⟩) fun r0 =>
     ElabSpec.bind (raw_candidate_elab g ⟨1, by omega⟩) fun r1 =>
     ElabSpec.bind (raw_candidate_elab g ⟨2, by omega⟩) fun r2 =>
     ElabSpec.bind (raw_candidate_elab g ⟨3, by omega⟩) fun r3 =>
     ElabSpec.bind (raw_candidate_elab g ⟨4, by omega⟩) fun r4 =>
     ElabSpec.bind (raw_candidate_elab g ⟨5, by omega⟩) fun r5 =>
     ElabSpec.bind (raw_candidate_elab g ⟨6, by omega⟩) fun r6 =>
     ElabSpec.bind (raw_candidate_elab g ⟨7, by omega⟩) fun r7 =>
     ElabSpec.pure _) (by decide)



end GF2OddAxisIntegrate
