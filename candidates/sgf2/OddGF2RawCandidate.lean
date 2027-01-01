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
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.SignedTaggedNeg
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep


section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point q)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Construct positive and negative raw candidates for one grid row. -/
def oddRawCandidate (g : OddGridOutput) (d : Fin 8) : Circuit K (MontWire × MontWire) := do
  let positive := project (oddGridCells g)[d]
  let y ← subConstLeft q positive.2.1
  pure (positive, (positive.1, y.1, positive.2.2))

def OddRawCandidateFacts (e : Environment K) (P Q : Point)
    (g : OddGridOutput) (d : Fin 8) (r : MontWire × MontWire) : Prop :=
  WeierWireValid e (oddGridPoints P Q)[d] r.1 ∧
  WeierWireValid e (edNeg (oddGridPoints P Q)[d]) r.2 ∧
  r.1 = project (oddGridCells g)[d] ∧
  wordVal e r.2.1 = wordVal e (oddGridCells g)[d].1 ∧
  (wordVal e r.2.2.1 : ℤ) = (q : ℤ) - (wordVal e (oddGridCells g)[d].2.1 : ℤ)

theorem oddRawCandidate_cost (g : OddGridOutput) (d : Fin 8) :
    CostIs (oddRawCandidate g d) ⟨253, 253⟩ := by
  exact costIs_eq (CostIs.bind (subConstLeft_cost q _) fun r => CostIs.pure _) rfl

end GF2BatchTileTree

end

section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def oddRawCandidates (g : OddGridOutput) : Circuit K (Vector (MontWire × MontWire) 8) := do
  let r0 ← oddRawCandidate g ⟨0, by omega⟩
  let r1 ← oddRawCandidate g ⟨1, by omega⟩
  let r2 ← oddRawCandidate g ⟨2, by omega⟩
  let r3 ← oddRawCandidate g ⟨3, by omega⟩
  let r4 ← oddRawCandidate g ⟨4, by omega⟩
  let r5 ← oddRawCandidate g ⟨5, by omega⟩
  let r6 ← oddRawCandidate g ⟨6, by omega⟩
  let r7 ← oddRawCandidate g ⟨7, by omega⟩
  pure #v[r0, r1, r2, r3, r4, r5, r6, r7]

theorem oddRawCandidates_cost (g : OddGridOutput) :
    CostIs (oddRawCandidates g) ⟨2024, 2024⟩ := by
  unfold oddRawCandidates
  exact costIs_eq
    (CostIs.bind (oddRawCandidate_cost g ⟨0, by omega⟩) fun r0 =>
     CostIs.bind (oddRawCandidate_cost g ⟨1, by omega⟩) fun r1 =>
     CostIs.bind (oddRawCandidate_cost g ⟨2, by omega⟩) fun r2 =>
     CostIs.bind (oddRawCandidate_cost g ⟨3, by omega⟩) fun r3 =>
     CostIs.bind (oddRawCandidate_cost g ⟨4, by omega⟩) fun r4 =>
     CostIs.bind (oddRawCandidate_cost g ⟨5, by omega⟩) fun r5 =>
     CostIs.bind (oddRawCandidate_cost g ⟨6, by omega⟩) fun r6 =>
     CostIs.bind (oddRawCandidate_cost g ⟨7, by omega⟩) fun r7 =>
     CostIs.pure _) (by rfl)
end GF2BatchTileTree

end
