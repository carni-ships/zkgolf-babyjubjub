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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTopRows
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidateAligned
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedStep
import Solution.BabyJubJubScalarMulGF2.OddGF2ShadowCandidateMatch
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof


section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The candidate at the one-hot row matches for either sign. -/
theorem oddShadowInput_match (e : Environment K) (P Q : Point)
    (out : OddGridBoundTopOutput) (r : Fin 63) (d : Fin 8)
    (row : MontWire × MontWire) (s : Bool)
    (hf : ∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[r.val][i].eval e =
      if i = d.val then 1 else 0)
    (hr : OddRawCandidateFacts e P Q out.1.1 d row) :
    SelectedRawMatches e out r (if s then row.2 else row.1) s :=
  oddShadowSelectedCandidate_match e out r d _ s hf
    (oddShadowInput_coordinates e P Q out.1.1 d row hr s)
end GF2BatchTileTree

end

section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Both inputs at the actual one-hot row match, for all generated requests. -/
theorem oddShadowInputs_selected (e : Environment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e P Q Qorig a b out)
    (rows : Vector (MontWire × MontWire) 8)
    (hr : ∀ d : Fin 8, OddRawCandidateFacts e P Q out.1.1 d rows[d])
    (r : Fin 63) :
    ∃ d : Fin 8,
      (∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[r.val][i].eval e =
        if i = d.val then 1 else 0) ∧
      SelectedRawMatches e out r rows[d].1 false ∧
      SelectedRawMatches e out r rows[d].2 true := by
  obtain ⟨d, hd⟩ := oddGridBoundTop_onehot e P Q Qorig a b out h r
  refine ⟨d, hd, ?_, ?_⟩
  · exact oddShadowInput_match e P Q out r d rows[d] false hd (hr d)
  · exact oddShadowInput_match e P Q out r d rows[d] true hd (hr d)
end GF2BatchTileTree

end
