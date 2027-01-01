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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2RawAligned
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidate
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedStep
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep


section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point q)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2WitgenRns
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The checked per-row candidate facts discharge the coordinate and validity
    premises of selector-aligned raw-vector assembly. -/
theorem oddRawCandidate_selected (e : Environment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e P Q Qorig a b out)
    (rows : Fin 8 → MontWire × MontWire)
    (hr : ∀ d, OddRawCandidateFacts e P Q out.1.1 d (rows d)) :
    ∃ raws : Vector MontWire 63, ∃ ps : Fin 63 → Point, ∀ r : Fin 63,
      WeierWireValid e (ps r) raws[r.val] ∧
      SelectedRawMatches e out r raws[r.val] (oddSelectorNegative e out r) ∧
      (scalarSigns out.2.1.1 out.2.2.1.1)[r.val].eval e =
        if oddSelectorNegative e out r then 1 else 0 := by
  let candidate : Bool → Fin 8 → MontWire := fun s d => if s then (rows d).2 else (rows d).1
  let points : Bool → Fin 8 → Point := fun s d =>
    if s then edNeg (oddGridPoints P Q)[d] else (oddGridPoints P Q)[d]
  apply oddSelectedRaw_aligned e P Q Qorig a b out h candidate points
  · intro s d
    have hd := hr d
    cases s with
    | false =>
      simp only [candidate, Bool.false_eq_true, ↓reduceIte]
      rw [hd.2.2.1]
      exact ⟨rfl, rfl⟩
    | true =>
      simp only [candidate, ↓reduceIte]
      exact ⟨by exact_mod_cast hd.2.2.2.1, hd.2.2.2.2⟩
  · intro s d
    have hd := hr d
    cases s with
    | false => simpa [candidate, points] using hd.1
    | true => simpa [candidate, points] using hd.2.1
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

/-- Coordinates of either candidate at one actual grid row. -/
theorem oddShadowInput_coordinates (e : Environment K) (P Q : Point)
    (g : OddGridOutput) (d : Fin 8) (row : MontWire × MontWire)
    (hr : OddRawCandidateFacts e P Q g d row) (s : Bool) :
    (wordVal e (if s then row.2 else row.1).1 : ℤ) =
      (wordVal e (oddGridCells g)[d.val].1 : ℤ) ∧
    (wordVal e (if s then row.2 else row.1).2.1 : ℤ) =
      (if s then (Specs.BabyJubJub.q : ℤ) - (wordVal e (oddGridCells g)[d.val].2.1 : ℤ)
       else (wordVal e (oddGridCells g)[d.val].2.1 : ℤ)) := by
  cases s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hr.2.2.1]
    exact ⟨rfl, rfl⟩
  | true =>
    simp only [↓reduceIte]
    exact ⟨by exact_mod_cast hr.2.2.2.1, hr.2.2.2.2⟩
end GF2BatchTileTree

end
