import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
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
import Solution.BabyJubJubScalarMulGF2.ShortMath
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Each row point has the tag of an on-curve joint. -/
theorem oddGridPoints_tagged (P Q : Point) (hP : OnCurve P) (hQ : OnCurve Q)
    (d : Fin 8) : ∃ Z, OnCurve Z ∧ Tagged Z (oddGridPoints P Q)[d] := by
  fin_cases d
  · exact ⟨_, joint_on hP hQ 1 0, tagAt_ok hP hQ 1 0⟩
  · exact ⟨_, joint_on hP hQ 3 0, tagAt_ok hP hQ 3 0⟩
  · exact ⟨_, joint_on hP hQ 1 1, tagAt_ok hP hQ 1 1⟩
  · exact ⟨_, joint_on hP hQ 3 1, tagAt_ok hP hQ 3 1⟩
  · exact ⟨_, joint_on hP hQ 1 2, tagAt_ok hP hQ 1 2⟩
  · exact ⟨_, joint_on hP hQ 3 2, tagAt_ok hP hQ 3 2⟩
  · exact ⟨_, joint_on hP hQ 1 3, tagAt_ok hP hQ 1 3⟩
  · exact ⟨_, joint_on hP hQ 3 3, tagAt_ok hP hQ 3 3⟩

/-- Every actual odd-grid row has positive canonical raw y under the grid's tag assumptions. -/
theorem oddGridCells_y_pos (e : Environment K) (P Q Qorig : Point)
    (g : OddGridOutput) (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hg : OddGridValid e P Q Qorig g) (d : Fin 8) :
    0 < wordVal e (oddGridCells g)[d].2.1 := by
  obtain ⟨Z, hz, ht⟩ := oddGridPoints_tagged P Q hP hQ d
  have hv : WeierWireValid e (oddGridPoints P Q)[d] (project (oddGridCells g)[d]) :=
    project_valid (oddGridCells_valid e P Q Qorig g hg d)
  change 0 < wordVal e (project (oddGridCells g)[d]).2.1
  exact tagged_y_pos hz ht ann hv
end GF2BatchTileTree
