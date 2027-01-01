import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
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
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidatePositive
import Solution.BabyJubJubScalarMulGF2.SignedTaggedAdvance

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core Short WeierCurve WeierTable17
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

/-- Row index encodes odd coefficient 1 or 3 and even coefficient 0 through 3. -/
theorem oddGridPoints_row_tagged (P Q : Point) (hP : OnCurve P) (hQ : OnCurve Q)
    (d : Fin 8) : Tagged (joint P Q (1 + 2 * (d.val % 2)) (d.val / 2)) (oddGridPoints P Q)[d] := by
  fin_cases d <;> exact tagAt_ok hP hQ _ _

theorem oddGridPoints_signed_row_tagged (P Q : Point) (hP : OnCurve P) (hQ : OnCurve Q)
    (d : Fin 8) (negative : Bool) :
    Tagged (if negative then edNeg (joint P Q (1 + 2 * (d.val % 2)) (d.val / 2))
      else joint P Q (1 + 2 * (d.val % 2)) (d.val / 2))
      (if negative then edNeg (oddGridPoints P Q)[d] else (oddGridPoints P Q)[d]) := by
  cases negative with
  | false => exact oddGridPoints_row_tagged P Q hP hQ d
  | true => exact (oddGridPoints_row_tagged P Q hP hQ d).neg_general (joint_on hP hQ _ _)

theorem oddGridPoints_signed_tagged (P Q : Point) (hP : OnCurve P) (hQ : OnCurve Q)
    (d : Fin 8) (negative : Bool) :
    ∃ Z, OnCurve Z ∧ Tagged Z (if negative then edNeg (oddGridPoints P Q)[d] else (oddGridPoints P Q)[d]) := by
  obtain ⟨Z, hz, ht⟩ := oddGridPoints_tagged P Q hP hQ d
  cases negative with
  | false => exact ⟨Z, hz, ht⟩
  | true => exact ⟨edNeg Z, edNeg_onCurve hz, ht.neg_general hz⟩
end GF2BatchTileTree
