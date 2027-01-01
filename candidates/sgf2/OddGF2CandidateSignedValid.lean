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
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2RawCandidate
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep


section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384

theorem oddCandidate_signed_valid (e : Environment K) (P Q : Point) (g : OddGridOutput)
    (d : Fin 8) (row : MontWire × MontWire) (neg : Bool)
    (hr : OddRawCandidateFacts e P Q g d row) :
    WeierWireValid e (if neg then edNeg (oddGridPoints P Q)[d] else (oddGridPoints P Q)[d])
      (if neg then row.2 else row.1) := by
  cases neg
  · exact hr.1
  · exact hr.2.1
end GF2BatchTileTree

end

section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS
open Specs.BabyJubJub (Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers Short WeierCurve
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000




end GF2BatchTileTree

end
