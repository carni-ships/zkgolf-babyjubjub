import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridResidueLoop
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedStep
import Solution.BabyJubJubScalarMulGF2.ReverseTargets
import Solution.BabyJubJubScalarMulGF2.RnsPackFields


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2WitgenRns
set_option maxRecDepth 16384

theorem oddLoopXs_get (out : OddGridBoundTopOutput) (r : Fin 63) :
    (oddLoopXs out)[r.val] = unpackRnsFields (sliceWord 0 549 out.2.2.2[r.val]) := by
  simp only [oddLoopXs, Vector.getElem_ofFn]
  rfl

theorem oddLoopYs_get (out : OddGridBoundTopOutput) (r : Fin 63) :
    (oddLoopYs out)[r.val] = unpackRnsFields (sliceWord 550 549 out.2.2.2[r.val]) := by
  simp only [oddLoopYs, Vector.getElem_ofFn]
  rfl
end GF2BatchTileTree

end

section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve add)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2WitgenRns
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000




end GF2BatchTileTree

end
