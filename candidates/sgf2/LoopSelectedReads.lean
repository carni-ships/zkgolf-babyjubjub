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
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridResidueLoop
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.RnsWordMetadata


section



namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep GF2RnsVec GF2RnsOps Short WeierCurve WeierRnsAdd GF2BatchTileTree GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem loop_selected_reads {n : ℕ} (out : OddGridBoundTopOutput)
    (hw : ∀ i (hi : i < 63), ReadsW n out.2.2.2[i])
    (i : ℕ) (hi : i < 63) :
    RnsReads n (oddLoopXs out)[i] ∧ RnsReads n (oddLoopYs out)[i] := by
  constructor
  · simpa only [oddLoopXs, Vector.getElem_ofFn, Fin.getElem_fin] using
      unpack_reads _ (reads_sliceWord 0 549 (hw i hi))
  · simpa only [oddLoopYs, Vector.getElem_ofFn, Fin.getElem_fin] using
      unpack_reads _ (reads_sliceWord 550 549 (hw i hi))

theorem loop_selected_affine (out : OddGridBoundTopOutput)
    (hw : ∀ i (hi : i < 63), AffineW out.2.2.2[i])
    (i : ℕ) (hi : i < 63) :
    RnsAffine (oddLoopXs out)[i] ∧ RnsAffine (oddLoopYs out)[i] := by
  constructor
  · simpa only [oddLoopXs, Vector.getElem_ofFn, Fin.getElem_fin] using
      unpack_affine _ (affine_sliceWord 0 549 (hw i hi))
  · simpa only [oddLoopYs, Vector.getElem_ofFn, Fin.getElem_fin] using
      unpack_affine _ (affine_sliceWord 550 549 (hw i hi))



end GF2OddAxisIntegrate

end

section


namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep GF2RnsVec Short WeierCurve WeierRnsAdd GF2BatchTileTree GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000







end GF2OddAxisIntegrate

end
