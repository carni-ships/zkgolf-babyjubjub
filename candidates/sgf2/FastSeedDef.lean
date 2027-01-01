import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FastConstSub
import Solution.BabyJubJubScalarMulGF2.FastConstSubOpt
import Solution.BabyJubJubScalarMulGF2.FastSeedFinite
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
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
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2SeedSelect
import Solution.BabyJubJubScalarMulGF2.RnsWordMetadata

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsOps GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep NineRow
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def oddSelectedSeedStartFast (out : OddGridBoundTopOutput) : Circuit K MontRnsWire := do
  let raw ← oddSeedSelectZero out
  let xRns := unpackRnsFields (sliceWord 0 549 out.2.2.2[0])
  let yOffRns := unpackRnsFields (sliceWord 550 549 out.2.2.2[0])
  let yRns ← rnsSubRightConstOpt offset yOffRns
  pure (raw.1, raw.2.1, raw.2.2, xRns, yRns)

def seedLengthFast : Nat := 4104

theorem oddSeedSelect_elab_fast (out : OddGridBoundTopOutput) :
    ElabSpec (oddSeedSelectZero out) 3556 :=
  oddSeedSelectZero_elab out

theorem oddSelectedSeedStartFast_cost (out : OddGridBoundTopOutput) :
    CostIs (oddSelectedSeedStartFast out) ⟨4104, 4104⟩ := by
  unfold oddSelectedSeedStartFast
  exact costIs_eq (CostIs.bind (oddSeedSelectZero_cost out) fun raw =>
    CostIs.bind (rnsSubRightConstOpt_offset_cost (unpackRnsFields (sliceWord 550 549 out.2.2.2[0]))) fun yRns => CostIs.pure _)
    rfl

theorem oddSelectedSeedStartFast_elab (out : OddGridBoundTopOutput) :
    ElabSpec (oddSelectedSeedStartFast out) seedLengthFast := by
  unfold oddSelectedSeedStartFast seedLengthFast
  exact (ElabSpec.bind (oddSeedSelect_elab_fast out) fun raw =>
    ElabSpec.bind (rnsSubRightConstOpt_offset_elab _) fun yRns => ElabSpec.pure _).eq
    (by omega)



end GF2BatchTileTree
