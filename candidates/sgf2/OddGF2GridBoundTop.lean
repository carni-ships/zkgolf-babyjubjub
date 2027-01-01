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
import Solution.BabyJubJubScalarMulGF2.OddGF2BoundTopSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridJudge
import Solution.BabyJubJubScalarMulGF2.OddGF2PackedPort
import Solution.BabyJubJubScalarMulGF2.OddGF2Setup

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2RnsVec GF2RnsOps GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep NineRow
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

abbrev OddGridBoundTopOutput := (OddGridOutput × Vector (RnsVal × RnsVal) 8) ×
  ((Word 8 × Wire) × (List DigitOut × Wire) × Vector (Word 1134) 63)



def OddGridBoundTopFacts (e : Environment K) (P Q Qorig : Point) (a b : Word 126)
    (out : OddGridBoundTopOutput) : Prop :=
  OddGridValid e P Q Qorig out.1.1 ∧ OddSetupFacts e out.1.1 out.1.2 ∧
  BoundTopSelectorFacts e (oddPackedTable out.1.1 out.1.2) a b out.2






end GF2BatchTileTree
