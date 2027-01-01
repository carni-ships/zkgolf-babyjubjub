import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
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
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
import Solution.BabyJubJubScalarMulGF2.OddGF2BoundTopSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTopRows
import Solution.BabyJubJubScalarMulGF2.OddGF2GridJudge
import Solution.BabyJubJubScalarMulGF2.OddGF2LoopProjection
import Solution.BabyJubJubScalarMulGF2.OddGF2PackedPort
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedStep
import Solution.BabyJubJubScalarMulGF2.OddGF2Setup
import Solution.BabyJubJubScalarMulGF2.OddGF2TopRequest
import Solution.BabyJubJubScalarMulGF2.ReverseTargets
import Solution.BabyJubJubScalarMulGF2.RnsPackFields
import Solution.BabyJubJubScalarMulGF2.Sparse63SelectedSlices
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GF2WitgenRns GroupLaw MontCurve
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem selectedShadow_rns (e : Environment K) (P Q Qorig : Point)
    (ca cb : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e P Q Qorig ca cb out) (r : Fin 63) (negative : Bool)
    (hsign : (scalarSigns out.2.1.1 out.2.2.1.1)[r.val].eval e = if negative then 1 else 0)
    (raw : MontWire) (hmatch : SelectedRawMatches e out r raw negative) :
    RnsRepresents e (oddLoopXs out)[r.val] (wordVal e raw.1) ∧
    RnsRepresents e (oddLoopYs out)[r.val] ((wordVal e raw.2.1 : ℤ) + (NineRow.offset : ℤ)) := by
  obtain ⟨d, hd⟩ := oddGridBoundTop_onehot e P Q Qorig ca cb out h r
  obtain ⟨hx, hy⟩ := oddSelectedGrid_rns e P Q Qorig out.1.1 out.1.2 _ _ out.2.2.2 h.1 h.2.1 h.2.2.2.2 r.val d.val r.isLt d.isLt hd negative hsign
  obtain ⟨hxe, hye⟩ := hmatch d hd
  rw [← hxe] at hx
  rw [← hye] at hy
  rw [oddLoopXs_get out r, oddLoopYs_get out r]
  exact ⟨hx, hy⟩


end GF2OddAxisIntegrate
