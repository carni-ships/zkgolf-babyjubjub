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
import Solution.BabyJubJubScalarMulGF2.OddGF2CheapShadow
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000


def shadow508IR (flags : Word 8) (sign : Expression K) (rows : Vector (MontWire × MontWire) 8) : WitgenIR K 508 :=
  .ofFExprs (Vector.ofFn (oddShadowExpr flags sign rows))



theorem shadow508_isIR (flags : Word 8) (sign : Expression K) (rows : Vector (MontWire × MontWire) 8) :
    IsIR (shadow508IR flags sign rows) := by
  unfold shadow508IR WitgenIR.ofFExprs
  exact isIR_ir _ _










end GF2BatchTileTree
