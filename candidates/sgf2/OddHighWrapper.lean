import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortCoeffs
import Solution.BabyJubJubScalarMulGF2.ShortMath
import Solution.BabyJubJubScalarMulGF2.SignedFallbackMath
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble
import Solution.BabyJubJubScalarMulGF2.TagMath

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open Solution.BabyJubJubScalarMulGF2
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree Short GF2Batch GF2OddTransfer
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open WeierWindow5Signed
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] signPoint assertEqWire

abbrev OddHighResult := OddGridBoundTopOutput × Vector (MontWire × MontWire) 8 × MontRnsWire × MontRnsWire

def OddHighCorrected (e : Environment K) (P Q : Point) (z : Coeffs) (r : OddHighResult) : Prop :=
  ∃ A, Tagged (joint (signedFallback (signedBase (z.2.2.eval e).val P))
    (signedFallback Q) (wordVal e z.1) (wordVal e z.2.1)) A ∧ WeierLoose e A r.2.2.2

def OddHighOutput (e : Environment K) (k : Word 254) (P : Point) (o : Var Output K) : Prop :=
  let R := mul (wordVal e k) P
  wordVal e o.x = R.x.val ∧ wordVal e o.y = R.y.val















end GF2BatchTileTree
