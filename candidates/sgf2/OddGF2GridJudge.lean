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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
attribute [local irreducible] toMontRns weierDblRns 

def OddGridValid (e : Environment K) (P Q Qorig : Point) (r : OddGridOutput) : Prop :=
  WeierRnsWireValid e (tagAt P Q 1 0) r.a10 ∧
  WeierRnsWireValid e (tagAt P Q 3 0) r.a30 ∧
  WeierRnsWireValid e (tagAt P Q 1 1) r.a11 ∧
  WeierRnsWireValid e (tagAt P Q 3 1) r.a31 ∧
  WeierRnsWireValid e (tagAt P Q 1 2) r.a12 ∧
  WeierRnsWireValid e (tagAt P Q 3 2) r.a32 ∧
  WeierRnsWireValid e (tagAt P Q 1 3) r.a13 ∧
  WeierRnsWireValid e (tagAt P Q 3 3) r.a33 ∧
  WeierRnsWireValid e (smul 2 P) r.pstep ∧
  WeierRnsWireValid e (smul 2 Qorig) r.qdouble





end Solution.BabyJubJubScalarMulGF2.Short
