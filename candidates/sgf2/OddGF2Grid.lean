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
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

structure OddGridOutput where
  a10 : MontRnsWire
  a30 : MontRnsWire
  a11 : MontRnsWire
  a31 : MontRnsWire
  a12 : MontRnsWire
  a32 : MontRnsWire
  a13 : MontRnsWire
  a33 : MontRnsWire
  pstep : MontRnsWire
  qdouble : MontRnsWire






attribute [local irreducible] toMontRns 




end Solution.BabyJubJubScalarMulGF2.Short
