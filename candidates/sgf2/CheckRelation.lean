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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace Solution.BabyJubJubScalarMulGF2.Short

set_option maxRecDepth 8192
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba254
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.MontCurve














/-- Natural number interpretation of the signed scalar certificate. -/
def CheckedRelation (env : Environment K) (k : Word 254) (n d : Word 126) (c : Word 127) (s : Wire) : Prop :=
  0 < wordVal env d ∧
  wordVal env k * wordVal env d + (s.eval env).val * wordVal env n =
    l_order * wordVal env c + ((1+s).eval env).val * wordVal env n





end Solution.BabyJubJubScalarMulGF2.Short
