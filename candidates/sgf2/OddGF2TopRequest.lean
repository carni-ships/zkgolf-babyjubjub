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
import Solution.BabyJubJubScalarMulGF2.OddGF2Recoder
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000



def TopRequestRel (e : Environment K) (aHigh bLow bHigh carry : Wire)
    (out : Word 8 × Wire) : Prop :=
  (∀ i (hi : i < 8), out.1[i].eval e =
    if i = (aHigh.eval e).val + 2*(bLow.eval e + carry.eval e).val +
      4*(bHigh.eval e + bLow.eval e * carry.eval e).val then 1 else 0) ∧
  out.2.eval e = bHigh.eval e * (bLow.eval e * carry.eval e)







/-- The two high even bits and carry decompose into the selected row and overflow. -/
theorem topRequest_integer (b c carry : K) :
    (b.val : ℕ) + 2*c.val + carry.val =
      (b+carry).val + 2*(c+b*carry).val + 4*(c*(b*carry)).val := by
  rcases f2_cases b with rfl | rfl <;>
  rcases f2_cases c with rfl | rfl <;>
  rcases f2_cases carry with rfl | rfl <;> decide
end GF2OddTransfer
