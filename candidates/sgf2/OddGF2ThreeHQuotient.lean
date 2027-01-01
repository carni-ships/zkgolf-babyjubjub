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
import Solution.BabyJubJubScalarMulGF2.OddGF2ThreeHStop
namespace Solution.BabyJubJubScalarMulGF2.Short
open Specs.BabyJubJub (order)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000 in
theorem quotientThreeH_lt (k : ℕ) (hk : k < 2^251) :
    quotient k (resultThreeH k) < 2^127 := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < order)).mpr
  have hb := resultThreeH_denominator k
  have hv := resultThreeH_small k
  have hg := Nat.mul_lt_mul'' hk hb
  unfold numerator
  norm_num [threeH,order] at hv hg ⊢
  split <;> omega
end Solution.BabyJubJubScalarMulGF2.Short
