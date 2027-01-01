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
import Solution.BabyJubJubScalarMulGF2.OddGF2CallerDigits
import Solution.BabyJubJubScalarMulGF2.OddHighThreeHGuards
import Solution.BabyJubJubScalarMulGF2.ThreeHHonestBounds


section





namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core Short
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] andGate wordVal

theorem bit_val_zero_iff (x : K) : x.val = 0 ↔ x = 0 := ZMod.val_eq_zero x

theorem bit_val_lt_two (x : K) : x.val < 2 := x.val_lt

theorem bits_product_zero (x y : K) : x * y = 0 ↔ y.val = 0 ∨ x.val = 0 :=
  mul_eq_zero.trans (or_comm.trans (or_congr (bit_val_zero_iff y).symm (bit_val_zero_iff x).symm))

theorem top_bits_word_bound (e : Environment K) (w : Word 126) :
    (w[125].eval e * w[124].eval e = 0) ↔ wordVal e w < threeH := by
  have hlo : wordVal e w % 2^124 < 2^124 := Nat.mod_lt _ (by decide)
  have ha : (w[124].eval e).val < 2 := bit_val_lt_two (w[124].eval e)
  have hb : (w[125].eval e).val < 2 := bit_val_lt_two (w[125].eval e)
  have h := top_two_bits_threeH_arithmetic (wordVal e w % 2^124)
    (w[124].eval e).val (w[125].eval e).val hlo ha hb
  rw [← GF2OddTransfer.evenCoefficient_word_high_split e w] at h
  exact (bits_product_zero (w[125].eval e) (w[124].eval e)).trans h








end GF2BatchTileTree

end

section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core Short
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

-- Reuse the output lane's exact guarded circuit rather than a second copy.











end GF2BatchTileTree

end
