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
import Solution.BabyJubJubScalarMulGF2.OddGF2BoundTopSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridJudge
import Solution.BabyJubJubScalarMulGF2.OddGF2PackedPort
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwapSound
import Solution.BabyJubJubScalarMulGF2.OddGF2Setup
import Solution.BabyJubJubScalarMulGF2.OddGF2TopRequest
import Solution.BabyJubJubScalarMulGF2.OddHighGuardComplete

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] oddSwapWords assertEqWire wordVal

theorem word_odd_low_bit (e : Environment K) (w : Word 126)
    (h : wordVal e w % 2 = 1) : w[0].eval e = 1 := by
  have ht := GF2Signed5Recode.wordVal_bit_at' e w 0 (by omega)
  simp only [pow_zero, Nat.div_one] at ht
  have hbit : (w[0].eval e).val = 1 := ht.symm.trans h
  rcases f2_cases (w[0].eval e) with h0 | h1
  · simp [h0] at hbit
  · exact h1



/-- The actual overflow assertion accepts selected 3H words whenever the grid facts hold. -/
theorem boundedThreeH_overflow_assert_complete (e : ProverEnvironment K)
    (P Q Qorig : Specs.BabyJubJub.Point) (v b A B : Word 126) (out : OddGridBoundTopOutput)
    (hv : wordVal e.toEnvironment v < threeH) (hb : wordVal e.toEnvironment b < threeH)
    (hB : wordVal e.toEnvironment B = if v[0].eval e.toEnvironment = 1 then
      wordVal e.toEnvironment b else wordVal e.toEnvironment v)
    (hgrid : OddGridBoundTopFacts e.toEnvironment P Q Qorig A B out) :
    completeJudge e (assertEqWire out.2.1.2 0) (fun _ => True) := by
  have hbound : wordVal e.toEnvironment B < threeH := by rw [hB]; split <;> assumption
  have hg := (top_bits_word_bound e.toEnvironment B).2 hbound
  have hz : out.2.1.2.eval e.toEnvironment = 0 := by
    rw [hgrid.2.2.1.2, ← mul_assoc, hg, zero_mul]
  apply assertEqWire_complete
  simpa [Expression.eval] using hz



end GF2BatchTileTree
