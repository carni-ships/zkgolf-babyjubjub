import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BMultiples

namespace OptOrderWindow7B
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2
open OptOrderWindow7

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def getMultiple (ms : Multiples) : Digit → Word 134
  | .d1 => ms.m1
  | .d17 => ms.m17
  | .d51 => ms.m51
  | .d55 => ms.m55
  | .d69 => ms.m69
  | .d83 => ms.m83
  | .d99 => ms.m99
  | .d119 => ms.m119

theorem getMultiple_value (env : Environment K) (c : Word 127) (ms : Multiples)
    (hm : wordVal env ms.m1 = wordVal env c ∧
      wordVal env ms.m17 = 17 * wordVal env c ∧
      wordVal env ms.m51 = 51 * wordVal env c ∧
      wordVal env ms.m55 = 55 * wordVal env c ∧
      wordVal env ms.m69 = 69 * wordVal env c ∧
      wordVal env ms.m83 = 83 * wordVal env c ∧
      wordVal env ms.m99 = 99 * wordVal env c ∧
      wordVal env ms.m119 = 119 * wordVal env c) :
    ∀ d : Digit, wordVal env (getMultiple ms d) = d.val * wordVal env c := by
  rcases hm with ⟨h1, h17, h51, h55, h69, h83, h99, h119⟩
  intro d
  cases d <;> simp [getMultiple, Digit.val, h1, h17, h51, h55, h69, h83, h99, h119]

theorem getMultiple_affine (ms : Multiples) {aff : Prop}
    (hm : aff → (Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW ms.m1 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW ms.m17 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW ms.m51 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW ms.m55 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW ms.m69 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW ms.m83 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW ms.m99 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW ms.m119)) :
    ∀ d : Digit, aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (getMultiple ms d) := by
  intro d h
  rcases hm h with ⟨h1, h17, h51, h55, h69, h83, h99, h119⟩
  cases d
  · exact h1
  · exact h17
  · exact h51
  · exact h55
  · exact h69
  · exact h83
  · exact h99
  · exact h119

theorem getMultiple_reads (ms : Multiples) {m : ℕ}
    (hm : ReadsW m ms.m1 ∧ ReadsW m ms.m17 ∧ ReadsW m ms.m51 ∧ ReadsW m ms.m55 ∧
      ReadsW m ms.m69 ∧ ReadsW m ms.m83 ∧ ReadsW m ms.m99 ∧ ReadsW m ms.m119) :
    ∀ d : Digit, ReadsW m (getMultiple ms d) := by
  rcases hm with ⟨h1, h17, h51, h55, h69, h83, h99, h119⟩
  intro d
  cases d
  · exact h1
  · exact h17
  · exact h51
  · exact h55
  · exact h69
  · exact h83
  · exact h99
  · exact h119

def positiveSchedule : Schedule 134 379 :=
Schedule.next (s := 5) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (
Schedule.next (s := 20) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (
Schedule.next (s := 43) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (
Schedule.next (s := 52) (w := 134) (by omega) (by omega) (by decide) Digit.d119 (by decide) (
Schedule.next (s := 61) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (
Schedule.next (s := 73) (w := 134) (by omega) (by omega) (by decide) Digit.d119 (by decide) (
Schedule.next (s := 94) (w := 127) (by omega) (by omega) (by decide) Digit.d1 (by decide) (
Schedule.next (s := 99) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (
Schedule.next (s := 130) (w := 134) (by omega) (by omega) (by decide) Digit.d99 (by decide) (
Schedule.next (s := 135) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (
Schedule.next (s := 148) (w := 133) (by omega) (by omega) (by decide) Digit.d51 (by decide) (
Schedule.next (s := 160) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (
Schedule.next (s := 167) (w := 132) (by omega) (by omega) (by decide) Digit.d17 (by decide) (
Schedule.next (s := 180) (w := 134) (by omega) (by omega) (by decide) Digit.d119 (by decide) (
Schedule.next (s := 188) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (
Schedule.next (s := 208) (w := 134) (by omega) (by omega) (by decide) Digit.d119 (by decide) (
Schedule.next (s := 233) (w := 134) (by omega) (by omega) (by decide) Digit.d69 (by decide) (
Schedule.next (s := 242) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (
Schedule.next (s := 244) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (
Schedule.done 379)))))))))))))))))))

def negativeSchedule : Schedule 134 345 :=
Schedule.next (s := 13) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (
Schedule.next (s := 18) (w := 134) (by omega) (by omega) (by decide) Digit.d69 (by decide) (
Schedule.next (s := 72) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (
Schedule.next (s := 93) (w := 134) (by omega) (by omega) (by decide) Digit.d69 (by decide) (
Schedule.next (s := 105) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (
Schedule.next (s := 113) (w := 127) (by omega) (by omega) (by decide) Digit.d1 (by decide) (
Schedule.next (s := 139) (w := 133) (by omega) (by omega) (by decide) Digit.d51 (by decide) (
Schedule.next (s := 164) (w := 133) (by omega) (by omega) (by decide) Digit.d51 (by decide) (
Schedule.next (s := 189) (w := 133) (by omega) (by omega) (by decide) Digit.d51 (by decide) (
Schedule.next (s := 199) (w := 134) (by omega) (by omega) (by decide) Digit.d69 (by decide) (
Schedule.next (s := 208) (w := 127) (by omega) (by omega) (by decide) Digit.d1 (by decide) (
Schedule.next (s := 210) (w := 134) (by omega) (by omega) (by decide) Digit.d99 (by decide) (
Schedule.done 345))))))))))))

theorem positiveSchedule_cost : positiveSchedule.cost = 2532 := by decide
theorem negativeSchedule_cost : negativeSchedule.cost = 1590 := by decide

def positiveCoeff : ℕ := 2736031697321749833322751889522943704975360436571932352447147642765068732145
def negativeRelCoeff : ℕ := 163371806693181390523848362343615545222706709606109244626686599287
def negativeCoeff : ℕ := 1338341840430541951171365784318898546464413365093246931981816621359104

theorem positiveSchedule_coeff :
    17 + positiveSchedule.coeff = positiveCoeff := by decide
theorem negativeSchedule_coeff :
    119 + negativeSchedule.coeff = negativeRelCoeff := by decide
theorem negativeCoeff_eq : 2^13 * negativeRelCoeff = negativeCoeff := by decide
theorem coefficient_identity : positiveCoeff = l_order + negativeCoeff := by decide
theorem positiveCoeff_lt : positiveCoeff < 2^251 := by decide
theorem negativeCoeff_lt : negativeCoeff < 2^251 := by decide

end OptOrderWindow7B












