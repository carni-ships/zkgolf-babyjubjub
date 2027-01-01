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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BSchedule
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncChain

namespace OptOrderWindow7BTrunc
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderWindow7 OptOrderWindow7B

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def positiveScheduleTrunc : TSchedule 17 134 378 :=
TSchedule.nextTrunc (s := 5) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (by decide) (
  TSchedule.nextTrunc (s := 20) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (by decide) (
    TSchedule.nextTrunc (s := 43) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (by decide) (
      TSchedule.nextTrunc (s := 52) (w := 134) (by omega) (by omega) (by decide) Digit.d119 (by decide) (by decide) (
        TSchedule.nextTrunc (s := 61) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (by decide) (
          TSchedule.nextTrunc (s := 73) (w := 134) (by omega) (by omega) (by decide) Digit.d119 (by decide) (by decide) (
            TSchedule.nextFull (s := 94) (w := 127) (by omega) (by omega) (by decide) Digit.d1 (by decide) (
              TSchedule.nextTrunc (s := 99) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (by decide) (
                TSchedule.nextTrunc (s := 130) (w := 134) (by omega) (by omega) (by decide) Digit.d99 (by decide) (by decide) (
                  TSchedule.nextTrunc (s := 135) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (by decide) (
                    TSchedule.nextTrunc (s := 148) (w := 133) (by omega) (by omega) (by decide) Digit.d51 (by decide) (by decide) (
                      TSchedule.nextTrunc (s := 160) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (by decide) (
                        TSchedule.nextTrunc (s := 167) (w := 132) (by omega) (by omega) (by decide) Digit.d17 (by decide) (by decide) (
                          TSchedule.nextTrunc (s := 180) (w := 134) (by omega) (by omega) (by decide) Digit.d119 (by decide) (by decide) (
                            TSchedule.nextTrunc (s := 188) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (by decide) (
                              TSchedule.nextTrunc (s := 208) (w := 134) (by omega) (by omega) (by decide) Digit.d119 (by decide) (by decide) (
                                TSchedule.nextTrunc (s := 233) (w := 134) (by omega) (by omega) (by decide) Digit.d69 (by decide) (by decide) (
                                  TSchedule.nextTrunc (s := 242) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (by decide) (
                                    TSchedule.nextTrunc (s := 244) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (by decide) (
                                      TSchedule.done 378)))))))))))))))))))

def negativeScheduleTrunc : TSchedule 119 134 344 :=
TSchedule.nextTrunc (s := 13) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (by decide) (
  TSchedule.nextTrunc (s := 18) (w := 134) (by omega) (by omega) (by decide) Digit.d69 (by decide) (by decide) (
    TSchedule.nextTrunc (s := 72) (w := 133) (by omega) (by omega) (by decide) Digit.d55 (by decide) (by decide) (
      TSchedule.nextTrunc (s := 93) (w := 134) (by omega) (by omega) (by decide) Digit.d69 (by decide) (by decide) (
        TSchedule.nextTrunc (s := 105) (w := 134) (by omega) (by omega) (by decide) Digit.d83 (by decide) (by decide) (
          TSchedule.nextFull (s := 113) (w := 127) (by omega) (by omega) (by decide) Digit.d1 (by decide) (
            TSchedule.nextTrunc (s := 139) (w := 133) (by omega) (by omega) (by decide) Digit.d51 (by decide) (by decide) (
              TSchedule.nextTrunc (s := 164) (w := 133) (by omega) (by omega) (by decide) Digit.d51 (by decide) (by decide) (
                TSchedule.nextTrunc (s := 189) (w := 133) (by omega) (by omega) (by decide) Digit.d51 (by decide) (by decide) (
                  TSchedule.nextTrunc (s := 199) (w := 134) (by omega) (by omega) (by decide) Digit.d69 (by decide) (by decide) (
                    TSchedule.nextFull (s := 208) (w := 127) (by omega) (by omega) (by decide) Digit.d1 (by decide) (
                      TSchedule.nextTrunc (s := 210) (w := 134) (by omega) (by omega) (by decide) Digit.d99 (by decide) (by decide) (
                        TSchedule.done 344))))))))))))

theorem positiveScheduleTrunc_cost : positiveScheduleTrunc.cost = 2514 := by decide
theorem negativeScheduleTrunc_cost : negativeScheduleTrunc.cost = 1580 := by decide

theorem positiveScheduleTrunc_coeff :
    17 + positiveScheduleTrunc.coeff = positiveCoeff := by decide
theorem negativeScheduleTrunc_coeff :
    119 + negativeScheduleTrunc.coeff = negativeRelCoeff := by decide

end OptOrderWindow7BTrunc





