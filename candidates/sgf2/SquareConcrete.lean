import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.SquareShape


section


set_option maxHeartbeats 1000000
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

def squarePublicBias : Word 42 := constWord 42 4360545977589

theorem square_bias_value (env : Environment K) :
    (bucketValue env (wordBuckets squarePublicBias.toList 0 42) : ℤ) = 4360545977589 := by
  rw [wordBuckets_highValue env _ 42 (by simp [squarePublicBias])]
  rw [show squarePublicBias.toList.length = 42 by simp]
  rw [highValue_word]
  simp [squarePublicBias, wordVal_constWord]

theorem square_concrete_value (env : Environment K) (x : Word 33) (k : Word 35) :
    squareApprox env x k - (-8) =
      (bucketValue env (squareWindowPositive x.toList k.toList 33 42) : ℤ) -
      bucketValue env (squareWindowNegative x.toList k.toList 33 42) +
      bucketValue env (wordBuckets squarePublicBias.toList 0 42) +
      bucketWeight (squareWindowNegative x.toList k.toList 33 42) - (2:ℤ)^42 := by
  have hp := bucketValue_merge env (wordBuckets x.toList 0 42) (quotientBuckets k.toList 33 1 42 false)
  have hn := bucketValue_merge env (triangleBuckets x.toList 33 42) (quotientBuckets k.toList 33 1 42 true)
  have hx := wordBuckets_highValue env x.toList 42 (by simp)
  have hb := square_bias_value env
  have hw := square_negative_weight x k
  simp only [show x.toList.length = 33 by simp] at hx
  unfold squareApprox squareWindowPositive squareWindowNegative at ⊢
  unfold squareWindowNegative at hw
  rw [hp, hn, hb, hw]
  push_cast
  omega



theorem squareBiasNZ_bucketValue_public (env : Environment K) :
    bucketValue env squareBiasNZBuckets =
      bucketValue env (wordBuckets squarePublicBias.toList 0 42) := by
  simpa [squarePublicBias] using squareBiasNZ_bucketValue env

theorem square_concrete_value_NZ (env : Environment K) (x : Word 33) (k : Word 35) :
    squareApprox env x k - (-8) =
      (bucketValue env (squareWindowPositive x.toList k.toList 33 42) : ℤ) -
      bucketValue env (squareWindowNegative x.toList k.toList 33 42) +
      bucketValue env squareBiasNZBuckets +
      bucketWeight (squareWindowNegative x.toList k.toList 33 42) - (2:ℤ)^42 := by
  rw [squareBiasNZ_bucketValue_public]
  exact square_concrete_value env x k



end GF2BatchTileTree.HighWindow

end

section


set_option maxHeartbeats 1000000
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

attribute [local irreducible] highValue triangleBuckets quotientBuckets bucketValue wordVal





end GF2BatchTileTree.HighWindow

end
