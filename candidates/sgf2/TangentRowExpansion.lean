import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.TangentWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Exact expansion of the actual tangent signed buckets into their constituent
    rows. This is not yet an interpretation of those rows as products. -/
theorem tangent_rows_expand (env : Environment K) (a b x k bias : List Wire)
    (h width : ℕ) :
    (bucketValue env (tangentPositive a b x k h width) : ℤ) -
      bucketValue env (tangentNegative a b x k h width) +
      bucketValue env (wordBuckets bias 0 width) =
    (bucketValue env (wordBuckets a 0 width) : ℤ) +
      bucketValue env (wordBuckets b 0 width) +
      bucketValue env (triangleBuckets x h width) +
      bucketValue env (shiftedBuckets (triangleBuckets x h width) 1 width) +
      bucketValue env (quotientBuckets k h 1 width false) -
      bucketValue env (rectangleBuckets a b h 0 width) -
      bucketValue env (wordBuckets x 0 width) -
      bucketValue env (wordBuckets x 1 width) -
      bucketValue env (quotientBuckets k h 1 width true) +
      bucketValue env (wordBuckets bias 0 width) := by
  have hp1 := bucketValue_merge env (wordBuckets a 0 width) (wordBuckets b 0 width)
  have hp2 := bucketValue_merge env (triangleBuckets x h width)
    (shiftedBuckets (triangleBuckets x h width) 1 width)
  have hp3 := bucketValue_merge env (mergeBuckets (wordBuckets a 0 width) (wordBuckets b 0 width))
    (mergeBuckets (triangleBuckets x h width) (shiftedBuckets (triangleBuckets x h width) 1 width))
  have hp4 := bucketValue_merge env (mergeBuckets (mergeBuckets (wordBuckets a 0 width) (wordBuckets b 0 width))
    (mergeBuckets (triangleBuckets x h width) (shiftedBuckets (triangleBuckets x h width) 1 width)))
    (quotientBuckets k h 1 width false)
  have hn1 := bucketValue_merge env (rectangleBuckets a b h 0 width) (wordBuckets x 0 width)
  have hn2 := bucketValue_merge env (mergeBuckets (rectangleBuckets a b h 0 width) (wordBuckets x 0 width))
    (wordBuckets x 1 width)
  have hn3 := bucketValue_merge env (mergeBuckets (mergeBuckets (rectangleBuckets a b h 0 width)
    (wordBuckets x 0 width)) (wordBuckets x 1 width)) (quotientBuckets k h 1 width true)
  unfold tangentPositive tangentNegative
  dsimp only
  omega


end GF2BatchTileTree.HighWindow
