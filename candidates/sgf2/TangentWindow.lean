import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.DeferredWindow
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.SquareWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-! Tangent approximation: the high XOR rectangle encodes twice the
product, and one triangular XOR row plus its double encodes three squares.
The public bias and integer approximation must be certified by the caller. -/
def tangentPositive (a b x k : List Wire) (h width : ℕ) : List (List Wire) :=
  let tri := triangleBuckets x h width
  mergeBuckets (mergeBuckets (mergeBuckets (wordBuckets a 0 width) (wordBuckets b 0 width))
    (mergeBuckets tri (shiftedBuckets tri 1 width))) (quotientBuckets k h 1 width false)

def tangentNegative (a b x k : List Wire) (h width : ℕ) : List (List Wire) :=
  mergeBuckets (mergeBuckets (mergeBuckets (rectangleBuckets a b h 0 width)
    (wordBuckets x 0 width)) (wordBuckets x 1 width)) (quotientBuckets k h 1 width true)

def tangentWindow (a b x k bias : List Wire) (h width free : ℕ) : Circuit K (List Wire × List Wire) :=
  signedWindow (tangentPositive a b x k h width) (tangentNegative a b x k h width)
    (wordBuckets bias 0 width) free

theorem tangentWindow_sound (env : Environment K) (a b x k bias : List Wire) (h width free : ℕ) :
    soundJudge env (tangentWindow a b x k bias h width free) (fun out =>
      (bucketValue env (tangentPositive a b x k h width) : ℤ) -
          bucketValue env (tangentNegative a b x k h width) + bucketValue env (wordBuckets bias 0 width) =
        (lowValue env out.1 : ℤ) +
          (2 : ℤ)^(signedWindowBuckets (tangentPositive a b x k h width)
            (tangentNegative a b x k h width) (wordBuckets bias 0 width)).length *
              wireSum env out.2 - bucketWeight (tangentNegative a b x k h width) ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k h width)
        (tangentNegative a b x k h width) (wordBuckets bias 0 width)).take free).length) := by
  exact signedWindow_sound env _ _ _ _

theorem tangentWindow_complete (env : ProverEnvironment K) (a b x k bias : List Wire) (h width free : ℕ)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] + bucketValue env.toEnvironment
        ((signedWindowBuckets (tangentPositive a b x k h width) (tangentNegative a b x k h width)
          (wordBuckets bias 0 width)).take free) =
        lowValue env.toEnvironment low + 2^((signedWindowBuckets (tangentPositive a b x k h width)
          (tangentNegative a b x k h width) (wordBuckets bias 0 width)).take free).length *
            wireSum env.toEnvironment carry →
      2^((signedWindowBuckets (tangentPositive a b x k h width) (tangentNegative a b x k h width)
        (wordBuckets bias 0 width)).drop free).length ∣
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment
          ((signedWindowBuckets (tangentPositive a b x k h width) (tangentNegative a b x k h width)
            (wordBuckets bias 0 width)).drop free)) :
    completeJudge env (tangentWindow a b x k bias h width free) (fun out =>
      (bucketValue env.toEnvironment (tangentPositive a b x k h width) : ℤ) -
          bucketValue env.toEnvironment (tangentNegative a b x k h width) +
          bucketValue env.toEnvironment (wordBuckets bias 0 width) =
        (lowValue env.toEnvironment out.1 : ℤ) +
          (2 : ℤ)^(signedWindowBuckets (tangentPositive a b x k h width)
            (tangentNegative a b x k h width) (wordBuckets bias 0 width)).length *
              wireSum env.toEnvironment out.2 - bucketWeight (tangentNegative a b x k h width) ∧
      out.1.length = ((signedWindowBuckets (tangentPositive a b x k h width)
        (tangentNegative a b x k h width) (wordBuckets bias 0 width)).take free).length) := by
  exact signedWindow_complete env _ _ _ _ hdiv

theorem tangentWindow_cost (a b x k bias : List Wire) (h width free : ℕ) :
    CostIs (tangentWindow a b x k bias h width free)
      (emittedBucketCount (((signedWindowBuckets (tangentPositive a b x k h width)
        (tangentNegative a b x k h width) (wordBuckets bias 0 width)).take free).map List.length) 0 +
       checkedBucketCount (((signedWindowBuckets (tangentPositive a b x k h width)
        (tangentNegative a b x k h width) (wordBuckets bias 0 width)).drop free).map List.length)
          (emittedFinalCarry (((signedWindowBuckets (tangentPositive a b x k h width)
            (tangentNegative a b x k h width) (wordBuckets bias 0 width)).take free).map List.length) 0)) := by
  exact signedWindow_cost _ _ _ _
end GF2BatchTileTree.HighWindow
