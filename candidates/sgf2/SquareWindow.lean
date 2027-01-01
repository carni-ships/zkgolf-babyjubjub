import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.WordRows

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-! A concrete square window. The caller supplies the public bias as a row;
its value must include the complement offset and the chosen window shift.
The integer approximation and the required bias remain separate obligations. -/
def squareWindowPositive (x k : List Wire) (h width : ℕ) : List (List Wire) :=
  mergeBuckets (wordBuckets x 0 width) (quotientBuckets k h 1 width false)

def squareWindowNegative (x k : List Wire) (h width : ℕ) : List (List Wire) :=
  mergeBuckets (triangleBuckets x h width) (quotientBuckets k h 1 width true)

def squareWindow (x k bias : List Wire) (h width free : ℕ) : Circuit K (List Wire × List Wire) :=
  signedWindow (squareWindowPositive x k h width) (squareWindowNegative x k h width)
    (wordBuckets bias 0 width) free

theorem squareWindow_sound (env : Environment K) (x k bias : List Wire) (h width free : ℕ) :
    soundJudge env (squareWindow x k bias h width free) (fun out =>
      (bucketValue env (wordBuckets x 0 width) : ℤ) +
          bucketValue env (quotientBuckets k h 1 width false) -
          bucketValue env (triangleBuckets x h width) -
          bucketValue env (quotientBuckets k h 1 width true) +
          bucketValue env (wordBuckets bias 0 width) =
        (lowValue env out.1 : ℤ) +
          (2 : ℤ)^(signedWindowBuckets (squareWindowPositive x k h width)
            (squareWindowNegative x k h width) (wordBuckets bias 0 width)).length *
              wireSum env out.2 - bucketWeight (squareWindowNegative x k h width) ∧
      out.1.length = ((signedWindowBuckets (squareWindowPositive x k h width)
        (squareWindowNegative x k h width) (wordBuckets bias 0 width)).take free).length) := by
  unfold squareWindow
  refine soundJudge.weaken (signedWindow_sound env _ _ _ free) fun out hs => ?_
  have hp := bucketValue_merge env (wordBuckets x 0 width) (quotientBuckets k h 1 width false)
  have hn := bucketValue_merge env (triangleBuckets x h width) (quotientBuckets k h 1 width true)
  unfold squareWindowPositive squareWindowNegative at hs ⊢
  constructor
  · omega
  · exact hs.2

theorem squareWindow_complete (env : ProverEnvironment K) (x k bias : List Wire) (h width free : ℕ)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] + bucketValue env.toEnvironment
        ((signedWindowBuckets (squareWindowPositive x k h width) (squareWindowNegative x k h width)
          (wordBuckets bias 0 width)).take free) =
        lowValue env.toEnvironment low + 2^((signedWindowBuckets (squareWindowPositive x k h width)
          (squareWindowNegative x k h width) (wordBuckets bias 0 width)).take free).length *
            wireSum env.toEnvironment carry →
      2^((signedWindowBuckets (squareWindowPositive x k h width) (squareWindowNegative x k h width)
        (wordBuckets bias 0 width)).drop free).length ∣
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment
          ((signedWindowBuckets (squareWindowPositive x k h width) (squareWindowNegative x k h width)
            (wordBuckets bias 0 width)).drop free)) :
    completeJudge env (squareWindow x k bias h width free) (fun out =>
      (bucketValue env (wordBuckets x 0 width) : ℤ) +
          bucketValue env (quotientBuckets k h 1 width false) -
          bucketValue env (triangleBuckets x h width) -
          bucketValue env (quotientBuckets k h 1 width true) +
          bucketValue env (wordBuckets bias 0 width) =
        (lowValue env.toEnvironment out.1 : ℤ) +
          (2 : ℤ)^(signedWindowBuckets (squareWindowPositive x k h width)
            (squareWindowNegative x k h width) (wordBuckets bias 0 width)).length *
              wireSum env.toEnvironment out.2 - bucketWeight (squareWindowNegative x k h width) ∧
      out.1.length = ((signedWindowBuckets (squareWindowPositive x k h width)
        (squareWindowNegative x k h width) (wordBuckets bias 0 width)).take free).length) := by
  unfold squareWindow
  refine completeJudge.weaken (signedWindow_complete env _ _ _ free hdiv) fun out hs => ?_
  have hp := bucketValue_merge env.toEnvironment (wordBuckets x 0 width) (quotientBuckets k h 1 width false)
  have hn := bucketValue_merge env.toEnvironment (triangleBuckets x h width) (quotientBuckets k h 1 width true)
  unfold squareWindowPositive squareWindowNegative at hs ⊢
  constructor
  · omega
  · exact hs.2

theorem squareWindow_cost (x k bias : List Wire) (h width free : ℕ) :
    CostIs (squareWindow x k bias h width free)
      (emittedBucketCount (((signedWindowBuckets (squareWindowPositive x k h width)
        (squareWindowNegative x k h width) (wordBuckets bias 0 width)).take free).map List.length) 0 +
       checkedBucketCount (((signedWindowBuckets (squareWindowPositive x k h width)
        (squareWindowNegative x k h width) (wordBuckets bias 0 width)).drop free).map List.length)
          (emittedFinalCarry (((signedWindowBuckets (squareWindowPositive x k h width)
            (squareWindowNegative x k h width) (wordBuckets bias 0 width)).take free).map List.length) 0)) := by
  exact signedWindow_cost _ _ _ _
/-! ## Square window with literal-zero public-bias wires omitted -/

def squareBiasNZBuckets : List (List Wire) :=
  (List.range 42).map (fun k =>
    if (4360545977589).testBit k then [(1 : Wire)] else [])

theorem wireSum_constBit_sq (env : Environment K) (b : Bool) :
    wireSum env [constBit b] = wireSum env (if b then [(1 : Wire)] else []) := by
  cases b <;> simp [constBit, wireSum, Expression.eval]

theorem wireSum_squareBiasNZ (env : Environment K) :
    (wordBuckets (constWord 42 4360545977589).toList 0 42).map (wireSum env) =
    squareBiasNZBuckets.map (wireSum env) := by
  unfold wordBuckets squareBiasNZBuckets
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply]
  have hk' : k < 42 := List.mem_range.mp hk
  have hcol : wordColumn (constWord 42 4360545977589).toList 0 k =
      [constBit ((4360545977589).testBit k)] := by
    unfold wordColumn
    have hcond : 0 ≤ k ∧ k - 0 < (constWord 42 4360545977589).toList.length := by
      constructor <;> simp [constWord, hk']
    rw [if_pos hcond]
    congr 1
    have hget : (constWord 42 4360545977589).toList[k]?.getD 0 =
        constBit ((4360545977589).testBit k) := by
      simp [constWord, constBit, hk']
    exact hget
  rw [hcol]
  exact wireSum_constBit_sq env _

theorem bucketValue_congr_wireSum_sq (env : Environment K) :
    ∀ (xs ys : List (List Wire)), xs.length = ys.length →
      xs.map (wireSum env) = ys.map (wireSum env) →
      bucketValue env xs = bucketValue env ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hmap => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    simp only [bucketValue, hmap.1, bucketValue_congr_wireSum_sq env xs ys (by simpa using hlen) hmap.2]

theorem squareBiasNZ_bucketValue (env : Environment K) :
    bucketValue env squareBiasNZBuckets =
      bucketValue env (wordBuckets (constWord 42 4360545977589).toList 0 42) := by
  apply bucketValue_congr_wireSum_sq env
  · simp [squareBiasNZBuckets, wordBuckets]
  · exact (wireSum_squareBiasNZ env).symm

theorem squareBiasNZ_buckets_length : squareBiasNZBuckets.length = 42 := by
  simp [squareBiasNZBuckets]

theorem signedWindowBuckets_sq_NZ_value (env : Environment K)
    (positive negative : List (List Wire)) :
    bucketValue env (signedWindowBuckets positive negative squareBiasNZBuckets) =
      bucketValue env (signedWindowBuckets positive negative
        (wordBuckets (constWord 42 4360545977589).toList 0 42)) := by
  unfold signedWindowBuckets
  simp only [bucketValue_merge, squareBiasNZ_bucketValue]

private theorem mergeBuckets_length_sq (xs ys : List (List Wire)) :
    (mergeBuckets xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeBuckets]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mergeBuckets]
    | cons y ys => simp [mergeBuckets, ih, Nat.succ_max_succ]

theorem square_bucket_length_NZ (x k : List Wire) :
    (signedWindowBuckets (squareWindowPositive x k 33 42)
      (squareWindowNegative x k 33 42) squareBiasNZBuckets).length = 42 := by
  simp [signedWindowBuckets, squareWindowPositive, squareWindowNegative,
    mergeBuckets_length_sq, complementBuckets, squareBiasNZ_buckets_length]

def squareWindowNZ (x k : List Wire) (h width free : ℕ) : Circuit K (List Wire × List Wire) :=
  signedWindow (squareWindowPositive x k h width) (squareWindowNegative x k h width)
    squareBiasNZBuckets free

theorem squareWindowNZ_cost (x k : List Wire) (h width free : ℕ) :
    CostIs (squareWindowNZ x k h width free)
      (emittedBucketCount (((signedWindowBuckets (squareWindowPositive x k h width)
        (squareWindowNegative x k h width) squareBiasNZBuckets).take free).map List.length) 0 +
       checkedBucketCount (((signedWindowBuckets (squareWindowPositive x k h width)
        (squareWindowNegative x k h width) squareBiasNZBuckets).drop free).map List.length)
          (emittedFinalCarry (((signedWindowBuckets (squareWindowPositive x k h width)
            (squareWindowNegative x k h width) squareBiasNZBuckets).take free).map List.length) 0)) := by
  exact signedWindow_cost _ _ _ _

end GF2BatchTileTree.HighWindow
