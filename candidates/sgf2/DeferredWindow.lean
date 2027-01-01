import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RowSemantics
import Solution.BabyJubJubScalarMulGF2.WordRows


section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-! Concrete row assembly for a deferred product. The shared H buckets are
retained by the caller and can be put on either side of this signed sum.
The caller must separately prove that each row represents its intended
integer approximation and that the supplied public bias is correct. -/
def shiftedBuckets (cols : List (List Wire)) (shift width : ℕ) : List (List Wire) :=
  ((List.replicate shift []) ++ cols).take width

def deferredPositive (b k : List Wire) (shared : List (List Wire))
    (h width rshift hshift : ℕ) (sharedPositive : Bool) : List (List Wire) :=
  let base := mergeBuckets (wordBuckets b rshift width) (quotientBuckets k h 2 width false)
  if sharedPositive then mergeBuckets base (shiftedBuckets shared hshift width) else base

def deferredNegative (a b k : List Wire) (shared : List (List Wire))
    (h width hshift : ℕ) (sharedPositive : Bool) : List (List Wire) :=
  let base := mergeBuckets (rectangleBuckets a b h 0 width) (quotientBuckets k h 2 width true)
  if sharedPositive then base else mergeBuckets base (shiftedBuckets shared hshift width)

def deferredWindow (a b k bias : List Wire) (shared : List (List Wire))
    (h width free rshift hshift : ℕ) (sharedPositive : Bool) : Circuit K (List Wire × List Wire) :=
  signedWindow (deferredPositive b k shared h width rshift hshift sharedPositive)
    (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width) free

theorem deferredWindow_sound (env : Environment K) (a b k bias : List Wire) (shared : List (List Wire))
    (h width free rshift hshift : ℕ) (sharedPositive : Bool) :
    soundJudge env (deferredWindow a b k bias shared h width free rshift hshift sharedPositive) (fun out =>
      (bucketValue env (deferredPositive b k shared h width rshift hshift sharedPositive) : ℤ) -
          bucketValue env (deferredNegative a b k shared h width hshift sharedPositive) +
          bucketValue env (wordBuckets bias 0 width) =
        (lowValue env out.1 : ℤ) +
          (2 : ℤ)^(signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
            (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).length *
              wireSum env out.2 - bucketWeight (deferredNegative a b k shared h width hshift sharedPositive) ∧
      out.1.length = ((signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
        (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).take free).length) := by
  exact signedWindow_sound env _ _ _ _

theorem deferredWindow_complete (env : ProverEnvironment K) (a b k bias : List Wire) (shared : List (List Wire))
    (h width free rshift hshift : ℕ) (sharedPositive : Bool)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] + bucketValue env.toEnvironment
        ((signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
          (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).take free) =
        lowValue env.toEnvironment low + 2^((signedWindowBuckets
          (deferredPositive b k shared h width rshift hshift sharedPositive)
          (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).take free).length *
            wireSum env.toEnvironment carry →
      2^((signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
        (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).drop free).length ∣
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment
          ((signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
            (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).drop free)) :
    completeJudge env (deferredWindow a b k bias shared h width free rshift hshift sharedPositive) (fun out =>
      (bucketValue env.toEnvironment (deferredPositive b k shared h width rshift hshift sharedPositive) : ℤ) -
          bucketValue env.toEnvironment (deferredNegative a b k shared h width hshift sharedPositive) +
          bucketValue env.toEnvironment (wordBuckets bias 0 width) =
        (lowValue env.toEnvironment out.1 : ℤ) +
          (2 : ℤ)^(signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
            (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).length *
              wireSum env.toEnvironment out.2 - bucketWeight (deferredNegative a b k shared h width hshift sharedPositive) ∧
      out.1.length = ((signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
        (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).take free).length) := by
  exact signedWindow_complete env _ _ _ _ hdiv

theorem deferredWindow_cost (a b k bias : List Wire) (shared : List (List Wire))
    (h width free rshift hshift : ℕ) (sharedPositive : Bool) :
    CostIs (deferredWindow a b k bias shared h width free rshift hshift sharedPositive)
      (emittedBucketCount (((signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
        (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).take free).map List.length) 0 +
       checkedBucketCount (((signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
        (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).drop free).map List.length)
          (emittedFinalCarry (((signedWindowBuckets (deferredPositive b k shared h width rshift hshift sharedPositive)
            (deferredNegative a b k shared h width hshift sharedPositive) (wordBuckets bias 0 width)).take free).map List.length) 0)) := by
  exact signedWindow_cost _ _ _ _
end GF2BatchTileTree.HighWindow

end

section



namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

theorem bucketValue_empty_prefix (env : Environment K) (n : ℕ) :
    bucketValue env (List.replicate n []) = 0 := by
  induction n with
  | zero => simp [bucketValue]
  | succ n ih => simp [List.replicate_succ, bucketValue, wireSum, ih]

theorem bucketValue_take_mod (env : Environment K) (cols : List (List Wire)) (width : ℕ) :
    bucketValue env (cols.take width) % 2^width = bucketValue env cols % 2^width := by
  by_cases h : width ≤ cols.length
  · have hs := bucketValue_take_drop env cols width
    have hl : (cols.take width).length = width := by simp [List.length_take, Nat.min_eq_left h]
    rw [hl] at hs
    rw [hs]; simp [Nat.add_mod, Nat.mul_mod]
  · have h' : cols.length ≤ width := by omega
    simp [List.take_of_length_le h']

theorem shiftedBuckets_mod (env : Environment K) (cols : List (List Wire)) (shift width : ℕ) :
    bucketValue env (shiftedBuckets cols shift width) % 2^width =
      (2^shift * bucketValue env cols) % 2^width := by
  unfold shiftedBuckets
  rw [bucketValue_take_mod, bucketValue_append, bucketValue_empty_prefix]
  simp
end GF2BatchTileTree.HighWindow

end
