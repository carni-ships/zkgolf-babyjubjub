import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.WindowCompress


section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Complementing a wire is affine over GF(2), so this sign change introduces
    no witness or constraint.  `bucketWeight` is its public integer offset. -/
def complementBuckets (cols : List (List Wire)) : List (List Wire) :=
  cols.map fun col => col.map fun x => 1 + x

def bucketWeight : List (List Wire) → ℕ
  | [] => 0
  | col :: cols => col.length + 2 * bucketWeight cols

/-- Merge rows column by column, padding the shorter input with empty columns. -/
def mergeBuckets : List (List Wire) → List (List Wire) → List (List Wire)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x ++ y) :: mergeBuckets xs ys

theorem bucketValue_merge (env : Environment K) (xs ys : List (List Wire)) :
    bucketValue env (mergeBuckets xs ys) = bucketValue env xs + bucketValue env ys := by
  induction xs generalizing ys with
  | nil => simp [mergeBuckets, bucketValue]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mergeBuckets, bucketValue]
    | cons y ys =>
      simp only [mergeBuckets, bucketValue, wireSum_append, ih]
      omega

theorem wireSum_complement (env : Environment K) (xs : List Wire) :
    wireSum env (xs.map fun x => 1 + x) + wireSum env xs = xs.length := by
  induction xs with
  | nil => simp [wireSum]
  | cons a xs ih =>
    simp only [List.map_cons, wireSum, List.sum_cons, List.length_cons,
      Expression.eval, f2_not_val] at *
    have ha : (a.eval env).val ≤ 1 := by
      rcases f2_cases (a.eval env) with h | h <;> rw [h] <;> decide
    omega

theorem bucketValue_complement (env : Environment K) (cols : List (List Wire)) :
    bucketValue env (complementBuckets cols) + bucketValue env cols = bucketWeight cols := by
  induction cols with
  | nil => simp [bucketValue, complementBuckets, bucketWeight]
  | cons col cols ih =>
    simp only [complementBuckets, List.map_cons, bucketValue, bucketWeight] at *
    have hc := wireSum_complement env col
    omega

theorem complementBuckets_shapes (cols : List (List Wire)) :
    (complementBuckets cols).map List.length = cols.map List.length := by
  simp [complementBuckets, List.map_map]

end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- A signed weighted sum uses affine complements and a public offset. -/
def signedWindowBuckets (positive negative bias : List (List Wire)) : List (List Wire) :=
  mergeBuckets (mergeBuckets positive (complementBuckets negative)) bias

def signedWindow (positive negative bias : List (List Wire)) (free : ℕ) :
    Circuit K (List Wire × List Wire) :=
  windowCheck (signedWindowBuckets positive negative bias) free

/-- Sound for every assignment, including overflow of the modular window. -/
theorem signedWindow_sound (env : Environment K) (positive negative bias : List (List Wire)) (free : ℕ) :
    soundJudge env (signedWindow positive negative bias free) (fun out =>
      (bucketValue env positive : ℤ) - bucketValue env negative + bucketValue env bias =
        (lowValue env out.1 : ℤ) + (2 : ℤ)^(signedWindowBuckets positive negative bias).length *
          wireSum env out.2 - bucketWeight negative ∧
      out.1.length = ((signedWindowBuckets positive negative bias).take free).length) := by
  unfold signedWindow
  refine soundJudge.weaken (windowCheck_sound env _ free) fun out h => ?_
  constructor
  · have hm := bucketValue_merge env (mergeBuckets positive (complementBuckets negative)) bias
    have hp := bucketValue_merge env positive (complementBuckets negative)
    have hn := bucketValue_complement env negative
    simp only [signedWindowBuckets] at h
    have hw : (bucketValue env (mergeBuckets (mergeBuckets positive (complementBuckets negative)) bias) : ℤ) =
      (lowValue env out.1 : ℤ) + (2 : ℤ)^(mergeBuckets (mergeBuckets positive (complementBuckets negative)) bias).length * wireSum env out.2 := by exact_mod_cast h.1
    change (bucketValue env positive : ℤ) - bucketValue env negative + bucketValue env bias =
      (lowValue env out.1 : ℤ) + (2 : ℤ)^(mergeBuckets (mergeBuckets positive (complementBuckets negative)) bias).length * wireSum env out.2 - bucketWeight negative
    omega
  · exact h.2
/-- Honest completion follows from the explicit high-window divisibility certificate. -/
theorem signedWindow_complete (env : ProverEnvironment K)
    (positive negative bias : List (List Wire)) (free : ℕ)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] + bucketValue env.toEnvironment ((signedWindowBuckets positive negative bias).take free) =
        lowValue env.toEnvironment low + 2^((signedWindowBuckets positive negative bias).take free).length * wireSum env.toEnvironment carry →
      2^((signedWindowBuckets positive negative bias).drop free).length ∣
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment ((signedWindowBuckets positive negative bias).drop free)) :
    completeJudge env (signedWindow positive negative bias free) (fun out =>
      (bucketValue env.toEnvironment positive : ℤ) - bucketValue env.toEnvironment negative + bucketValue env.toEnvironment bias =
        (lowValue env.toEnvironment out.1 : ℤ) + (2 : ℤ)^(signedWindowBuckets positive negative bias).length *
          wireSum env.toEnvironment out.2 - bucketWeight negative ∧
      out.1.length = ((signedWindowBuckets positive negative bias).take free).length) := by
  unfold signedWindow
  refine completeJudge.weaken (windowCheck_complete env _ free hdiv) fun out h => ?_
  constructor
  · have hm := bucketValue_merge env.toEnvironment (mergeBuckets positive (complementBuckets negative)) bias
    have hp := bucketValue_merge env.toEnvironment positive (complementBuckets negative)
    have hn := bucketValue_complement env.toEnvironment negative
    simp only [signedWindowBuckets] at h
    have hw : (bucketValue env.toEnvironment (mergeBuckets (mergeBuckets positive (complementBuckets negative)) bias) : ℤ) =
      (lowValue env.toEnvironment out.1 : ℤ) + (2 : ℤ)^(mergeBuckets (mergeBuckets positive (complementBuckets negative)) bias).length * wireSum env.toEnvironment out.2 := by exact_mod_cast h.1
    change (bucketValue env.toEnvironment positive : ℤ) - bucketValue env.toEnvironment negative + bucketValue env.toEnvironment bias =
      (lowValue env.toEnvironment out.1 : ℤ) + (2 : ℤ)^(mergeBuckets (mergeBuckets positive (complementBuckets negative)) bias).length * wireSum env.toEnvironment out.2 - bucketWeight negative
    omega
  · exact h.2

theorem signedWindow_cost (positive negative bias : List (List Wire)) (free : ℕ) :
    CostIs (signedWindow positive negative bias free)
      (emittedBucketCount (((signedWindowBuckets positive negative bias).take free).map List.length) 0 +
        checkedBucketCount (((signedWindowBuckets positive negative bias).drop free).map List.length)
          (emittedFinalCarry (((signedWindowBuckets positive negative bias).take free).map List.length) 0)) := by
  exact windowCheck_cost _ _

end GF2BatchTileTree.HighWindow

end
