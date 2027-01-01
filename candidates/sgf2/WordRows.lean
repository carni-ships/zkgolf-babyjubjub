import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.QuotientCertificates
import Solution.BabyJubJubScalarMulGF2.RowSemantics


section



namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

/-- A shifted wire word, padded with empty columns. -/
def wordColumn (xs : List Wire) (shift k : ℕ) : List Wire :=
  if shift ≤ k ∧ k-shift < xs.length then [xs.getD (k-shift) 0] else []

def wordBuckets (xs : List Wire) (shift width : ℕ) : List (List Wire) :=
  (List.range width).map (wordColumn xs shift)

/-- One polarity of the signed-digit approximation to q. Every emitted wire
    is copied from the supplied quotient bits and incurs no multiplication. -/
def quotientColumn (bits : List Wire) (h d k : ℕ) (positive : Bool) : List Wire :=
  (List.range bits.length).flatMap fun i =>
    (certDigits h d).filterMap fun (j,s) =>
      if i+j = h+k ∧ ((s > 0) == positive) then some (bits.getD i 0) else none

def quotientBuckets (bits : List Wire) (h d width : ℕ) (positive : Bool) : List (List Wire) :=
  (List.range width).map (fun k => quotientColumn bits h d k positive)

@[simp] theorem wordBuckets_length (xs : List Wire) (shift width : ℕ) :
    (wordBuckets xs shift width).length = width := by simp [wordBuckets]
@[simp] theorem quotientBuckets_length (xs : List Wire) (h d width : ℕ) (pos : Bool) :
    (quotientBuckets xs h d width pos).length = width := by simp [quotientBuckets]

theorem wordBuckets_value (env : Environment K) (xs : List Wire) (shift width : ℕ) :
    bucketValue env (wordBuckets xs shift width) =
      ∑ i ∈ Finset.range width, 2^i * wireSum env (wordColumn xs shift i) := by
  exact bucketValue_range env _ _

theorem quotientBuckets_value (env : Environment K) (xs : List Wire) (h d width : ℕ) (pos : Bool) :
    bucketValue env (quotientBuckets xs h d width pos) =
      ∑ i ∈ Finset.range width, 2^i * wireSum env (quotientColumn xs h d i pos) := by
  exact bucketValue_range env _ _

end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Shared high approximation H = B - R(A,B), retaining two wires per
    column. Carries above `width` are explicitly returned for the proof. -/
def sharedWindowBuckets (a b : List Wire) (h skip width : ℕ) : List (List Wire) :=
  mergeBuckets (wordBuckets b 0 width) (complementBuckets (rectangleBuckets a b h skip width))

def sharedWindow (a b : List Wire) (h skip width : ℕ) : Circuit K (List (List Wire) × List Wire) :=
  compressBuckets (sharedWindowBuckets a b h skip width) []

theorem sharedWindow_sound (env : Environment K) (a b : List Wire) (h skip width : ℕ) :
    soundJudge env (sharedWindow a b h skip width) (fun out =>
      (bucketValue env (wordBuckets b 0 width) : ℤ) - bucketValue env (rectangleBuckets a b h skip width) =
        (bucketValue env out.1 : ℤ) + (2 : ℤ)^(sharedWindowBuckets a b h skip width).length *
          wireSum env out.2 - bucketWeight (rectangleBuckets a b h skip width) ∧
      out.1.length = (sharedWindowBuckets a b h skip width).length ∧
      ∀ col ∈ out.1, col.length ≤ 2) := by
  unfold sharedWindow
  refine soundJudge.weaken (compressBuckets_sound env _ []) fun out hs => ?_
  simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at hs
  have hm := bucketValue_merge env (wordBuckets b 0 width) (complementBuckets (rectangleBuckets a b h skip width))
  have hn := bucketValue_complement env (rectangleBuckets a b h skip width)
  have hw : (bucketValue env (sharedWindowBuckets a b h skip width) : ℤ) =
      (bucketValue env out.1 : ℤ) + (2 : ℤ)^(sharedWindowBuckets a b h skip width).length * wireSum env out.2 := by exact_mod_cast hs.1
  constructor
  · unfold sharedWindowBuckets at hw
    change (bucketValue env (wordBuckets b 0 width) : ℤ) - bucketValue env (rectangleBuckets a b h skip width) =
      (bucketValue env out.1 : ℤ) + (2 : ℤ)^(mergeBuckets (wordBuckets b 0 width) (complementBuckets (rectangleBuckets a b h skip width))).length * wireSum env out.2 - bucketWeight (rectangleBuckets a b h skip width)
    omega
  · exact hs.2

theorem sharedWindow_complete (env : ProverEnvironment K) (a b : List Wire) (h skip width : ℕ) :
    completeJudge env (sharedWindow a b h skip width) (fun out =>
      (bucketValue env (wordBuckets b 0 width) : ℤ) - bucketValue env (rectangleBuckets a b h skip width) =
        (bucketValue env.toEnvironment out.1 : ℤ) + (2 : ℤ)^(sharedWindowBuckets a b h skip width).length *
          wireSum env.toEnvironment out.2 - bucketWeight (rectangleBuckets a b h skip width) ∧
      out.1.length = (sharedWindowBuckets a b h skip width).length ∧
      ∀ col ∈ out.1, col.length ≤ 2) := by
  unfold sharedWindow
  refine completeJudge.weaken (compressBuckets_complete env _ []) fun out hs => ?_
  simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at hs
  have hm := bucketValue_merge env.toEnvironment (wordBuckets b 0 width) (complementBuckets (rectangleBuckets a b h skip width))
  have hn := bucketValue_complement env.toEnvironment (rectangleBuckets a b h skip width)
  have hw : (bucketValue env.toEnvironment (sharedWindowBuckets a b h skip width) : ℤ) =
      (bucketValue env.toEnvironment out.1 : ℤ) + (2 : ℤ)^(sharedWindowBuckets a b h skip width).length * wireSum env.toEnvironment out.2 := by exact_mod_cast hs.1
  constructor
  · unfold sharedWindowBuckets at hw
    change (bucketValue env.toEnvironment (wordBuckets b 0 width) : ℤ) - bucketValue env.toEnvironment (rectangleBuckets a b h skip width) =
      (bucketValue env.toEnvironment out.1 : ℤ) + (2 : ℤ)^(mergeBuckets (wordBuckets b 0 width) (complementBuckets (rectangleBuckets a b h skip width))).length * wireSum env.toEnvironment out.2 - bucketWeight (rectangleBuckets a b h skip width)
    omega
  · exact hs.2

theorem sharedWindow_cost (a b : List Wire) (h skip width : ℕ) :
    CostIs (sharedWindow a b h skip width) ⟨bucketCount ((sharedWindowBuckets a b h skip width).map List.length) 0,
      bucketCount ((sharedWindowBuckets a b h skip width).map List.length) 0⟩ := by
  exact compressBuckets_cost _ _
end GF2BatchTileTree.HighWindow

end
