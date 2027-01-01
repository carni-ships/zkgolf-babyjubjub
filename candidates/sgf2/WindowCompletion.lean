import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.WindowBridge

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- With a 42-bit modular word in the low window, its residual high-column
    carry vanishes. This establishes the high-check divisibility obligation
    for the three window widths used by the planned callers. -/
theorem windowHighDivisibility (free s low carry : ℕ)
    (hf : free = 5 ∨ free = 7 ∨ free = 8)
    (hlow : low < 2^free)
    (hdecomp : s = low + 2^free * carry)
    (hwindow : s % (2^42) < 2^free) :
    2^(42-free) ∣ carry := by
  rcases hf with h | h | h <;> subst free <;> norm_num at * <;>
    rw [Nat.dvd_iff_mod_eq_zero] <;> omega


theorem windowCompress_complete_sized (env : ProverEnvironment K) (lo hi : List (List Wire))
    (hdiv : ∀ low carry, wireSum env.toEnvironment [] + bucketValue env.toEnvironment lo =
        lowValue env.toEnvironment low + 2^lo.length * wireSum env.toEnvironment carry →
      low.length = lo.length →
      2^hi.length ∣ wireSum env.toEnvironment carry + bucketValue env.toEnvironment hi) :
    completeJudge env (windowCompress lo hi) (fun out =>
      bucketValue env.toEnvironment lo + 2^lo.length * bucketValue env.toEnvironment hi =
      lowValue env.toEnvironment out.1 + 2^(lo.length + hi.length) * wireSum env.toEnvironment out.2 ∧
      out.1.length = lo.length) := by
  simp only [windowCompress]
  refine completeJudge.bind (emitBuckets_complete env lo []) fun low hlow => ?_
  refine completeJudge.bind (checkBuckets_complete env hi low.2 (hdiv low.1 low.2 hlow.1 hlow.2)) fun carry hcarry => ?_
  apply completeJudge.pure
  simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at hlow
  simp only [wireSum] at hcarry
  simp only [Nat.pow_add, wireSum]
  constructor
  · rw [hlow.1, Nat.add_assoc, ← Nat.mul_add, hcarry, Nat.mul_assoc]
  · exact hlow.2


theorem windowCheck_complete_sized (env : ProverEnvironment K) (cols : List (List Wire)) (free : ℕ)
    (hdiv : ∀ low carry, wireSum env.toEnvironment [] + bucketValue env.toEnvironment (cols.take free) =
        lowValue env.toEnvironment low + 2^(cols.take free).length * wireSum env.toEnvironment carry →
      low.length = (cols.take free).length →
      2^(cols.drop free).length ∣ wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.drop free)) :
    completeJudge env (windowCheck cols free) (fun out =>
      bucketValue env.toEnvironment cols = lowValue env.toEnvironment out.1 +
        2^cols.length * wireSum env.toEnvironment out.2 ∧
      out.1.length = (cols.take free).length) := by
  unfold windowCheck
  refine completeJudge.weaken (windowCompress_complete_sized env (cols.take free) (cols.drop free) hdiv) fun out h => ?_
  constructor
  · rw [bucketValue_take_drop env.toEnvironment cols free]
    have hl : (cols.take free).length + (cols.drop free).length = cols.length := by
      simpa only [List.length_append] using congrArg List.length (List.take_append_drop free cols)
    simpa only [hl] using h.1
  · exact h.2


theorem signedWindow_complete_sized (env : ProverEnvironment K)
    (positive negative bias : List (List Wire)) (free : ℕ)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] + bucketValue env.toEnvironment ((signedWindowBuckets positive negative bias).take free) =
        lowValue env.toEnvironment low + 2^((signedWindowBuckets positive negative bias).take free).length * wireSum env.toEnvironment carry →
      low.length = ((signedWindowBuckets positive negative bias).take free).length →
      2^((signedWindowBuckets positive negative bias).drop free).length ∣
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment ((signedWindowBuckets positive negative bias).drop free)) :
    completeJudge env (signedWindow positive negative bias free) (fun out =>
      (bucketValue env.toEnvironment positive : ℤ) - bucketValue env.toEnvironment negative + bucketValue env.toEnvironment bias =
        (lowValue env.toEnvironment out.1 : ℤ) + (2 : ℤ)^(signedWindowBuckets positive negative bias).length *
          wireSum env.toEnvironment out.2 - bucketWeight negative ∧
      out.1.length = ((signedWindowBuckets positive negative bias).take free).length) := by
  unfold signedWindow
  refine completeJudge.weaken (windowCheck_complete_sized env _ free hdiv) fun out h => ?_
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


/-- A bounded low output suffices to derive the honest high-column checks
    from the full modular window, without assuming anything about arbitrary
    malformed low-output lists. -/
theorem signedWindow_complete_of_window (env : ProverEnvironment K)
    (positive negative bias : List (List Wire)) (free : ℕ)
    (hf : free = 5 ∨ free = 7 ∨ free = 8)
    (hlen : (signedWindowBuckets positive negative bias).length = 42)
    (hwindow : bucketValue env.toEnvironment (signedWindowBuckets positive negative bias) % (2^42) < 2^free) :
    completeJudge env (signedWindow positive negative bias free) (fun out =>
      (bucketValue env.toEnvironment positive : ℤ) - bucketValue env.toEnvironment negative + bucketValue env.toEnvironment bias =
        (lowValue env.toEnvironment out.1 : ℤ) + (2 : ℤ)^(signedWindowBuckets positive negative bias).length *
          wireSum env.toEnvironment out.2 - bucketWeight negative ∧
      out.1.length = ((signedWindowBuckets positive negative bias).take free).length) := by
  apply signedWindow_complete_sized env positive negative bias free
  intro low carry heq hlowlen
  have hfree : free ≤ 42 := by rcases hf with h | h | h <;> omega
  have htake : ((signedWindowBuckets positive negative bias).take free).length = free := by
    simp [List.length_take, hlen, Nat.min_eq_left hfree]
  have hdrop : ((signedWindowBuckets positive negative bias).drop free).length = 42-free := by
    simp [List.length_drop, hlen]
  have hlow : lowValue env.toEnvironment low < 2^free := by
    have h := lowValue_lt env.toEnvironment low
    simpa [hlowlen, htake] using h
  have hdecomp : bucketValue env.toEnvironment (signedWindowBuckets positive negative bias) =
      lowValue env.toEnvironment low + 2^free *
        (wireSum env.toEnvironment carry + bucketValue env.toEnvironment ((signedWindowBuckets positive negative bias).drop free)) := by
    rw [bucketValue_take_drop env.toEnvironment _ free, htake]
    simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at heq
    rw [htake] at heq
    rw [heq, Nat.mul_add, Nat.add_assoc]
    rfl
  rw [hdrop]
  exact windowHighDivisibility free _ _ _ hf hlow hdecomp hwindow

end GF2BatchTileTree.HighWindow
