import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.EmitColumn
import Mathlib.Tactic.LinearCombination

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Keep the low columns and assert all following columns vanish. -/
def windowCompress (lo hi : List (List Wire)) : Circuit K (List Wire × List Wire) := do
  let low ← emitBuckets lo []
  let carry ← checkBuckets hi low.2
  pure (low.1, carry)

/-- Number of wires carried out of a sequence of emitted columns. -/
def emittedFinalCarry : List ℕ → ℕ → ℕ
  | [], carry => carry
  | n :: ns, carry =>
      let input := n + carry
      let triples := columnCount input
      let extra := emittedCarryCount (columnRemainder input)
      emittedFinalCarry ns (triples + extra)

theorem emitBuckets_carry_length (cols : List (List Wire)) (carry : List Wire) (n : ℕ) :
    ((emitBuckets cols carry).output n).2.length =
      emittedFinalCarry (cols.map List.length) carry.length := by
  induction cols generalizing carry n with
  | nil => simp [emitBuckets, emittedFinalCarry, Circuit.pure_output_eq]
  | cons col cols ih =>
    simp only [emitBuckets, Circuit.bind_output_eq, Circuit.pure_output_eq]
    rw [ih]
    simp only [List.map_cons, emittedFinalCarry, List.length_append,
      compressColumn_carry_length, compressColumn_remainder_length, emitColumn_carry_length]

theorem windowCompress_cost (lo hi : List (List Wire)) :
    CostIs (windowCompress lo hi)
      (emittedBucketCount (lo.map List.length) 0 +
        checkedBucketCount (hi.map List.length) (emittedFinalCarry (lo.map List.length) 0)) := by
  intro n
  rw [windowCompress, Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    emitBuckets_cost _ _]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    checkBuckets_cost _ _]
  simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero,
    emitBuckets_carry_length, List.length_nil]

theorem windowCompress_sound (env : Environment K) (lo hi : List (List Wire)) :
    soundJudge env (windowCompress lo hi) (fun out =>
      bucketValue env lo + 2^lo.length * bucketValue env hi =
      lowValue env out.1 + 2^(lo.length + hi.length) * wireSum env out.2 ∧
      out.1.length = lo.length) := by
  simp only [windowCompress]
  refine soundJudge.bind (emitBuckets_sound env lo []) fun low hlow => ?_
  refine soundJudge.bind (checkBuckets_sound env hi low.2) fun carry hcarry => ?_
  apply soundJudge.pure
  simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at hlow
  simp only [wireSum] at hcarry
  simp only [Nat.pow_add, wireSum]
  constructor
  · rw [hlow.1, Nat.add_assoc, ← Nat.mul_add, hcarry, Nat.mul_assoc]
  · exact hlow.2

/-- Completeness is factored over the arithmetic interval certificate: it
    supplies divisibility for every low result satisfying the emitter relation. -/
theorem windowCompress_complete (env : ProverEnvironment K) (lo hi : List (List Wire))
    (hdiv : ∀ low carry, wireSum env.toEnvironment [] + bucketValue env.toEnvironment lo =
        lowValue env.toEnvironment low + 2^lo.length * wireSum env.toEnvironment carry →
      2^hi.length ∣ wireSum env.toEnvironment carry + bucketValue env.toEnvironment hi) :
    completeJudge env (windowCompress lo hi) (fun out =>
      bucketValue env.toEnvironment lo + 2^lo.length * bucketValue env.toEnvironment hi =
      lowValue env.toEnvironment out.1 + 2^(lo.length + hi.length) * wireSum env.toEnvironment out.2 ∧
      out.1.length = lo.length) := by
  simp only [windowCompress]
  refine completeJudge.bind (emitBuckets_complete env lo []) fun low hlow => ?_
  refine completeJudge.bind (checkBuckets_complete env hi low.2 (hdiv low.1 low.2 hlow.1)) fun carry hcarry => ?_
  apply completeJudge.pure
  simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at hlow
  simp only [wireSum] at hcarry
  simp only [Nat.pow_add, wireSum]
  constructor
  · rw [hlow.1, Nat.add_assoc, ← Nat.mul_add, hcarry, Nat.mul_assoc]
  · exact hlow.2

theorem bucketValue_take_drop (env : Environment K) (cols : List (List Wire)) (n : ℕ) :
    bucketValue env cols = bucketValue env (cols.take n) +
      2^(cols.take n).length * bucketValue env (cols.drop n) := by
  induction n generalizing cols with
  | zero => simp [bucketValue]
  | succ n ih =>
    cases cols with
    | nil => simp [bucketValue]
    | cons col cols =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.length_cons,
        bucketValue, Nat.pow_succ]
      rw [ih cols]
      ring

/-- Check that all but the lowest `free` bits of the column sum are zero,
    retaining those bits and allowing overflow modulo the bucket width. -/
def windowCheck (cols : List (List Wire)) (free : ℕ) : Circuit K (List Wire × List Wire) :=
  windowCompress (cols.take free) (cols.drop free)

theorem windowCheck_sound (env : Environment K) (cols : List (List Wire)) (free : ℕ) :
    soundJudge env (windowCheck cols free) (fun out =>
      bucketValue env cols = lowValue env out.1 + 2^cols.length * wireSum env out.2 ∧
      out.1.length = (cols.take free).length) := by
  unfold windowCheck
  apply soundJudge.weaken (windowCompress_sound env (cols.take free) (cols.drop free))
  intro out h
  constructor
  · rw [bucketValue_take_drop env cols free]
    have hl : (cols.take free).length + (cols.drop free).length = cols.length := by
      simpa only [List.length_append] using congrArg List.length (List.take_append_drop free cols)
    simpa only [hl] using h.1
  · exact h.2
/-- Completeness reduces to the honest arithmetic window certificate. -/
theorem windowCheck_complete (env : ProverEnvironment K) (cols : List (List Wire)) (free : ℕ)
    (hdiv : ∀ low carry, wireSum env.toEnvironment [] + bucketValue env.toEnvironment (cols.take free) =
        lowValue env.toEnvironment low + 2^(cols.take free).length * wireSum env.toEnvironment carry →
      2^(cols.drop free).length ∣ wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.drop free)) :
    completeJudge env (windowCheck cols free) (fun out =>
      bucketValue env.toEnvironment cols = lowValue env.toEnvironment out.1 +
        2^cols.length * wireSum env.toEnvironment out.2 ∧
      out.1.length = (cols.take free).length) := by
  unfold windowCheck
  refine completeJudge.weaken (windowCompress_complete env (cols.take free) (cols.drop free) hdiv) fun out h => ?_
  constructor
  · rw [bucketValue_take_drop env.toEnvironment cols free]
    have hl : (cols.take free).length + (cols.drop free).length = cols.length := by
      simpa only [List.length_append] using congrArg List.length (List.take_append_drop free cols)
    simpa only [hl] using h.1
  · exact h.2

theorem windowCheck_cost (cols : List (List Wire)) (free : ℕ) :
    CostIs (windowCheck cols free)
      (emittedBucketCount ((cols.take free).map List.length) 0 +
        checkedBucketCount ((cols.drop free).map List.length)
          (emittedFinalCarry ((cols.take free).map List.length) 0)) := by
  exact windowCompress_cost (cols.take free) (cols.drop free)

end GF2BatchTileTree.HighWindow
