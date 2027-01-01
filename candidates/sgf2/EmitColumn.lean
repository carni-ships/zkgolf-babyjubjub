import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Solution.BabyJubJubScalarMulGF2.CheckedColumn
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Emit the low bit of a compressed column and propagate its carry. -/
def emitColumn : List Wire → Circuit K (Wire × List Wire)
  | [] => pure (0, [])
  | [a] => pure (a, [])
  | a :: b :: _ => do
      let sc ← fullAdder a b 0
      pure (sc.1, [sc.2])

theorem emitColumn_sound (env : Environment K) (xs : List Wire) (h : xs.length ≤ 2) :
    soundJudge env (emitColumn xs) (fun out =>
      wireSum env xs = (out.1.eval env).val + 2 * wireSum env out.2 ∧ out.2.length ≤ 1) := by
  cases xs with
  | nil => simp [emitColumn, soundJudge.pure, wireSum, Expression.eval]
  | cons a xs =>
    cases xs with
    | nil => simp [emitColumn, soundJudge.pure, wireSum]
    | cons b xs =>
      cases xs with
      | nil =>
        simp only [emitColumn]
        refine soundJudge.bind (fullAdder_sound env a b 0) fun sc hsc => ?_
        apply soundJudge.pure
        simp [wireSum, Expression.eval] at *
        omega
      | cons c xs => simp at h

theorem emitColumn_complete (env : ProverEnvironment K) (xs : List Wire) (h : xs.length ≤ 2) :
    completeJudge env (emitColumn xs) (fun out =>
      wireSum env.toEnvironment xs = (out.1.eval env.toEnvironment).val + 2 * wireSum env.toEnvironment out.2 ∧ out.2.length ≤ 1) := by
  cases xs with
  | nil => simp [emitColumn, completeJudge.pure, wireSum, Expression.eval]
  | cons a xs =>
    cases xs with
    | nil => simp [emitColumn, completeJudge.pure, wireSum]
    | cons b xs =>
      cases xs with
      | nil =>
        simp only [emitColumn]
        refine completeJudge.bind (fullAdder_complete env a b 0) fun sc hsc => ?_
        apply completeJudge.pure
        simp [wireSum, Expression.eval] at *
        omega
      | cons c xs => simp at h
end GF2BatchTileTree.HighWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

def lowValue (env : Environment K) : List Wire → ℕ
  | [] => 0
  | x :: xs => (x.eval env).val + 2 * lowValue env xs

def emitBuckets : List (List Wire) → List Wire → Circuit K (List Wire × List Wire)
  | [], carry => pure ([],carry)
  | col :: cols, carry => do
      let one ← compressColumn (col ++ carry)
      let bit ← emitColumn one.1
      let rest ← emitBuckets cols (one.2 ++ bit.2)
      pure (bit.1 :: rest.1, rest.2)

theorem emitBuckets_sound (env : Environment K) (cols : List (List Wire)) (carry : List Wire) :
    soundJudge env (emitBuckets cols carry) (fun out =>
      wireSum env carry + bucketValue env cols = lowValue env out.1 + 2^cols.length * wireSum env out.2 ∧
      out.1.length = cols.length) := by
  induction cols generalizing carry with
  | nil => simp [emitBuckets, soundJudge.pure, lowValue, bucketValue]
  | cons col cols ih =>
    simp only [emitBuckets]
    refine soundJudge.bind (compressColumn_sound env (col ++ carry)) fun one hone => ?_
    refine soundJudge.bind (emitColumn_sound env one.1 hone.2) fun bit hbit => ?_
    refine soundJudge.bind (ih (one.2 ++ bit.2)) fun out hout => ?_
    apply soundJudge.pure
    rw [wireSum_append] at hone hout
    simp only [lowValue, bucketValue, List.length_cons, Nat.pow_succ]
    constructor
    · nlinarith [hone.1, hbit.1, hout.1]
    · omega

theorem emitBuckets_complete (env : ProverEnvironment K) (cols : List (List Wire)) (carry : List Wire) :
    completeJudge env (emitBuckets cols carry) (fun out =>
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment cols = lowValue env.toEnvironment out.1 + 2^cols.length * wireSum env.toEnvironment out.2 ∧
      out.1.length = cols.length) := by
  induction cols generalizing carry with
  | nil => simp [emitBuckets, completeJudge.pure, lowValue, bucketValue]
  | cons col cols ih =>
    simp only [emitBuckets]
    refine completeJudge.bind (compressColumn_complete env (col ++ carry)) fun one hone => ?_
    refine completeJudge.bind (emitColumn_complete env one.1 hone.2) fun bit hbit => ?_
    refine completeJudge.bind (ih (one.2 ++ bit.2)) fun out hout => ?_
    apply completeJudge.pure
    rw [wireSum_append] at hone hout
    simp only [lowValue, bucketValue, List.length_cons, Nat.pow_succ]
    constructor
    · nlinarith [hone.1, hbit.1, hout.1]
    · omega
end GF2BatchTileTree.HighWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

def emittedCarryCount (n : ℕ) : ℕ := if n ≥ 2 then 1 else 0

theorem emitColumn_carry_length (xs : List Wire) (n : ℕ) :
    ((emitColumn xs).output n).2.length = emittedCarryCount xs.length := by
  cases xs with
  | nil => simp [emitColumn, emittedCarryCount, Circuit.pure_output_eq]
  | cons a xs =>
    cases xs with
    | nil => simp [emitColumn, emittedCarryCount, Circuit.pure_output_eq]
    | cons b xs =>
      change (((fullAdder a b 0) >>= fun sc => pure (sc.1, [sc.2])).output n).2.length = 1
      rw [Circuit.bind_output_eq, Circuit.pure_output_eq]
      rfl

theorem emitColumn_cost (xs : List Wire) :
    CostIs (emitColumn xs) ⟨emittedCarryCount xs.length, emittedCarryCount xs.length⟩ := by
  cases xs with
  | nil => simpa [emitColumn, emittedCarryCount, Count.zero] using CostIs.pure (0, ([] : List Wire))
  | cons a xs =>
    cases xs with
    | nil => simpa [emitColumn, emittedCarryCount, Count.zero] using CostIs.pure (a, ([] : List Wire))
    | cons b xs =>
      simpa [emitColumn, emittedCarryCount, Count.add_zero] using
        (CostIs.bind (fullAdder_cost a b 0) fun sc => CostIs.pure (sc.1, [sc.2]))

def emittedBucketCount : List ℕ → ℕ → Count
  | [], _ => ⟨0,0⟩
  | n :: ns, carry =>
      let input := n + carry
      let triples := columnCount input
      let extra := emittedCarryCount (columnRemainder input)
      (⟨triples + extra, triples + extra⟩ : Count) + emittedBucketCount ns (triples + extra)

theorem emitBuckets_cost (cols : List (List Wire)) (carry : List Wire) :
    CostIs (emitBuckets cols carry) (emittedBucketCount (cols.map List.length) carry.length) := by
  induction cols generalizing carry with
  | nil => simpa [emitBuckets, emittedBucketCount, Count.zero] using CostIs.pure ([], carry)
  | cons col cols ih =>
    intro n
    rw [emitBuckets, Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
      compressColumn_cost _ n]
    rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
      emitColumn_cost _ _]
    have h := ih (((compressColumn (col ++ carry)).output n).2 ++
      ((emitColumn ((compressColumn (col ++ carry)).output n).1).output (n + (compressColumn (col ++ carry)).localLength n)).2)
    simp only [List.length_append, compressColumn_carry_length, compressColumn_remainder_length,
      emitColumn_carry_length] at h
    rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append, h]
    simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero]
    simp only [List.map_cons, emittedBucketCount, compressColumn_remainder_length, List.length_append, ← Count.add_assoc]
    rfl
end GF2BatchTileTree.HighWindow
