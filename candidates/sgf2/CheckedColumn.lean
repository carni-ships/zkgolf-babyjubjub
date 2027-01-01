import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.ColumnCompress
import Mathlib.Tactic.LinearCombination

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- When a compressed checked column is zero, two surviving bits are equal:
    pass either as its carry without allocating a multiplication. -/
def checkColumn : List Wire → Circuit K (List Wire)
  | [] => pure []
  | [a] => do
      assertEqWire a 0
      pure []
  | a :: b :: _ => do
      assertEqWire a b
      pure [a]

theorem checkColumn_sound (env : Environment K) (xs : List Wire) (h : xs.length ≤ 2) :
    soundJudge env (checkColumn xs) (fun out => wireSum env xs = 2 * wireSum env out ∧ out.length ≤ 1) := by
  cases xs with
  | nil => simp [checkColumn, soundJudge.pure, wireSum]
  | cons a xs =>
    cases xs with
    | nil =>
      simp only [checkColumn]
      refine soundJudge.bind (assertEqWire_sound env a 0) fun _ heq => ?_
      apply soundJudge.pure
      change a.eval env = 0 at heq
      simpa [wireSum] using heq
    | cons b xs =>
      cases xs with
      | nil =>
        simp only [checkColumn]
        refine soundJudge.bind (assertEqWire_sound env a b) fun _ heq => ?_
        apply soundJudge.pure
        have hv := congrArg ZMod.val heq
        simp [wireSum]
        omega
      | cons c xs => simp at h

theorem checkColumn_complete (env : ProverEnvironment K) (xs : List Wire)
    (h : xs.length ≤ 2) (heven : wireSum env.toEnvironment xs % 2 = 0) :
    completeJudge env (checkColumn xs) (fun out => wireSum env.toEnvironment xs = 2 * wireSum env.toEnvironment out ∧ out.length ≤ 1) := by
  cases xs with
  | nil => simp [checkColumn, completeJudge.pure, wireSum]
  | cons a xs =>
    cases xs with
    | nil =>
      have hv : (a.eval env.toEnvironment).val = 0 := by
        have hlt := f2_val_lt (a.eval env.toEnvironment)
        simp [wireSum] at heven
        omega
      have heq : a.eval env.toEnvironment = (0 : Wire).eval env.toEnvironment := by
        change a.eval env.toEnvironment = 0
        exact (ZMod.val_eq_zero _).mp hv
      simp only [checkColumn]
      refine completeJudge.bind (assertEqWire_complete env a 0 heq) fun _ _ => ?_
      apply completeJudge.pure
      simp [wireSum, hv]
    | cons b xs =>
      cases xs with
      | nil =>
        have ha := f2_val_lt (a.eval env.toEnvironment)
        have hb := f2_val_lt (b.eval env.toEnvironment)
        simp [wireSum] at heven
        have hv : (a.eval env.toEnvironment).val = (b.eval env.toEnvironment).val := by omega
        have heq : a.eval env.toEnvironment = b.eval env.toEnvironment := ZMod.val_injective 2 hv
        simp only [checkColumn]
        refine completeJudge.bind (assertEqWire_complete env a b heq) fun _ _ => ?_
        apply completeJudge.pure
        simp [wireSum]
        omega
      | cons c xs => simp at h
end GF2BatchTileTree.HighWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Check a run of zero sum bits, forwarding carries. The final carry is
    returned, so the result states the precise divisibility by 2^width. -/
def checkBuckets : List (List Wire) → List Wire → Circuit K (List Wire)
  | [], carry => pure carry
  | col :: cols, carry => do
      let one ← compressColumn (col ++ carry)
      let checked ← checkColumn one.1
      checkBuckets cols (one.2 ++ checked)

theorem checkBuckets_sound (env : Environment K) (cols : List (List Wire)) (carry : List Wire) :
    soundJudge env (checkBuckets cols carry) (fun out =>
      wireSum env carry + bucketValue env cols = 2^cols.length * wireSum env out) := by
  induction cols generalizing carry with
  | nil => simp [checkBuckets, soundJudge.pure, bucketValue]
  | cons col cols ih =>
    simp only [checkBuckets]
    refine soundJudge.bind (compressColumn_sound env (col ++ carry)) fun one hone => ?_
    refine soundJudge.bind (checkColumn_sound env one.1 hone.2) fun checked hchecked => ?_
    refine soundJudge.weaken (ih (one.2 ++ checked)) fun out hout => ?_
    rw [wireSum_append] at hone hout
    simp only [bucketValue, List.length_cons, Nat.pow_succ]
    nlinarith [hone.1, hchecked.1, hout]

end GF2BatchTileTree.HighWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

theorem checkBuckets_complete (env : ProverEnvironment K) (cols : List (List Wire)) (carry : List Wire)
    (hzero : 2^cols.length ∣ wireSum env.toEnvironment carry + bucketValue env.toEnvironment cols) :
    completeJudge env (checkBuckets cols carry) (fun out =>
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment cols =
        2^cols.length * wireSum env.toEnvironment out) := by
  induction cols generalizing carry with
  | nil => simp [checkBuckets, completeJudge.pure, bucketValue]
  | cons col cols ih =>
    simp only [checkBuckets]
    refine completeJudge.bind (compressColumn_complete env (col ++ carry)) fun one hone => ?_
    have htotal : 2^(cols.length+1) ∣ wireSum env.toEnvironment carry + wireSum env.toEnvironment col + 2 * bucketValue env.toEnvironment cols := by
      simpa [bucketValue, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hzero
    have htwo : 2 ∣ wireSum env.toEnvironment one.1 := by
      obtain ⟨z,hz⟩ := htotal
      rw [wireSum_append] at hone
      simp only [Nat.pow_succ] at hz
      have hz' : wireSum env.toEnvironment one.1 + 2 * (wireSum env.toEnvironment one.2 + bucketValue env.toEnvironment cols) = 2 * (2^cols.length * z) := by nlinarith [hone.1, hz]
      use 2^cols.length * z - wireSum env.toEnvironment one.2 - bucketValue env.toEnvironment cols
      omega
    have heven : wireSum env.toEnvironment one.1 % 2 = 0 := Nat.mod_eq_zero_of_dvd htwo
    refine completeJudge.bind (checkColumn_complete env one.1 hone.2 heven) fun checked hc => ?_
    have hnext : 2^cols.length ∣ wireSum env.toEnvironment (one.2 ++ checked) + bucketValue env.toEnvironment cols := by
      obtain ⟨z,hz⟩ := htotal
      use z
      rw [wireSum_append] at hone ⊢
      simp only [Nat.pow_succ] at hz
      nlinarith [hone.1, hc.1, hz]
    refine completeJudge.weaken (ih (one.2 ++ checked) hnext) fun out hout => ?_
    rw [wireSum_append] at hone hout
    simp only [bucketValue, List.length_cons, Nat.pow_succ]
    nlinarith [hone.1, hc.1, hout]
end GF2BatchTileTree.HighWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Number of retained wires after compressing one column. -/
def columnRemainder : ℕ → ℕ
  | n + 3 => columnRemainder (n + 1)
  | n => n
termination_by n => n

theorem compressColumn_remainder_length (xs : List Wire) (n : ℕ) :
    ((compressColumn xs).output n).1.length = columnRemainder xs.length := by
  induction xs using compressColumn.induct generalizing n with
  | case1 a b c xs ih =>
    rw [compressColumn]
    simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]
    rw [ih]
    simp only [List.length_cons, Nat.add_comm 1, ← Nat.add_assoc]
    rw [columnRemainder.eq_1]
  | case2 xs h =>
    rw [compressColumn.eq_2 xs h]
    simp only [Circuit.pure_output_eq]
    cases xs with
    | nil => simp [columnRemainder]
    | cons a xs =>
      cases xs with
      | nil => simp [columnRemainder]
      | cons b xs =>
        cases xs with
        | nil => simp [columnRemainder]
        | cons c xs => exact (h a b c xs rfl).elim

def checkedCarryCount (n : ℕ) : ℕ := if n ≥ 2 then 1 else 0

theorem checkColumn_carry_length (xs : List Wire) (n : ℕ) :
    ((checkColumn xs).output n).length = checkedCarryCount xs.length := by
  cases xs with
  | nil => simp [checkColumn, checkedCarryCount, Circuit.pure_output_eq]
  | cons a xs =>
    cases xs with
    | nil =>
      change (((assertEqWire a 0) >>= fun _ => pure ([] : List Wire)).output n).length = 0
      rw [Circuit.bind_output_eq, Circuit.pure_output_eq]
      rfl
    | cons b xs =>
      change (((assertEqWire a b) >>= fun _ => pure ([a] : List Wire)).output n).length = 1
      rw [Circuit.bind_output_eq, Circuit.pure_output_eq]
      rfl

def checkConstraintCount (n : ℕ) : ℕ := if n = 0 then 0 else 1

theorem checkColumn_cost (xs : List Wire) :
    CostIs (checkColumn xs) ⟨0, checkConstraintCount xs.length⟩ := by
  cases xs with
  | nil => simpa [checkColumn, checkConstraintCount, Count.zero] using CostIs.pure ([] : List Wire)
  | cons a xs =>
    cases xs with
    | nil =>
      simpa [checkColumn, checkConstraintCount, Count.add_zero] using
        (CostIs.bind (assertEqWire_cost a 0) fun _ => CostIs.pure ([] : List Wire))
    | cons b xs =>
      simpa [checkColumn, checkConstraintCount, Count.add_zero] using
        (CostIs.bind (assertEqWire_cost a b) fun _ => CostIs.pure ([a] : List Wire))

end GF2BatchTileTree.HighWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Exact allocation and constraint counts for zero-checked columns. -/
def checkedBucketCount : List ℕ → ℕ → Count
  | [], _ => ⟨0,0⟩
  | n :: ns, carry =>
      let input := n + carry
      let triples := columnCount input
      let rem := columnRemainder input
      (⟨triples, triples + checkConstraintCount rem⟩ : Count) +
        checkedBucketCount ns (triples + checkedCarryCount rem)

theorem checkBuckets_cost (cols : List (List Wire)) (carry : List Wire) :
    CostIs (checkBuckets cols carry) (checkedBucketCount (cols.map List.length) carry.length) := by
  induction cols generalizing carry with
  | nil => simpa [checkBuckets, checkedBucketCount, Count.zero] using CostIs.pure carry
  | cons col cols ih =>
    intro n
    rw [checkBuckets, Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
      compressColumn_cost _ n]
    rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
      checkColumn_cost _ _]
    have h := ih (((compressColumn (col ++ carry)).output n).2 ++
      ((checkColumn ((compressColumn (col ++ carry)).output n).1).output (n + (compressColumn (col ++ carry)).localLength n)))
    simp only [List.length_append, compressColumn_carry_length, compressColumn_remainder_length,
      checkColumn_carry_length] at h
    rw [h]
    simp only [List.map_cons, checkedBucketCount, compressColumn_remainder_length, List.length_append, ← Count.add_assoc]
    rfl

end GF2BatchTileTree.HighWindow
