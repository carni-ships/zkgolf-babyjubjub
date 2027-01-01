import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Mathlib.Tactic.LinearCombination

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Reduce one binary column to at most two wires. Every removed triple emits
    its carry into the next column; the retained wires stay at this weight. -/
def compressColumn : List Wire → Circuit K (List Wire × List Wire)
  | a :: b :: c :: xs => do
      let sc ← fullAdder a b c
      let out ← compressColumn (sc.1 :: xs)
      pure (out.1, sc.2 :: out.2)
  | xs => pure (xs, [])
termination_by xs => xs.length

def wireSum (env : Environment K) (xs : List Wire) : ℕ :=
  (xs.map fun x => (x.eval env).val).sum

theorem compressColumn_sound (env : Environment K) (xs : List Wire) :
    soundJudge env (compressColumn xs) (fun out =>
      wireSum env xs = wireSum env out.1 + 2 * wireSum env out.2 ∧ out.1.length ≤ 2) := by
  induction xs using compressColumn.induct with
  | case1 a b c xs ih =>
      rw [compressColumn]
      refine soundJudge.bind (fullAdder_sound env a b c) fun sc hsc => ?_
      refine soundJudge.bind (ih sc) fun out hout => ?_
      apply soundJudge.pure
      constructor
      · simp only [wireSum, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at *
        omega
      · exact hout.2
  | case2 xs h =>
      rw [compressColumn.eq_2 xs h]
      apply soundJudge.pure
      simp [wireSum]
      cases xs with
      | nil => simp
      | cons a xs =>
        cases xs with
        | nil => simp
        | cons b xs =>
          cases xs with
          | nil => simp
          | cons c xs => exact (h a b c xs rfl).elim
theorem compressColumn_complete (env : ProverEnvironment K) (xs : List Wire) :
    completeJudge env (compressColumn xs) (fun out =>
      wireSum env.toEnvironment xs = wireSum env.toEnvironment out.1 + 2 * wireSum env.toEnvironment out.2 ∧ out.1.length ≤ 2) := by
  induction xs using compressColumn.induct with
  | case1 a b c xs ih =>
      rw [compressColumn]
      refine completeJudge.bind (fullAdder_complete env a b c) fun sc hsc => ?_
      refine completeJudge.bind (ih sc) fun out hout => ?_
      apply completeJudge.pure
      constructor
      · simp only [wireSum, List.map_cons, List.sum_cons] at *
        omega
      · exact hout.2
  | case2 xs h =>
      rw [compressColumn.eq_2 xs h]
      apply completeJudge.pure
      simp [wireSum]
      cases xs with
      | nil => simp
      | cons a xs =>
        cases xs with
        | nil => simp
        | cons b xs =>
          cases xs with
          | nil => simp
          | cons c xs => exact (h a b c xs rfl).elim
/-- Compress each position and propagate its carries. The final carry list is
    retained for the exact invariant; dropping it is sound modulo 2^width. -/
def compressBuckets : List (List Wire) → List Wire → Circuit K (List (List Wire) × List Wire)
  | [], carry => pure ([], carry)
  | col :: cols, carry => do
      let one ← compressColumn (col ++ carry)
      let rest ← compressBuckets cols one.2
      pure (one.1 :: rest.1, rest.2)

def bucketValue (env : Environment K) : List (List Wire) → ℕ
  | [] => 0
  | col :: cols => wireSum env col + 2 * bucketValue env cols

theorem wireSum_append (env : Environment K) (a b : List Wire) :
    wireSum env (a ++ b) = wireSum env a + wireSum env b := by
  simp [wireSum, List.map_append, List.sum_append]

theorem compressBuckets_sound (env : Environment K) (cols : List (List Wire)) (carry : List Wire) :
    soundJudge env (compressBuckets cols carry) (fun out =>
      wireSum env carry + bucketValue env cols =
        bucketValue env out.1 + 2^cols.length * wireSum env out.2 ∧
      out.1.length = cols.length ∧ ∀ col ∈ out.1, col.length ≤ 2) := by
  induction cols generalizing carry with
  | nil =>
      simp only [compressBuckets]
      exact soundJudge.pure _ (by simp [bucketValue])
  | cons col cols ih =>
      simp only [compressBuckets]
      refine soundJudge.bind (compressColumn_sound env (col ++ carry)) fun one hone => ?_
      refine soundJudge.bind (ih one.2) fun rest hrest => ?_
      apply soundJudge.pure
      simp only [bucketValue, List.length_cons, Nat.pow_succ, List.mem_cons]
      rw [wireSum_append] at hone
      constructor
      · nlinarith [hone.1, hrest.1]
      constructor
      · omega
      · intro x hx
        rcases hx with rfl | hx
        · exact hone.2
        · exact hrest.2.2 x hx
theorem compressBuckets_complete (env : ProverEnvironment K) (cols : List (List Wire)) (carry : List Wire) :
    completeJudge env (compressBuckets cols carry) (fun out =>
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment cols =
        bucketValue env.toEnvironment out.1 + 2^cols.length * wireSum env.toEnvironment out.2 ∧
      out.1.length = cols.length ∧ ∀ col ∈ out.1, col.length ≤ 2) := by
  induction cols generalizing carry with
  | nil =>
      simp only [compressBuckets]
      exact completeJudge.pure _ (by simp [bucketValue])
  | cons col cols ih =>
      simp only [compressBuckets]
      refine completeJudge.bind (compressColumn_complete env (col ++ carry)) fun one hone => ?_
      refine completeJudge.bind (ih one.2) fun rest hrest => ?_
      apply completeJudge.pure
      simp only [bucketValue, List.length_cons, Nat.pow_succ, List.mem_cons]
      rw [wireSum_append] at hone
      constructor
      · nlinarith [hone.1, hrest.1]
      constructor
      · omega
      · intro x hx
        rcases hx with rfl | hx
        · exact hone.2
        · exact hrest.2.2 x hx

/-- Number of one-product full adders used by a bucket of a given length. -/
def columnCount : ℕ → ℕ
  | n + 3 => 1 + columnCount (n + 1)
  | _ => 0
termination_by n => n

theorem compressColumn_cost (xs : List Wire) :
    CostIs (compressColumn xs) ⟨columnCount xs.length, columnCount xs.length⟩ := by
  induction xs using compressColumn.induct with
  | case1 a b c xs ih =>
      rw [compressColumn]
      have ih' (sc : Wire × Wire) : CostIs (compressColumn (sc.1 :: xs)) ⟨columnCount (xs.length+1), columnCount (xs.length+1)⟩ := by
        simpa using ih sc
      apply costIs_eq (CostIs.bind (fullAdder_cost a b c) fun sc =>
        CostIs.bind (ih' sc) fun out => CostIs.pure _)
      simp only [List.length_cons, Nat.add_comm 1, ← Nat.add_assoc]
      rw [columnCount.eq_1]
      rfl
  | case2 xs h =>
      rw [compressColumn.eq_2 xs h]
      cases xs with
      | nil => simpa [columnCount, Count.zero] using CostIs.pure _
      | cons a xs =>
        cases xs with
        | nil => simpa [columnCount, Count.zero] using CostIs.pure _
        | cons b xs =>
          cases xs with
          | nil => simpa [columnCount, Count.zero] using CostIs.pure _
          | cons c xs => exact (h a b c xs rfl).elim

/-- The number of carry wires is determined entirely by the input shape. -/
theorem compressColumn_carry_length (xs : List Wire) (n : ℕ) :
    ((compressColumn xs).output n).2.length = columnCount xs.length := by
  induction xs using compressColumn.induct generalizing n with
  | case1 a b c xs ih =>
      rw [compressColumn]
      simp only [Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons]
      rw [ih]
      simp only [List.length_cons, Nat.add_comm 1, ← Nat.add_assoc]
      rw [columnCount.eq_1]
      omega
  | case2 xs h =>
      rw [compressColumn.eq_2 xs h]
      simp only [Circuit.pure_output_eq, List.length_nil]
      cases xs with
      | nil => simp [columnCount]
      | cons a xs =>
        cases xs with
        | nil => simp [columnCount]
        | cons b xs =>
          cases xs with
          | nil => simp [columnCount]
          | cons c xs => exact (h a b c xs rfl).elim

def bucketCount : List ℕ → ℕ → ℕ
  | [], _ => 0
  | n :: ns, carry => columnCount (n + carry) + bucketCount ns (columnCount (n + carry))

theorem compressBuckets_cost (cols : List (List Wire)) (carry : List Wire) :
    CostIs (compressBuckets cols carry)
      ⟨bucketCount (cols.map List.length) carry.length,
       bucketCount (cols.map List.length) carry.length⟩ := by
  induction cols generalizing carry with
  | nil => simpa [compressBuckets, bucketCount, Count.zero] using CostIs.pure ([], carry)
  | cons col cols ih =>
      intro n
      rw [compressBuckets, Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
        compressColumn_cost _ n]
      simp only [List.map_cons, bucketCount]
      have h := ih ((compressColumn (col ++ carry)).output n).2
      rw [compressColumn_carry_length, List.length_append] at h
      rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append, h]
      simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero, List.length_append]
      rfl

end GF2BatchTileTree.HighWindow
