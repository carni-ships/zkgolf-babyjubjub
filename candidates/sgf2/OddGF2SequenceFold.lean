import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OddGF2DigitKeyMeaning
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarReconstruct
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2BatchTileTree
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The row and sign actually encoded in each low-to-high recoder output. -/
def RowSequence (e : Environment K) (ds : List DigitOut) (rows : List (Fin 8 × Wire)) : Prop :=
  List.Forall₂ (fun d r => d.2 = r.2 ∧
    ∀ i (hi : i < 8), d.1[i].eval e = if i = r.1.val then 1 else 0) ds rows

def rowOdd (e : Environment K) : List (Fin 8 × Wire) → ℤ
  | [] => 0
  | (k,s) :: xs => selectedSign e s * (1 + 2 * ((k.val % 2 : Nat) : ℤ)) + 4 * rowOdd e xs

def rowEven (e : Environment K) : List (Fin 8 × Wire) → ℤ
  | [] => 0
  | (k,s) :: xs => selectedSign e s * ((k.val / 2 : Nat) : ℤ) + 4 * rowEven e xs

 theorem digitSequence_rows (e : Environment K) (xs : List FourWire) (c : K)
    (ds : List DigitOut) (last : K) (h : DigitSequence e xs c ds last) :
    ∃ rows, RowSequence e ds rows ∧ rowOdd e rows = oddOutput e xs ∧
      evenInput e xs + (c.val : ℤ) = rowEven e rows + 4 ^ xs.length * (last.val : ℤ) := by
  induction xs generalizing c ds with
  | nil =>
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], .nil, rfl, by simp [evenInput, rowEven]⟩
  | cons x xs ih =>
    rcases x with ⟨lo,hi,p,q⟩
    obtain ⟨key,sign,rest,k,rfl,hkey,ho,he,ht⟩ := digitSequence_head_contributions e lo hi p q xs c ds last h
    obtain ⟨rows,hr,hodd,heven⟩ := ih _ _ ht
    refine ⟨(k,sign)::rows, List.Forall₂.cons ⟨rfl,hkey⟩ hr, ?_, ?_⟩
    · simp only [rowOdd, oddOutput, hodd]; linarith
    · simp only [evenInput, rowEven, List.length_cons, pow_succ]
      nlinarith

/-- All 62 actual recoder flags and signs jointly satisfy the signed radix-four
recurrence; the independently supplied top request is not included. -/
theorem scalarSelector_lower_rows (e : Environment K) (T : Eight63Table)
    (a b : Word 126) (top : Word 8)
    (out : (List DigitOut × Wire) × Vector (Word 1134) 63)
    (h : ScalarSelectorFacts e T a b top out) :
    ∃ rows, RowSequence e out.1.1 rows ∧
      rowOdd e rows + 4 ^ (scalarDigits a b).length = 1 + oddInput e (scalarDigits a b) ∧
      evenInput e (scalarDigits a b) = rowEven e rows +
        4 ^ (scalarDigits a b).length * ((out.1.2.eval e).val : ℤ) := by
  have hs := scalarSelector_reconstruct e T a b top out h
  obtain ⟨rows, hr, ho, he⟩ := digitSequence_rows e (scalarDigits a b) 0 out.1.1 (out.1.2.eval e) hs.1
  refine ⟨rows, hr, ?_, ?_⟩
  · rw [ho]; exact hs.2.2.1
  · simpa only [ZMod.val_zero, Nat.cast_zero, add_zero] using he
end GF2OddTransfer
