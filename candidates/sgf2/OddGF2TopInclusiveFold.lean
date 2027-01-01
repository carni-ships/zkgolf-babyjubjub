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
import Solution.BabyJubJubScalarMulGF2.OddGF2BoundTopFacts
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The top selector row and overflow extend the signed lower-row fold. The
    inputs here are the digit-list values plus the explicit high bits. -/
theorem boundTopSelector_inclusive_fold (e : Environment K) (T : Eight63Table)
    (a b : Word 126)
    (out : (Word 8 × Wire) × (List DigitOut × Wire) × Vector (Word 1134) 63)
    (h : BoundTopSelectorFacts e T a b out) :
    ∃ rows : List (Fin 8 × Wire), ∃ hlen : rows.length = 62,
      (∀ (r : Fin 63) (hr : 0 < r.val),
        (scalarSigns out.1.1 out.2.1.1)[r.val] = (rows[62-r.val]'(by omega)).2 ∧
        ∀ i (hi : i < 8), (scalarFlags out.1.1 out.2.1.1)[r.val][i].eval e =
          if i = (rows[62-r.val]'(by omega)).1.val then 1 else 0) ∧
      (∀ i (hi : i < 8), out.1.1[i].eval e =
        if i = topRowIndex e a b out.2.1.2 then 1 else 0) ∧
      1 + oddInput e (scalarDigits a b) +
        (4 : ℤ) ^ (scalarDigits a b).length * (2 * ((a[125].eval e).val : ℤ)) =
        rowOdd e rows + (4 : ℤ) ^ (scalarDigits a b).length *
          (1 + 2 * ((topRowIndex e a b out.2.1.2 % 2 : ℕ) : ℤ)) ∧
      evenInput e (scalarDigits a b) + (4 : ℤ) ^ (scalarDigits a b).length *
        (((b[124].eval e).val : ℤ) + 2 * ((b[125].eval e).val : ℤ)) =
        rowEven e rows + (4 : ℤ) ^ (scalarDigits a b).length *
          (((topRowIndex e a b out.2.1.2 / 2 : ℕ) : ℤ) + 4 * ((out.1.2.eval e).val : ℤ)) := by
  obtain ⟨rows, hlen, hw, ho, he⟩ := scalarSelector_rows_requests e T a b out.1.1 (out.2.1,out.2.2) h.2
  have ht := boundTopSelector_top e T a b out h
  have ha := (a[125].eval e).val_lt
  have hp := (b[124].eval e + out.2.1.2.eval e).val_lt
  have hq := (b[125].eval e + b[124].eval e * out.2.1.2.eval e).val_lt
  change (a[125].eval e).val < 2 at ha
  change (b[124].eval e + out.2.1.2.eval e).val < 2 at hp
  change (b[125].eval e + b[124].eval e * out.2.1.2.eval e).val < 2 at hq
  have hmod : topRowIndex e a b out.2.1.2 % 2 = (a[125].eval e).val := by
    unfold topRowIndex; omega
  have hdiv : topRowIndex e a b out.2.1.2 / 2 =
      (b[124].eval e + out.2.1.2.eval e).val +
      2*(b[125].eval e + b[124].eval e * out.2.1.2.eval e).val := by
    unfold topRowIndex; omega
  have htint : ((b[124].eval e).val : ℤ) + 2 * ((b[125].eval e).val : ℤ) +
      ((out.2.1.2.eval e).val : ℤ) =
      ((topRowIndex e a b out.2.1.2 / 2 : ℕ) : ℤ) + 4 * ((out.1.2.eval e).val : ℤ) := by
    rw [hdiv]
    exact_mod_cast ht.2
  refine ⟨rows, hlen, hw, ht.1, ?_, ?_⟩
  · rw [hmod]
    norm_num only [Nat.cast_ofNat] at *
    nlinarith [ho]
  · norm_num only [Nat.cast_ofNat] at *
    have hm := congrArg (fun z : ℤ => (4 : ℤ) ^ (scalarDigits a b).length * z) htint
    nlinarith [he, hm]
end GF2OddTransfer
