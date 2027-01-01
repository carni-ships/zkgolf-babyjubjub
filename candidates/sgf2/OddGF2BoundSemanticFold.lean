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
import Solution.BabyJubJubScalarMulGF2.OddGF2RowFoldBinding
import Solution.BabyJubJubScalarMulGF2.OddGF2TopInclusiveFold
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Top-inclusive arithmetic uses the same lower rows as any semantic row
    function specified by the actual selector flags. -/
theorem boundTopSelector_semantic_fold (e : Environment K) (T : Eight63Table)
    (a b : Word 126)
    (out : (Word 8 × Wire) × (List DigitOut × Wire) × Vector (Word 1134) 63)
    (h : BoundTopSelectorFacts e T a b out) (row : Fin 63 → Fin 8)
    (hr : ∀ r : Fin 63, ∀ i (hi : i < 8),
      (scalarFlags out.1.1 out.2.1.1)[r.val][i].eval e = if i = (row r).val then 1 else 0) :
    ∃ rows : List (Fin 8 × Wire), ∃ hlen : rows.length = 62,
      (∀ (r : Fin 63) (hp : 0 < r.val),
        row r = (rows[62-r.val]'(by omega)).1 ∧
        (scalarSigns out.1.1 out.2.1.1)[r.val] = (rows[62-r.val]'(by omega)).2) ∧
      (∀ i (hi : i < 8), out.1.1[i].eval e = if i = topRowIndex e a b out.2.1.2 then 1 else 0) ∧
      1 + oddInput e (scalarDigits a b) +
        (4 : ℤ) ^ (scalarDigits a b).length * (2 * ((a[125].eval e).val : ℤ)) =
        rowOdd e rows + (4 : ℤ) ^ (scalarDigits a b).length *
          (1 + 2 * ((topRowIndex e a b out.2.1.2 % 2 : ℕ) : ℤ)) ∧
      evenInput e (scalarDigits a b) + (4 : ℤ) ^ (scalarDigits a b).length *
        (((b[124].eval e).val : ℤ) + 2 * ((b[125].eval e).val : ℤ)) =
        rowEven e rows + (4 : ℤ) ^ (scalarDigits a b).length *
          (((topRowIndex e a b out.2.1.2 / 2 : ℕ) : ℤ) + 4 * ((out.1.2.eval e).val : ℤ)) := by
  obtain ⟨rows, hlen, hw, ht, ho, he⟩ := boundTopSelector_inclusive_fold e T a b out h
  refine ⟨rows, hlen, ?_, ht, ho, he⟩
  intro r hp
  have hf := hw r hp
  exact ⟨oddOneHot_fold_row e ((scalarFlags out.1.1 out.2.1.1)[r.val]) (row r) rows hlen r hp (hr r) hf.2, hf.1⟩
end GF2OddTransfer
