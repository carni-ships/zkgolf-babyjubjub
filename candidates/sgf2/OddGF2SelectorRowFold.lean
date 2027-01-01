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
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelectorFacts
import Solution.BabyJubJubScalarMulGF2.OddGF2SequenceFold
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof


section



namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2BatchTileTree
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The low-to-high folded rows are exactly the selector's reversed lower requests. -/
theorem scalarSelector_rows_requests (e : Environment K) (T : Eight63Table)
    (a b : Word 126) (top : Word 8)
    (out : (List DigitOut × Wire) × Vector (Word 1134) 63)
    (h : ScalarSelectorFacts e T a b top out) :
    ∃ rows : List (Fin 8 × Wire), ∃ hlen : rows.length = 62,
      (∀ (r : Fin 63) (hr : 0 < r.val),
        (scalarSigns top out.1.1)[r.val] = (rows[62-r.val]'(by omega)).2 ∧
        ∀ i (hi : i < 8), (scalarFlags top out.1.1)[r.val][i].eval e =
          if i = (rows[62-r.val]'(by omega)).1.val then 1 else 0) ∧
      rowOdd e rows + 4 ^ (scalarDigits a b).length = 1 + oddInput e (scalarDigits a b) ∧
      evenInput e (scalarDigits a b) = rowEven e rows +
        4 ^ (scalarDigits a b).length * ((out.1.2.eval e).val : ℤ) := by
  obtain ⟨rows, hr, ho, he⟩ := scalarSelector_lower_rows e T a b top out h
  have hd : out.1.1.length = 62 := by
    rw [recodeRunRel_length e _ _ _ _ h.1]
    simp [scalarDigits]
  have hl : rows.length = 62 := by
    have := hr.length_eq
    omega
  refine ⟨rows, hl, ?_, ho, he⟩
  intro r hpos
  have ht := hr.get (show 62-r.val < out.1.1.length by omega)
    (show 62-r.val < rows.length by omega)
  have hn : r.val ≠ 0 := by omega
  have hr0 : r ≠ 0 := by intro heq; have := congrArg Fin.val heq; simp at this; omega
  simpa [scalarSigns, scalarFlags, scalarRequest, hn, hr0,
    List.getElem?_eq_getElem (show 62-r.val < out.1.1.length by omega)] using ht
end GF2OddTransfer

end

section


namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2BatchTileTree
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Every folded lower row determines the bits of the corresponding selector output. -/
theorem scalarSelector_folded_selected (e : Environment K) (T : Eight63Table)
    (a b : Word 126) (top : Word 8)
    (out : (List DigitOut × Wire) × Vector (Word 1134) 63)
    (h : ScalarSelectorFacts e T a b top out) :
    ∃ rows : List (Fin 8 × Wire), ∃ hlen : rows.length = 62,
      (∀ (r : Fin 63) (hr : 0 < r.val) c (hc : c < 1100),
        (out.2[r.val][c]).eval e =
          (T[(rows[62-r.val]'(by omega)).1.val][c]).eval e +
          (if 550 ≤ c ∧ c < 1100 then (rows[62-r.val]'(by omega)).2.eval e else 0)) ∧
      rowOdd e rows + 4 ^ (scalarDigits a b).length = 1 + oddInput e (scalarDigits a b) ∧
      evenInput e (scalarDigits a b) = rowEven e rows +
        4 ^ (scalarDigits a b).length * ((out.1.2.eval e).val : ℤ) := by
  obtain ⟨rows, hl, hm, ho, he⟩ := scalarSelector_rows_requests e T a b top out h
  refine ⟨rows, hl, ?_, ho, he⟩
  intro r hr c hc
  obtain ⟨hs, hk⟩ := hm r hr
  have ht := h.2 r.val c (rows[62-r.val]'(by omega)).1.val r.isLt hc
    (rows[62-r.val]'(by omega)).1.isLt hk
  simpa only [hs] using ht
end GF2OddTransfer

end
