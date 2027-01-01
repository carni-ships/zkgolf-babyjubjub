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
import Solution.BabyJubJubScalarMulGF2.OddGF2BoundTopSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectorRowFold
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def topRowIndex (e : Environment K) (a b : Word 126) (carry : Wire) : ℕ :=
  (a[125].eval e).val + 2*(b[124].eval e + carry.eval e).val +
    4*(b[125].eval e + b[124].eval e * carry.eval e).val

theorem topRowIndex_bound (e : Environment K) (a b : Word 126) (carry : Wire) :
    topRowIndex e a b carry < 8 := by
  have h0 := (a[125].eval e).val_lt
  have h1 := (b[124].eval e + carry.eval e).val_lt
  have h2 := (b[125].eval e + b[124].eval e * carry.eval e).val_lt
  change (a[125].eval e).val < 2 at h0
  change (b[124].eval e + carry.eval e).val < 2 at h1
  change (b[125].eval e + b[124].eval e * carry.eval e).val < 2 at h2
  unfold topRowIndex
  omega

/-- Request zero is one-hot at the row formed by the high bits and final carry;
    its overflow completes the unsigned high radix-four addition. -/
theorem boundTopSelector_top (e : Environment K) (T : Eight63Table) (a b : Word 126)
    (out : (Word 8 × Wire) × (List DigitOut × Wire) × Vector (Word 1134) 63)
    (h : BoundTopSelectorFacts e T a b out) :
    (∀ i (hi : i < 8), out.1.1[i].eval e =
      if i = topRowIndex e a b out.2.1.2 then 1 else 0) ∧
    (b[124].eval e).val + 2*(b[125].eval e).val + (out.2.1.2.eval e).val =
      (b[124].eval e + out.2.1.2.eval e).val +
      2*(b[125].eval e + b[124].eval e * out.2.1.2.eval e).val +
      4*(out.1.2.eval e).val := by
  constructor
  · exact h.1.1
  · rw [h.1.2]
    exact topRequest_integer (b[124].eval e) (b[125].eval e) (out.2.1.2.eval e)
/-- Request zero reads the generated top row with positive sign. -/
theorem boundTopSelector_top_selected (e : Environment K) (T : Eight63Table) (a b : Word 126)
    (out : (Word 8 × Wire) × (List DigitOut × Wire) × Vector (Word 1134) 63)
    (h : BoundTopSelectorFacts e T a b out) (c : ℕ) (hc : c < 1100) :
    (out.2.2[0][c]).eval e = ((T[topRowIndex e a b out.2.1.2]'(topRowIndex_bound e a b out.2.1.2))[c]).eval e := by
  have flags : ∀ i (hi : i < 8),
      ((scalarFlags out.1.1 out.2.1.1)[0][i]).eval e =
        if i = topRowIndex e a b out.2.1.2 then 1 else 0 := by
    intro i hi
    simpa [scalarFlags, scalarRequest] using (boundTopSelector_top e T a b out h).1 i hi
  have ht := h.2.2 0 c (topRowIndex e a b out.2.1.2) (by decide) hc
    (topRowIndex_bound e a b out.2.1.2) flags
  simpa [scalarSigns, scalarRequest, Expression.eval] using ht
end GF2OddTransfer
