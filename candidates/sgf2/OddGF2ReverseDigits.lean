import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GroupLaw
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
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2LoopSelectedTagged
import Solution.BabyJubJubScalarMulGF2.OddGF2RawAligned
import Solution.BabyJubJubScalarMulGF2.OddGF2SignedHorner
import Solution.BabyJubJubScalarMulGF2.ShortMath

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point add)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2Core GF2Arith GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddLoopAccumulator_range (initial : Point) (D : ℕ → Point) (n : ℕ) :
    oddLoopAccumulator initial D n = (List.range n).foldl
      (fun acc i => add (smul 4 acc) (D i)) initial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [oddLoopAccumulator, List.range_succ, List.foldl_append, ih]

theorem oddReverseRow_digit (e : Environment K) (P Q : Point)
    (out : OddGridBoundTopOutput) (D : ℕ → Point) (row : Fin 63 → Fin 8)
    (rows : List (Fin 8 × Wire)) (hlen : rows.length = 62)
    (hd : ∀ i (hi : i < 62), D i =
      if oddSelectorNegative e out ⟨i+1, by omega⟩ then
        edNeg (joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
      else joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
    (hr : ∀ (r : Fin 63) (hp : 0 < r.val),
      row r = (rows[62-r.val]'(by omega)).1 ∧
      (scalarSigns out.2.1.1 out.2.2.1.1)[r.val] = (rows[62-r.val]'(by omega)).2)
    (i : ℕ) (hi : i < 62) :
    D i = if selectedSign e (rows.reverse[i]'(by simpa [hlen] using hi)).2 = -1 then
      edNeg (joint P Q (1 + 2 * ((rows.reverse[i]'(by simpa [hlen] using hi)).1.val % 2)) ((rows.reverse[i]'(by simpa [hlen] using hi)).1.val / 2))
      else joint P Q (1 + 2 * ((rows.reverse[i]'(by simpa [hlen] using hi)).1.val % 2)) ((rows.reverse[i]'(by simpa [hlen] using hi)).1.val / 2) := by
  have hr' := hr ⟨i+1, by omega⟩ (by simp)
  have hs := oddSelectorNegative_selectedSign e out ⟨i+1, by omega⟩ _ hr'.2
  rw [List.getElem_reverse]
  simp only [hlen] 
  have heq : 62 - 1 - i = 62 - (i + 1) := by omega
  simp only [heq]
  rw [hd i hi, hr'.1, hs]
  cases h : oddSelectorNegative e out ⟨i+1, by omega⟩ <;>
    simp only [h, Bool.false_eq_true, ↓reduceIte] <;> norm_num



end GF2BatchTileTree
