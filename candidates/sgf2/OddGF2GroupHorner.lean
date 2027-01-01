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
import Solution.BabyJubJubScalarMulGF2.OddGF2ReverseDigits
import Solution.BabyJubJubScalarMulGF2.ShortMath
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point add)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2Core GF2Arith GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- An indexed accumulator is the fold of the corresponding list digits. -/
theorem oddLoopAccumulator_eq_list_fold {α : Type} (initial : Point) (D : ℕ → Point)
    (xs : List α) (digit : α → Point)
    (hd : ∀ i (hi : i < xs.length), D i = digit xs[i]) :
    oddLoopAccumulator initial D xs.length =
      xs.foldl (fun acc x => add (smul 4 acc) (digit x)) initial := by
  have h : ∀ n (hn : n ≤ xs.length), oddLoopAccumulator initial D n =
      (xs.take n).foldl (fun acc x => add (smul 4 acc) (digit x)) initial := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [oddLoopAccumulator, ih (by omega), List.take_succ_eq_append_getElem (by omega),
        List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, hd n (by omega)]
  simpa only [List.take_length] using h xs.length (Nat.le_refl _)

/-- Actual selector digits, including negative digits, form the reversed-row group Horner fold. -/
theorem oddLoopAccumulator_reverse_rows (e : Environment K) (P Q : Point)
    (out : OddGridBoundTopOutput) (D : ℕ → Point) (row : Fin 63 → Fin 8)
    (rows : List (Fin 8 × Wire)) (hlen : rows.length = 62)
    (hd : ∀ i (hi : i < 62), D i =
      if oddSelectorNegative e out ⟨i+1, by omega⟩ then
        edNeg (joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
      else joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
    (hr : ∀ (r : Fin 63) (hp : 0 < r.val),
      row r = (rows[62-r.val]'(by omega)).1 ∧
      (scalarSigns out.2.1.1 out.2.2.1.1)[r.val] = (rows[62-r.val]'(by omega)).2)
    (initial : Point) :
    oddLoopAccumulator initial D 62 = rows.reverse.foldl (fun acc r =>
      add (smul 4 acc) (if selectedSign e r.2 = -1 then
        edNeg (joint P Q (1 + 2 * (r.1.val % 2)) (r.1.val / 2))
        else joint P Q (1 + 2 * (r.1.val % 2)) (r.1.val / 2))) initial := by
  have h := oddLoopAccumulator_eq_list_fold initial D rows.reverse
    (fun r => if selectedSign e r.2 = -1 then
      edNeg (joint P Q (1 + 2 * (r.1.val % 2)) (r.1.val / 2))
      else joint P Q (1 + 2 * (r.1.val % 2)) (r.1.val / 2))
    (by
      intro i hi
      apply oddReverseRow_digit e P Q out D row rows hlen hd hr i
      simpa [hlen] using hi)
  simpa [hlen] using h

/-- The same signed rows give the group Horner fold and the two reconstructed words. -/
theorem oddLoopAccumulator_words_reverse_horner (e : Environment K) (P Q : Point)
    (out : OddGridBoundTopOutput) (D : ℕ → Point) (row : Fin 63 → Fin 8)
    (rows : List (Fin 8 × Wire)) (seed : Fin 8) (topIndex : ℕ)
    (a b : Word 126) (hlen : rows.length = 62)
    (hs : ∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[0][i].eval e = if i = seed.val then 1 else 0)
    (ht : ∀ i (hi : i < 8), out.2.1.1[i].eval e = if i = topIndex then 1 else 0)
    (hz : out.2.1.2.eval e = 0)
    (hd : ∀ i (hi : i < 62), D i =
      if oddSelectorNegative e out ⟨i+1, by omega⟩ then
        edNeg (joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
      else joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
    (hr : ∀ (r : Fin 63) (hp : 0 < r.val),
      row r = (rows[62-r.val]'(by omega)).1 ∧
      (scalarSigns out.2.1.1 out.2.2.1.1)[r.val] = (rows[62-r.val]'(by omega)).2)
    (ha : 1 + ((wordVal e a : ℕ) : ℤ) = ((a[0].eval e).val : ℤ) + rowOdd e rows +
      (4 : ℤ)^62 * (1 + 2 * ((topIndex % 2 : ℕ) : ℤ)))
    (hb : ((wordVal e b : ℕ) : ℤ) = rowEven e rows + (4 : ℤ)^62 *
      (((topIndex / 2 : ℕ) : ℤ) + 4 * ((out.2.1.2.eval e).val : ℤ))) :
    oddLoopAccumulator (joint P Q (1 + 2 * (seed.val % 2)) (seed.val / 2)) D 62 =
      rows.reverse.foldl (fun acc r => add (smul 4 acc)
        (if selectedSign e r.2 = -1 then edNeg (joint P Q (1 + 2 * (r.1.val % 2)) (r.1.val / 2))
         else joint P Q (1 + 2 * (r.1.val % 2)) (r.1.val / 2)))
        (joint P Q (1 + 2 * (seed.val % 2)) (seed.val / 2)) ∧
    rows.reverse.foldl (fun x r => 4 * x + selectedSign e r.2 *
      (1 + 2 * ((r.1.val % 2 : ℕ) : ℤ))) (1 + 2 * ((seed.val % 2 : ℕ) : ℤ)) =
      1 + ((wordVal e a : ℕ) : ℤ) - ((a[0].eval e).val : ℤ) ∧
    rows.reverse.foldl (fun x r => 4 * x + selectedSign e r.2 *
      ((r.1.val / 2 : ℕ) : ℤ)) ((seed.val / 2 : ℕ) : ℤ) = ((wordVal e b : ℕ) : ℤ) := by
  have hseed := oddSeed_eq_topRow e out.2.1.1 out.2.2.1.1 seed topIndex hs ht
  rw [← hseed] at ha hb
  exact ⟨oddLoopAccumulator_reverse_rows e P Q out D row rows hlen hd hr _,
    rowWords_reverse_horner e a b rows seed out.2.1.2 hlen hz ha hb⟩




end GF2BatchTileTree
