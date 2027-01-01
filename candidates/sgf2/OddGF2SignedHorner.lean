import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2RawAligned
import Solution.BabyJubJubScalarMulGF2.OddGF2RowFoldBinding
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- High-to-low Horner evaluation of the low-to-high signed selector rows. -/
theorem rowOdd_reverse_horner (e : Environment K) (rows : List (Fin 8 × Wire)) (seed : ℤ) :
    rows.reverse.foldl (fun a r => 4 * a + selectedSign e r.2 *
      (1 + 2 * ((r.1.val % 2 : ℕ) : ℤ))) seed =
      rowOdd e rows + 4 ^ rows.length * seed := by
  induction rows generalizing seed with
  | nil => simp [rowOdd]
  | cons r rs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, rowOdd, List.length_cons, pow_succ]
    ring

/-- The even coefficient uses the same reversed signed rows. -/
theorem rowEven_reverse_horner (e : Environment K) (rows : List (Fin 8 × Wire)) (seed : ℤ) :
    rows.reverse.foldl (fun a r => 4 * a + selectedSign e r.2 *
      ((r.1.val / 2 : ℕ) : ℤ)) seed =
      rowEven e rows + 4 ^ rows.length * seed := by
  induction rows generalizing seed with
  | nil => simp [rowEven]
  | cons r rs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, rowEven, List.length_cons, pow_succ]
    ring

/-- The actual zero-th one-hot selector binds the seed to the top row. -/
theorem oddSeed_eq_topRow (e : Environment K) (top : Word 8) (ds : List DigitOut)
    (seed : Fin 8) (topIndex : ℕ)
    (hs : ∀ i (hi : i < 8), (scalarFlags top ds)[0][i].eval e = if i = seed.val then 1 else 0)
    (ht : ∀ i (hi : i < 8), top[i].eval e = if i = topIndex then 1 else 0) :
    seed.val = topIndex := by
  have h := hs seed.val seed.isLt
  simp only [scalarFlags, Vector.getElem_ofFn, scalarRequest, ↓reduceIte] at h
  have ht' := ht seed.val seed.isLt
  rw [ht'] at h
  by_contra hn
  simp [hn] at h

/-- The selector's Boolean negative flag agrees with the signed integer digit. -/
theorem oddSelectorNegative_selectedSign (e : Environment K) (out : OddGridBoundTopOutput)
    (r : Fin 63) (s : Wire)
    (hs : (scalarSigns out.2.1.1 out.2.2.1.1)[r.val] = s) :
    selectedSign e s = if oddSelectorNegative e out r then -1 else 1 := by
  have h := oddSelectorNegative_spec e out r
  rw [hs] at h
  cases hneg : oddSelectorNegative e out r <;>
    simp [hneg, selectedSign] at h ⊢ <;> simp [h]

/-- The reconstructed words equal the two reversed Horner folds when overflow is zero. -/
theorem rowWords_reverse_horner (e : Environment K) (a b : Word 126)
    (rows : List (Fin 8 × Wire)) (seed : Fin 8) (overflow : Wire)
    (hlen : rows.length = 62) (hz : overflow.eval e = 0)
    (ha : 1 + ((wordVal e a : ℕ) : ℤ) = ((a[0].eval e).val : ℤ) + rowOdd e rows +
      (4 : ℤ)^62 * (1 + 2 * ((seed.val % 2 : ℕ) : ℤ)))
    (hb : ((wordVal e b : ℕ) : ℤ) = rowEven e rows + (4 : ℤ)^62 *
      (((seed.val / 2 : ℕ) : ℤ) + 4 * ((overflow.eval e).val : ℤ))) :
    rows.reverse.foldl (fun x r => 4 * x + selectedSign e r.2 *
      (1 + 2 * ((r.1.val % 2 : ℕ) : ℤ))) (1 + 2 * ((seed.val % 2 : ℕ) : ℤ)) =
        1 + ((wordVal e a : ℕ) : ℤ) - ((a[0].eval e).val : ℤ) ∧
    rows.reverse.foldl (fun x r => 4 * x + selectedSign e r.2 *
      ((r.1.val / 2 : ℕ) : ℤ)) ((seed.val / 2 : ℕ) : ℤ) =
        ((wordVal e b : ℕ) : ℤ) := by
  rw [rowOdd_reverse_horner, rowEven_reverse_horner, hlen]
  rw [hz] at hb
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at hb
  constructor <;> linarith






end GF2BatchTileTree
