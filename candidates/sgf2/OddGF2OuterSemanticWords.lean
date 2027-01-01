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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridJudge
import Solution.BabyJubJubScalarMulGF2.OddGF2LoopSelectedTagged
import Solution.BabyJubJubScalarMulGF2.OddGF2PackedPort
import Solution.BabyJubJubScalarMulGF2.OddGF2RawAligned
import Solution.BabyJubJubScalarMulGF2.OddGF2RealShadowOuterBoundBridge
import Solution.BabyJubJubScalarMulGF2.OddGF2SemanticWords
import Solution.BabyJubJubScalarMulGF2.OddGF2Setup
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble
import Solution.BabyJubJubScalarMulGF2.TagMath

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2WitgenRns
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The outer accumulator and both supplied-word identities use the same selector rows. -/
theorem oddRealShadowBound_semantic_words (e : Environment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput) (acc : MontRnsWire)
    (hg : OddGridBoundTopFacts e P Q Qorig a b out)
    (hb : OddRealShadowBoundResult e P Q out acc) :
    ∃ seed : Fin 8, ∃ D : ℕ → Point, ∃ row : Fin 63 → Fin 8,
    ∃ rows : List (Fin 8 × Wire), ∃ hlen : rows.length = 62,
      seed = row 0 ∧
      (∀ i (hi : i < 62), D i =
        if oddSelectorNegative e out ⟨i+1, by omega⟩ then
          edNeg (joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
        else joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2)) ∧
      (∀ (r : Fin 63) (hp : 0 < r.val),
        row r = (rows[62-r.val]'(by omega)).1 ∧
        (scalarSigns out.2.1.1 out.2.2.1.1)[r.val] = (rows[62-r.val]'(by omega)).2) ∧
      (∀ i (hi : i < 8), out.2.1.1[i].eval e = if i = topRowIndex e a b out.2.2.1.2 then 1 else 0) ∧
      1 + ((wordVal e a : ℕ) : ℤ) = ((a[0].eval e).val : ℤ) + rowOdd e rows +
        (4 : ℤ)^62 * (1 + 2 * ((topRowIndex e a b out.2.2.1.2 % 2 : ℕ) : ℤ)) ∧
      ((wordVal e b : ℕ) : ℤ) = rowEven e rows + (4 : ℤ)^62 *
        (((topRowIndex e a b out.2.2.1.2 / 2 : ℕ) : ℤ) + 4 * ((out.2.1.2.eval e).val : ℤ)) ∧
      (∀ i, i < 62 → OnCurve (D i)) ∧
      ∃ A, Tagged (oddLoopAccumulator (joint P Q (1 + 2 * (seed.val % 2)) (seed.val / 2)) D 62) A ∧ WeierLoose e A acc := by
  obtain ⟨seed, hs, D, ⟨row, hr, hd⟩, hon, hacc⟩ := hb
  have hseed : seed = row 0 := oddOneHot_unique e ((scalarFlags out.2.1.1 out.2.2.1.1)[0]) seed (row 0) hs (hr 0)
  obtain ⟨rows, hlen, hw, ht, ho, he⟩ := boundTopSelector_semantic_words e
    (oddPackedTable out.1.1 out.1.2) a b out.2 hg.2.2 row hr
  exact ⟨seed, D, row, rows, hlen, hseed, hd, hw, ht, ho, he, hon, hacc⟩

/-- The outer accumulator and both supplied-word identities use the same selector rows. -/
theorem oddRealShadowBound_semantic_words_with_seed (e : Environment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput) (acc : MontRnsWire)
    (hg : OddGridBoundTopFacts e P Q Qorig a b out)
    (hb : OddRealShadowBoundResult e P Q out acc) :
    ∃ seed : Fin 8, ∃ D : ℕ → Point, ∃ row : Fin 63 → Fin 8,
    ∃ rows : List (Fin 8 × Wire), ∃ hlen : rows.length = 62,
      (∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[0][i].eval e = if i = seed.val then 1 else 0) ∧
      seed = row 0 ∧
      (∀ i (hi : i < 62), D i =
        if oddSelectorNegative e out ⟨i+1, by omega⟩ then
          edNeg (joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
        else joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2)) ∧
      (∀ (r : Fin 63) (hp : 0 < r.val),
        row r = (rows[62-r.val]'(by omega)).1 ∧
        (scalarSigns out.2.1.1 out.2.2.1.1)[r.val] = (rows[62-r.val]'(by omega)).2) ∧
      (∀ i (hi : i < 8), out.2.1.1[i].eval e = if i = topRowIndex e a b out.2.2.1.2 then 1 else 0) ∧
      1 + ((wordVal e a : ℕ) : ℤ) = ((a[0].eval e).val : ℤ) + rowOdd e rows +
        (4 : ℤ)^62 * (1 + 2 * ((topRowIndex e a b out.2.2.1.2 % 2 : ℕ) : ℤ)) ∧
      ((wordVal e b : ℕ) : ℤ) = rowEven e rows + (4 : ℤ)^62 *
        (((topRowIndex e a b out.2.2.1.2 / 2 : ℕ) : ℤ) + 4 * ((out.2.1.2.eval e).val : ℤ)) ∧
      (∀ i, i < 62 → OnCurve (D i)) ∧
      ∃ A, Tagged (oddLoopAccumulator (joint P Q (1 + 2 * (seed.val % 2)) (seed.val / 2)) D 62) A ∧ WeierLoose e A acc := by
  obtain ⟨seed, hs, D, ⟨row, hr, hd⟩, hon, hacc⟩ := hb
  have hseed : seed = row 0 := oddOneHot_unique e ((scalarFlags out.2.1.1 out.2.2.1.1)[0]) seed (row 0) hs (hr 0)
  obtain ⟨rows, hlen, hw, ht, ho, he⟩ := boundTopSelector_semantic_words e
    (oddPackedTable out.1.1 out.1.2) a b out.2 hg.2.2 row hr
  exact ⟨seed, D, row, rows, hlen, hs, hseed, hd, hw, ht, ho, he, hon, hacc⟩
end GF2BatchTileTree
