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
import Solution.BabyJubJubScalarMulGF2.OddGF2CurveHornerEval
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2LoopSelectedTagged
import Solution.BabyJubJubScalarMulGF2.OddGF2ParityHorner
import Solution.BabyJubJubScalarMulGF2.OddGF2RawAligned
import Solution.BabyJubJubScalarMulGF2.ShortMath
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point add)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2Core GF2Arith GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

local instance : AddCommGroup {P : Point // Specs.BabyJubJub.OnCurve P} := curvePointGroup

theorem oddLoopAccumulator_words_joint (e : Environment K) (P Q : Point)
    (hP : Specs.BabyJubJub.OnCurve P) (hQ : Specs.BabyJubJub.OnCurve Q)
    (out : OddGridBoundTopOutput) (D : ℕ → Point) (row : Fin 63 → Fin 8)
    (rows : List (Fin 8 × Wire)) (seed : Fin 8) (topIndex : ℕ)
    (a b : Word 126) (hlen : rows.length = 62)
    (hs : ∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[0][i].eval e = if i = seed.val then 1 else 0)
    (ht : ∀ i (hi : i < 8), out.2.1.1[i].eval e = if i = topIndex then 1 else 0)
    (hz : out.2.1.2.eval e = 0) (hodd : a[0].eval e = 1)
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
      joint P Q (wordVal e a) (wordVal e b) := by
  have hseed := oddSeed_eq_topRow e out.2.1.1 out.2.2.1.1 seed topIndex hs ht
  rw [← hseed] at ha hb
  have hw := rowWords_reverse_horner_odd e a b rows seed out.2.1.2 hlen hz hodd ha hb
  have hf := oddLoopAccumulator_reverse_rows e P Q out D row rows hlen hd hr
    (joint P Q (1 + 2 * (seed.val % 2)) (seed.val / 2))
  let P' : {P : Point // Specs.BabyJubJub.OnCurve P} := ⟨P, hP⟩
  let Q' : {P : Point // Specs.BabyJubJub.OnCurve P} := ⟨Q, hQ⟩
  have hg := curveGroup_signed_horner e P' Q' rows.reverse
    (1 + 2 * (seed.val % 2)) (seed.val / 2)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hg
  rw [hw.1, hw.2] at hg
  exact hf.trans (hg.trans (curveGroup_joint P' Q' _ _))


end GF2BatchTileTree
