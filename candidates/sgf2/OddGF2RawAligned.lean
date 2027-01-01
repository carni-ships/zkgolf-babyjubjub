import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTopRows
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedStep
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2WitgenRns
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The Boolean sign is read from the actual selector wire, not supplied externally. -/
def oddSelectorNegative (e : Environment K) (out : OddGridBoundTopOutput) (r : Fin 63) : Bool :=
  decide ((scalarSigns out.2.1.1 out.2.2.1.1)[r.val].eval e = 1)

theorem oddSelectorNegative_spec (e : Environment K) (out : OddGridBoundTopOutput) (r : Fin 63) :
    (scalarSigns out.2.1.1 out.2.2.1.1)[r.val].eval e =
      if oddSelectorNegative e out r then 1 else 0 := by
  let x := (scalarSigns out.2.1.1 out.2.2.1.1)[r.val].eval e
  have hx : x.val < 2 := by have h := ZMod.val_lt x; exact h
  have hx01 : x = 0 ∨ x = 1 := by
    by_cases h : x.val = 0
    · left; apply ZMod.val_injective; simpa using h
    · right; apply ZMod.val_injective; change x.val = 1; omega
  change x = if decide (x = 1) then 1 else 0
  rcases hx01 with h | h <;> simp [h]

/-- Select valid candidates by the actual one-hot rows and selector signs. -/
theorem oddSelectedRaw_aligned (e : Environment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e P Q Qorig a b out)
    (candidate : Bool → Fin 8 → MontWire) (points : Bool → Fin 8 → Point)
    (hc : ∀ s d,
      (wordVal e (candidate s d).1 : ℤ) = (wordVal e (oddGridCells out.1.1)[d.val].1 : ℤ) ∧
      (wordVal e (candidate s d).2.1 : ℤ) =
        (if s then (Specs.BabyJubJub.q : ℤ) - (wordVal e (oddGridCells out.1.1)[d.val].2.1 : ℤ)
         else (wordVal e (oddGridCells out.1.1)[d.val].2.1 : ℤ)))
    (hv : ∀ s d, WeierWireValid e (points s d) (candidate s d)) :
    ∃ raws : Vector MontWire 63, ∃ ps : Fin 63 → Point, ∀ r : Fin 63,
      WeierWireValid e (ps r) raws[r.val] ∧
      SelectedRawMatches e out r raws[r.val] (oddSelectorNegative e out r) ∧
      (scalarSigns out.2.1.1 out.2.2.1.1)[r.val].eval e =
        if oddSelectorNegative e out r then 1 else 0 := by
  classical
  let row : Fin 63 → Fin 8 := fun r => Classical.choose (oddGridBoundTop_onehot e P Q Qorig a b out h r)
  have hrow (r : Fin 63) := Classical.choose_spec (oddGridBoundTop_onehot e P Q Qorig a b out h r)
  refine ⟨Vector.ofFn (fun r => candidate (oddSelectorNegative e out r) (row r)),
    fun r => points (oddSelectorNegative e out r) (row r), ?_⟩
  intro r
  refine ⟨?_, ?_, oddSelectorNegative_spec e out r⟩
  · simpa only [Vector.getElem_ofFn] using hv (oddSelectorNegative e out r) (row r)
  · intro d hd
    have heq : d = row r := by
      by_contra hn
      have hw := hrow r d.val d.isLt
      have hd' := hd d.val d.isLt
      have hn' : d.val ≠ (row r).val := fun he => hn (Fin.ext he)
      change (scalarFlags out.2.1.1 out.2.2.1.1)[r.val][d.val].eval e =
        (if d.val = (row r).val then 1 else 0) at hw
      simp only [if_neg hn'] at hw
      simp only [if_pos rfl] at hd'
      rw [hw] at hd'
      exact zero_ne_one hd'
    subst d
    simpa only [Vector.getElem_ofFn] using hc (oddSelectorNegative e out r) (row r)
end GF2BatchTileTree
