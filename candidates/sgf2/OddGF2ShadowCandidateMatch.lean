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
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedStep
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A candidate with the selected row's coordinates satisfies the selector match. -/
theorem oddShadowSelectedCandidate_match (e : Environment K) (out : OddGridBoundTopOutput)
    (r : Fin 63) (d : Fin 8) (raw : MontWire) (negative : Bool)
    (hf : ∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[r.val][i].eval e =
      if i = d.val then 1 else 0)
    (hc : (wordVal e raw.1 : ℤ) = (wordVal e (oddGridCells out.1.1)[d.val].1 : ℤ) ∧
      (wordVal e raw.2.1 : ℤ) =
        (if negative then (Specs.BabyJubJub.q : ℤ) - (wordVal e (oddGridCells out.1.1)[d.val].2.1 : ℤ)
         else (wordVal e (oddGridCells out.1.1)[d.val].2.1 : ℤ))) :
    SelectedRawMatches e out r raw negative := by
  intro j hj
  have heq : j = d := by
    by_contra hn
    have hne : j.val ≠ d.val := fun h => hn (Fin.ext h)
    have h1 := hj j.val j.isLt
    have h2 := hf j.val j.isLt
    simp only [if_pos rfl] at h1
    simp only [if_neg hne] at h2
    rw [h2] at h1
    exact zero_ne_one h1
  subst j
  exact hc
end GF2BatchTileTree
