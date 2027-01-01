import Solution.BabyJubJubScalarMulGF2.ActualHighLoopReads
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
import Solution.BabyJubJubScalarMulGF2.OddGF2SeedSelect
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.OddGF2SetupMetadata
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.WeierTable17

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd GF2Batch GF2BatchTileTree GF2RnsVec WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddGridCells_project_affine (g : OddGridOutput) (hg : OddSetupAffine g) :
    ∀ d : Fin 8, AffineM (project (oddGridCells g)[d]) := by
  intro d
  fin_cases d <;> simp only [oddGridCells] <;> apply project_affine <;>
    first | exact hg.1 | exact hg.2.1 | exact hg.2.2.1 | exact hg.2.2.2.1 |
      exact hg.2.2.2.2.1 | exact hg.2.2.2.2.2.1 | exact hg.2.2.2.2.2.2.1 | exact hg.2.2.2.2.2.2.2

theorem oddSeedMux_checked {aff : Prop} (bits : Wire × Wire × Wire) (cells : Vector MontWire 8)
    (hb : aff → Affine bits.1 ∧ Affine bits.2.1 ∧ Affine bits.2.2)
    (hc : aff → ∀ i (hi : i < 8), AffineM cells[i]) :
    Checked aff (oddSeedMux bits cells) AffineM := by
  unfold oddSeedMux
  refine Checked.bind (muxWeier4_checked _ _ _ _ _ _ (fun h => (hb h).1) (fun h => (hb h).2.1)
    (fun h => hc h 0 (by decide)) (fun h => hc h 1 (by decide)) (fun h => hc h 2 (by decide)) (fun h => hc h 3 (by decide))) fun lo hlo => ?_
  refine Checked.bind (muxWeier4_checked _ _ _ _ _ _ (fun h => (hb h).1) (fun h => (hb h).2.1)
    (fun h => hc h 4 (by decide)) (fun h => hc h 5 (by decide)) (fun h => hc h 6 (by decide)) (fun h => hc h 7 (by decide))) fun hi hhi => ?_
  exact muxMont_checked _ _ _ (fun h => (hb h).2.2) hhi hlo

theorem oddSelectedSeedStart_checked_of_affine {aff : Prop} (out : OddGridBoundTopOutput)
    (ht : aff → GF2Core.AffineW out.2.1.1) (hg : aff → OddSetupAffine out.1.1) :
    Checked aff (oddSelectedSeedStart out) AffineMR := by
  have hf : aff → GF2Core.AffineW ((scalarFlags out.2.1.1 out.2.2.1.1)[0]) := by
    intro h
    rw [(scalar_top_request _ _).1]
    exact ht h
  have hb : aff → Affine (oddSeedBits out).1 ∧ Affine (oddSeedBits out).2.1 ∧ Affine (oddSeedBits out).2.2 := by
    intro h
    simp only [oddSeedBits, oddSeedFlagBits]
    exact ⟨affine_add (affine_add (affine_add (hf h 1 (by decide)) (hf h 3 (by decide))) (hf h 5 (by decide))) (hf h 7 (by decide)),
      affine_add (affine_add (affine_add (hf h 2 (by decide)) (hf h 3 (by decide))) (hf h 6 (by decide))) (hf h 7 (by decide)),
      affine_add (affine_add (affine_add (hf h 4 (by decide)) (hf h 5 (by decide))) (hf h 6 (by decide))) (hf h 7 (by decide))⟩
  have hc : aff → ∀ i (hi : i < 8), AffineM ((Vector.ofFn fun i => project (oddGridCells out.1.1)[i] : Vector MontWire 8)[i]) := by
    intro h i hi
    simpa only [Vector.getElem_ofFn] using oddGridCells_project_affine out.1.1 (hg h) ⟨i, hi⟩
  unfold oddSelectedSeedStart oddSeedSelect
  exact Checked.bind (oddSeedMux_checked _ _ hb hc) fun raw hr => toMontRns_checked raw hr




end GF2OddAxisIntegrate
