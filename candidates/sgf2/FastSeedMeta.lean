import Solution.BabyJubJubScalarMulGF2.ActualHighLoopReads
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.ConcreteCandidateReads
import Solution.BabyJubJubScalarMulGF2.FastSeedDef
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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.RnsWordMetadata
import Solution.BabyJubJubScalarMulGF2.SeedAffine
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsOps GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep NineRow
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddSelectedSeedStartFast_checked_of_affine {aff : Prop} (out : OddGridBoundTopOutput)
    (ht : aff → GF2Core.AffineW out.2.1.1) (hg : aff → OddSetupAffine out.1.1)
    (hw : aff → GF2Core.AffineW out.2.2.2[0]) :
    Checked aff (oddSelectedSeedStartFast out) AffineMR := by
  have hf : aff → GF2Core.AffineW ((scalarFlags out.2.1.1 out.2.2.1.1)[0]) := by
    intro h
    rw [(GF2OddAxisIntegrate.scalar_top_request _ _).1]
    exact ht h
  have hb : aff → Affine (oddSeedBits out).1 ∧ Affine (oddSeedBits out).2.1 ∧ Affine (oddSeedBits out).2.2 := by
    intro h
    simp only [oddSeedBits, oddSeedFlagBits]
    exact ⟨affine_add (affine_add (affine_add (hf h 1 (by decide)) (hf h 3 (by decide))) (hf h 5 (by decide))) (hf h 7 (by decide)),
      affine_add (affine_add (affine_add (hf h 2 (by decide)) (hf h 3 (by decide))) (hf h 6 (by decide))) (hf h 7 (by decide)),
      affine_add (affine_add (affine_add (hf h 4 (by decide)) (hf h 5 (by decide))) (hf h 6 (by decide))) (hf h 7 (by decide))⟩
  have hc : aff → ∀ i (hi : i < 8), AffineM ((Vector.ofFn fun i => project (oddGridCells out.1.1)[i] : Vector MontWire 8)[i]) := by
    intro h i hi
    simpa only [Vector.getElem_ofFn] using GF2OddAxisIntegrate.oddGridCells_project_affine out.1.1 (hg h) ⟨i, hi⟩
  have hx : aff → RnsAffine (unpackRnsFields (sliceWord 0 549 out.2.2.2[0])) :=
    fun h => unpack_affine _ (affine_sliceWord 0 549 (hw h))
  have hyOff : aff → RnsAffine (unpackRnsFields (sliceWord 550 549 out.2.2.2[0])) :=
    fun h => unpack_affine _ (affine_sliceWord 550 549 (hw h))
  unfold oddSelectedSeedStartFast oddSeedSelectZero
  refine Checked.bind (oddSeedMuxZero_checked _ _ hb hc) fun raw hraw => ?_
  refine Checked.bind (rnsSubRightConstOpt_checked offset (a := unpackRnsFields (sliceWord 550 549 out.2.2.2[0])) hyOff) fun yRns hyRns => ?_
  exact Checked.pure _ (fun h => ⟨(hraw h).1, (hraw h).2.1, (hraw h).2.2, hx h, hyRns h⟩)

theorem oddSelectedSeedStartFast_safe_of_reads {n : ℕ} (out : OddGridBoundTopOutput)
    (ht : ReadsW n out.2.1.1) (hg : OddSetupReads n out.1.1)
    (hw : ReadsW n out.2.2.2[0]) :
    Safe n (oddSelectedSeedStartFast out) ReadsMR := by
  have hf : ReadsW n ((scalarFlags out.2.1.1 out.2.2.1.1)[0]) := by
    rw [(GF2OddAxisIntegrate.scalar_top_request _ _).1]
    exact ht
  have hb : Reads n (oddSeedBits out).1 ∧ Reads n (oddSeedBits out).2.1 ∧ Reads n (oddSeedBits out).2.2 := by
    simp only [oddSeedBits, oddSeedFlagBits]
    exact ⟨((hf 1 (by decide)).add (hf 3 (by decide))).add (hf 5 (by decide)) |>.add (hf 7 (by decide)),
      ((hf 2 (by decide)).add (hf 3 (by decide))).add (hf 6 (by decide)) |>.add (hf 7 (by decide)),
      ((hf 4 (by decide)).add (hf 5 (by decide))).add (hf 6 (by decide)) |>.add (hf 7 (by decide))⟩
  have hc : ∀ i (hi : i < 8), ReadsM n ((Vector.ofFn fun i => project (oddGridCells out.1.1)[i] : Vector MontWire 8)[i]) := by
    intro i hi
    simpa only [Vector.getElem_ofFn] using GF2OddAxisIntegrate.oddGridCells_project_reads out.1.1 hg ⟨i, hi⟩
  unfold oddSelectedSeedStartFast oddSeedSelectZero
  refine Safe.bind (oddSeedMuxZero_safe _ _ hb hc) fun k hk raw hraw => ?_
  refine Safe.bind (rnsSubRightConstOpt_safe offset
    (a := unpackRnsFields (sliceWord 550 549 out.2.2.2[0]))
    (unpack_reads _ (reads_sliceWord 550 549 (hw.mono hk)))) fun m hm yRns hyRns => ?_
  apply Safe.pure
  intro l hl
  exact ⟨readsW_mono hraw.1 (by omega), readsW_mono hraw.2.1 (by omega), hraw.2.2.mono (by omega),
    unpack_reads _ (reads_sliceWord 0 549 (hw.mono (by omega))),
    rnsReads_mono (by omega) hyRns⟩



end GF2BatchTileTree
