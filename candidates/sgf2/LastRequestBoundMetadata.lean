import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.Eight63OutputMetadata
import Solution.BabyJubJubScalarMulGF2.FastBoundSelector
import Solution.BabyJubJubScalarMulGF2.LastRequestBoundTop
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
import Solution.BabyJubJubScalarMulGF2.SelectedBoundSelectorChecked
import Solution.BabyJubJubScalarMulGF2.SelectedBoundSelectorReads
namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
theorem lastRequestBoundTopSelector_checked {aff : Prop} (T : Eight63Table) (a b : Word 126)
    (ht : aff → ∀ i (hi : i < 8), GF2Core.AffineW T[i])
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (lastRequestBoundTopSelector T a b) (fun out =>
      (GF2Core.AffineW out.1.1 ∧ Affine out.1.2) ∧
      ((∀ d ∈ out.2.1.1, GF2Core.AffineW d.1 ∧ Affine d.2) ∧ Affine out.2.1.2) ∧
      Eight63WordsAffine out.2.2) := by
  unfold lastRequestBoundTopSelector
  refine Checked.bind (recodeRunFast_checked (scalarDigits a b) 0
    (fun h => scalarDigits_affine a b (ha h) (hb h)) (fun _ => affine_const _)) fun rec hr => ?_
  refine Checked.bind (topRequestFast_checked a[125] b[124] b[125] rec.2
    (fun h => ha h 125 (by omega)) (fun h => hb h 124 (by omega))
    (fun h => hb h 125 (by omega)) (fun h => (hr h).2)) fun top htop => ?_
  refine Checked.bind (lastRequestSelector_checked T (scalarFlags top.1 rec.1) (scalarSigns top.1 rec.1) ht
    (fun h i hi => (scalar_flags_signs_affine top.1 rec.1 (htop h).1 (hr h).1 i hi).1)
    (fun h i hi => (scalar_flags_signs_affine top.1 rec.1 (htop h).1 (hr h).1 i hi).2)) fun selected hs => ?_
  exact Checked.pure _ (fun h => ⟨htop h, hr h, hs h⟩)

theorem lastRequestBoundTopSelector_safe {n : ℕ} (T : Eight63Table) (a b : Word 126)
    (ht : ∀ i (hi : i < 8), ReadsW n T[i]) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (lastRequestBoundTopSelector T a b) (fun m out =>
      (ReadsW m out.1.1 ∧ Reads m out.1.2) ∧
      ((∀ d ∈ out.2.1.1, ReadsW m d.1 ∧ Reads m d.2) ∧ Reads m out.2.1.2) ∧
      Eight63WordsReads m out.2.2) := by
  unfold lastRequestBoundTopSelector
  refine Safe.bind (recodeRunFast_safe (scalarDigits a b) 0 (selectedScalarDigits_reads a b ha hb) (Reads.const _ _)) fun j hj rec hr => ?_
  refine Safe.bind (topRequestFast_safe a[125] b[124] b[125] rec.2
    ((ha 125 (by omega)).mono hj) ((hb 124 (by omega)).mono hj) ((hb 125 (by omega)).mono hj) hr.2) fun k hk top htop => ?_
  have hd : ∀ d ∈ rec.1, ReadsW k d.1 ∧ Reads k d.2 := by
    intro d h
    exact ⟨(hr.1 d h).1.mono hk, (hr.1 d h).2.mono hk⟩
  refine Safe.bind (lastRequestSelector_safe T (scalarFlags top.1 rec.1) (scalarSigns top.1 rec.1)
    (fun i hi => (ht i hi).mono (by omega))
    (fun i hi => (scalar_flags_signs_reads top.1 rec.1 htop.1 hd i hi).1)
    (fun i hi => (scalar_flags_signs_reads top.1 rec.1 htop.1 hd i hi).2)) fun l hl selected hselected => ?_
  apply Safe.pure
  intro m hm
  exact ⟨⟨htop.1.mono (by omega), htop.2.mono (by omega)⟩,
    ⟨fun d h => ⟨(hd d h).1.mono (by omega), (hd d h).2.mono (by omega)⟩, hr.2.mono (by omega)⟩,
    fun i hi => (hselected i hi).mono hm⟩



end GF2OddAxisIntegrate
