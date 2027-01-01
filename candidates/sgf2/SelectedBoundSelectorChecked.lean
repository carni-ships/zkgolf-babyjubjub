import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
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
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.SelectedRecodeChecked
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000



theorem scalarDigits_affine (a b : Word 126) (ha : GF2Core.AffineW a) (hb : GF2Core.AffineW b) :
    ∀ x ∈ scalarDigits a b, FourAffine x := by
  intro x hx
  simp only [scalarDigits, List.mem_ofFn] at hx
  rcases hx with ⟨i, rfl⟩
  exact ⟨ha _ (by omega), ha _ (by omega), hb _ (by omega), hb _ (by omega)⟩

theorem scalar_request_affine (top : Word 8) (ds : List DigitOut)
    (ht : GF2Core.AffineW top) (hd : ∀ d ∈ ds, GF2Core.AffineW d.1 ∧ Affine d.2) (r : Fin 63) :
    GF2Core.AffineW (scalarRequest top ds r).1 ∧ Affine (scalarRequest top ds r).2 := by
  unfold scalarRequest
  split
  · exact ⟨ht, affine_const _⟩
  · cases h : ds[62 - r.val]? with
    | none => simpa [h] using (show GF2Core.AffineW top ∧ Affine (0 : Wire) from ⟨ht, affine_const _⟩)
    | some d =>
      have hm : d ∈ ds := List.mem_of_getElem? h
      simpa [h] using hd d hm

theorem scalar_flags_signs_affine (top : Word 8) (ds : List DigitOut)
    (ht : GF2Core.AffineW top) (hd : ∀ d ∈ ds, GF2Core.AffineW d.1 ∧ Affine d.2)
    (i : ℕ) (hi : i < 63) :
    GF2Core.AffineW ((scalarFlags top ds)[i]) ∧ Affine ((scalarSigns top ds)[i]) := by
  simpa only [scalarFlags, scalarSigns, Vector.getElem_ofFn] using scalar_request_affine top ds ht hd ⟨i, hi⟩







end GF2OddAxisIntegrate
