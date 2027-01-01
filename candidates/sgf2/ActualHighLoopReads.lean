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
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof


section


namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep GF2RnsVec Short WeierCurve WeierRnsAdd GF2BatchTileTree GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] scalarFlags scalarSigns 




end GF2OddAxisIntegrate

end

section


namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem scalar_request_reads {n : ℕ} (top : Word 8) (ds : List DigitOut)
    (ht : ReadsW n top)
    (hd : ∀ d ∈ ds, ReadsW n d.1 ∧ Reads n d.2) (r : Fin 63) :
    ReadsW n (scalarRequest top ds r).1 ∧ Reads n (scalarRequest top ds r).2 := by
  unfold scalarRequest
  split
  · exact ⟨ht, Reads.const _ _⟩
  · cases h : ds[62 - r.val]? with
    | none => simpa [h] using (show ReadsW n top ∧ Reads n (0 : Wire) from ⟨ht, Reads.const _ _⟩)
    | some d =>
      have hm : d ∈ ds := List.mem_of_getElem? h
      simpa [h] using hd d hm

theorem scalar_flags_signs_reads {n : ℕ} (top : Word 8) (ds : List DigitOut)
    (ht : ReadsW n top) (hd : ∀ d ∈ ds, ReadsW n d.1 ∧ Reads n d.2)
    (i : ℕ) (hi : i < 63) :
    ReadsW n ((scalarFlags top ds)[i]) ∧ Reads n ((scalarSigns top ds)[i]) := by
  simpa only [scalarFlags, scalarSigns, Vector.getElem_ofFn] using
    scalar_request_reads top ds ht hd ⟨i, hi⟩

theorem scalar_top_request (top : Word 8) (ds : List DigitOut) :
    (scalarFlags top ds)[0] = top ∧ (scalarSigns top ds)[0] = 0 := by
  simp [scalarFlags, scalarSigns, scalarRequest]




end GF2OddAxisIntegrate

end
