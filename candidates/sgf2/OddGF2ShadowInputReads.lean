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
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.OddGF2CheapShadow
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Each coordinate read by the shadow witness is bounded whenever its candidate is. -/
theorem oddShadowColumns_reads {n : ℕ} (p : MontWire) (hp : ReadsM n p) :
    ReadsW n (oddShadowColumns p) := by
  intro i hi
  by_cases h : i < 254
  · simpa [oddShadowColumns, Vector.getElem_ofFn, h] using hp.1 i h
  · simpa [oddShadowColumns, Vector.getElem_ofFn, h] using hp.2.1 (i-254) (by omega)

/-- Padding the eight flag wires with constants introduces no additional reads. -/
theorem oddShadowFlags16_reads {n : ℕ} (flags : Word 8) (hf : ReadsW n flags) :
    ReadsW n (oddShadowFlags16 flags) := by
  intro i hi
  by_cases h : i < 8
  · simpa [oddShadowFlags16, Vector.getElem_ofFn, h] using hf i h
  · simpa [oddShadowFlags16, Vector.getElem_ofFn, h] using (show Reads n (0 : Wire) from fun _ _ _ => rfl)
end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def oddShadowChoiceWord (rows : Vector (MontWire × MontWire) 8) (i : Fin 508) (neg : Bool) : Word 16 :=
  Vector.ofFn fun j => if h : j.val < 8 then (oddShadowColumns (if neg then rows[j.val].2 else rows[j.val].1))[i.val] else 0

theorem oddShadowChoiceWord_reads {n : ℕ} (rows : Vector (MontWire × MontWire) 8)
    (i : Fin 508) (neg : Bool)
    (hr : ∀ j : Fin 8, ReadsM n rows[j].1 ∧ ReadsM n rows[j].2) :
    ReadsW n (oddShadowChoiceWord rows i neg) := by
  intro j hj
  by_cases h : j < 8
  · have hp := hr ⟨j, h⟩
    have hread : ReadsM n (if neg then rows[j].2 else rows[j].1) := by
      cases neg
      · exact hp.1
      · exact hp.2
    simpa only [oddShadowChoiceWord, Vector.getElem_ofFn, dif_pos h] using
      oddShadowColumns_reads _ hread i.val i.isLt
  · simpa only [oddShadowChoiceWord, Vector.getElem_ofFn, dif_neg h] using (show Reads n (0 : Wire) from fun _ _ _ => rfl)


end GF2BatchTileTree

end
