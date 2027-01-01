import Solution.BabyJubJubScalarMulGF2.ActualHighLoopReads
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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridResidueLoop
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.ShadowHighLoopSelected
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep GF2RnsVec Short WeierCurve WeierRnsAdd GF2BatchTileTree GF2OddTransfer
open GF2BatchTileTree.HighWindowLoopSelected
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
attribute [local irreducible] scalarFlags scalarSigns oddLoopXs oddLoopYs

theorem selected_actual_loop_safe_of_request_reads {n : ℕ} (out : OddGridBoundTopOutput)
    (rows : Vector (MontWire × MontWire) 8) (start : MontRnsWire)
    (hstart : ReadsMR n start)
    (hx : ∀ i (hi : i < 63), RnsReads n (oddLoopXs out)[i])
    (hy : ∀ i (hi : i < 63), RnsReads n (oddLoopYs out)[i])
    (ht : ReadsW n out.2.1.1)
    (hd : ∀ d ∈ out.2.2.1.1, ReadsW n d.1 ∧ Reads n d.2)
    (hr : ∀ j : Fin 8, ReadsM n rows[j].1 ∧ ReadsM n rows[j].2) :
    Safe n (actualLoop out rows start) ReadsMR := by
  apply actualLoop_safe out rows start hstart hx hy
  · intro i hi; exact (scalar_flags_signs_reads _ _ ht hd i hi).1
  · intro i hi; exact (scalar_flags_signs_reads _ _ ht hd i hi).2
  · intro j hj; exact hr ⟨j, hj⟩

theorem selected_actual_loop_checked {aff : Prop} (out : OddGridBoundTopOutput)
    (rows : Vector (MontWire × MontWire) 8) (start : MontRnsWire)
    (hstart : aff → AffineMR start)
    (hx : ∀ i (hi : i < 63), aff → RnsAffine (oddLoopXs out)[i])
    (hy : ∀ i (hi : i < 63), aff → RnsAffine (oddLoopYs out)[i]) :
    Checked aff (actualLoop out rows start) AffineMR :=
  actualLoop_checked out rows start hstart hx hy



end GF2OddAxisIntegrate
