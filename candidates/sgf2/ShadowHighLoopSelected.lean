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
import Solution.BabyJubJubScalarMulGF2.HighWindowBothLoop
import Solution.BabyJubJubScalarMulGF2.HighWindowBothStep
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridResidueLoop
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShadowHighBothStepSelected
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree.HighWindowLoopSelected
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve add)
open Solution.BabyJubJubScalarMulGF2
open GroupLaw MontCurve GF2Core GF2MontHelpers GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd WeierTable17 GF2BatchTileTree Short GF2RnsVec
open GF2BatchTileTree.HighWindowBothStepSelected GF2OddTransfer
attribute [local irreducible] scalarFlags scalarSigns oddLoopXs oddLoopYs
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
attribute [local irreducible] shadow508IR HighWindowBothStepSelected.step

def loop (start : MontRnsWire) (flags : Vector (Word 8) 63) (signs : Word 63)
    (rows : Vector (MontWire × MontWire) 8) (xs ys : Vector RnsVal 63) :
    (w : ℕ) → w ≤ 62 → Circuit K MontRnsWire
  | 0, _ => pure start
  | w+1, hw => do
    let acc ← loop start flags signs rows xs ys w (by omega)
    HighWindowBothStepSelected.step acc flags[w+1] signs[w+1] rows xs[w+1] ys[w+1]

def loopA : ℕ → ℕ | 0 => 0 | w+1 => loopA w + HighWindowBothStep.stepCost.allocations
def loopC : ℕ → ℕ | 0 => 0 | w+1 => loopC w + HighWindowBothStep.stepCost.constraints
def loopLength : ℕ → ℕ | 0 => 0 | w+1 => loopLength w + GF2OddAxisIntegrate.stepLength

theorem loop_cost (start : MontRnsWire) (flags : Vector (Word 8) 63) (signs : Word 63)
    (rows : Vector (MontWire × MontWire) 8) (xs ys : Vector RnsVal 63) :
    ∀ w (hw : w ≤ 62), CostIs (loop start flags signs rows xs ys w hw) ⟨loopA w, loopC w⟩
  | 0, _ => by simpa [loop, loopA, loopC, Count.zero] using (CostIs.pure start)
  | w+1, hw => by
    rw [loop, loopA, loopC]
    exact costIs_eq (CostIs.bind (loop_cost start flags signs rows xs ys w (by omega)) fun r =>
      HighWindowBothStepSelected.step_cost r _ _ _ _ _) (by cases h : HighWindowBothStep.stepCost with | mk a c => simp [count_add_mk])

theorem loop_elab (start : MontRnsWire) (flags : Vector (Word 8) 63) (signs : Word 63)
    (rows : Vector (MontWire × MontWire) 8) (xs ys : Vector RnsVal 63) :
    ∀ w (hw : w ≤ 62), ElabSpec (loop start flags signs rows xs ys w hw) (loopLength w)
  | 0, _ => ElabSpec.pure start
  | w+1, hw => by
    rw [loop, loopLength]
    exact ElabSpec.eq (ElabSpec.bind (loop_elab start flags signs rows xs ys w (by omega)) fun acc =>
      HighWindowBothStepSelected.step_elab acc _ _ _ _ _) rfl

theorem old_allocations_eq (w : ℕ) : HighWindowBothLoop.loopA w = loopA w + 508 * w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [HighWindowBothLoop.loopA, loopA, ih]; omega

theorem old_constraints_eq (w : ℕ) : HighWindowBothLoop.loopC w = loopC w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [HighWindowBothLoop.loopC, loopC, ih]







theorem loop_checked {aff : Prop} (start : MontRnsWire) (flags : Vector (Word 8) 63) (signs : Word 63)
    (rows : Vector (MontWire × MontWire) 8) (xs ys : Vector RnsVal 63)
    (hstart : aff → AffineMR start)
    (hx : ∀ i (hi : i < 63), aff → RnsAffine xs[i])
    (hy : ∀ i (hi : i < 63), aff → RnsAffine ys[i]) :
    ∀ w (hw : w ≤ 62), Checked aff (loop start flags signs rows xs ys w hw) AffineMR
  | 0, _ => Checked.pure start hstart
  | w+1, hw => by
    rw [loop]
    refine Checked.bind (loop_checked start flags signs rows xs ys hstart hx hy w (by omega)) fun acc ha => ?_
    exact HighWindowBothStepSelected.step_checked acc _ _ _ _ _ ha (hx (w+1) (by omega)) (hy (w+1) (by omega))

theorem loop_safe {n : ℕ} (start : MontRnsWire) (flags : Vector (Word 8) 63) (signs : Word 63)
    (rows : Vector (MontWire × MontWire) 8) (xs ys : Vector RnsVal 63)
    (hstart : ReadsMR n start)
    (hx : ∀ i (hi : i < 63), RnsReads n xs[i])
    (hy : ∀ i (hi : i < 63), RnsReads n ys[i])
    (hf : ∀ i (hi : i < 63), ReadsW n flags[i])
    (hs : ∀ i (hi : i < 63), Reads n signs[i])
    (hr : ∀ j (hj : j < 8), ReadsM n rows[j].1 ∧ ReadsM n rows[j].2) :
    ∀ w (hw : w ≤ 62), Safe n (loop start flags signs rows xs ys w hw) ReadsMR
  | 0, _ => Safe.pure start (fun _ hk => readsMR_mono hstart hk)
  | w+1, hw => by
    rw [loop]
    refine Safe.bind (loop_safe start flags signs rows xs ys hstart hx hy hf hs hr w (by omega)) fun k hk acc ha => ?_
    exact HighWindowBothStepSelected.step_safe acc _ _ _ _ _ ha
      (readsW_mono (hf (w+1) (by omega)) hk) ((hs (w+1) (by omega)).mono hk)
      (fun j hj => ⟨readsM_mono (hr j hj).1 hk, readsM_mono (hr j hj).2 hk⟩)
      (rnsReads_mono hk (hx (w+1) (by omega))) (rnsReads_mono hk (hy (w+1) (by omega)))

/-- Actual scalar request/selected-RNS wiring, without a per-step shadow circuit. -/
def actualLoop (out : OddGridBoundTopOutput) (rows : Vector (MontWire × MontWire) 8)
    (start : MontRnsWire) : Circuit K MontRnsWire :=
  loop start (scalarFlags out.2.1.1 out.2.2.1.1) (scalarSigns out.2.1.1 out.2.2.1.1)
    rows (oddLoopXs out) (oddLoopYs out) 62 (by decide)

theorem actualLoop_cost (out : OddGridBoundTopOutput) (rows : Vector (MontWire × MontWire) 8)
    (start : MontRnsWire) : CostIs (actualLoop out rows start) ⟨loopA 62, loopC 62⟩ :=
  loop_cost start _ _ rows _ _ 62 (by decide)

theorem actualLoop_elab (out : OddGridBoundTopOutput) (rows : Vector (MontWire × MontWire) 8)
    (start : MontRnsWire) : ElabSpec (actualLoop out rows start) (loopLength 62) :=
  loop_elab start _ _ rows _ _ 62 (by decide)



theorem actualLoop_checked {aff : Prop} (out : OddGridBoundTopOutput)
    (rows : Vector (MontWire × MontWire) 8) (start : MontRnsWire)
    (hstart : aff → AffineMR start)
    (hx : ∀ i (hi : i < 63), aff → RnsAffine (oddLoopXs out)[i])
    (hy : ∀ i (hi : i < 63), aff → RnsAffine (oddLoopYs out)[i]) :
    Checked aff (actualLoop out rows start) AffineMR :=
  loop_checked start _ _ rows _ _ hstart hx hy 62 (by decide)

theorem actualLoop_safe {n : ℕ} (out : OddGridBoundTopOutput)
    (rows : Vector (MontWire × MontWire) 8) (start : MontRnsWire)
    (hstart : ReadsMR n start)
    (hx : ∀ i (hi : i < 63), RnsReads n (oddLoopXs out)[i])
    (hy : ∀ i (hi : i < 63), RnsReads n (oddLoopYs out)[i])
    (hf : ∀ i (hi : i < 63), ReadsW n ((scalarFlags out.2.1.1 out.2.2.1.1)[i]))
    (hs : ∀ i (hi : i < 63), Reads n ((scalarSigns out.2.1.1 out.2.2.1.1)[i]))
    (hr : ∀ j (hj : j < 8), ReadsM n rows[j].1 ∧ ReadsM n rows[j].2) :
    Safe n (actualLoop out rows start) ReadsMR :=
  loop_safe start _ _ rows _ _ hstart hx hy hf hs hr 62 (by decide)





















end GF2BatchTileTree.HighWindowLoopSelected
