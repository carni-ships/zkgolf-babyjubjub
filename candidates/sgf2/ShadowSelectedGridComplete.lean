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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTopRows
import Solution.BabyJubJubScalarMulGF2.OddGF2LoopSelectedTagged
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedLoopExecuted
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedRowFacts
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2Core GF2Arith GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GroupLaw MontCurve
open GF2BatchTileTree.ShadowSelectedRow GF2BatchTileTree.HighWindowLoopSelected
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
attribute [local irreducible] oddSelectorNegative oddGridPoints scalarFlags scalarSigns wordVal shadow508IR oddLoopXs oddLoopYs

theorem selectedGridLoop_rows_complete (e : ProverEnvironment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e.toEnvironment P Q Qorig a b out)
    (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (rows : Vector (MontWire × MontWire) 8)
    (hr : ∀ d : Fin 8, OddRawCandidateFacts e.toEnvironment P Q out.1.1 d rows[d])
    (initial : Point) (hinit : OnCurve initial) (start : MontRnsWire)
    (hstart : ∃ A, Tagged initial A ∧ WeierRnsWireValid e.toEnvironment A start) :
    ∃ (D : ℕ → Point) (row : Fin 63 → Fin 8),
      (∀ r : Fin 63, ∀ i (hi : i < 8),
        (scalarFlags out.2.1.1 out.2.2.1.1)[r.val][i].eval e.toEnvironment = if i = (row r).val then 1 else 0) ∧
      (∀ i (hi : i < 62), D i =
        if oddSelectorNegative e.toEnvironment out ⟨i+1, by omega⟩ then
          edNeg (joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
        else joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2)) ∧
      (∀ i, i < 62 → OnCurve (D i)) ∧
      completeJudge e (actualLoop out rows start)
        (fun acc => ∃ A, Tagged (oddLoopAccumulator initial D 62) A ∧ WeierRnsWireValid e.toEnvironment A acc) := by
  classical
  let row : Fin 63 → Fin 8 := fun r => Classical.choose (oddGridBoundTop_onehot e.toEnvironment P Q Qorig a b out h r)
  have hf (r : Fin 63) := Classical.choose_spec (oddGridBoundTop_onehot e.toEnvironment P Q Qorig a b out h r)
  let ix : ℕ → Fin 63 := fun i => if hi : i < 62 then ⟨i+1, by omega⟩ else 0
  let neg : ℕ → Bool := fun i => oddSelectorNegative e.toEnvironment out (ix i)
  let D : ℕ → Point := fun i =>
    if neg i then edNeg (joint P Q (1 + 2 * ((row (ix i)).val % 2)) ((row (ix i)).val / 2))
    else joint P Q (1 + 2 * ((row (ix i)).val % 2)) ((row (ix i)).val / 2)
  let B : ℕ → Point := fun i =>
    if neg i then edNeg (oddGridPoints P Q)[row (ix i)] else (oddGridPoints P Q)[row (ix i)]
  let raw : ℕ → MontWire := fun i => if neg i then rows[row (ix i)].2 else rows[row (ix i)].1
  have hd : ∀ i, i < 62 → OnCurve (D i) := by
    intro i _
    dsimp only [D]
    split
    · exact edNeg_onCurve (joint_on hP hQ _ _)
    · exact joint_on hP hQ _ _
  refine ⟨D, row, hf, ?_, hd, ?_⟩
  · intro i hi
    simp only [D, neg, ix, dif_pos hi]
  change completeJudge e (loop start (scalarFlags out.2.1.1 out.2.2.1.1)
    (scalarSigns out.2.1.1 out.2.2.1.1) rows (oddLoopXs out) (oddLoopYs out) 62 (by omega)) _
  apply GF2BatchTileTree.HighWindowLoopSelected.highLoop_complete e (oddLoopAccumulator initial D) D B ann start _ _ rows _ _ raw hstart ?_ ?_ hd ?_ ?_ ?_ ?_ 62 (by omega)
  · intro i hi; rfl
  · intro i hi; exact oddLoopAccumulator_onCurve initial D hinit hd i (by omega)
  · intro i hi
    exact oddGridPoints_signed_row_tagged P Q hP hQ (row (ix i)) (neg i)
  · intro i hi
    have hrow := selectedRow_facts e.toEnvironment P Q Qorig a b out h rows hr (ix i) (row (ix i)) (hf (ix i))
    simpa only [raw, B, neg, ix, dif_pos hi] using hrow
  · intro i hi
    have hfi := hf ⟨i+1, by omega⟩
    have hsi := oddSelectorNegative_spec e.toEnvironment out ⟨i+1, by omega⟩
    have hp := rowPointwise_selected e ((scalarFlags out.2.1.1 out.2.2.1.1)[i+1])
      ((scalarSigns out.2.1.1 out.2.2.1.1)[i+1]) rows (row ⟨i+1, by omega⟩) (neg i)
      (by
        intro j hj
        rw [getElem!_pos ((scalarFlags out.2.1.1 out.2.2.1.1)[i+1]) j hj]
        exact hfi j hj)
      (by simpa only [neg, ix, dif_pos hi] using hsi)
    simpa only [rowPointwise, raw, neg, ix, dif_pos hi] using hp.1
  · intro i hi
    have hfi := hf ⟨i+1, by omega⟩
    have hsi := oddSelectorNegative_spec e.toEnvironment out ⟨i+1, by omega⟩
    have hp := rowPointwise_selected e ((scalarFlags out.2.1.1 out.2.2.1.1)[i+1])
      ((scalarSigns out.2.1.1 out.2.2.1.1)[i+1]) rows (row ⟨i+1, by omega⟩) (neg i)
      (by
        intro j hj
        rw [getElem!_pos ((scalarFlags out.2.1.1 out.2.2.1.1)[i+1]) j hj]
        exact hfi j hj)
      (by simpa only [neg, ix, dif_pos hi] using hsi)
    simpa only [rowPointwise, raw, neg, ix, dif_pos hi] using hp.2


end GF2OddAxisIntegrate
