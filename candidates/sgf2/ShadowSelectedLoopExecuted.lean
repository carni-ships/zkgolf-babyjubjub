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
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
import Solution.BabyJubJubScalarMulGF2.ShadowHighLoopSelected
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble
import Solution.BabyJubJubScalarMulGF2.TagMath

namespace GF2BatchTileTree.HighWindowLoopSelected
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve add)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontHelpers NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep GroupLaw MontCurve
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
attribute [local irreducible] shadow508IR HighWindowBothStepSelected.step

/-- Executed-index completeness: request index zero is not read by this loop. -/
theorem highLoop_complete (e : ProverEnvironment K) (Z D B : ℕ → Point)
    (ann : TagAnn) (start : MontRnsWire) (flags : Vector (Word 8) 63) (signs : Word 63)
    (rows : Vector (MontWire × MontWire) 8) (xs ys : Vector RnsVal 63) (raw : ℕ → MontWire)
    (hstart : ∃ A, Tagged (Z 0) A ∧ WeierRnsWireValid e.toEnvironment A start)
    (hrec : ∀ i, i < 62 → Z (i+1) = add (smul 4 (Z i)) (D i))
    (hz : ∀ i, i < 62 → OnCurve (Z i))
    (hd : ∀ i, i < 62 → OnCurve (D i))
    (htag : ∀ i, i < 62 → Tagged (D i) (B i))
    (hraw : ∀ i (hi : i < 62), WeierWireValid e.toEnvironment (B i) (raw i) ∧
      RnsRepresents e.toEnvironment xs[i+1] (wordVal e.toEnvironment (raw i).1) ∧
      RnsRepresents e.toEnvironment ys[i+1] ((wordVal e.toEnvironment (raw i).2.1 : ℤ) + (NineRow.offset : ℤ)))
    (hx : ∀ i (hi : i < 62) j (hj : j < 254), ((shadow508IR flags[i+1] signs[i+1] rows).eval e)[j]'(by omega) = (raw i).1[j].eval e.toEnvironment)
    (hy : ∀ i (hi : i < 62) j (hj : j < 254), ((shadow508IR flags[i+1] signs[i+1] rows).eval e)[254+j]'(by omega) = (raw i).2.1[j].eval e.toEnvironment)
    (w : ℕ) (hw : w ≤ 62) :
    completeJudge e (loop start flags signs rows xs ys w hw)
      (fun acc => ∃ A, Tagged (Z w) A ∧ WeierRnsWireValid e.toEnvironment A acc) := by
  induction w with
  | zero => rw [loop]; exact completeJudge.pure _ hstart
  | succ w ih =>
    rw [loop, hrec w (by omega)]
    refine completeJudge.bind (ih (by omega)) fun acc hacc => ?_
    exact HighWindowBothStepSelected.step_complete e (hz w (by omega)) (hd w (by omega))
      (htag w (by omega)) ann acc (raw w) flags[w+1] signs[w+1] rows
      (hx w (by omega)) (hy w (by omega)) hacc (hraw w (by omega)).1 xs[w+1] ys[w+1]
      (hraw w (by omega)).2.1 (hraw w (by omega)).2.2

/-- The sound interface needs only executed row facts, and no selector agreement. -/
theorem highLoop_sound (e : Environment K) (Z D B : ℕ → Point)
    (ann : TagAnn) (start : MontRnsWire) (flags : Vector (Word 8) 63) (signs : Word 63)
    (rows : Vector (MontWire × MontWire) 8) (xs ys : Vector RnsVal 63) (raw : ℕ → MontWire)
    (hstart : ∃ A, Tagged (Z 0) A ∧ WeierLoose e A start)
    (hrec : ∀ i, i < 62 → Z (i+1) = add (smul 4 (Z i)) (D i))
    (hz : ∀ i, i < 62 → OnCurve (Z i))
    (hd : ∀ i, i < 62 → OnCurve (D i))
    (htag : ∀ i, i < 62 → Tagged (D i) (B i))
    (hraw : ∀ i (hi : i < 62), WeierWireValid e (B i) (raw i) ∧
      RnsRepresents e xs[i+1] (wordVal e (raw i).1) ∧
      RnsRepresents e ys[i+1] ((wordVal e (raw i).2.1 : ℤ) + (NineRow.offset : ℤ)))
    (w : ℕ) (hw : w ≤ 62) :
    soundJudge e (loop start flags signs rows xs ys w hw)
      (fun acc => ∃ A, Tagged (Z w) A ∧ WeierLoose e A acc) := by
  induction w with
  | zero => rw [loop]; exact soundJudge.pure _ hstart
  | succ w ih =>
    rw [loop, hrec w (by omega)]
    refine soundJudge.bind (ih (by omega)) fun acc hacc => ?_
    exact HighWindowBothStepSelected.step_sound e (hz w (by omega)) (hd w (by omega))
      (htag w (by omega)) ann acc (raw w) hacc (hraw w (by omega)).1
      flags[w+1] signs[w+1] rows xs[w+1] ys[w+1]
      (hraw w (by omega)).2.1 (hraw w (by omega)).2.2



end GF2BatchTileTree.HighWindowLoopSelected
