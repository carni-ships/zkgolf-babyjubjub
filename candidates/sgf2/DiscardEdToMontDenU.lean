import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.ConstMuxOpt
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

namespace Solution.BabyJubJubScalarMulGF2.GF2MontComplete

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra

private theorem int_cast_one_add_q_sub_denu {v qv : ℕ} (hv : v < qv) :
    ((1 + qv - v : ℕ) : ℤ) = (1 : ℤ) + (qv : ℤ) - (v : ℤ) := by
  have h1 : v ≤ 1 + qv := by omega
  rw [Nat.cast_sub h1]; push_cast; ring

theorem denU_selectors_disjoint {env : Environment K} {y : Word 254} {om2 isY1 : Wire}
    (hy : wordVal env y < q)
    (homwrap : (om2.eval env).val = if (1 : ℕ) ≥ wordVal env y then 0 else 1)
    (hisY1 : isY1.eval env = 1 ↔ wordVal env y = 1) :
    ¬(om2.eval env = 1 ∧ isY1.eval env = 1) := by
  rintro ⟨h2, h1⟩
  have hy1 : wordVal env y = 1 := hisY1.mp h1
  have hge : (1 : ℕ) ≥ wordVal env y := by omega
  have hv : (om2.eval env).val = 1 := by rw [h2]; decide
  rw [homwrap, if_pos hge] at hv
  omega

theorem denU_rep_of_components {env : Environment K} {y om1 : Word 254} {om2 isY1 : Wire}
    (hy : wordVal env y < q)
    (homval : wordVal env om1 =
      if (1 : ℕ) ≥ wordVal env y then 1 - wordVal env y else 1 + q - wordVal env y)
    (homwrap : (om2.eval env).val = if (1 : ℕ) ≥ wordVal env y then 0 else 1)
    (hisY1 : isY1.eval env = 1 ↔ wordVal env y = 1) :
    (if om2.eval env = 1 then ((q : ℤ) + 1) else if isY1.eval env = 1 then 2 else 1) -
        (wordVal env y : ℤ) =
      ((if isY1.eval env = 1 then (1 : ℕ) else wordVal env om1 : ℕ) : ℤ) := by
  by_cases hY : isY1.eval env = 1
  · have hy1 : wordVal env y = 1 := hisY1.mp hY
    have hge : (1 : ℕ) ≥ wordVal env y := by omega
    have hnot : om2.eval env ≠ 1 := by
      intro h
      have hv : (om2.eval env).val = 1 := by rw [h]; decide
      rw [homwrap, if_pos hge] at hv
      omega
    simp only [if_neg hnot, if_pos hY, hy1]
    norm_num
  · by_cases hO : om2.eval env = 1
    · have h1 : (om2.eval env).val = 1 := by rw [hO]; decide
      have hnotge : ¬((1 : ℕ) ≥ wordVal env y) := by
        intro hge; rw [homwrap, if_pos hge] at h1; omega
      simp only [if_pos hO, if_neg hY, homval, if_neg hnotge]
      rw [int_cast_one_add_q_sub_denu hy]
      ring
    · have hv0 : (om2.eval env).val = 0 := by
        rcases f2_cases (om2.eval env) with h | h
        · rw [h]; decide
        · exact absurd h hO
      have hge : (1 : ℕ) ≥ wordVal env y := by
        by_contra h
        rw [homwrap, if_neg h] at hv0
        omega
      simp only [if_neg hO, if_neg hY, homval, if_pos hge]
      have hle : wordVal env y ≤ 1 := hge
      rw [Nat.cast_sub hle, Nat.cast_one]

end Solution.BabyJubJubScalarMulGF2.GF2MontComplete
