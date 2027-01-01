import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BChain
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

namespace OptOrderWindow7B
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderWindow7

set_option maxRecDepth 8192

/-- Odd multiples of `c` used by the width-7B signed-digit expansion, each as a 134-bit word. -/
structure Multiples where
  m1 : Word 134
  m17 : Word 134
  m51 : Word 134
  m55 : Word 134
  m69 : Word 134
  m83 : Word 134
  m99 : Word 134
  m119 : Word 134

/-- Precompute the odd multiples 17,51,55,69,83,99,119 times `c` with minimal adders. -/
def makeMultiples (c : Word 127) : Circuit K Multiples := do
  let w17 ← addWord (zextWord c 4) (shlWord 4 c)
  let w51 ← addWord (zextWord w17 1) (shlWord 1 w17)
  let w55 ← addWord (sliceWord 0 133 w51) (zextWord (shlWord 2 c) 4)
  let w69 ← addWord (zextWord c 7) (shlWord 2 w17)
  let w83 ← addWord (sliceWord 0 133 w51) (zextWord (shlWord 5 c) 1)
  let w99 ← addWord w83 (zextWord (shlWord 4 c) 3)
  let w119 ← addWord (sliceWord 0 133 w55) (shlWord 6 c)
  pure ⟨zextWord c 7, zextWord w17 2, w51, w55,
        sliceWord 0 134 w69, w83, sliceWord 0 134 w99, w119⟩

theorem makeMultiples_sound (env : Environment K) (c : Word 127) :
    soundJudge env (makeMultiples c) (fun m =>
      wordVal env m.m1 = wordVal env c ∧
      wordVal env m.m17 = 17 * wordVal env c ∧
      wordVal env m.m51 = 51 * wordVal env c ∧
      wordVal env m.m55 = 55 * wordVal env c ∧
      wordVal env m.m69 = 69 * wordVal env c ∧
      wordVal env m.m83 = 83 * wordVal env c ∧
      wordVal env m.m99 = 99 * wordVal env c ∧
      wordVal env m.m119 = 119 * wordVal env c) :=
  soundJudge.bind (addWord_sound env (zextWord c 4) (shlWord 4 c)) fun w17 h17 =>
  soundJudge.bind (addWord_sound env (zextWord w17 1) (shlWord 1 w17)) fun w51 h51 =>
  soundJudge.bind (addWord_sound env (sliceWord 0 133 w51) (zextWord (shlWord 2 c) 4)) fun w55 h55 =>
  soundJudge.bind (addWord_sound env (zextWord c 7) (shlWord 2 w17)) fun w69 h69 =>
  soundJudge.bind (addWord_sound env (sliceWord 0 133 w51) (zextWord (shlWord 5 c) 1)) fun w83 h83 =>
  soundJudge.bind (addWord_sound env w83 (zextWord (shlWord 4 c) 3)) fun w99 h99 =>
  soundJudge.bind (addWord_sound env (sliceWord 0 133 w55) (shlWord 6 c)) fun w119 h119 =>
  have h17v : wordVal env w17 = 17 * wordVal env c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h17
    omega
  have h51v : wordVal env w51 = 51 * wordVal env c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h51
    rw [h51, h17v]; ring
  have h51s : wordVal env (sliceWord 0 133 w51) = 51 * wordVal env c := by
    rw [sliceWord_zero_value env w51 (by omega)
      (by rw [h51v]; exact digit_mul_lt (d := Digit.d51) (w := 133) (wordVal_lt env c) (by decide)), h51v]
  have h55v : wordVal env w55 = 55 * wordVal env c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h55
    rw [h55, h51s]; ring
  have h55s : wordVal env (sliceWord 0 133 w55) = 55 * wordVal env c := by
    rw [sliceWord_zero_value env w55 (by omega)
      (by rw [h55v]; exact digit_mul_lt (d := Digit.d55) (w := 133) (wordVal_lt env c) (by decide)), h55v]
  have h69v : wordVal env w69 = 69 * wordVal env c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h69
    rw [h69, h17v]; ring
  have h69s : wordVal env (sliceWord 0 134 w69) = 69 * wordVal env c := by
    rw [sliceWord_zero_value env w69 (by omega)
      (by rw [h69v]; exact digit_mul_lt (d := Digit.d69) (w := 134) (wordVal_lt env c) (by decide)), h69v]
  have h83v : wordVal env w83 = 83 * wordVal env c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h83
    rw [h83, h51s]; ring
  have h99v : wordVal env w99 = 99 * wordVal env c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h99
    rw [h99, h83v]; ring
  have h99s : wordVal env (sliceWord 0 134 w99) = 99 * wordVal env c := by
    rw [sliceWord_zero_value env w99 (by omega)
      (by rw [h99v]; exact digit_mul_lt (d := Digit.d99) (w := 134) (wordVal_lt env c) (by decide)), h99v]
  have h119v : wordVal env w119 = 119 * wordVal env c := by
    simp only [wordVal_shlWord] at h119
    rw [h119, h55s]; ring
  soundJudge.pure _ (by
    simp only [wordVal_zextWord] at h17v ⊢
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

theorem makeMultiples_complete (env : ProverEnvironment K) (c : Word 127) :
    completeJudge env (makeMultiples c) (fun m =>
      wordVal env.toEnvironment m.m1 = wordVal env.toEnvironment c ∧
      wordVal env.toEnvironment m.m17 = 17 * wordVal env.toEnvironment c ∧
      wordVal env.toEnvironment m.m51 = 51 * wordVal env.toEnvironment c ∧
      wordVal env.toEnvironment m.m55 = 55 * wordVal env.toEnvironment c ∧
      wordVal env.toEnvironment m.m69 = 69 * wordVal env.toEnvironment c ∧
      wordVal env.toEnvironment m.m83 = 83 * wordVal env.toEnvironment c ∧
      wordVal env.toEnvironment m.m99 = 99 * wordVal env.toEnvironment c ∧
      wordVal env.toEnvironment m.m119 = 119 * wordVal env.toEnvironment c) :=
  completeJudge.bind (addWord_complete env (zextWord c 4) (shlWord 4 c)) fun w17 h17 =>
  completeJudge.bind (addWord_complete env (zextWord w17 1) (shlWord 1 w17)) fun w51 h51 =>
  completeJudge.bind (addWord_complete env (sliceWord 0 133 w51) (zextWord (shlWord 2 c) 4)) fun w55 h55 =>
  completeJudge.bind (addWord_complete env (zextWord c 7) (shlWord 2 w17)) fun w69 h69 =>
  completeJudge.bind (addWord_complete env (sliceWord 0 133 w51) (zextWord (shlWord 5 c) 1)) fun w83 h83 =>
  completeJudge.bind (addWord_complete env w83 (zextWord (shlWord 4 c) 3)) fun w99 h99 =>
  completeJudge.bind (addWord_complete env (sliceWord 0 133 w55) (shlWord 6 c)) fun w119 h119 =>
  have h17v : wordVal env.toEnvironment w17 = 17 * wordVal env.toEnvironment c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h17
    omega
  have h51v : wordVal env.toEnvironment w51 = 51 * wordVal env.toEnvironment c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h51
    rw [h51, h17v]; ring
  have h51s : wordVal env.toEnvironment (sliceWord 0 133 w51) = 51 * wordVal env.toEnvironment c := by
    rw [sliceWord_zero_value env.toEnvironment w51 (by omega)
      (by rw [h51v]; exact digit_mul_lt (d := Digit.d51) (w := 133) (wordVal_lt env.toEnvironment c) (by decide)), h51v]
  have h55v : wordVal env.toEnvironment w55 = 55 * wordVal env.toEnvironment c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h55
    rw [h55, h51s]; ring
  have h55s : wordVal env.toEnvironment (sliceWord 0 133 w55) = 55 * wordVal env.toEnvironment c := by
    rw [sliceWord_zero_value env.toEnvironment w55 (by omega)
      (by rw [h55v]; exact digit_mul_lt (d := Digit.d55) (w := 133) (wordVal_lt env.toEnvironment c) (by decide)), h55v]
  have h69v : wordVal env.toEnvironment w69 = 69 * wordVal env.toEnvironment c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h69
    rw [h69, h17v]; ring
  have h69s : wordVal env.toEnvironment (sliceWord 0 134 w69) = 69 * wordVal env.toEnvironment c := by
    rw [sliceWord_zero_value env.toEnvironment w69 (by omega)
      (by rw [h69v]; exact digit_mul_lt (d := Digit.d69) (w := 134) (wordVal_lt env.toEnvironment c) (by decide)), h69v]
  have h83v : wordVal env.toEnvironment w83 = 83 * wordVal env.toEnvironment c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h83
    rw [h83, h51s]; ring
  have h99v : wordVal env.toEnvironment w99 = 99 * wordVal env.toEnvironment c := by
    simp only [wordVal_zextWord, wordVal_shlWord] at h99
    rw [h99, h83v]; ring
  have h99s : wordVal env.toEnvironment (sliceWord 0 134 w99) = 99 * wordVal env.toEnvironment c := by
    rw [sliceWord_zero_value env.toEnvironment w99 (by omega)
      (by rw [h99v]; exact digit_mul_lt (d := Digit.d99) (w := 134) (wordVal_lt env.toEnvironment c) (by decide)), h99v]
  have h119v : wordVal env.toEnvironment w119 = 119 * wordVal env.toEnvironment c := by
    simp only [wordVal_shlWord] at h119
    rw [h119, h55s]; ring
  completeJudge.pure _ (by
    simp only [wordVal_zextWord] at h17v ⊢
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)

theorem makeMultiples_cost (c : Word 127) :
    CostIs (makeMultiples c) ⟨931, 931⟩ := by
  apply costIs_eq
    (CostIs.bind (addWord_cost (zextWord c 4) (shlWord 4 c)) fun w17 =>
     CostIs.bind (addWord_cost (zextWord w17 1) (shlWord 1 w17)) fun w51 =>
     CostIs.bind (addWord_cost (sliceWord 0 133 w51) (zextWord (shlWord 2 c) 4)) fun w55 =>
     CostIs.bind (addWord_cost (zextWord c 7) (shlWord 2 w17)) fun w69 =>
     CostIs.bind (addWord_cost (sliceWord 0 133 w51) (zextWord (shlWord 5 c) 1)) fun w83 =>
     CostIs.bind (addWord_cost w83 (zextWord (shlWord 4 c) 3)) fun w99 =>
     CostIs.bind (addWord_cost (sliceWord 0 133 w55) (shlWord 6 c)) fun w119 =>
     CostIs.pure _)
    (by decide)

theorem makeMultiples_elab (c : Word 127) :
    ElabSpec (makeMultiples c) 931 := by
  apply ElabSpec.eq
    (ElabSpec.bind (addWord_elab (zextWord c 4) (shlWord 4 c)) fun w17 =>
     ElabSpec.bind (addWord_elab (zextWord w17 1) (shlWord 1 w17)) fun w51 =>
     ElabSpec.bind (addWord_elab (sliceWord 0 133 w51) (zextWord (shlWord 2 c) 4)) fun w55 =>
     ElabSpec.bind (addWord_elab (zextWord c 7) (shlWord 2 w17)) fun w69 =>
     ElabSpec.bind (addWord_elab (sliceWord 0 133 w51) (zextWord (shlWord 5 c) 1)) fun w83 =>
     ElabSpec.bind (addWord_elab w83 (zextWord (shlWord 4 c) 3)) fun w99 =>
     ElabSpec.bind (addWord_elab (sliceWord 0 133 w55) (shlWord 6 c)) fun w119 =>
     ElabSpec.pure _)
    (by omega)

theorem makeMultiples_checked {aff : Prop} (c : Word 127)
    (hc : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW c) :
    Checked aff (makeMultiples c) (fun m =>
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW m.m1 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW m.m17 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW m.m51 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW m.m55 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW m.m69 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW m.m83 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW m.m99 ∧
      Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW m.m119) :=
  Checked.bind (addWord_checked (zextWord c 4) (shlWord 4 c)
    (fun h => affine_zextWord (hc h) 4) (fun h => affine_shlWord 4 (hc h))) fun w17 h17 =>
  Checked.bind (addWord_checked (zextWord w17 1) (shlWord 1 w17)
    (fun h => affine_zextWord (h17 h) 1) (fun h => affine_shlWord 1 (h17 h))) fun w51 h51 =>
  Checked.bind (addWord_checked (sliceWord 0 133 w51) (zextWord (shlWord 2 c) 4)
    (fun h => affine_sliceWord 0 133 (h51 h))
    (fun h => affine_zextWord (affine_shlWord 2 (hc h)) 4)) fun w55 h55 =>
  Checked.bind (addWord_checked (zextWord c 7) (shlWord 2 w17)
    (fun h => affine_zextWord (hc h) 7) (fun h => affine_shlWord 2 (h17 h))) fun w69 h69 =>
  Checked.bind (addWord_checked (sliceWord 0 133 w51) (zextWord (shlWord 5 c) 1)
    (fun h => affine_sliceWord 0 133 (h51 h))
    (fun h => affine_zextWord (affine_shlWord 5 (hc h)) 1)) fun w83 h83 =>
  Checked.bind (addWord_checked w83 (zextWord (shlWord 4 c) 3)
    (fun h => h83 h)
    (fun h => affine_zextWord (affine_shlWord 4 (hc h)) 3)) fun w99 h99 =>
  Checked.bind (addWord_checked (sliceWord 0 133 w55) (shlWord 6 c)
    (fun h => affine_sliceWord 0 133 (h55 h))
    (fun h => affine_shlWord 6 (hc h))) fun w119 h119 =>
  Checked.pure _ fun h =>
    ⟨affine_zextWord (hc h) 7, affine_zextWord (h17 h) 2, h51 h, h55 h,
      affine_sliceWord 0 134 (h69 h), h83 h,
      affine_sliceWord 0 134 (h99 h), h119 h⟩

theorem makeMultiples_safe {m : ℕ} (c : Word 127) (hc : ReadsW m c) :
    Safe m (makeMultiples c) (fun m' r =>
      ReadsW m' r.m1 ∧ ReadsW m' r.m17 ∧ ReadsW m' r.m51 ∧ ReadsW m' r.m55 ∧
      ReadsW m' r.m69 ∧ ReadsW m' r.m83 ∧ ReadsW m' r.m99 ∧ ReadsW m' r.m119) := by
  apply Safe.bind (addWord_safe (zextWord c 4) (shlWord 4 c)
    (reads_zextWord hc 4) (reads_shlWord 4 hc)); intro m1 hm1 w17 h17
  have hc1 : ReadsW m1 c := readsW_mono hc hm1
  apply Safe.bind (addWord_safe (zextWord w17 1) (shlWord 1 w17)
    (reads_zextWord h17 1) (reads_shlWord 1 h17)); intro m2 hm2 w51 h51
  have hc2 : ReadsW m2 c := readsW_mono hc1 hm2
  have hw17_2 : ReadsW m2 w17 := readsW_mono h17 hm2
  apply Safe.bind (addWord_safe (sliceWord 0 133 w51) (zextWord (shlWord 2 c) 4)
    (reads_sliceWord 0 133 h51) (reads_zextWord (reads_shlWord 2 hc2) 4)); intro m3 hm3 w55 h55
  have hc3 : ReadsW m3 c := readsW_mono hc2 hm3
  have hw17_3 : ReadsW m3 w17 := readsW_mono hw17_2 hm3
  have hw51_3 : ReadsW m3 w51 := readsW_mono h51 hm3
  apply Safe.bind (addWord_safe (zextWord c 7) (shlWord 2 w17)
    (reads_zextWord hc3 7) (reads_shlWord 2 hw17_3)); intro m4 hm4 w69 h69
  have hc4 : ReadsW m4 c := readsW_mono hc3 hm4
  have hw51_4 : ReadsW m4 w51 := readsW_mono hw51_3 hm4
  have hw55_4 : ReadsW m4 w55 := readsW_mono h55 hm4
  apply Safe.bind (addWord_safe (sliceWord 0 133 w51) (zextWord (shlWord 5 c) 1)
    (reads_sliceWord 0 133 hw51_4) (reads_zextWord (reads_shlWord 5 hc4) 1)); intro m5 hm5 w83 h83
  have hc5 : ReadsW m5 c := readsW_mono hc4 hm5
  have hw83_5 : ReadsW m5 w83 := h83
  have hw55_5 : ReadsW m5 w55 := readsW_mono hw55_4 hm5
  apply Safe.bind (addWord_safe w83 (zextWord (shlWord 4 c) 3)
    hw83_5 (reads_zextWord (reads_shlWord 4 hc5) 3)); intro m6 hm6 w99 h99
  have hc6 : ReadsW m6 c := readsW_mono hc5 hm6
  have hw55_6 : ReadsW m6 w55 := readsW_mono hw55_5 hm6
  apply Safe.bind (addWord_safe (sliceWord 0 133 w55) (shlWord 6 c)
    (reads_sliceWord 0 133 hw55_6) (reads_shlWord 6 hc6)); intro m7 hm7 w119 h119
  apply Safe.pure
  intro m' hm'
  change ReadsW m' (zextWord c 7) ∧ ReadsW m' (zextWord w17 2) ∧ ReadsW m' w51 ∧
    ReadsW m' w55 ∧ ReadsW m' (sliceWord 0 134 w69) ∧ ReadsW m' w83 ∧
    ReadsW m' (sliceWord 0 134 w99) ∧ ReadsW m' w119
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact reads_zextWord (readsW_mono hc (by omega)) 7
  · exact reads_zextWord (readsW_mono h17 (by omega)) 2
  · exact readsW_mono h51 (by omega)
  · exact readsW_mono h55 (by omega)
  · exact reads_sliceWord 0 134 (readsW_mono h69 (by omega))
  · exact readsW_mono h83 (by omega)
  · exact reads_sliceWord 0 134 (readsW_mono h99 (by omega))
  · exact readsW_mono h119 (by omega)

end OptOrderWindow7B







