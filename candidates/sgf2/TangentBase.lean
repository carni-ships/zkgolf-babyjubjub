import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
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
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.TangentApproxSemantics
import Solution.BabyJubJubScalarMulGF2.WeierCurve
import Solution.BabyJubJubScalarMulGF2.WordSplit


section








namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

def tangentD : ℤ := (2:ℤ)^474
def tangentM : ℤ := (2:ℤ)^34
def tangentU : ℤ := (2:ℤ)^220

theorem tangentD_eq_MU2 : tangentD = tangentM * tangentU^2 := by norm_num [tangentD, tangentM, tangentU]
theorem tangentD_eq_UT : tangentD = tangentU * certT := by norm_num [tangentD, tangentU, certT]
theorem tangentM_pos : 0 < tangentM := by norm_num [tangentM]
theorem tangentU_pos : 0 < tangentU := by norm_num [tangentU]
theorem tangentD_pos : 0 < tangentD := by norm_num [tangentD]

def tangentLo220 (w : Word 254) : Word 220 := sliceWord w 0 220 (by omega)
def tangentHi34 (w : Word 254) : Word 34 := sliceWord w 220 34 (by omega)
def tangentKLo (w : Word 256) : Word 220 := sliceWord w 0 220 (by omega)
def tangentKHi (w : Word 256) : Word 36 := sliceWord w 220 36 (by omega)

theorem wordVal_split_254 (env : Environment K) (w : Word 254) :
    (wordVal env w : ℤ) = (wordVal env (tangentLo220 w) : ℤ) +
      tangentU * (wordVal env (tangentHi34 w) : ℤ) := by
  have h := wordVal_slice_split env w 0 220 34 (by omega)
  have hfull := wordVal_slice_full env w
  have h' : wordVal env w =
      wordVal env (sliceWord w 0 220 (by omega)) +
        2^220 * wordVal env (sliceWord w (0+220) 34 (by omega)) := by
    rw [← hfull]
    exact h
  have hZ := congrArg (fun n : ℕ => (n : ℤ)) h'
  push_cast at hZ
  unfold tangentLo220 tangentHi34 tangentU
  exact hZ

theorem wordVal_split_256 (env : Environment K) (w : Word 256) :
    (wordVal env w : ℤ) = (wordVal env (tangentKLo w) : ℤ) +
      tangentU * (wordVal env (tangentKHi w) : ℤ) := by
  have h := wordVal_slice_split env w 0 220 36 (by omega)
  have hfull := wordVal_slice_full env w
  have h' : wordVal env w =
      wordVal env (sliceWord w 0 220 (by omega)) +
        2^220 * wordVal env (sliceWord w (0+220) 36 (by omega)) := by
    rw [← hfull]
    exact h
  have hZ := congrArg (fun n : ℕ => (n : ℤ)) h'
  push_cast at hZ
  unfold tangentKLo tangentKHi tangentU
  exact hZ

def tangentPublicBias : Word 42 := constWord 42 4289518856646

theorem tangentBiasValue (env : Environment K) :
    (bucketValue env (wordBuckets tangentPublicBias.toList 0 42) : ℤ) = 4289518856646 := by
  rw [wordBuckets_highValue env _ 42 (by simp [tangentPublicBias])]
  rw [show tangentPublicBias.toList.length = 42 by simp]
  rw [highValue_word]
  simp [tangentPublicBias, wordVal_constWord]

def tangentBiasQuot : ℤ := 29466266200
def tangentBiasRem : ℤ := (dblBiasQ : ℤ) - (aW_nat : ℤ) - tangentD * tangentBiasQuot

theorem tangentBiasSplit :
    (dblBiasQ : ℤ) - (aW_nat : ℤ) = tangentD * tangentBiasQuot + tangentBiasRem := by
  unfold tangentBiasRem; ring

theorem tangentBiasRem_bounds : 0 ≤ tangentBiasRem ∧ tangentBiasRem < tangentD := by
  unfold tangentBiasRem tangentD dblBiasQ dblBiasK montANat aW_nat tangentBiasQuot
  norm_num [q, montANat]

theorem tangentBiasConstant_relation :
    (4289518856646 : ℤ) + 137993920723 = (2:ℤ)^42 + tangentBiasQuot - (-65) := by
  norm_num [tangentBiasQuot]



private theorem highValue_toList_eq (env : Environment K) {n : ℕ} (w : Word n) :
    highValue env w.toList n = (wordVal env w : ℤ) := by
  exact highValue_word env w

private theorem wordVal_lo_bounds (env : Environment K) (w : Word 254) :
    0 ≤ (wordVal env (tangentLo220 w) : ℤ) ∧
      (wordVal env (tangentLo220 w) : ℤ) < tangentU := by
  have h := wordVal_lt env (tangentLo220 w)
  have hU : (2:ℤ)^220 = tangentU := by norm_num [tangentU]
  constructor
  · exact Nat.cast_nonneg _
  · have h' : (wordVal env (tangentLo220 w) : ℤ) < (2:ℤ)^220 := by exact_mod_cast h
    rwa [hU] at h'

private theorem wordVal_hi_bounds (env : Environment K) (w : Word 254) :
    0 ≤ (wordVal env (tangentHi34 w) : ℤ) ∧
      (wordVal env (tangentHi34 w) : ℤ) < tangentM := by
  have h := wordVal_lt env (tangentHi34 w)
  have hM : (2:ℤ)^34 = tangentM := by norm_num [tangentM]
  constructor
  · exact Nat.cast_nonneg _
  · have h' : (wordVal env (tangentHi34 w) : ℤ) < (2:ℤ)^34 := by exact_mod_cast h
    rwa [hM] at h'

private theorem wordVal_klo_bounds (env : Environment K) (w : Word 256) :
    0 ≤ (wordVal env (tangentKLo w) : ℤ) ∧
      (wordVal env (tangentKLo w) : ℤ) < tangentU := by
  have h := wordVal_lt env (tangentKLo w)
  have hU : (2:ℤ)^220 = tangentU := by norm_num [tangentU]
  constructor
  · exact Nat.cast_nonneg _
  · have h' : (wordVal env (tangentKLo w) : ℤ) < (2:ℤ)^220 := by exact_mod_cast h
    rwa [hU] at h'

private theorem wordVal_khi_bounds (env : Environment K) (w : Word 256) :
    0 ≤ (wordVal env (tangentKHi w) : ℤ) ∧
      (wordVal env (tangentKHi w) : ℤ) < 4 * tangentM := by
  have h := wordVal_lt env (tangentKHi w)
  have hM : (2:ℤ)^36 = 4 * tangentM := by norm_num [tangentM]
  constructor
  · exact Nat.cast_nonneg _
  · have h' : (wordVal env (tangentKHi w) : ℤ) < (2:ℤ)^36 := by exact_mod_cast h
    rwa [hM] at h'

theorem tangent_rectangle_interval (env : Environment K) (lam v : Word 254) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let A := highValue env a 34
    let B := highValue env b 34
    let R : ℤ := bucketValue env (rectangleBuckets a b 34 0 42)
    (-5 * tangentD ≤ tangentD * (A + B - R) -
        2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) ∧
      tangentD * (A + B - R) -
        2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) ≤ 34 * tangentD) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let A : ℤ := highValue env a 34
  let B : ℤ := highValue env b 34
  let R : ℤ := bucketValue env (rectangleBuckets a b 34 0 42)
  let a0 : ℤ := (wordVal env (tangentLo220 lam) : ℤ)
  let b0 : ℤ := (wordVal env (tangentLo220 v) : ℤ)
  change (-5 * tangentD ≤ tangentD * (A + B - R) -
      2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) ∧
    tangentD * (A + B - R) -
      2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) ≤ 34 * tangentD)
  have hrect := actualRectangle34_34_bound env a b (by simp [a]) (by simp [b])
  have hE0 : 0 ≤ tangentM * (A + B - R) - 2*A*B := hrect.1
  have hE1 : tangentM * (A + B - R) - 2*A*B ≤ 34 * tangentM := hrect.2
  have hAeq : A = (wordVal env (tangentHi34 lam) : ℤ) := highValue_toList_eq env (tangentHi34 lam)
  have hBeq : B = (wordVal env (tangentHi34 v) : ℤ) := highValue_toList_eq env (tangentHi34 v)
  have hlam := wordVal_split_254 env lam
  have hv := wordVal_split_254 env v
  have hAb := wordVal_hi_bounds env lam
  have hBb := wordVal_hi_bounds env v
  have ha0 := wordVal_lo_bounds env lam
  have hb0 := wordVal_lo_bounds env v
  have hAb' : A = (wordVal env (tangentHi34 lam) : ℤ) := hAeq
  have hBb' : B = (wordVal env (tangentHi34 v) : ℤ) := hBeq
  have hD : tangentD = tangentM * tangentU^2 := tangentD_eq_MU2
  have hMpos := tangentM_pos
  have hUpos := tangentU_pos
  have hAb2 : 0 ≤ A ∧ A < tangentM := by rw [hAb']; exact hAb
  have hBb2 : 0 ≤ B ∧ B < tangentM := by rw [hBb']; exact hBb
  have hAU : A * b0 * tangentU ≤ tangentM * tangentU^2 := by
    have h1 : A * b0 ≤ tangentM * tangentU := by
      exact mul_le_mul (le_of_lt hAb2.2) (le_of_lt hb0.2) hb0.1 (le_of_lt hMpos)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hUpos)
    simpa [pow_two, mul_assoc] using h2
  have hBU : a0 * B * tangentU ≤ tangentM * tangentU^2 := by
    have h1 : a0 * B ≤ a0 * tangentM :=
      mul_le_mul_of_nonneg_left (le_of_lt hBb2.2) ha0.1
    have h2 : a0 * tangentM ≤ tangentU * tangentM :=
      mul_le_mul_of_nonneg_right (le_of_lt ha0.2) (le_of_lt hMpos)
    have h3 : a0 * B ≤ tangentM * tangentU := by
      calc a0 * B ≤ a0 * tangentM := h1
        _ ≤ tangentU * tangentM := h2
        _ = tangentM * tangentU := by ring
    have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hUpos)
    simpa [pow_two, mul_assoc] using h4
  have hab : a0 * b0 ≤ tangentU^2 := by
    have h1 : a0 * b0 ≤ tangentU * tangentU :=
      mul_le_mul (le_of_lt ha0.2) (le_of_lt hb0.2) hb0.1 (le_of_lt hUpos)
    simpa [pow_two] using h1
  have hterm : tangentD * (A + B - R) -
      2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) =
      (tangentM * (A + B - R) - 2*A*B) * tangentU^2 -
        2*A*b0*tangentU - 2*a0*B*tangentU - 2*a0*b0 := by
    rw [hD, hlam, hv, hAb', hBb']
    ring
  have hAU0 : 0 ≤ A * b0 * tangentU :=
    mul_nonneg (mul_nonneg hAb2.1 hb0.1) (le_of_lt hUpos)
  have hBU0 : 0 ≤ a0 * B * tangentU :=
    mul_nonneg (mul_nonneg ha0.1 hBb2.1) (le_of_lt hUpos)
  have hab0 : 0 ≤ a0 * b0 := mul_nonneg ha0.1 hb0.1
  have hM2 : (2:ℤ) ≤ tangentM := by norm_num [tangentM]
  have hU1 : (1:ℤ) ≤ tangentU := by norm_num [tangentU]
  rw [hterm, hD]
  constructor <;> nlinarith [hE0, hE1, hAb2, hBb2, ha0, hb0, hAU, hBU, hab,
    hAU0, hBU0, hab0, hMpos, hUpos, hM2, hU1]



theorem tangent_triangle_interval (env : Environment K) (u : Word 254) :
    let x := (tangentHi34 u).toList
    let X := highValue env x 34
    let T : ℤ := bucketValue env (triangleBuckets x 34 42)
    (-51 * tangentD ≤ tangentD * (3 * T - 3 * X) +
        3 * (wordVal env u : ℤ)^2 ∧
      tangentD * (3 * T - 3 * X) +
        3 * (wordVal env u : ℤ)^2 ≤ 7 * tangentD) := by
  dsimp only
  let x := (tangentHi34 u).toList
  let X : ℤ := highValue env x 34
  let T : ℤ := bucketValue env (triangleBuckets x 34 42)
  let x0 : ℤ := (wordVal env (tangentLo220 u) : ℤ)
  change (-51 * tangentD ≤ tangentD * (3 * T - 3 * X) +
      3 * (wordVal env u : ℤ)^2 ∧
    tangentD * (3 * T - 3 * X) +
      3 * (wordVal env u : ℤ)^2 ≤ 7 * tangentD)
  have htri := triangle34_bound env x (by simp [x])
  have hE0 : 0 ≤ tangentM * (X - T) - X*X := htri.1
  have hE1 : tangentM * (X - T) - X*X ≤ 17 * tangentM := htri.2
  have hXeq : X = (wordVal env (tangentHi34 u) : ℤ) := highValue_toList_eq env (tangentHi34 u)
  have hu := wordVal_split_254 env u
  have hXb := wordVal_hi_bounds env u
  have hx0 := wordVal_lo_bounds env u
  have hXb2 : 0 ≤ X ∧ X < tangentM := by rw [hXeq]; exact hXb
  have hD : tangentD = tangentM * tangentU^2 := tangentD_eq_MU2
  have hMpos := tangentM_pos
  have hUpos := tangentU_pos
  have hM2 : (2:ℤ) ≤ tangentM := by norm_num [tangentM]
  have hM3 : (3:ℤ) ≤ tangentM := by norm_num [tangentM]
  have hEU0 : 0 ≤ (tangentM * (X - T) - X*X) * tangentU^2 :=
    mul_nonneg hE0 (sq_nonneg tangentU)
  have hXx0 : X * x0 * tangentU ≤ tangentM * tangentU^2 := by
    have h1 : X * x0 ≤ tangentM * tangentU :=
      mul_le_mul (le_of_lt hXb2.2) (le_of_lt hx0.2) hx0.1 (le_of_lt hMpos)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hUpos)
    simpa [pow_two, mul_assoc] using h2
  have hXx0_0 : 0 ≤ X * x0 * tangentU :=
    mul_nonneg (mul_nonneg hXb2.1 hx0.1) (le_of_lt hUpos)
  have hx02 : 0 ≤ x0^2 := sq_nonneg x0
  have hx02_le : x0^2 ≤ tangentU^2 := by
    have h1 : x0 * x0 ≤ tangentU * tangentU :=
      mul_le_mul (le_of_lt hx0.2) (le_of_lt hx0.2) hx0.1 (le_of_lt hUpos)
    simpa [pow_two] using h1
  have hterm : tangentD * (3 * T - 3 * X) + 3 * (wordVal env u : ℤ)^2 =
      -3 * (tangentM * (X - T) - X*X) * tangentU^2 +
        6 * X * x0 * tangentU + 3 * x0^2 := by
    rw [hD, hu, hXeq]
    ring
  rw [hterm, hD]
  constructor <;> nlinarith [hE0, hE1, hXb2, hx0, hXx0, hXx0_0, hx02, hx02_le,
    hMpos, hUpos, hM2, hM3, hEU0]



end GF2BatchTileTree.HighWindow

end

section

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600
theorem tangent_quotient_interval (env : Environment K) (klam : Word 256) :
    let k := (tangentKHi klam).toList
    let Q : ℤ := (bucketValue env (quotientBuckets k 34 1 42 true) : ℤ) -
      (bucketValue env (quotientBuckets k 34 1 42 false) : ℤ)
    (-6 * tangentD ≤ tangentD * Q - (q : ℤ) * (wordVal env klam : ℤ) ∧
      tangentD * Q - (q : ℤ) * (wordVal env klam : ℤ) ≤ 5 * tangentD) := by
  dsimp only
  let k := (tangentKHi klam).toList
  let Q : ℤ := (bucketValue env (quotientBuckets k 34 1 42 true) : ℤ) -
    (bucketValue env (quotientBuckets k 34 1 42 false) : ℤ)
  have hEq : (wordVal env (tangentKLo klam ++ tangentKHi klam) : ℤ) =
      (wordVal env klam : ℤ) := by
    have hspNat : wordVal env klam =
        wordVal env (tangentKLo klam) + 2^220 * wordVal env (tangentKHi klam) := by
      have h := wordVal_slice_split env klam 0 220 36 (by omega)
      have hfull := wordVal_slice_full env klam
      rw [← hfull]
      exact h
    have hNat : wordVal env (tangentKLo klam ++ tangentKHi klam) = wordVal env klam := by
      rw [wordVal_append, hspNat]
    exact_mod_cast hNat
  have hsplit := splitWord_quotient_interval env (tangentKLo klam) (tangentKHi klam)
    34 2 1 (by decide) (by left; exact ⟨rfl, Or.inl rfl, by simp [tangentKHi]⟩)
  have hq : (q : ℤ) = certQ := by rfl
  have hD2 : (2:ℤ)^220 * certT = tangentD := by norm_num [tangentD, certT]
  have hlo : certLower 34 2 1 * (2:ℤ)^220 ≤
      tangentD * Q - (q : ℤ) * (wordVal env klam : ℤ) := by
    have h := hsplit.1
    rw [hEq, ←hq, hD2] at h
    dsimp only [Q] at h ⊢
    simpa only [Nat.cast_one, one_mul] using h
  have hhi : tangentD * Q - (q : ℤ) * (wordVal env klam : ℤ) ≤
      certUpper 34 2 1 * (2:ℤ)^220 := by
    have h := hsplit.2
    rw [hEq, ←hq, hD2] at h
    dsimp only [Q] at h ⊢
    simpa only [Nat.cast_one, one_mul] using h
  have hcert := q34_single_certificate
  have hU : 0 ≤ (2:ℤ)^220 := by positivity
  have hlo' : -576 * certT * (2:ℤ)^220 ≤ 100 * (certLower 34 2 1 * (2:ℤ)^220) := by
    nlinarith [hcert.1, hU]
  have hhi' : 100 * (certUpper 34 2 1 * (2:ℤ)^220) ≤ 446 * certT * (2:ℤ)^220 := by
    nlinarith [hcert.2, hU]
  have hDpos := tangentD_pos
  constructor <;> nlinarith [hlo, hhi, hlo', hhi', hDpos, hD2]

theorem tangent_interval (env : Environment K)
    (lam v u : Word 254) (klam : Word 256) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    (-61 * tangentD ≤ tangentApprox env a b x k * tangentD -
        (2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
          3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ)) ∧
      tangentApprox env a b x k * tangentD -
        (2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
          3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ)) ≤ 47 * tangentD) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  have heq := tangentApprox_eq env a b x k (by simp [a]) (by simp [b]) (by simp [x]) (by simp [k])
  have hrect := tangent_rectangle_interval env lam v
  have htri := tangent_triangle_interval env u
  have hquot := tangent_quotient_interval env klam
  dsimp only at hrect htri hquot
  change (-61 * tangentD ≤ tangentApprox env a b x k * tangentD -
      (2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
        3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ)) ∧
    tangentApprox env a b x k * tangentD -
      (2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
        3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ)) ≤ 47 * tangentD)
  rw [heq]
  constructor <;> nlinarith [hrect.1, hrect.2, htri.1, htri.2, hquot.1, hquot.2]

end GF2BatchTileTree.HighWindow

end
