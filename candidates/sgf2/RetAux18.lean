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
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TangentFastSkip
import Solution.BabyJubJubScalarMulGF2.TangentRetained
import Solution.BabyJubJubScalarMulGF2.TangentSelectiveAssert
import Solution.BabyJubJubScalarMulGF2.TangentSelectiveProd
import Solution.BabyJubJubScalarMulGF2.TangentSquareSame
import Solution.BabyJubJubScalarMulGF2.TangentWindowBridge
import Solution.BabyJubJubScalarMulGF2.TangentWindowFused
import Solution.BabyJubJubScalarMulGF2.TangentWindowMeta

namespace OptOther18

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open GF2BatchTileTree.HighWindow

set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024

theorem pow2W_le_254 : pow2W ≤ 254 := by simp [pow2W]
theorem pow2W_le_256 : pow2W ≤ 256 := by simp [pow2W]

theorem count_eta (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl
theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') :
    ReadsW m' w := fun i hi => (hw i hi).mono h

theorem tangentHi34_len' (w : Word 254) : (tangentHi34 w).toList.length = 34 := by
  simp [tangentHi34]
theorem tangentKHi_len' (w : Word 256) : (tangentKHi w).toList.length = 36 := by
  simp [tangentKHi]
theorem tangentBias_len' : tangentPublicBias.toList.length = 42 := by
  simp [tangentPublicBias]
theorem affineList_of_affineW'' {n : ℕ} {w : Word n}
    (h : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW w) : AffineList w.toList := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact h i (by simpa using hi)
theorem readsList_of_readsW'' {n m : ℕ} {w : Word m} (h : ReadsW n w) : ReadsList n w.toList := by
  intro x hx
  rw [List.mem_iff_getElem] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact h i (by simpa using hi)
theorem tangentHi34_affine' {w : Word 254}
    (h : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW w) :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (tangentHi34 w) :=
  affine_sliceWord h 220 34 (by omega)
theorem tangentKHi_affine' {w : Word 256}
    (h : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW w) :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (tangentKHi w) :=
  affine_sliceWord h 220 36 (by omega)
theorem readsW_of_tangentHi34' {k : ℕ} {w : Word 254} (h : ReadsW k w) :
    ReadsW k (tangentHi34 w) := reads_sliceWord h 220 34 (by omega)
theorem readsW_of_tangentKHi' {k : ℕ} {w : Word 256} (h : ReadsW k w) :
    ReadsW k (tangentKHi w) := reads_sliceWord h 220 36 (by omega)
theorem tangentPublicBias_affine' :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW tangentPublicBias := by
  simpa [tangentPublicBias] using affine_constWord 42 4289518856646
theorem tangentPublicBias_reads' (k : ℕ) : ReadsW k tangentPublicBias := by
  simpa [tangentPublicBias] using ReadsW.constWord k 42 4289518856646

/-! ## Integer residual lemmas (private copies) -/

theorem weier_dblLam_fq_of_Z' {lam den u klam : ℕ}
    (h : (lam : ℤ) * (den : ℤ) - (3 : ℤ) * ((u : ℤ) * (u : ℤ)) -
      (q : ℤ) * (klam : ℤ) + ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0) :
    (den : Fq) * (lam : Fq) = 3 * (u : Fq) ^ 2 + aW := by
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  have hdb0 : (dblBiasQ : Fq) = 0 := dblBiasQ_cast_zero
  rw [hq0, zero_mul, sub_zero, hdb0, zero_sub] at hc
  have haW_eq : (aW_nat : Fq) = aW := rfl
  rw [haW_eq] at hc
  linear_combination hc

theorem nat_weier_dbl_lam_to_int' {lam den klam vu : ℕ}
    (h : lam * den + dblBiasQ = klam * q + (3 * (vu * vu) + aW_nat)) :
    (lam : ℤ) * (den : ℤ) - (q : ℤ) * (klam : ℤ) -
      (3 : ℤ) * ((vu : ℤ) * (vu : ℤ)) + ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0 := by
  have hZ := congrArg Int.ofNat h
  simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ
  have hq_val : (q : ℤ) = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
  rw [hq_val]
  linarith only [hZ]

theorem weierDblGuard_spec' {P : Point} {w : MontRep} (hP : OnCurve P)
    (hw : WeierRepValid P w) {lam x3 y3 : Fq}
    (hlam : (if w.v = 0 then (1 : Fq) else 2 * w.v) * lam = 3 * w.u ^ 2 + aW)
    (hx3 : x3 = lam ^ 2 - 2 * w.u)
    (hy3 : y3 = lam * (w.u - x3) - w.v) :
    WeierRepValid (add P P) ⟨x3, y3, decide (w.isInf = true ∨ w.v = 0)⟩ := by
  by_cases hi : w.isInf = true
  · have hz := (montRepValid_isInf_iff (weierRepValid_iff.mp hw)).mp hi
    subst P
    rw [Solution.BabyJubJubScalarMulGF2.GroupLaw.zero_add, decide_eq_true (Or.inl hi)]
    exact weierRepValid_zero _ _
  · apply weierDblComplete_spec hP hw _ hx3 hy3
    simpa [hi] using hlam

/-! ## Retained-modulus uniqueness with the masked-denominator slack -/

theorem retained_gt_pow481_add :
    (2 : ℕ)^481 + 2^254 < retainedWithoutPlus31 := by
  norm_num [retainedWithoutPlus31, rnsModListTrunc, pairModList, fermModList, listLcm]

theorem retained_unique_of_abs_lt' (z : ℤ)
    (hdvd : (retainedWithoutPlus31 : ℤ) ∣ z)
    (hbound : |z| < (2 : ℤ)^481 + (2 : ℤ)^254) : z = 0 := by
  by_contra hz
  have hL : (2:ℤ)^481 + (2:ℤ)^254 < (retainedWithoutPlus31 : ℤ) := by
    exact_mod_cast retained_gt_pow481_add
  rcases le_total 0 z with hpos | hneg
  · have hp : 0 < z := lt_of_le_of_ne hpos (Ne.symm hz)
    have h := Int.le_of_dvd hp hdvd
    rw [abs_of_nonneg hpos] at hbound
    omega
  · have hp : 0 < -z := by omega
    have h := Int.le_of_dvd hp (dvd_neg.mpr hdvd)
    rw [abs_of_nonpos hneg] at hbound
    omega

/-! ## Masked-denominator tangent window completeness -/

theorem tangent_honest_bounds_masked (env : Environment K)
    (lam v u : Word 254) (klam : Word 256) (isV0 : Wire)
    (hisV0 : isV0.eval env = 1 ↔ wordVal env v = 0)
    (hz : (wordVal env lam : ℤ) *
        (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env v : ℤ)) -
      (q : ℤ) * (wordVal env klam : ℤ) -
      (3 : ℤ) * ((wordVal env u : ℤ) * (wordVal env u : ℤ)) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    let j := tangentApprox env a b x k + tangentBiasQuot
    (-65 ≤ j ∧ j < 63) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  let j := tangentApprox env a b x k + tangentBiasQuot
  let z := 2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
    3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ) +
    ((dblBiasQ : ℤ) - (aW_nat : ℤ))
  have hcar := tangent_carry_residual env lam v u klam
  dsimp only at hcar
  change -62 * tangentD ≤ j * tangentD - z ∧ j * tangentD - z ≤ 47 * tangentD at hcar
  have hz' : z = (wordVal env lam : ℤ) *
      (2 * (wordVal env v : ℤ) - (if isV0.eval env = 1 then (1 : ℤ) else 2 * (wordVal env v : ℤ))) := by
    dsimp only [z]
    linarith only [hz]
  have hzabs : |z| ≤ (wordVal env lam : ℤ) := by
    rw [hz']
    by_cases h1 : isV0.eval env = 1
    · have hv0 : wordVal env v = 0 := hisV0.mp h1
      rw [if_pos h1, hv0]
      simp only [Nat.cast_zero, mul_zero, zero_sub, mul_neg_one, abs_neg, sub_zero, mul_one]
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
    · rw [if_neg h1]
      have hzero : (2 * (wordVal env v : ℤ) - 2 * (wordVal env v : ℤ)) = 0 := by ring
      rw [hzero, mul_zero, abs_zero]
      exact Int.natCast_nonneg _
  have hlamZ : (wordVal env lam : ℤ) < (2 : ℤ)^254 := by exact_mod_cast wordVal_lt env lam
  have hDpos : 0 < tangentD := tangentD_pos
  have h254 : (2 : ℤ)^254 < tangentD := by norm_num [tangentD]
  have hzle := abs_le.mp hzabs
  have hlo : (-63 : ℤ) * tangentD < j * tangentD := by nlinarith [hcar.1, hzle.1, hlamZ, h254]
  have hhi : j * tangentD < (48 : ℤ) * tangentD := by nlinarith [hcar.2, hzle.2, hlamZ, h254]
  have hjlo : -63 < j := by nlinarith [hlo, hDpos]
  have hjhi : j < 48 := by nlinarith [hhi, hDpos]
  change -65 ≤ j ∧ j < 63
  constructor <;> omega

theorem tangent_honest_window_masked (env : ProverEnvironment K)
    (lam v u : Word 254) (klam : Word 256) (isV0 : Wire)
    (hisV0 : isV0.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment v = 0)
    (hz : (wordVal env.toEnvironment lam : ℤ) *
        (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment v : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment klam : ℤ) -
      (3 : ℤ) * ((wordVal env.toEnvironment u : ℤ) * (wordVal env.toEnvironment u : ℤ)) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    (bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) % (2^42) < 2^7) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  let H := tangentApprox env.toEnvironment a b x k
  let j := H + tangentBiasQuot
  change (bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) % (2^42) < 2^7)
  have hbounds := tangent_honest_bounds_masked env.toEnvironment lam v u klam isV0 hisV0 hz
  dsimp only at hbounds
  change -65 ≤ j ∧ j < 63 at hbounds
  have hval := tangent_hvalue_relation env.toEnvironment a b x k (by simp [a]) (by simp [b]) (by simp [x]) (by simp [k])
  have hsw := signedWindowBuckets_value_eq env.toEnvironment (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)
  have hj : (bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) : ℤ) =
      (j - (-65)) + (2:ℤ)^42 * 1 := by
    rw [hsw]
    dsimp only [j, H, tangentApprox]
    linarith
  have hnon : 0 ≤ j - (-65) := by linarith [hbounds.1]
  have hupper : j - (-65) < (2:ℤ)^42 := by norm_num; linarith [hbounds.2]
  have hmod : (bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) : ℤ) % (2:ℤ)^42 =
      j - (-65) := by
    rw [hj]
    simp only [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hnon (by linarith)
  have hlt : ((j - (-65)) : ℤ) < (2:ℤ)^7 := by norm_num; linarith [hbounds.2]
  have hlt' : ((bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) % (2^42) : ℕ) : ℤ) <
      (2:ℤ)^7 := by
    rw [Int.natCast_emod]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmod]
    exact hlt
  exact_mod_cast hlt'



theorem tangentWindowCheckedNZ1_complete_masked (env : ProverEnvironment K)
    (lam v u : Word 254) (klam : Word 256) (isV0 : Wire)
    (hisV0 : isV0.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment v = 0)
    (hz : (wordVal env.toEnvironment lam : ℤ) *
        (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment v : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment klam : ℤ) -
      (3 : ℤ) * ((wordVal env.toEnvironment u : ℤ) * (wordVal env.toEnvironment u : ℤ)) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    completeJudge env (tangentWindowCheckedNZ1 a b x k 34)
      (fun _ => True) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  have ha : a.length = 34 := by simp [a]
  have hb : b.length = 34 := by simp [b]
  have hx : x.length = 34 := by simp [x]
  have hk : k.length = 36 := by simp [k]
  have hwin0 : bucketValue env.toEnvironment (signedWindowBuckets
      (tangentPositive a b x k 34 42) (tangentNegative a b x k 34 42)
      (wordBuckets tangentPublicBias.toList 0 42)) % (2^42) < 2^7 :=
    tangent_honest_window_masked env lam v u klam isV0 hisV0 hz
  have hvalNZ := signedWindowBuckets_NZ_value env.toEnvironment
    (tangentPositive a b x k 34 42) (tangentNegative a b x k 34 42)
  have hwin : bucketValue env.toEnvironment (signedWindowBuckets
      (tangentPositive a b x k 34 42) (tangentNegative a b x k 34 42)
      tangentBiasNZBuckets) % (2^42) < 2^7 := by
    rw [hvalNZ]; exact hwin0
  unfold tangentWindowCheckedNZ1
  exact completeJudge.weaken (tangentWindowNZ1_complete_of_window env a b x k ha hb hx hk hwin)
    fun _ _ => trivial

theorem tangentWindowCheckedNZ1F_complete_masked (env : ProverEnvironment K)
    (lam v u : Word 254) (klam : Word 256) (isV0 : Wire)
    (hisV0 : isV0.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment v = 0)
    (hz : (wordVal env.toEnvironment lam : ℤ) *
        (if isV0.eval env.toEnvironment = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env.toEnvironment v : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment klam : ℤ) -
      (3 : ℤ) * ((wordVal env.toEnvironment u : ℤ) * (wordVal env.toEnvironment u : ℤ)) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    completeJudge env (tangentWindowCheckedNZ1F a b x k 34)
      (fun _ => True) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  have ha : a.length = 34 := by simp [a]
  have hb : b.length = 34 := by simp [b]
  have hx : x.length = 34 := by simp [x]
  have hk : k.length = 36 := by simp [k]
  have hwin0 : bucketValue env.toEnvironment (signedWindowBuckets
      (tangentPositive a b x k 34 42) (tangentNegative a b x k 34 42)
      (wordBuckets tangentPublicBias.toList 0 42)) % (2^42) < 2^7 :=
    tangent_honest_window_masked env lam v u klam isV0 hisV0 hz
  have hvalNZ := signedWindowBuckets_NZ_value env.toEnvironment
    (tangentPositive a b x k 34 42) (tangentNegative a b x k 34 42)
  have hwin : bucketValue env.toEnvironment (signedWindowBuckets
      (tangentPositive a b x k 34 42) (tangentNegative a b x k 34 42)
      tangentBiasNZBuckets) % (2^42) < 2^7 := by
    rw [hvalNZ]; exact hwin0
  unfold tangentWindowCheckedNZ1F
  exact completeJudge.weaken (tangentWindowNZ1F_complete_of_window env a b x k ha hb hx hk hwin)
    fun _ _ => trivial

theorem sound_skip_arith (env : Environment K) (isV0 : Wire) (lam v u : Word 254) (klam : Word 256)
    (hisV0 : isV0.eval env = 1 ↔ wordVal env v = 0)
    (hj : -65 ≤ tangentApprox env (tangentHi34 lam).toList (tangentHi34 v).toList
        (tangentHi34 u).toList (tangentKHi klam).toList + tangentBiasQuot ∧
      tangentApprox env (tangentHi34 lam).toList (tangentHi34 v).toList
        (tangentHi34 u).toList (tangentKHi klam).toList + tangentBiasQuot < 63)
    (hdiv : ∀ m' ∈ retainedModList, (m' : ℤ) ∣
      ((slopeD : ℤ) * ((wordVal env lam : ℤ) *
          (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env v : ℤ)))) -
        ((slopeD * q : ℕ) : ℤ) * (wordVal env klam : ℤ) -
        ((slopeD * 3 : ℕ) : ℤ) * ((wordVal env u : ℤ) * (wordVal env u : ℤ)) -
        ((slopeD * 0 : ℕ) : ℤ) * (wordVal env u : ℤ) +
        ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ)))) :
    (wordVal env lam : ℤ) *
        (if isV0.eval env = 1 then (1 : ℤ) else 2 * (wordVal env v : ℤ)) -
      3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0 := by
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  let j := tangentApprox env a b x k + tangentBiasQuot
  let z := 2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
    3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ) +
    ((dblBiasQ : ℤ) - (aW_nat : ℤ))
  let z_assert : ℤ := (wordVal env lam : ℤ) *
      (if isV0.eval env = 1 then (1 : ℤ) else 2 * (wordVal env v : ℤ)) -
    3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ) +
    ((dblBiasQ : ℤ) - (aW_nat : ℤ))
  change -65 ≤ j ∧ j < 63 at hj
  have hcar := tangent_carry_residual env lam v u klam
  dsimp only at hcar
  change -62 * tangentD ≤ j * tangentD - z ∧ j * tangentD - z ≤ 47 * tangentD at hcar
  have hDpos := tangentD_pos
  have hpow : (2:ℤ)^481 = 128 * tangentD := by
    unfold tangentD
    rw [show (481:ℕ) = 474 + 7 by decide, pow_add]
    norm_num
  have hzlo : -((2:ℤ)^481) < z := by
    have : -65 * tangentD - 47 * tangentD = -112 * tangentD := by ring
    have h112 : 112 * tangentD < 128 * tangentD := by nlinarith [hDpos]
    nlinarith [hcar.1, hcar.2, hj.1, hDpos, hpow]
  have hzhi : z < (2:ℤ)^481 := by
    have h125 : 125 * tangentD < 128 * tangentD := by nlinarith [hDpos]
    nlinarith [hcar.1, hcar.2, hj.2, hDpos, hpow]
  have hzabs : |z| < (2:ℤ)^481 := abs_lt.mpr ⟨hzlo, hzhi⟩
  have hdiff : z_assert - z = (wordVal env lam : ℤ) *
      ((if isV0.eval env = 1 then (1 : ℤ) else 2 * (wordVal env v : ℤ)) -
        2 * (wordVal env v : ℤ)) := by
    dsimp only [z_assert, z]; ring
  have hdiffabs : |z_assert - z| ≤ (wordVal env lam : ℤ) := by
    rw [hdiff]
    by_cases h1 : isV0.eval env = 1
    · have hv0 : wordVal env v = 0 := hisV0.mp h1
      rw [if_pos h1, hv0]
      simp only [Nat.cast_zero, mul_zero, zero_sub, mul_neg_one, abs_neg, sub_zero, mul_one]
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
    · rw [if_neg h1]
      have hzero : (2 * (wordVal env v : ℤ) - 2 * (wordVal env v : ℤ)) = 0 := by ring
      rw [hzero, mul_zero, abs_zero]
      exact Int.natCast_nonneg _
  have hlamZ : (wordVal env lam : ℤ) < (2 : ℤ)^254 := by exact_mod_cast wordVal_lt env lam
  have hz_abs : |z_assert| < (2:ℤ)^481 + (2:ℤ)^254 := by
    have h1 : |z_assert| ≤ |z| + |z_assert - z| := by
      have hzz : z_assert = z + (z_assert - z) := by ring
      exact (congrArg abs hzz).le.trans (abs_add_le z (z_assert - z))
    linarith [hzabs, hdiffabs, hlamZ]
  have hdvd : ∀ m' ∈ retainedModList, (m' : ℤ) ∣ (slopeD : ℤ) * z_assert := by
    intro m' hm'
    have h := hdiv m' hm'
    have hEq : ((slopeD : ℤ) * ((wordVal env lam : ℤ) *
        (if isV0.eval env = 1 then (1 : ℤ) else (2 : ℤ) * (wordVal env v : ℤ)))) -
        ((slopeD * q : ℕ) : ℤ) * (wordVal env klam : ℤ) -
        ((slopeD * 3 : ℕ) : ℤ) * ((wordVal env u : ℤ) * (wordVal env u : ℤ)) -
        ((slopeD * 0 : ℕ) : ℤ) * (wordVal env u : ℤ) +
        ((slopeD : ℤ) * ((dblBiasQ : ℤ) - (aW_nat : ℤ))) = (slopeD : ℤ) * z_assert := by
      dsimp only [z_assert]; push_cast; ring
    rw [hEq] at h
    exact h
  exact retained_unique_of_abs_lt' z_assert (retained_dvd_of_scaled_dvd z_assert hdvd) hz_abs

theorem zmod_val_eq_iff' {a b : ℕ} (ha : a < q) (hb : b < q) :
    (a : Fq) = (b : Fq) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    exact h1
  · intro h; rw [h]

theorem zmod_eq_zero_iff_nat' {a : ℕ} (ha : a < q) : (a : Fq) = 0 ↔ a = 0 := by
  simpa using zmod_val_eq_iff' ha q_pos

end OptOther18
