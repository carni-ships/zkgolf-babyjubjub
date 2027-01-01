import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.SquareError

set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- Bounds independent of the circuit assignment rule out all 42-bit wraps. -/
theorem square_no_wrap_integer (x k u v w j : ℤ)
    (hx : 0 ≤ x ∧ x < certT) (hk : 0 ≤ k ∧ k < 4*certT)
    (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT)
    (hw : 0 ≤ w ∧ w < certT)
    (hlo : -8*(2:ℤ)^475 ≤ j*(2:ℤ)^475-(x*x-u-v-w-certQ*k+4*certQ))
    (hhi : j*(2:ℤ)^475-(x*x-u-v-w-certQ*k+4*certQ) ≤ 23*(2:ℤ)^475) :
    -(2:ℤ)^41 < j ∧ j < (2:ℤ)^41 := by
  have ht : 0 < certT := by norm_num [certT]
  have hq : 0 ≤ certQ ∧ certQ ≤ certT := by norm_num [certQ, certT]
  have hx2 : 0 ≤ x*x ∧ x*x ≤ certT*certT := by
    constructor
    · exact mul_nonneg hx.1 hx.1
    · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hx.2)) (add_nonneg (le_of_lt ht) hx.1)]
  have hqk : 0 ≤ certQ*k ∧ certQ*k ≤ 4*certT*certT := by
    constructor
    · exact mul_nonneg hq.1 hk.1
    · nlinarith [mul_nonneg (sub_nonneg.mpr hq.2) hk.1,
        mul_nonneg (le_of_lt ht) (sub_nonneg.mpr (le_of_lt hk.2))]
  have helo : -(8*certT*certT) ≤ x*x-u-v-w-certQ*k+4*certQ := by
    have hbig : 3*certT ≤ 4*certT*certT := by nlinarith
    nlinarith [hx2.1, hqk.2, hq.1]
  have hehi : x*x-u-v-w-certQ*k+4*certQ ≤ 8*certT*certT := by
    have hbig : 4*certT ≤ 7*certT*certT := by nlinarith
    nlinarith [hx2.2, hqk.1, hq.2, hu.1, hv.1, hw.1]
  have hscale : 8*certT*certT+23*(2:ℤ)^475 < (2:ℤ)^41*(2:ℤ)^475 := by
    norm_num [certT]
  constructor <;> nlinarith
attribute [local irreducible] highValue triangleBuckets quotientBuckets bucketValue wordVal

/-- The real split-word square cannot satisfy a translated copy of the test. -/
theorem square_caller_no_wrap (env : Environment K)
    (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT)
    (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT) :
    let j : ℤ := highValue env xhi.toList 33 -
      bucketValue env (triangleBuckets xhi.toList 33 42) -
      ((bucketValue env (quotientBuckets khi.toList 33 1 42 true) : ℤ) -
        bucketValue env (quotientBuckets khi.toList 33 1 42 false));
    -(2:ℤ)^41 < j ∧ j < (2:ℤ)^41 := by
  have hx := wordVal_lt env (xlo ++ xhi)
  have hk := wordVal_lt env (klo ++ khi)
  have hxi : (wordVal env (xlo ++ xhi) : ℤ) < certT := by
    have h : (wordVal env (xlo ++ xhi) : ℤ) < (2:ℤ)^254 := by exact_mod_cast hx
    simpa [certT] using h
  have hki : (wordVal env (klo ++ khi) : ℤ) < 4*certT := by
    have h : (wordVal env (klo ++ khi) : ℤ) < (2:ℤ)^256 := by exact_mod_cast hk
    have heq : (2:ℤ)^256 = 4*certT := by norm_num [certT]
    rwa [heq] at h
  have hi := square_caller_interval env xlo xhi klo khi u v w hu hv hw
  dsimp only at hi ⊢
  apply square_no_wrap_integer _ _ _ _ _ _ ⟨Nat.cast_nonneg _,hxi⟩
    ⟨Nat.cast_nonneg _,hki⟩ hu hv hw hi.1 hi.2
end GF2BatchTileTree.HighWindow
