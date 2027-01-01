import Solution.BabyJubJubScalarMulGF2.BitInterval
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.SquareTail


section



namespace GF2BatchTileTree.HighWindow
/-- Exact arithmetic composition for the 32-value square test. The quotient
    and square approximations may share arbitrary witness bits. -/
theorem square_error_window (D x u v w q k S Q : ℤ)
    (hD : 0 ≤ D)
    (hslo : -3*D ≤ S*D-x*x) (hshi : S*D-x*x ≤ 17*D)
    (hqlo : -562*D ≤ 100*(Q*D-q*k))
    (hqhi : 100*(Q*D-q*k) ≤ 446*D)
    (hlinlo : -D ≤ 100*(u+v+w-4*q))
    (hlinhi : 100*(u+v+w-4*q) ≤ D) :
    -8*D ≤ (S-Q)*D-(x*x-u-v-w-q*k+4*q) ∧
      (S-Q)*D-(x*x-u-v-w-q*k+4*q) ≤ 23*D := by
  constructor <;> nlinarith
end GF2BatchTileTree.HighWindow

end

section


set_option exponentiation.threshold 512
set_option maxHeartbeats 1000000

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- The complete [−8,23] gap with the retained low-width-31 CRT modulus. -/
theorem square_revised_gap :
    (31 : ℤ) * 97554642197374757230674913431036447054643691958280348464348654988292866838117675628759565720734124098744591597543956965482749239977758915821568 <
      3992366915876839757673580096112511366573646832230075669439551038959658052084556674301776396148335325204784378129821773926180506465407616711393280 := by norm_num

/-- Bounds on the three linear square terms, in the exact common scale. -/
theorem square_linear_bounds (u v w : ℤ)
    (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT)
    (hw : 0 ≤ w ∧ w < certT) :
    -(2:ℤ)^475 ≤ 100*(u+v+w-4*certQ) ∧
      100*(u+v+w-4*certQ) ≤ (2:ℤ)^475 := by
  have hq : 0 ≤ certQ := by norm_num [certQ]
  have hlow : 400*certQ ≤ (2:ℤ)^475 := by norm_num [certQ]
  have hhigh : 300*certT ≤ (2:ℤ)^475 := by norm_num [certT]
  constructor <;> nlinarith [hu.1,hu.2,hv.1,hv.2,hw.1,hw.2]

/-- Signed quotient row bounds at the square's actual 221-bit split. -/
theorem square_quotient_bounds (env : Environment K) (lo : Word 221) (hi : Word 35) :
    let Q := (bucketValue env (quotientBuckets hi.toList 33 1 42 true) : ℤ) -
      (bucketValue env (quotientBuckets hi.toList 33 1 42 false) : ℤ)
    let k : ℤ := wordVal env (lo ++ hi);
    -562*(2:ℤ)^475 ≤ 100*(Q*(2:ℤ)^475-certQ*k) ∧
      100*(Q*(2:ℤ)^475-certQ*k) ≤ 446*(2:ℤ)^475 := by
  have hs := splitWord_quotient_interval env lo hi 33 2 1 (by decide) (by omega)
  have hc := q33_single_certificate
  have hU : 0 ≤ (2:ℤ)^221 := by positivity
  have hcl := mul_le_mul_of_nonneg_right hc.1 hU
  have hcu := mul_le_mul_of_nonneg_right hc.2 hU
  have hslo := mul_le_mul_of_nonneg_left hs.1 (show (0:ℤ) ≤ 100 by norm_num)
  have hshi := mul_le_mul_of_nonneg_left hs.2 (show (0:ℤ) ≤ 100 by norm_num)
  have hd : (2:ℤ)^221*certT = (2:ℤ)^475 := by norm_num [certT]
  dsimp only
  rw [← hd]
  constructor <;> ring_nf at hcl hcu hslo hshi ⊢ <;> linarith
attribute [local irreducible] highValue triangleBuckets quotientBuckets bucketValue wordVal

/-- The actual square and quotient bucket rows meet the revised 32-value
    interval for every Boolean assignment, including correlated inputs. -/
theorem square_caller_interval (env : Environment K)
    (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT)
    (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT) :
    let D : ℤ := (2:ℤ)^475
    let x : ℤ := wordVal env (xlo ++ xhi)
    let k : ℤ := wordVal env (klo ++ khi)
    let S : ℤ := highValue env xhi.toList 33 -
      bucketValue env (triangleBuckets xhi.toList 33 42)
    let Q : ℤ := (bucketValue env (quotientBuckets khi.toList 33 1 42 true) : ℤ) -
      (bucketValue env (quotientBuckets khi.toList 33 1 42 false) : ℤ);
    -8*D ≤ (S-Q)*D-(x*x-u-v-w-certQ*k+4*certQ) ∧
      (S-Q)*D-(x*x-u-v-w-certQ*k+4*certQ) ≤ 23*D := by
  have hs := square_split_words env xlo xhi
  have hq := square_quotient_bounds env klo khi
  have hl := square_linear_bounds u v w hu hv hw
  have hp : (2:ℤ)^33*((2:ℤ)^221)^2 = (2:ℤ)^475 := by norm_num
  dsimp only at hs hq ⊢
  rw [hp] at hs
  apply square_error_window _ _ _ _ _ _ _ _ _ (by positivity) ?_ ?_ hq.1 hq.2 hl.1 hl.2
  · convert hs.1 using 1 <;> ring_nf <;> norm_num
  · convert hs.2 using 1 <;> ring_nf <;> norm_num
end GF2BatchTileTree.HighWindow

end
