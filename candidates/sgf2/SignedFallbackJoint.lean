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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.SignedFallbackMath


section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Specs.BabyJubJub (Point OnCurve)
open GroupLaw MontCurve
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem signedFallback_joint_eight {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (i j : ℕ) :
    smul 8 (joint (signedFallback P) (signedFallback Q) i j) = smul 8 (joint P Q i j) := by
  unfold joint
  rw [smul_add_point (smul_onCurve (signedFallback_on hP) i) (smul_onCurve (signedFallback_on hQ) j),
      smul_add_point (smul_onCurve hP i) (smul_onCurve hQ j)]
  rw [← smul_mul (signedFallback_on hP), ← smul_mul (signedFallback_on hQ),
      ← smul_mul hP, ← smul_mul hQ]
  rw [show 8*i = i*8 by omega, show 8*j = j*8 by omega,
      smul_mul (signedFallback_on hP), smul_mul (signedFallback_on hQ),
      smul_mul hP, smul_mul hQ, signedFallback_eight hP, signedFallback_eight hQ]
end Solution.BabyJubJubScalarMulGF2.Short

end

section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Specs.BabyJubJub (Point OnCurve)
open GroupLaw MontCurve
set_option maxRecDepth 8192

theorem signedFallback_tagged {P Q A : Point} (hP : OnCurve P) (hQ : OnCurve Q) (i j : ℕ)
    (h : Tagged (joint (signedFallback P) (signedFallback Q) i j) A) : Tagged (joint P Q i j) A :=
  ⟨h.on, by rw [h.quad, signedFallback_joint_eight hP hQ]⟩
end Solution.BabyJubJubScalarMulGF2.Short

end
