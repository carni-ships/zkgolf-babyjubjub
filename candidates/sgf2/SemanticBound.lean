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
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeCore
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SelectedCore

namespace Solution.BabyJubJubScalarMulGF2.DeferredFirstCore
open Challenge.F2Bits Challenge.WitgenIR Challenge.CostR1CS
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2MontRnsStep GF2RnsVec GF2RnsExtra WeierRnsStep WeierWitgen
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] DeferredBounds.T DeferredBounds.B DeferredBounds.Q DeferredBounds.C32

theorem first_bound_semantic (env : Environment K) (m xp : Word 254) (u v : ℕ) (k : Word 256) (y : ℤ)
    (hu : u < 2 ^ 254) (hv : v < 2 ^ 254)
    (hy : |y| ≤ DeferredBounds.B + DeferredBounds.T) :
    2 * |(wordVal env m : ℤ) * ((u : ℤ) - wordVal env xp) + y - v -
      (Specs.BabyJubJub.q : ℤ) * wordVal env k + (dblBiasQ : ℤ)| < (rnsLimitTrunc 32 : ℤ) := by
  have hm : (wordVal env m : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr (wordVal_lt env m))
  have hx : (wordVal env xp : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr (wordVal_lt env xp))
  have huZ : (u : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr hu)
  have hvZ : (v : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr hv)
  have hk : (wordVal env k : ℤ) < 2^256 := by exact_mod_cast wordVal_lt env k
  have hm0 : 0 ≤ (wordVal env m : ℤ) := Int.natCast_nonneg _
  have hx0 : 0 ≤ (wordVal env xp : ℤ) := Int.natCast_nonneg _
  have hu0 : 0 ≤ (u : ℤ) := Int.natCast_nonneg _
  have hv0 : 0 ≤ (v : ℤ) := Int.natCast_nonneg _
  have hk0 : 0 ≤ (wordVal env k : ℤ) := Int.natCast_nonneg _
  have ht : 0 ≤ DeferredBounds.T := by unfold DeferredBounds.T; positivity
  have hp : |(wordVal env m : ℤ) * ((u : ℤ) - wordVal env xp)| ≤ DeferredBounds.B := by
    unfold DeferredBounds.B
    rw [abs_le]; constructor <;> nlinarith
  have hv' : |(v : ℤ)| ≤ DeferredBounds.T := by rw [abs_of_nonneg hv0]; linarith
  have hq0 : 0 ≤ DeferredBounds.Q := by unfold DeferredBounds.Q; positivity
  have hqk : DeferredBounds.Q * (wordVal env k : ℤ) ≤ DeferredBounds.Q*(2^256-1) := by nlinarith
  have h := DeferredBounds.first_sound_interval _ _ _ _ hp hy hv' (mul_nonneg hq0 hk0) hqk
  unfold DeferredBounds.C32 DeferredBounds.Q DeferredBounds.firstBias at h
  simpa only [rnsLimitTrunc, dblBiasQ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    (mul_lt_mul_of_pos_left h (show (0 : ℤ) < 2 by decide))


theorem first_bound_semantic_guarded (env : Environment K) (m xp : Word 254) (u v : ℕ) (k : Word 256) (y : ℤ)
    (hu : u < 2 ^ 254) (hv : v < 2 ^ 254)
    (hy : |y| ≤ DeferredBounds.B) (hguard : 2^253 ≤ wordVal env k) :
    2 * |(wordVal env m : ℤ) * ((u : ℤ) - wordVal env xp) + y - v -
      (Specs.BabyJubJub.q : ℤ) * wordVal env k + (dblBiasQ : ℤ)| < (rnsLimitTrunc 31 : ℤ) := by
  have hm : (wordVal env m : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr (wordVal_lt env m))
  have hx : (wordVal env xp : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr (wordVal_lt env xp))
  have huZ : (u : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr hu)
  have hvZ : (v : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr hv)
  have hk : (wordVal env k : ℤ) < 2^256 := by exact_mod_cast wordVal_lt env k
  have hm0 : 0 ≤ (wordVal env m : ℤ) := Int.natCast_nonneg _
  have hx0 : 0 ≤ (wordVal env xp : ℤ) := Int.natCast_nonneg _
  have hu0 : 0 ≤ (u : ℤ) := Int.natCast_nonneg _
  have hv0 : 0 ≤ (v : ℤ) := Int.natCast_nonneg _
  have hk0 : 0 ≤ (wordVal env k : ℤ) := Int.natCast_nonneg _
  have ht : 0 ≤ DeferredBounds.T := by unfold DeferredBounds.T; positivity
  have hp : |(wordVal env m : ℤ) * ((u : ℤ) - wordVal env xp)| ≤ DeferredBounds.B := by
    unfold DeferredBounds.B
    rw [abs_le]; constructor <;> nlinarith
  have hv' : |(v : ℤ)| ≤ DeferredBounds.T := by rw [abs_of_nonneg hv0]; linarith
  have hq0 : 0 ≤ DeferredBounds.Q := by unfold DeferredBounds.Q; positivity
  have hqk : DeferredBounds.Q * (wordVal env k : ℤ) ≤ DeferredBounds.Q*(2^256-1) := by nlinarith
  have hhalf : DeferredBounds.T / 2 = (2^253 : ℤ) := by
    unfold DeferredBounds.T
    rw [show (254 : ℕ) = 253 + 1 by decide, pow_succ]
    norm_num
  have hguardZ : (2^253 : ℤ) ≤ (wordVal env k : ℤ) := by exact_mod_cast hguard
  have hqkg : DeferredBounds.Q * (DeferredBounds.T / 2) ≤ DeferredBounds.Q * (wordVal env k : ℤ) := by
    rw [hhalf]; exact mul_le_mul_of_nonneg_left hguardZ hq0
  have h := DeferredBounds.first_guarded_interval _ _ _ _ hp hy hv' hqkg hqk
  unfold DeferredBounds.C31 DeferredBounds.Q DeferredBounds.firstBias at h
  simpa only [rnsLimitTrunc, dblBiasQ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    (mul_lt_mul_of_pos_left h (show (0 : ℤ) < 2 by decide))

end Solution.BabyJubJubScalarMulGF2.DeferredFirstCore
