import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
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
import Solution.BabyJubJubScalarMulGF2.TangentApproxSemantics
import Solution.BabyJubJubScalarMulGF2.TangentBase
import Solution.BabyJubJubScalarMulGF2.TangentCRT
import Solution.BabyJubJubScalarMulGF2.TangentWindowBridge
import Solution.BabyJubJubScalarMulGF2.WeierCurve

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

theorem retained_gt_pow481 : 2^481 < retainedWithoutPlus31 := by
  norm_num [retainedWithoutPlus31, rnsModListTrunc, pairModList, fermModList, listLcm]

theorem retained_unique_of_abs_lt (z : ℤ)
    (hdvd : (retainedWithoutPlus31 : ℤ) ∣ z)
    (hbound : |z| < (2 : ℤ)^481) : z = 0 := by
  by_contra hz
  rcases le_total 0 z with hpos | hneg
  · have hp : 0 < z := lt_of_le_of_ne hpos (Ne.symm hz)
    have h := Int.le_of_dvd hp hdvd
    have hL : (2:ℤ)^481 < (retainedWithoutPlus31 : ℤ) := by exact_mod_cast retained_gt_pow481
    rw [abs_of_nonneg hpos] at hbound
    omega
  · have hp : 0 < -z := by omega
    have h := Int.le_of_dvd hp (dvd_neg.mpr hdvd)
    have hL : (2:ℤ)^481 < (retainedWithoutPlus31 : ℤ) := by exact_mod_cast retained_gt_pow481
    rw [abs_of_nonpos hneg] at hbound
    omega

def retainedModList : List ℕ := (rnsModListTrunc 32).erase (2^31 + 1)

theorem retainedModList_lcm_eq :
    retainedWithoutPlus31 = listLcm retainedModList := rfl

private def slopeInvRetained : ℤ :=
  9821704413071231880730210816834704341774819988894205866154814282549547724530448675702273088607874516809077821603730512681501874688505794221176945855430657

private theorem retained_unit_mod : ∀ m ∈ retainedModList,
    slopeInvRetained * (slopeD : ℤ) ≡ 1 [ZMOD (m : ℤ)] := by decide

private theorem listLcm_dvd_of_forall_ret {l : List ℕ} {a : ℕ}
    (h : ∀ m ∈ l, m ∣ a) : listLcm l ∣ a := by
  induction l with
  | nil => exact one_dvd a
  | cons m ms ih =>
    simp only [listLcm]
    exact Nat.lcm_dvd (h m (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem m hx))

theorem retained_dvd_of_scaled_dvd (z : ℤ)
    (hd : ∀ m ∈ retainedModList, (m : ℤ) ∣ (slopeD : ℤ) * z) :
    (retainedWithoutPlus31 : ℤ) ∣ z := by
  have hforall : ∀ m ∈ retainedModList, (m : ℤ) ∣ z := by
    intro m hm
    have hu := (retained_unit_mod m hm).mul_right z
    have hdz : (m : ℤ) ∣ slopeInvRetained * ((slopeD : ℤ) * z) :=
      dvd_mul_of_dvd_right (hd m hm) slopeInvRetained
    have h0 : slopeInvRetained * ((slopeD : ℤ) * z) ≡ 0 [ZMOD (m : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr hdz
    have h1 : slopeInvRetained * ((slopeD : ℤ) * z) ≡ z [ZMOD (m : ℤ)] := by
      simpa [mul_assoc] using hu
    exact Int.modEq_zero_iff_dvd.mp (h1.symm.trans h0)
  have hnat : ∀ m ∈ retainedModList, m ∣ z.natAbs := by
    intro m hm
    exact Int.ofNat_dvd_left.mp (by
      have := hforall m hm
      simpa using this)
  have hlcm : retainedWithoutPlus31 ∣ z.natAbs := by
    rw [retainedModList_lcm_eq]
    exact listLcm_dvd_of_forall_ret hnat
  rcases le_total 0 z with hz0 | hz0
  · have hz : z = (z.natAbs : ℤ) := (Int.natAbs_of_nonneg hz0).symm
    rw [hz]
    exact Int.ofNat_dvd.mpr hlcm
  · have hz : z = - (z.natAbs : ℤ) := by
      have hneg : 0 ≤ -z := by omega
      have h := Int.natAbs_of_nonneg hneg
      rw [Int.natAbs_neg] at h
      omega
    rw [hz]
    exact dvd_neg.mpr (Int.ofNat_dvd.mpr hlcm)

def tangentResidual (env : Environment K)
    (lam v u : Word 254) (klam : Word 256) : ℤ :=
  2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
    3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ) +
    ((dblBiasQ : ℤ) - (aW_nat : ℤ))

theorem tangent_retained_zero (env : Environment K)
    (lam v u : Word 254) (klam : Word 256)
    (hj : -65 ≤ tangentApprox env (tangentHi34 lam).toList (tangentHi34 v).toList
        (tangentHi34 u).toList (tangentKHi klam).toList + tangentBiasQuot ∧
      tangentApprox env (tangentHi34 lam).toList (tangentHi34 v).toList
        (tangentHi34 u).toList (tangentKHi klam).toList + tangentBiasQuot < 63)
    (hd : ∀ m ∈ retainedModList, (m : ℤ) ∣ (slopeD : ℤ) *
      tangentResidual env lam v u klam) :
    tangentResidual env lam v u klam = 0 := by
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  let j := tangentApprox env a b x k + tangentBiasQuot
  let z := tangentResidual env lam v u klam
  have hcar := tangent_carry_residual env lam v u klam
  dsimp only at hcar
  change -62 * tangentD ≤ j * tangentD - z ∧ j * tangentD - z ≤ 47 * tangentD at hcar
  have hjlo : -65 ≤ j := hj.1
  have hjhi : j < 63 := hj.2
  have hDpos : 0 < tangentD := tangentD_pos
  have hpow : (2:ℤ)^481 = 128 * tangentD := by
    unfold tangentD
    rw [show (481:ℕ) = 474 + 7 by decide, pow_add]
    norm_num
  have hzlo : -((2:ℤ)^481) < z := by
    have : -65 * tangentD - 47 * tangentD = -112 * tangentD := by ring
    have h112 : 112 * tangentD < 128 * tangentD := by nlinarith [hDpos]
    nlinarith [hcar.1, hcar.2, hjlo, hDpos, hpow]
  have hzhi : z < (2:ℤ)^481 := by
    have h125 : 125 * tangentD < 128 * tangentD := by nlinarith [hDpos]
    nlinarith [hcar.1, hcar.2, hjhi, hDpos, hpow]
  have hdvd : (retainedWithoutPlus31 : ℤ) ∣ z := retained_dvd_of_scaled_dvd z hd
  exact retained_unique_of_abs_lt z hdvd (abs_lt.mpr ⟨hzlo, hzhi⟩)

end GF2BatchTileTree.HighWindow
