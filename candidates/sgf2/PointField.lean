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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.PointWords

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open GF2Core WitgenBigNat MontIR MontFermat GF2Witgen GF2WitgenRns
open Montgomery.Native64x8

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/- A logical relation for a canonical field element held in eight 32-bit words.
All operations are total, including the affine projection at Z = 0. This makes
the witness agreement theorem independent of input well-formedness. -/

abbrev PE := ProverEnvironment K
abbrev Steps := Array (Step K)

def radix : Fq := 2 ^ 256

theorem radix_ne : radix ≠ 0 := by
  refine pow_ne_zero _ fun h => ?_
  have h2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
  exact absurd (Nat.le_of_dvd two_pos h2) (by norm_num)

theorem qlimbs_val : qLimbs.toNat = q := by
  rw [qLimbs, Limbs8.ofNat_toNat, Nat.mod_eq_of_lt (by norm_num : q < 2 ^ 256)]

theorem qlimbs_small : 2 * qLimbs.toNat < 2 ^ 256 := by rw [qlimbs_val]; norm_num

structure Canon (w : Limbs8) (u : Fq) : Prop where
  bounded : w.Bounded
  lt : w.toNat < q
  cast : (w.toNat : Fq) = u

theorem Canon.val {w : Limbs8} {u : Fq} (h : Canon w u) : w.toNat = u.val := by
  rw [← h.cast, ZMod.val_natCast_of_lt h.lt]

def fieldConst (u : Fq) : Limbs8 := Limbs8.ofNat u.val

theorem canon_fieldConst (u : Fq) : Canon (fieldConst u) u := by
  have h : (fieldConst u).toNat = u.val := by
    rw [fieldConst, Limbs8.ofNat_toNat, Nat.mod_eq_of_lt (u.val_lt.trans (by norm_num))]
  exact ⟨Limbs8.ofNat_bounded _, by rw [h]; exact u.val_lt, by rw [h, ZMod.natCast_zmod_val]⟩

theorem Canon.sum {x y : Limbs8} {u v : Fq} (hx : Canon x u) (hy : Canon y v) :
    Canon (add qLimbs x y) (u + v) := by
  have h := add_toNat qLimbs x y (Limbs8.ofNat_bounded _) hx.bounded hy.bounded
    qlimbs_small (by rw [qlimbs_val]; exact hx.lt) (by rw [qlimbs_val]; exact hy.lt)
  rw [qlimbs_val] at h
  exact ⟨add_bounded _ _ _, by rw [h]; exact Nat.mod_lt _ (by norm_num),
    by rw [h, ZMod.natCast_mod, Nat.cast_add, hx.cast, hy.cast]⟩

theorem Canon.diff {x y : Limbs8} {u v : Fq} (hx : Canon x u) (hy : Canon y v) :
    Canon (sub qLimbs x y) (u - v) := by
  have h := sub_toNat qLimbs x y (Limbs8.ofNat_bounded _) hx.bounded hy.bounded
    qlimbs_small (by rw [qlimbs_val]; exact hx.lt) (by rw [qlimbs_val]; exact hy.lt)
  rw [qlimbs_val] at h
  refine ⟨sub_bounded _ _ _, by rw [h]; exact Nat.mod_lt _ (by norm_num), ?_⟩
  rw [h, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hy.lt.le, ZMod.natCast_self,
    hx.cast, hy.cast, zero_sub, sub_eq_add_neg]

/-- Only the first operand needs to be reduced. -/
theorem Canon.mulLeft {x y : Limbs8} {u v : Fq} (hx : Canon x (radix * u))
    (hy : y.Bounded) (hv : (y.toNat : Fq) = v) :
    Canon (mul qLimbs qNegInv x y) (u * v) := by
  obtain ⟨hb, ht, hm⟩ := mul_spec qLimbs qNegInv x y (Limbs8.ofNat_bounded _) hx.bounded hy
    (by decide) (by rw [qlimbs_val]; decide) (by rw [qlimbs_val]; exact hx.lt) qlimbs_small
  rw [qlimbs_val] at ht hm
  refine ⟨hb, ht, mul_left_cancel₀ radix_ne ?_⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hx.cast, hv, mul_assoc] at h
  exact h

/-- The scalar argument of EvalsField is the ordinary field value. -/
def EvalsField (S : Steps) (x : L8 K) (u : PE → Fq) : Prop :=
  ∃ X, EvalsL8 S x X ∧ ∀ env, Canon (X env) (radix * u env)

abbrev ComputesField := Computes EvalsField

variable {S S' : Steps} {x y : L8 K} {u v : PE → Fq}

theorem EvalsField.mono (h : EvalsField S x u) (hs : S.toList <+: S'.toList) :
    EvalsField S' x u :=
  let ⟨X, hX, hx⟩ := h
  ⟨X, hX.mono hs, hx⟩

def constant (u : Fq) : L8 K := L8.const (fieldConst (radix * u))

theorem evalsField_constant (a : Fq) : EvalsField S (constant a) (fun _ => a) :=
  ⟨_, evalsL8_const _, fun _ => canon_fieldConst _⟩

def productP (x y : L8 K) : M K (L8 K) := montMulP qLimbs qNegInv x y

theorem computesField_productP (hx : EvalsField S x u) (hy : EvalsField S y v) :
    ComputesField S (productP x y) (fun env => u env * v env) := by
  obtain ⟨X, hX, hx⟩ := hx
  obtain ⟨Y, hY, hy⟩ := hy
  have h := computesL8_montMulP qLimbs qNegInv hX hY
  refine ⟨h.1, _, h.2, fun env => ?_⟩
  rw [← mul_left_comm]
  exact (hx env).mulLeft (hy env).bounded (hy env).cast

theorem computesField_plusP (hx : EvalsField S x u) (hy : EvalsField S y v) :
    ComputesField S (plusP x y) (fun env => u env + v env) := by
  obtain ⟨X, hX, hx⟩ := hx
  obtain ⟨Y, hY, hy⟩ := hy
  have h := computesL8_plusP hX hY
  exact ⟨h.1, _, h.2, fun env => by rw [mul_add]; exact (hx env).sum (hy env)⟩

theorem computesField_minusP (hx : EvalsField S x u) (hy : EvalsField S y v) :
    ComputesField S (minusP x y) (fun env => u env - v env) := by
  obtain ⟨X, hX, hx⟩ := hx
  obtain ⟨Y, hY, hy⟩ := hy
  have h := computesL8_minusP hX hY
  exact ⟨h.1, _, h.2, fun env => by rw [mul_sub]; exact (hx env).diff (hy env)⟩

def fromWordP (w : Word 254) : M K (L8 K) :=
  productP (constant radix) (L8.ofList (wordDigits w))

theorem computesField_fromWordP (w : Word 254) :
    ComputesField S (fromWordP w) (fun env => (wordVal env.toEnvironment w : Fq)) := by
  have h := computesL8_montMulP qLimbs qNegInv
    (evalsL8_const (fieldConst (radix * radix)))
    (evalsL8_ofList (evalsBig_wordDigits (S := S) w) (length_limbsDigits 1 w.toList 8))
  refine ⟨h.1, _, h.2, fun env => ?_⟩
  have hs := limbsOfDigits_spec (WitgenNat.bounded_ofNat (wordVal env.toEnvironment w) 8)
      (WitgenNat.length_ofNat _ _)
  apply (canon_fieldConst (radix * radix)).mulLeft hs.1
  rw [hs.2, WitgenNat.lval_ofNat_of_lt]
  exact (wordVal_lt env.toEnvironment w).trans_le (by decide)

theorem computesField_select8 {b : U64Expr K} {B : PE → UInt64}
    (hb : EvalsW S b B) (hx : EvalsField S x u) (hy : EvalsField S y v) :
    ComputesField S (bindL8 (select8 b x y)) (fun env => if B env = 0 then u env else v env) := by
  obtain ⟨X, hX, hx⟩ := hx
  obtain ⟨Y, hY, hy⟩ := hy
  have h := computesL8_bindL8 (evalsL8_select8 hb hX hY)
  refine ⟨h.1, _, h.2, fun env => ?_⟩
  dsimp only
  split
  · exact hx env
  · exact hy env

end Solution.BabyJubJubScalarMulGF2.Short
