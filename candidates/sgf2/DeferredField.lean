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
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
namespace Solution.BabyJubJubScalarMulGF2.DeferredField
open Specs.BabyJubJub (q Fq)
open GF2MontRnsStep GF2WitgenRns
set_option maxHeartbeats 500000

theorem first {m u x v : ℕ} {y : ℤ} {k : ℕ}
    (h : (m : ℤ)*((u : ℤ)-x)+y-v-(q : ℤ)*k+(dblBiasQ : ℤ)=0) :
    (m : Fq)*((u : Fq)-x)=(v : Fq)-(y : Fq) := by
  have he := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at he
  have hq : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq, zero_mul, dblBiasQ_cast_zero] at he
  linear_combination he

theorem slope {m n x d : ℕ} {y : ℤ} {k : ℕ}
    (h : ((m : ℤ)+n)*((x : ℤ)-d)-2*y-(q : ℤ)*k+(4*2^254*q : ℤ)=0) :
    ((m : Fq)+n)*((x : Fq)-d)=2*(y : Fq) := by
  have he := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_pow] at he
  have hq : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq] at he
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at he
  linear_combination he

theorem final {n x z out : ℕ} {y : ℤ} {k : ℕ}
    (h : (n : ℤ)*((x : ℤ)-z)-(y+out)-(q : ℤ)*k+(2*2^254*q : ℤ)=0) :
    (out : Fq)=(n : Fq)*((x : Fq)-z)-(y : Fq) := by
  have he := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_pow] at he
  have hq : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq] at he
  simp only [mul_zero, zero_mul, add_zero, sub_zero] at he
  linear_combination -he
end Solution.BabyJubJubScalarMulGF2.DeferredField
