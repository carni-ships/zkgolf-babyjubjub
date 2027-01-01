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
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section





namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open GF2MontHelpers GF2Core GF2Arith GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierRnsStep
open WeierTable17 WeierTable17.PairTree







private theorem fuseCountAssoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem fuseCountZero (a : Count) : a + Count.zero = a := by cases a; rfl





end Solution.BabyJubJubScalarMulGF2.Short

end

section


namespace Solution.BabyJubJubScalarMulGF2.DeferredBounds
open Specs.BabyJubJub (q)
open GF2RnsVec GF2WitgenRns
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

def T : ℤ := 2^254
def B : ℤ := T*T
def C32 : ℤ := rnsLcmTrunc 32
def C31 : ℤ := rnsLcmTrunc 31
def C33 : ℤ := rnsLcmTrunc 33
def Q : ℤ := q
def firstBias : ℤ := dblBiasQ

private theorem first_lo : 2*B+2*T+Q*(2^256-1)-firstBias < C32 := by decide
private theorem first_hi : 2*B+2*T+firstBias < C32 := by decide
private theorem slope_lo : 4*B+2*T+Q*(2^257-1)-4*T*Q < C33 := by decide
private theorem slope_hi : 4*B+2*T+4*T*Q < C33 := by decide
private theorem final_lo : 2*B+2*T+Q*(2^256-1)-2*T*Q < C32 := by decide
private theorem final_hi : 2*B+2*T+2*T*Q < C32 := by decide
private theorem slope_guard_lo : 4*B+2*T+Q*(15*T/2-1)-4*T*Q < C32 := by decide
private theorem slope_guard_hi : 4*B+2*T+4*T*Q-Q*(T/2) < C32 := by decide
private theorem honest_guard_lo : Q*(T/2) ≤ 4*T*Q-4*Q*Q-2*Q := by decide
private theorem honest_guard_hi : 4*T*Q+4*Q*Q+2*Q < Q*(15*T/2) := by decide
private theorem first_guard_lo : 2*B + T + Q*(2^256-1) - firstBias < C31 := by decide
private theorem first_guard_hi : 2*B + T - Q*(T/2) + firstBias < C31 := by decide
private theorem q_pos : 0 < Q := by decide

theorem first_sound_interval (p y v qk : ℤ)
    (hp : |p| ≤ B) (hy : |y| ≤ B+T) (hv : |v| ≤ T)
    (hk0 : 0 ≤ qk) (hk1 : qk ≤ Q*(2^256-1)) :
    |p+y-v-qk+firstBias| < C32 := by
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  obtain ⟨hv0,hv1⟩ := abs_le.mp hv
  rw [abs_lt]
  constructor <;> linarith [first_lo, first_hi]

theorem first_guarded_interval (p y v qk : ℤ)
    (hp : |p| ≤ B) (hy : |y| ≤ B) (hv : |v| ≤ T)
    (hk0 : Q*(T/2) ≤ qk) (hk1 : qk ≤ Q*(2^256-1)) :
    |p+y-v-qk+firstBias| < C31 := by
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  obtain ⟨hv0,hv1⟩ := abs_le.mp hv
  rw [abs_lt]
  constructor <;> linarith [first_guard_lo, first_guard_hi]

theorem slope_sound_interval (p y qk : ℤ)
    (hp : |p| ≤ 2*B) (hy : |y| ≤ B+T)
    (hk0 : 0 ≤ qk) (hk1 : qk ≤ Q*(2^257-1)) :
    |p-2*y-qk+4*T*Q| < C33 := by
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  rw [abs_lt]
  constructor <;> linarith [slope_lo, slope_hi]

theorem slope_guarded_interval (p y qk : ℤ)
    (hp : |p| ≤ 2*B) (hy : |y| ≤ B+T)
    (hk0 : Q*(T/2) ≤ qk) (hk1 : qk ≤ Q*(15*T/2-1)) :
    |p-2*y-qk+4*T*Q| < C32 := by
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  rw [abs_lt]
  constructor <;> linarith [slope_guard_lo, slope_guard_hi]

theorem slope_honest_guard (p y k : ℤ)
    (hp : |p| ≤ 2*Q*Q) (hy : |y| ≤ Q*Q+Q)
    (heq : p-2*y+4*T*Q = Q*k) : T/2 ≤ k ∧ k < 15*T/2 := by
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  constructor <;> nlinarith [honest_guard_lo, honest_guard_hi, q_pos]

theorem final_sound_interval (p y v qk : ℤ)
    (hp : |p| ≤ B) (hy : |y| ≤ B+T) (hv : |v| ≤ T)
    (hk0 : 0 ≤ qk) (hk1 : qk ≤ Q*(2^256-1)) :
    |p-y-v-qk+2*T*Q| < C32 := by
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  obtain ⟨hv0,hv1⟩ := abs_le.mp hv
  rw [abs_lt]
  constructor <;> linarith [final_lo, final_hi]
private theorem final_guard_lo : 2*B + 2*T + Q*(15*2^252 - 1) - 2*T*Q < C31 := by decide
private theorem final_guard_hi : 2*B + 2*T + 2*T*Q - Q*(2^252) < C31 := by decide

theorem final_guarded_interval (p y v qk : ℤ)
    (hp : |p| ≤ B) (hy : |y| ≤ B+T) (hv : |v| ≤ T)
    (hk0 : Q*(2^252) ≤ qk) (hk1 : qk ≤ Q*(15*2^252 - 1)) :
    |p - y - v - qk + 2*T*Q| < C31 := by
  obtain ⟨hp0,hp1⟩ := abs_le.mp hp
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  obtain ⟨hv0,hv1⟩ := abs_le.mp hv
  rw [abs_lt]
  constructor <;> linarith [final_guard_lo, final_guard_hi]

end Solution.BabyJubJubScalarMulGF2.DeferredBounds

end
