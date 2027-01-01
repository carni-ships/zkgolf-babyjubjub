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
import Solution.BabyJubJubScalarMulGF2.OddGF2CallerDigits
import Solution.BabyJubJubScalarMulGF2.OddGF2Reconstruct


section



namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- A low-to-high list of radix-four digits reconstructs the corresponding low slice. -/
theorem radixFour_fold (xs : List ℕ) (n : ℕ)
    (h : ∀ i (hi : i < xs.length), xs[i] = n / 4^i % 4) :
    (xs.foldr (fun d acc => d + 4*acc) 0) = n % 4^xs.length := by
  induction xs generalizing n with
  | nil => simp [Nat.mod_one]
  | cons x xs ih =>
    have hx : x = n % 4 := by
      have h0 := h 0 (by simp)
      change x = n / 4^0 % 4 at h0
      simpa using h0
    have ht : ∀ i (hi : i < xs.length), xs[i] = (n / 4) / 4^i % 4 := by
      intro i hi
      have hh := h (i+1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hh
      rw [Nat.div_div_eq_div_mul]
      simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hh
    have hr := ih (n / 4) ht
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    rw [hx, hr]
    have hm : n % (4 * 4^xs.length) = n % 4 + 4 * (n / 4 % 4^xs.length) := Nat.mod_mul
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm.symm
end GF2OddTransfer

end

section


namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def oddDigitsNat (e : Environment K) (xs : List FourWire) : List ℕ :=
  xs.map fun (lo, hi, _, _) => (lo.eval e).val + 2*(hi.eval e).val

def evenDigitsNat (e : Environment K) (xs : List FourWire) : List ℕ :=
  xs.map fun (_, _, lo, hi) => (lo.eval e).val + 2*(hi.eval e).val

theorem oddInput_fold (e : Environment K) (xs : List FourWire) :
    oddInput e xs = 2 * ((oddDigitsNat e xs).foldr (fun d acc => d + 4*acc) 0 : ℕ) := by
  induction xs with
  | nil => simp [oddInput, oddDigitsNat]
  | cons x xs ih =>
    rcases x with ⟨a,b,c,d⟩
    simp only [oddInput, oddDigitsNat, List.map_cons, List.foldr_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
    linarith

theorem evenInput_fold (e : Environment K) (xs : List FourWire) :
    evenInput e xs = ((evenDigitsNat e xs).foldr (fun d acc => d + 4*acc) 0 : ℕ) := by
  induction xs with
  | nil => simp [evenInput, evenDigitsNat]
  | cons x xs ih =>
    rcases x with ⟨a,b,c,d⟩
    simp only [evenInput, evenDigitsNat, List.map_cons, List.foldr_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
    linarith

end GF2OddTransfer

end
