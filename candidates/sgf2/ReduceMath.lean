import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-! A short signed scalar relation by the extended Euclidean algorithm.
The two successive remainders have opposite signs as multiples of the input.
While the smaller one is still large, the determinant bounds both coefficients.
The algorithm uses precisely 250 conditional updates, including idle updates. -/
namespace Solution.BabyJubJubScalarMulGF2.Short

open Specs.BabyJubJub (order)

def limit : ℕ := 2^126

structure Pair where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
  neg : Bool

def initial (k : ℕ) : Pair := ⟨order, k % order, 0, 1, false⟩

def advance (x : Pair) : Pair :=
  if limit ≤ x.v then
    ⟨x.v, x.u % x.v, x.b, x.a + x.u / x.v * x.b, !x.neg⟩
  else x

def runSteps : ℕ → Pair → Pair
  | 0, x => x
  | n + 1, x => runSteps n (advance x)

def Relation (k : ℕ) (x : Pair) :=
  ∃ A B : ℕ, if x.neg then
    k * x.a = order * A + x.u ∧ x.v + k * x.b = order * B
  else
    x.u + k * x.a = order * A ∧ k * x.b = order * B + x.v

structure Valid (k : ℕ) (x : Pair) : Prop where
  bound : x.u ≤ order
  large : limit ≤ x.u
  lt : x.v < x.u
  pos : 0 < x.b
  mono : x.a ≤ x.b
  det : x.u * x.b + x.v * x.a = order
  rel : Relation k x

theorem initial_valid (k : ℕ) : Valid k (initial k) := by
  refine ⟨le_rfl, by change limit ≤ order; decide, Nat.mod_lt k (by decide), Nat.zero_lt_one, Nat.zero_le _, ?_, ?_⟩
  · simp [initial]
  · exact ⟨1, k / order, by simp [initial,Nat.div_add_mod]⟩

private theorem rel_advance {k : ℕ} {x : Pair} (h : Relation k x)
    (hv : limit ≤ x.v) : Relation k (advance x) := by
  obtain ⟨A, B, h⟩ := h
  refine ⟨B, A + x.u / x.v * B, ?_⟩
  have hd : x.v * (x.u / x.v) + x.u % x.v = x.u := Nat.div_add_mod x.u x.v
  cases e : x.neg <;> simp [advance,hv,e] at h ⊢
  · refine ⟨h.2, ?_⟩
    calc
      _ = x.u % x.v + k * x.a + (x.u / x.v) * (k * x.b) := by ring
      _ = _ := by rw [h.2]; linear_combination hd + h.1
  · refine ⟨h.2, ?_⟩
    calc
      _ = k * x.a + (x.u / x.v) * (k * x.b) := by ring
      _ = _ := by rw [h.1]; linear_combination -hd + (x.u / x.v) * h.2

theorem Valid.advance {k : ℕ} {x : Pair} (h : Valid k x) : Valid k (Short.advance x) := by
  by_cases hv : limit ≤ x.v
  · have hp : 0 < x.v := lt_of_lt_of_le (by decide : 0 < limit) hv
    have hq := Nat.div_pos h.lt.le hp
    have hb : x.b ≤ x.u / x.v * x.b := by simpa using Nat.mul_le_mul_right x.b hq
    have hd : x.v * (x.u / x.v) + x.u % x.v = x.u := Nat.div_add_mod x.u x.v
    have hr := rel_advance h.rel hv
    simp only [Short.advance,if_pos hv] at hr ⊢
    refine ⟨h.lt.le.trans h.bound, hv, Nat.mod_lt x.u hp, ?_, ?_, ?_, hr⟩
    · exact lt_of_lt_of_le h.pos (hb.trans (Nat.le_add_left _ _))
    · exact hb.trans (Nat.le_add_left _ _)
    · calc
        _ = (x.v * (x.u / x.v) + x.u % x.v) * x.b + x.v * x.a := by ring
        _ = _ := by rw [hd,h.det]
  · simpa [Short.advance,hv] using h

theorem Valid.runSteps {k : ℕ} {x : Pair} (h : Valid k x) (n : ℕ) :
    Valid k (Short.runSteps n x) := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih => exact ih h.advance

theorem Valid.small {k : ℕ} {x : Pair} (h : Valid k x) : x.b < 2^125 := by
  have hle : limit * x.b ≤ order := (Nat.mul_le_mul_right _ h.large).trans
    (le_trans (Nat.le_add_right _ _) h.det.le)
  norm_num [limit,order] at hle ⊢
  omega

private theorem idle {x : Pair} (h : x.v < limit) (n : ℕ) : runSteps n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runSteps, show advance x = x by simp [advance,not_le.mpr h], ih]

private theorem finishedAux {k : ℕ} {x : Pair} (h : Valid k x) (n : ℕ)
    (hv : x.v < limit * 2^n) : (runSteps (2*n) x).v < limit := by
  induction n generalizing x with
  | zero => simpa [runSteps] using hv
  | succ n ih =>
    by_cases hc : x.v < limit
    · rwa [idle hc]
    rw [Nat.mul_succ,runSteps,runSteps]
    by_cases hd : (advance x).v < limit
    · rw [show advance (advance x) = advance x by rw [advance,if_neg (not_le.mpr hd)],idle hd]
      exact hd
    apply ih h.advance.advance
    have huv := h.advance.lt
    have hp : 0 < (advance x).v := lt_of_lt_of_le (by decide : 0 < limit) (le_of_not_gt hd)
    have hq := Nat.div_pos huv.le hp
    have he := Nat.div_add_mod (advance x).u (advance x).v
    have hprod : (advance x).v ≤ (advance x).v * ((advance x).u / (advance x).v) := by
      simpa using Nat.mul_le_mul_left (advance x).v hq
    have hm := Nat.mod_lt (advance x).u hp
    have hu : (advance x).u = x.v := by simp [advance,le_of_not_gt hc]
    rw [show (advance (advance x)).v = (advance x).u % (advance x).v by
      rw [advance,if_pos (le_of_not_gt hd)]]
    rw [pow_succ,←mul_assoc] at hv
    omega

@[irreducible] def result (k : ℕ) := runSteps 250 (initial k)

theorem result_valid (k : ℕ) : Valid k (result k) := by
  unfold result
  exact (initial_valid k).runSteps 250

theorem result_small (k : ℕ) : (result k).v < limit := by
  unfold result
  exact finishedAux (initial_valid k) 125 ((initial_valid k).lt.trans (by change order < limit * 2^125; decide))

def numerator (k : ℕ) (x : Pair) := k * x.b + (if x.neg then x.v else 0)
def quotient (k : ℕ) (x : Pair) := numerator k x / order
def sign (x : Pair) : ℕ := if x.neg then 1 else 0

theorem quotient_lt (k : ℕ) (hk : k < 2^251) : quotient k (result k) < 2^127 := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < order)).mpr
  have hb := (result_valid k).small
  have hv := result_small k
  have hg := Nat.mul_lt_mul'' hk hb
  unfold numerator
  norm_num [limit,order] at hv hg ⊢
  split <;> omega

theorem result_eq (k : ℕ) :
    k * (result k).b + (result k).v * sign (result k) =
    order * quotient k (result k) + (result k).v * (1 - sign (result k)) := by
  obtain ⟨A,B,h⟩ := (result_valid k).rel
  have hv : (result k).v < order := (result_valid k).lt.trans_le (result_valid k).bound
  have hp : 0 < order := by decide
  cases e : (result k).neg <;> simp [e,sign,quotient,numerator] at h ⊢
  · rw [h.2, Nat.mul_add_div hp, Nat.div_eq_of_lt hv, Nat.add_zero]
  · rw [add_comm _ (result k).v,h.2, Nat.mul_div_cancel_left _ hp]

end Solution.BabyJubJubScalarMulGF2.Short
