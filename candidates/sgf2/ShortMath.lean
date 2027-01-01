import Challenge.Specs.BabyJubJub
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar

namespace Solution.BabyJubJubScalarMulGF2.Short

open Specs.BabyJubJub
open GroupLaw MontCurve

/- A scalar certificate describes k = 8K + t. The second input to the
   simultaneous multiplication is the claimed intermediate point Q.
   Clearing the cofactor on both sides allows Q to differ from [K]P by
   arbitrary 8-torsion without affecting the returned point. -/

def signedBase (s : ℕ) (P : Point) : Point := if s = 1 then P else edNeg P

def joint (P Q : Point) (n d : ℕ) : Point := add (smul n P) (smul d Q)

theorem signedBase_on {P : Point} (hP : OnCurve P) (s : ℕ) : OnCurve (signedBase s P) := by
  unfold signedBase
  split
  · exact hP
  · exact edNeg_onCurve hP

theorem joint_on {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (n d : ℕ) :
    OnCurve (joint P Q n d) :=
  add_onCurve (smul_onCurve hP n) (smul_onCurve hQ d)

theorem joint_add {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (n d a b : ℕ) :
    add (joint P Q n d) (joint P Q a b) = joint P Q (n+a) (d+b) := by
  have hn := smul_onCurve hP n
  have hd := smul_onCurve hQ d
  have ha := smul_onCurve hP a
  have hb := smul_onCurve hQ b
  unfold joint
  rw [smul_add hP n a, smul_add hQ d b, add_assoc hn hd (add_onCurve ha hb),
    ← add_assoc hd ha hb, GroupLaw.add_comm (smul d Q), add_assoc ha hd hb,
    ← add_assoc hn ha (add_onCurve hd hb)]

theorem joint_double {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (n d : ℕ) :
    add (joint P Q n d) (joint P Q n d) = joint P Q (2*n) (2*d) := by
  rw [joint_add hP hQ, two_mul, two_mul]

theorem double_point {P : Point} (hP : OnCurve P) (k : ℕ) :
    add (smul k P) (smul k P) = smul (2*k) P := by
  rw [← smul_add hP, two_mul]

theorem smul_one (P : Point) : smul 1 P = P := by rw [smul, smul, GroupLaw.zero_add]

private theorem all_zero (n : ℕ) : smul n zero = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smul, GroupLaw.add_zero, ih]

private theorem kill_multiple {P : Point} (hP : OnCurve P)
    (h : smul (8*order) P = zero) (k : ℕ) : smul (8*(order*k)) P = zero := by
  rw [← Nat.mul_assoc, Nat.mul_comm (8*order), smul_mul hP, h, all_zero]

private theorem cancel_point {P Q R : Point} (hP : OnCurve P) (hQ : OnCurve Q) (hR : OnCurve R)
    (heq : add P Q = add P R) : Q = R := by
  have h := congrArg (add (edNeg P)) heq
  rwa [← add_assoc (edNeg_onCurve hP) hP hQ, ← add_assoc (edNeg_onCurve hP) hP hR,
    GroupLaw.add_comm (edNeg P), add_edNeg hP, GroupLaw.zero_add, GroupLaw.zero_add] at h

private theorem inverse_nat {r d : ℕ} (hr : Nat.Prime r) (hd : 0 < d) (hl : d < r) :
    ∃ i c : ℕ, i*d = 1 + r*c := by
  let : Fact (Nat.Prime r) := ⟨hr⟩
  have hdv : (d : ZMod r).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hl]
  have hn : (d : ZMod r) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at hdv
    omega
  let i := (d : ZMod r)⁻¹.val
  have hi : i*d % r = 1 := by
    have hm := congrArg ZMod.val (inv_mul_cancel₀ hn)
    rwa [ZMod.val_mul, hdv, ZMod.val_one] at hm
  exact ⟨i, i*d/r, by rw [← hi, Nat.mod_add_div]⟩

private theorem undo {P : Point} (hP : OnCurve P) (h : smul (8*order) P = zero)
    {i d c : ℕ} (hi : i*d = 1 + order*c) :
    smul i (smul 8 (smul d P)) = smul 8 P := by
  rw [← smul_mul hP, ← smul_mul hP, show i*(8*d) = 8*(i*d) by ring, hi,
    Nat.mul_add, Nat.mul_one, smul_add hP, kill_multiple hP h c, GroupLaw.add_zero]

theorem reference_zero {P : Point} (hP : OnCurve P)
    (h : smul (8*order) P = zero) {k n d c s : ℕ} (hs : s < 2)
    (he : k*d + n*s = order*c + n*(1-s)) :
    smul 8 (joint (signedBase s P) (smul k P) n d) = zero := by
  unfold joint
  rw [smul_add_point (smul_onCurve (signedBase_on hP s) _) (smul_onCurve (smul_onCurve hP k) _),
      ← smul_mul hP d k, Nat.mul_comm d k]
  rcases show s = 0 ∨ s = 1 by omega with rfl | rfl
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_one] at he
    rw [show signedBase 0 P = edNeg P from rfl, smul_edNeg hP, he,
      smul_add hP (order*c) n, smul_add_point (smul_onCurve hP _) (smul_onCurve hP _),
      ← smul_mul hP 8 (order*c), kill_multiple hP h c, GroupLaw.zero_add,
      smul_edNeg (smul_onCurve hP n), GroupLaw.add_comm, add_edNeg (smul_onCurve (smul_onCurve hP _) _)]
  · simp only [Nat.mul_one, Nat.sub_self, Nat.mul_zero, Nat.add_zero] at he
    rw [show signedBase 1 P = P from rfl, ← smul_add_point (smul_onCurve hP _) (smul_onCurve hP _),
      GroupLaw.add_comm, ← smul_add hP, he, ← smul_mul hP, kill_multiple hP h c]

theorem recover (hp : Nat.Prime order)
    (ann : ∀ {T : Point}, OnCurve T → smul (8*order) T = zero)
    {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    {k n d c s : ℕ} (hs : s < 2) (hd : 0 < d) (hl : d < 2^126)
    (he : k*d + n*s = order*c + n*(1-s))
    (hz : smul 8 (joint (signedBase s P) Q n d) = zero) :
    smul 8 Q = smul 8 (smul k P) := by
  have href := reference_zero hP (ann hP) hs he
  have ha := smul_onCurve (signedBase_on hP s) n
  have hb := smul_onCurve hQ d
  have hc := smul_onCurve (smul_onCurve hP k) d
  unfold joint at hz href
  rw [smul_add_point ha hb] at hz
  rw [smul_add_point ha hc] at href
  have heq := cancel_point (smul_onCurve ha 8) (smul_onCurve hb 8) (smul_onCurve hc 8)
    (hz.trans href.symm)
  obtain ⟨i,u,hi⟩ := inverse_nat hp hd (lt_trans hl (by decide))
  have hh := congrArg (smul i) heq
  rwa [undo hQ (ann hQ) hi, undo (smul_onCurve hP k) (ann (smul_onCurve hP k)) hi] at hh

theorem finish {P Q : Point} (hP : OnCurve P) (k : ℕ)
    (hq : smul 8 Q = smul 8 (smul (k/8) P)) :
    add (smul 8 Q) (smul (k%8) P) = smul k P := by
  rw [hq, ← smul_mul hP, ← smul_add hP, Nat.add_comm, Nat.mod_add_div]

end Solution.BabyJubJubScalarMulGF2.Short
