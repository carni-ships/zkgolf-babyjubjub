import Challenge.Specs.BabyJubJub
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Solution.BabyJubJubScalarMulGF2.OrderPrime

/-!
A cardinality proof of the scalar period on the whole BabyJubJub curve.
The imported trace provides a nonidentity point killed by the prime order.
A separate order-eight point supplies the entire remaining cofactor. If a point
were not killed by the product, the subgroup and its translate would together
require more than two points per field abscissa.
-/

namespace Solution.BabyJubJubScalarMulGF2.Short

open Specs.BabyJubJub
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve

private theorem mul_zero_point (k : ℕ) : smul k zero = zero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [smul, ih, zero_add]

private theorem scalar_comm {P : Point} (hP : OnCurve P) (m n : ℕ) :
    smul m (smul n P) = smul n (smul m P) := by
  rw [← smul_mul hP, Nat.mul_comm m n, smul_mul hP]

private theorem cancel_tail {P Q R : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (hR : OnCurve R) (h : add P R = add Q R) : P = Q := by
  have e := congrArg (fun S => add S (edNeg R)) h
  rwa [add_assoc hP hR (edNeg_onCurve hR), add_assoc hQ hR (edNeg_onCurve hR),
       add_edNeg hR, add_zero, add_zero] at e

private theorem killed_gcd {P : Point} (hP : OnCurve P) (m n : ℕ)
    (hm : smul m P = zero) (hn : smul n P = zero) : smul (m.gcd n) P = zero := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simpa only [Nat.gcd_zero_left] using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hm
    have e : smul (n % m + m * (n / m)) P = zero := by rw [Nat.mod_add_div, hn]
    rwa [smul_add hP, Nat.mul_comm m, smul_mul hP, hm, mul_zero_point, add_zero] at e

private theorem injective_multiples {P : Point} (hP : OnCurve P) (n : ℕ)
    (h : ∀ k, 0 < k → k < n → smul k P ≠ zero) :
    Function.Injective (fun i : Fin n => smul i.val P) := by
  have aux : ∀ i j : Fin n, i.val < j.val → smul i.val P ≠ smul j.val P := by
    intro i j hij heq
    apply h (j.val - i.val) (by omega) (by omega)
    apply cancel_tail (smul_onCurve hP _) zero_onCurve (smul_onCurve hP i.val)
    rw [← smul_add hP, Nat.sub_add_cancel hij.le, zero_add, heq]
  intro i j heq
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact (aux i j hij heq).elim
  · exact Fin.ext hij
  · exact (aux j i hij heq.symm).elim

private theorem prime_multiples (hp : Nat.Prime order) :
    Function.Injective (fun i : Fin order => smul i.val G_half) := by
  apply injective_multiples G_half_onCurve
  intro k hk hlt he
  have h := killed_gcd G_half_onCurve order k smul_l_G_half he
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt)
  rw [cop.gcd_eq_one] at h
  have hne : G_half ≠ zero := by unfold G_half G_half_xNat G_half_yNat zero; decide
  exact hne (by simpa only [smul, zero_add] using h)

/-- One of the halves of the order-four point on the Edwards curve. -/
private def eighth : Point :=
  ⟨17545522957889784193459637215142187266023652151580582754000402781682644312291,
   17061719626832259898845741003733890968968767993363194771977168648564009544074⟩

private theorem eighth_on : OnCurve eighth := by
  unfold OnCurve eighth a d
  decide

private theorem eighth_two : smul 2 eighth = P4 := by
  simp only [smul, zero_add]
  rw [add_eq_iff eighth_on eighth_on]
  unfold eighth P4 x4 x4Nat a d
  decide

private theorem eighth_period : smul 8 eighth = zero := by
  rw [show (8 : ℕ) = 4 * 2 by rfl, smul_mul eighth_on, eighth_two, smul_4_P4]

private theorem eighth_prime : smul order eighth = eighth := by
  have e : order = order / 8 * 8 + 1 := by decide
  conv_lhs => rw [e]
  rw [smul_add eighth_on, smul_mul eighth_on, eighth_period, mul_zero_point, zero_add]
  simp only [smul, zero_add]

private theorem eighth_multiples :
    Function.Injective (fun i : Fin 8 => smul i.val eighth) := by
  apply injective_multiples eighth_on
  intro k hk hlt he
  have h := killed_gcd eighth_on k 8 he eighth_period
  have hd : k.gcd 8 ∣ 4 := by
    interval_cases k <;> decide
  obtain ⟨t, ht⟩ := hd
  have h4 : smul 4 eighth = zero := by
    rw [ht, Nat.mul_comm, smul_mul eighth_on, h, mul_zero_point]
  rw [show (4 : ℕ) = 2 + 2 by rfl, smul_add eighth_on, eighth_two, add_P4_P4] at h4
  exact (by unfold zero; decide : (⟨0, -1⟩ : Point) ≠ zero) h4

private abbrev Index := Fin order × Fin 8

private def table (i : Index) : Point := add (smul i.1.val G_half) (smul i.2.val eighth)

private theorem table_on (i : Index) : OnCurve (table i) :=
  add_onCurve (smul_onCurve G_half_onCurve _) (smul_onCurve eighth_on _)

private theorem table_projection (i : Index) : smul order (table i) = smul i.2.val eighth := by
  have h : smul order G_half = zero := smul_l_G_half
  unfold table
  rw [smul_add_point (smul_onCurve G_half_onCurve _) (smul_onCurve eighth_on _),
      scalar_comm G_half_onCurve order, scalar_comm eighth_on order,
      h, eighth_prime, mul_zero_point, zero_add]

private theorem table_period (i : Index) : smul (8 * order) (table i) = zero := by
  rw [smul_mul (table_on i), table_projection, scalar_comm eighth_on 8, eighth_period,
    mul_zero_point]

private theorem table_inj (hp : Nat.Prime order) : Function.Injective table := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  have e := congrArg (smul order) he
  rw [table_projection, table_projection] at e
  have hj : j = j' := eighth_multiples e
  subst j'
  have hi : i = i' := prime_multiples hp (cancel_tail (smul_onCurve G_half_onCurve i.val)
    (smul_onCurve G_half_onCurve i'.val) (smul_onCurve eighth_on j.val) he)
  rw [hi]

/-- At a fixed abscissa the Edwards equation fixes the square of the ordinate. -/
private theorem same_square {x y z : Fq} (hy : OnCurve ⟨x,y⟩) (hz : OnCurve ⟨x,z⟩) :
    y ^ 2 = z ^ 2 := by
  change a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 at hy
  change a * x ^ 2 + z ^ 2 = 1 + d * x ^ 2 * z ^ 2 at hz
  have hn : 1 - d * x ^ 2 ≠ 0 := by
    intro he
    have hd := (sub_eq_zero.mp he).symm
    rw [hd, one_mul] at hy
    have ha : a * x ^ 2 = 1 := add_right_cancel hy
    have h : (a - d) * x ^ 2 = 0 := by rw [sub_mul, ha, hd, sub_self]
    have had : a ≠ d := by decide
    have h0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr had)
    rw [h0, mul_zero] at hd
    exact zero_ne_one hd
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (1 - d * x ^ 2) * (y ^ 2 - z ^ 2) = 0 by
    linear_combination hy - hz)).resolve_left hn

private def compress (P : Point) : Fq × Bool := (P.x, decide (P.y.val ≤ (-P.y).val))

private theorem compress_inj {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q)
    (he : compress P = compress Q) : P = Q := by
  obtain ⟨x,y⟩ := P
  obtain ⟨u,z⟩ := Q
  simp only [compress, Prod.mk.injEq] at he
  obtain ⟨rfl, hs⟩ := he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (same_square hP hQ) with h | h
  · rw [h]
  · subst y
    rw [neg_neg] at hs
    have e : (-z).val = z.val := by
      by_cases h1 : (-z).val ≤ z.val <;> by_cases h2 : z.val ≤ (-z).val <;>
        simp [h1,h2] at hs <;> omega
    rw [ZMod.val_injective q e]

private def shift (P : Point) (b : Bool) : Point := if b then P else zero

private theorem shift_on {P : Point} (hP : OnCurve P) (b : Bool) : OnCurve (shift P b) := by
  cases b
  · exact zero_onCurve
  · exact hP

private theorem shift_inj {P : Point} (hne : P ≠ zero) : Function.Injective (shift P) := by
  intro b b' he
  cases b <;> cases b'
  · rfl
  · exact (hne he.symm).elim
  · exact (hne he).elim
  · rfl

private theorem scalar_shift (P : Point) (k : ℕ) (b : Bool) :
    smul k (shift P b) = shift (smul k P) b := by
  cases b
  · exact mul_zero_point _
  · rfl

private def twoTables (P : Point) (j : Index × Bool) : Point :=
  add (table j.1) (shift P j.2)

private theorem twoTables_on {P : Point} (hP : OnCurve P) (j : Index × Bool) :
    OnCurve (twoTables P j) := add_onCurve (table_on j.1) (shift_on hP j.2)

private theorem twoTables_proj {P : Point} (hP : OnCurve P) (j : Index × Bool) :
    smul (8 * order) (twoTables P j) = shift (smul (8 * order) P) j.2 := by
  rw [twoTables, smul_add_point (table_on _) (shift_on hP _), table_period, zero_add]
  exact scalar_shift P _ _

private theorem twoTables_inj (hp : Nat.Prime order) {P : Point} (hP : OnCurve P)
    (hne : smul (8 * order) P ≠ zero) : Function.Injective (twoTables P) := by
  rintro ⟨i,b⟩ ⟨i',b'⟩ he
  have e := congrArg (smul (8 * order)) he
  rw [twoTables_proj hP, twoTables_proj hP] at e
  have hb : b = b' := shift_inj hne e
  subst b'
  have hi := table_inj hp (cancel_tail (table_on i) (table_on i') (shift_on hP b) he)
  rw [hi]

private theorem table_card {n m : ℕ} [NeZero m]
    {f : (Fin n × Fin 8) × Bool → ZMod m × Bool} (hf : Function.Injective f) :
    n * 8 * 2 ≤ m * 2 := by
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card] using
    Fintype.card_le_of_injective f hf

/-- Every point on BabyJubJub is killed by eight times the prime subgroup order. -/
theorem smul_curve_order {P : Point} (hP : OnCurve P) :
    smul (8 * order) P = zero := by
  by_contra hne
  have hinj : Function.Injective (fun j => compress (twoTables P j)) := by
    intro j k e
    apply twoTables_inj order_prime hP hne
    exact compress_inj (twoTables_on hP j) (twoTables_on hP k) e
  exact (by decide : ¬order * 8 * 2 ≤ q * 2) (table_card hinj)

end Solution.BabyJubJubScalarMulGF2.Short
