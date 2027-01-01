import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.QuotientRowsSemantics

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

/-- Signed polarities reconstruct one coefficient of the quotient approximation. -/
theorem digit_polarity (i h width : Nat) (v : Nat) (js : Nat × Int)
    (hs : js.2 = 1 ∨ js.2 = -1)
    (hw : i + js.1 < h + width) :
    ((if h ≤ i + js.1 ∧ i + js.1 < h + width ∧ ((js.2 > 0) == true) then
        2^(i+js.1-h)*v else 0 : Nat) : Int) -
    ((if h ≤ i + js.1 ∧ i + js.1 < h + width ∧ ((js.2 > 0) == false) then
        2^(i+js.1-h)*v else 0 : Nat) : Int) =
    (if h ≤ i+js.1 then js.2 * (2 : Int)^(i+js.1-h) else 0) * v := by
  rcases js with ⟨j,s⟩
  simp only [Prod.fst, Prod.snd] at *
  rcases hs with hs | hs <;> subst s <;> by_cases hc : h ≤ i+j <;>
    simp [hc, hw, Nat.cast_mul, Nat.cast_pow]

private theorem digit_list_polarity (i h width v : Nat) (ds : List (Nat × Int))
    (hs : ∀ js ∈ ds, js.2 = 1 ∨ js.2 = -1)
    (hw : ∀ js ∈ ds, i + js.1 < h + width) :
    (((ds.map fun (j,s) => if h ≤ i+j ∧ i+j < h+width ∧ ((s > 0) == true)
      then 2^(i+j-h)*v else 0).sum : Nat) : Int) -
    (((ds.map fun (j,s) => if h ≤ i+j ∧ i+j < h+width ∧ ((s > 0) == false)
      then 2^(i+j-h)*v else 0).sum : Nat) : Int) =
    ((ds.map fun (j,s) => if h ≤ i+j then s*(2:Int)^(i+j-h) else 0).sum) * v := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha := digit_polarity i h width v a (hs a (by simp)) (hw a (by simp))
    have ht := ih (fun x hx => hs x (by simp [hx])) (fun x hx => hw x (by simp [hx]))
    rcases a with ⟨j,s⟩
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at *
    nlinarith

theorem intRangeSum (n : Nat) (f : Nat → Int) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- The actual positive and negative wires implement the signed-digit
    approximation, provided no digit is truncated at the upper boundary. -/
theorem quotientBuckets_signed (env : Environment K) (bits : List Wire)
    (h d width : Nat)
    (hs : ∀ js ∈ certDigits h d, js.2 = 1 ∨ js.2 = -1)
    (hw : ∀ i < bits.length, ∀ js ∈ certDigits h d, i + js.1 < h + width) :
    (bucketValue env (quotientBuckets bits h d width true) : Int) -
      (bucketValue env (quotientBuckets bits h d width false) : Int) =
    ((List.range bits.length).map fun i =>
      (((certDigits h d).map fun (j,s) =>
        if h ≤ i+j then s*(2:Int)^(i+j-h) else 0).sum) *
        (((bits.getD i 0).eval env).val : Int)).sum := by
  rw [quotientBuckets_diagonal, quotientBuckets_diagonal]
  simp only [Nat.cast_sum]
  rw [← Finset.sum_sub_distrib, intRangeSum]
  apply Finset.sum_congr rfl
  intro i hi
  exact digit_list_polarity i h width _ _ hs (hw i (Finset.mem_range.mp hi))

/-- Connect the emitted quotient wires to the independently checked coefficient
    interval. The split and the Boolean input contract remain explicit. -/
theorem quotientBuckets_interval (env : Environment K) (bits : List Wire)
    (h c d width : Nat) (W low k : Int)
    (hlen : bits.length = h+c)
    (hs : ∀ js ∈ certDigits h d, js.2 = 1 ∨ js.2 = -1)
    (hw : ∀ i < bits.length, ∀ js ∈ certDigits h d, i + js.1 < h + width)
    (hW : 0 ≤ W) (hlo : 0 ≤ low ∧ low ≤ W)
    (hx : ∀ i < h+c, (((bits.getD i 0).eval env).val : Int) = 0 ∨
      (((bits.getD i 0).eval env).val : Int) = 1)
    (hk : k = W * ((List.range (h+c)).map fun i => (2 : Int)^i *
      (((bits.getD i 0).eval env).val : Int)).sum + low) :
    certLower h c d * W ≤
      W*certT*((bucketValue env (quotientBuckets bits h d width true) : Int) -
        (bucketValue env (quotientBuckets bits h d width false) : Int)) - d*certQ*k ∧
    W*certT*((bucketValue env (quotientBuckets bits h d width true) : Int) -
        (bucketValue env (quotientBuckets bits h d width false) : Int)) - d*certQ*k ≤
      certUpper h c d * W := by
  rw [quotientBuckets_signed env bits h d width hs hw, hlen]
  exact quotient_split_interval h c d _ W low k hW hlo hx hk

/-- Public digit lists for all active variants contain only signs ±1 and have
    a maximum shift of 35. -/
theorem active_digit_certificate :
    (∀ js ∈ certDigits 34 1, (js.2 = 1 ∨ js.2 = -1) ∧ js.1 ≤ 35) ∧
    (∀ js ∈ certDigits 34 2, (js.2 = 1 ∨ js.2 = -1) ∧ js.1 ≤ 35) ∧
    (∀ js ∈ certDigits 33 1, (js.2 = 1 ∨ js.2 = -1) ∧ js.1 ≤ 35) := by
  norm_num [certDigits]

theorem active_digit_window (h d n : Nat)
    (ha : (h = 34 ∧ (d = 1 ∨ d = 2) ∧ n ≤ 37) ∨
      (h = 33 ∧ d = 1 ∧ n ≤ 35)) :
    (∀ js ∈ certDigits h d, js.2 = 1 ∨ js.2 = -1) ∧
    (∀ i < n, ∀ js ∈ certDigits h d, i + js.1 < h + 42) := by
  rcases ha with ⟨rfl, hd, hn⟩ | ⟨rfl, rfl, hn⟩
  · rcases hd with rfl | rfl
    · constructor
      · exact fun js hj => (active_digit_certificate.1 js hj).1
      · intro i hi js hj
        have hm := (active_digit_certificate.1 js hj).2
        omega
    · constructor
      · exact fun js hj => (active_digit_certificate.2.1 js hj).1
      · intro i hi js hj
        have hm := (active_digit_certificate.2.1 js hj).2
        omega
  · constructor
    · exact fun js hj => (active_digit_certificate.2.2 js hj).1
    · intro i hi js hj
      have hm := (active_digit_certificate.2.2 js hj).2
      omega

/-- Concrete 42-column layouts need no extra Boolean or truncation checks. -/
theorem active_quotientBuckets_interval (env : Environment K) (bits : List Wire)
    (h c d : Nat) (W low k : Int)
    (hlen : bits.length = h+c)
    (ha : (h = 34 ∧ (d = 1 ∨ d = 2) ∧ bits.length ≤ 37) ∨
      (h = 33 ∧ d = 1 ∧ bits.length ≤ 35))
    (hW : 0 ≤ W) (hlo : 0 ≤ low ∧ low ≤ W)
    (hk : k = W * ((List.range (h+c)).map fun i => (2 : Int)^i *
      (((bits.getD i 0).eval env).val : Int)).sum + low) :
    certLower h c d * W ≤
      W*certT*((bucketValue env (quotientBuckets bits h d 42 true) : Int) -
        (bucketValue env (quotientBuckets bits h d 42 false) : Int)) - d*certQ*k ∧
    W*certT*((bucketValue env (quotientBuckets bits h d 42 true) : Int) -
        (bucketValue env (quotientBuckets bits h d 42 false) : Int)) - d*certQ*k ≤
      certUpper h c d * W := by
  have hd := active_digit_window h d bits.length ha
  apply quotientBuckets_interval env bits h c d 42 W low k hlen hd.1 hd.2 hW hlo
  · intro i hi
    have hv := f2_val_lt ((bits.getD i 0).eval env)
    have hv' : ((bits.getD i 0).eval env).val = 0 ∨
        ((bits.getD i 0).eval env).val = 1 := by omega
    rcases hv' with hv' | hv'
    · exact Or.inl (by exact_mod_cast hv')
    · exact Or.inr (by exact_mod_cast hv')
  · exact hk

end GF2BatchTileTree.HighWindow
