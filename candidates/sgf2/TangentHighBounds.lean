import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.DiagonalSemantics
import Solution.BabyJubJubScalarMulGF2.FiniteRectangle
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.OperandSplit
import Solution.BabyJubJubScalarMulGF2.SharpTail
import Solution.BabyJubJubScalarMulGF2.SquareShape

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem highCoeffA34_34 (i : ℕ) (hi : i < 34) :
    highCoeffA 34 34 i + 1 = 2^i := by
  have h := highCoeffA34 i (Finset.mem_range.mpr hi)
  unfold highCoeffA at h ⊢
  rw [show (35:ℕ)=34+1 by decide, List.range_succ] at h
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, add_zero] at h
  have hterm : (if 34 ≤ i + 34 then 2 ^ (i + 34 - 34) else 0) = 2^i := by
    have hle : 34 ≤ i + 34 := by omega
    simp [hle, Nat.add_sub_cancel]
  rw [hterm] at h
  omega

theorem highCoeffB34_34 (j : ℕ) (hj : j < 34) :
    highCoeffB 34 34 j + 1 = 2^j := by
  exact highCoeffB34 j (Finset.mem_range.mpr (lt_trans hj (by decide)))

attribute [local irreducible] highCoeffA highCoeffB

theorem highLinear34_34 (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
      if 34 ≤ i+j then (2:ℤ)^(i+j-34) * (a i+b j) else 0) +
      (∑ i ∈ Finset.range 34, a i) + (∑ j ∈ Finset.range 34, b j) =
    (∑ i ∈ Finset.range 34, (2:ℤ)^i * a i) +
      (∑ j ∈ Finset.range 34, (2:ℤ)^j * b j) := by
  rw [highLinear_separate]
  calc
    _ = (∑ i ∈ Finset.range 34, ((highCoeffA 34 34 i : ℤ)+1)*a i) +
        (∑ j ∈ Finset.range 34, ((highCoeffB 34 34 j : ℤ)+1)*b j) := by
          simp only [add_mul, one_mul, Finset.sum_add_distrib]; abel
    _ = _ := by
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hc : (highCoeffA 34 34 i : ℤ)+1 = (2:ℤ)^i := by
          exact_mod_cast highCoeffA34_34 i (Finset.mem_range.mp hi)
        rw [hc]
      · apply Finset.sum_congr rfl
        intro j hj
        have hc : (highCoeffB 34 34 j : ℤ)+1 = (2:ℤ)^j := by
          exact_mod_cast highCoeffB34_34 j (Finset.mem_range.mp hj)
        rw [hc]

theorem lowCoeffA34_34 (i : ℕ) (hi : i < 34) :
    lowCoeffA 34 34 i + 2^i = 2^34 := by
  have h := lowCoeffB34 i (Finset.mem_range.mpr (lt_trans hi (by decide)))
  have hA : lowCoeffA 34 34 i = ∑ j ∈ Finset.range 34,
      (if i + j < 34 then 2 ^ (i + j) else 0) := by
    unfold lowCoeffA
    exact listRangeSum 34 (fun j => if i + j < 34 then 2 ^ (i + j) else 0)
  have hB : lowCoeffB 34 34 i = ∑ j ∈ Finset.range 34,
      (if j + i < 34 then 2 ^ (j + i) else 0) := by
    unfold lowCoeffB
    exact listRangeSum 34 (fun j => if j + i < 34 then 2 ^ (j + i) else 0)
  rw [hB] at h
  rw [hA]
  have heq : (∑ j ∈ Finset.range 34, (if i + j < 34 then 2 ^ (i + j) else 0)) =
      ∑ j ∈ Finset.range 34, (if j + i < 34 then 2 ^ (j + i) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.add_comm i j]
  rw [heq]
  exact h

theorem lowLinear34_34 (a b : ℕ → ℤ) :
    (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
      if i+j < 34 then (2:ℤ)^(i+j) * (a i+b j) else 0) +
      (∑ i ∈ Finset.range 34, (2:ℤ)^i * a i) +
      (∑ j ∈ Finset.range 34, (2:ℤ)^j * b j) =
    (2:ℤ)^34 * ((∑ i ∈ Finset.range 34, a i) + (∑ j ∈ Finset.range 34, b j)) := by
  rw [lowLinear_separate, mul_add]
  have hA : (∑ i ∈ Finset.range 34, (lowCoeffA 34 34 i : ℤ) * a i) +
      (∑ i ∈ Finset.range 34, (2:ℤ)^i * a i) =
      (2:ℤ)^34 * (∑ i ∈ Finset.range 34, a i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hc : (lowCoeffA 34 34 i : ℤ)+(2:ℤ)^i = (2:ℤ)^34 := by
      exact_mod_cast lowCoeffA34_34 i (Finset.mem_range.mp hi)
    rw [← add_mul, hc]
  have hB : (∑ j ∈ Finset.range 34, (lowCoeffB 34 34 j : ℤ) * b j) +
      (∑ j ∈ Finset.range 34, (2:ℤ)^j * b j) =
      (2:ℤ)^34 * (∑ j ∈ Finset.range 34, b j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hc : (lowCoeffB 34 34 j : ℤ)+(2:ℤ)^j = (2:ℤ)^34 := by
      exact_mod_cast lowCoeffB34 j (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hj) (by decide)))
    rw [← add_mul, hc]
  linarith

private theorem stripUpper34 (n m h width : ℕ) (f : ℕ → ℕ → ℕ)
    (bound : n + m ≤ h + width + 1) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
      if h ≤ i+j ∧ i+j < h+width then f i j else 0) =
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
      if h ≤ i+j then f i j else 0 := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hi hj
  have hu : i+j < h+width := by omega
  simp only [hu, and_true]


theorem actualRectangle34_34 (env : Environment K) (a b : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) :
    (bucketValue env (rectangleBuckets a b 34 0 42) : ℤ) +
      2 * (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
        if 34 ≤ i+j then (2:ℤ)^(i+j-34) *
          (((a.getD i 0).eval env).val : ℤ) * (((b.getD j 0).eval env).val : ℤ)
        else 0) +
      (∑ i ∈ Finset.range 34, (((a.getD i 0).eval env).val : ℤ)) +
      (∑ j ∈ Finset.range 34, (((b.getD j 0).eval env).val : ℤ)) =
    (∑ i ∈ Finset.range 34, (2:ℤ)^i * (((a.getD i 0).eval env).val : ℤ)) +
      (∑ j ∈ Finset.range 34, (2:ℤ)^j * (((b.getD j 0).eval env).val : ℤ)) := by
  have hp := rectangleBuckets_polarization env a b 34 0 42
  rw [ha,hb] at hp
  have h1 := stripUpper34 34 34 34 42
    (fun i j => 2^(i+j-34) * ((a.getD i 0).eval env).val * ((b.getD j 0).eval env).val) (by omega)
  have h2 := stripUpper34 34 34 34 42
    (fun i j => 2^(i+j-34) * (((a.getD i 0).eval env).val + ((b.getD j 0).eval env).val)) (by omega)
  simp only [Nat.add_zero] at hp
  rw [h1, h2] at hp
  have hpz : (bucketValue env (rectangleBuckets a b 34 0 42) : ℤ) +
      2 * (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
        if 34 ≤ i+j then (2:ℤ)^(i+j-34) *
          (((a.getD i 0).eval env).val : ℤ) * (((b.getD j 0).eval env).val : ℤ) else 0) =
      ∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
        if 34 ≤ i+j then (2:ℤ)^(i+j-34) *
          ((((a.getD i 0).eval env).val : ℤ) + (((b.getD j 0).eval env).val : ℤ)) else 0 := by
    exact_mod_cast hp
  have hl := highLinear34_34 (fun i => (((a.getD i 0).eval env).val : ℤ))
    (fun j => (((b.getD j 0).eval env).val : ℤ))
  rw [← hpz] at hl
  exact hl


private theorem bitBound34 (env : Environment K) (a : Wire) :
    0 ≤ ((a.eval env).val : ℤ) ∧ ((a.eval env).val : ℤ) ≤ 1 := by
  constructor
  · positivity
  · have h : (a.eval env).val ≤ 1 := by
      rcases f2_cases (a.eval env) with h | h <;> rw [h] <;> decide
    exact_mod_cast h

theorem lowTail34_double_le_linear (env : Environment K) (a b : List Wire) :
    2 * (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
      if i+j < 34 then (2:ℤ)^(i+j) * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) else 0) ≤
    ∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
      if i+j < 34 then (2:ℤ)^(i+j) *
        ((((a.getD i 0).eval env).val : ℤ) + (((b.getD j 0).eval env).val : ℤ)) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : i+j < 34
  · simp only [h, if_true]
    have ha := bitBound34 env (a.getD i 0)
    have hb := bitBound34 env (b.getD j 0)
    have hp : 2 * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) ≤
        (((a.getD i 0).eval env).val : ℤ) + (((b.getD j 0).eval env).val : ℤ) := by
      nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr hb.2), mul_nonneg hb.1 (sub_nonneg.mpr ha.2)]
    have hw : (0:ℤ) ≤ 2^(i+j) := by positivity
    nlinarith [mul_nonneg hw (sub_nonneg.mpr hp)]
  · simp [h]

theorem antiDiagonal34_le_low (env : Environment K) (a b : List Wire) :
    (2:ℤ)^33 * (∑ i ∈ Finset.range 34,
      (((a.getD i 0).eval env).val : ℤ) * (((b.getD (33-i) 0).eval env).val : ℤ)) ≤
    ∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
      if i+j < 34 then (2:ℤ)^(i+j) * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i < 34 := Finset.mem_range.mp hi
  have hj : 33-i ∈ Finset.range 34 := Finset.mem_range.mpr (by omega)
  have hh : i + (33-i) = 33 := by omega
  have hsingle := Finset.single_le_sum (s := Finset.range 34)
    (f := fun j => if i+j < 34 then (2:ℤ)^(i+j) *
      (((a.getD i 0).eval env).val : ℤ) * (((b.getD j 0).eval env).val : ℤ) else 0)
    (fun j _ => by split <;> positivity) hj
  simpa [hh, mul_assoc] using hsingle

theorem antiDiagonal34_popcount_bound (env : Environment K) (a b : List Wire) :
    (∑ i ∈ Finset.range 34, (((a.getD i 0).eval env).val : ℤ)) +
    (∑ j ∈ Finset.range 34, (((b.getD j 0).eval env).val : ℤ)) -
    (∑ i ∈ Finset.range 34,
      (((a.getD i 0).eval env).val : ℤ) * (((b.getD (33-i) 0).eval env).val : ℤ)) ≤ 34 := by
  have href : (∑ i ∈ Finset.range 34, (((b.getD (33-i) 0).eval env).val : ℤ)) =
      ∑ j ∈ Finset.range 34, (((b.getD j 0).eval env).val : ℤ) := by
    simpa using Finset.sum_range_reflect (fun j => (((b.getD j 0).eval env).val : ℤ)) 34
  have hpair : (∑ i ∈ Finset.range 34,
      ((((a.getD i 0).eval env).val : ℤ) + (((b.getD (33-i) 0).eval env).val : ℤ) -
       (((a.getD i 0).eval env).val : ℤ) * (((b.getD (33-i) 0).eval env).val : ℤ))) ≤ 34 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range 34, (1:ℤ) := by
        apply Finset.sum_le_sum
        intro i hi
        have ha := bitBound34 env (a.getD i 0)
        have hb := bitBound34 env (b.getD (33-i) 0)
        nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]
      _ = 34 := by simp
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, href] at hpair
  exact hpair

theorem actualRectangle34_34_bound (env : Environment K) (a b : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) :
    let A := ∑ i ∈ Finset.range 34, (2:ℤ)^i * (((a.getD i 0).eval env).val : ℤ)
    let B := ∑ j ∈ Finset.range 34, (2:ℤ)^j * (((b.getD j 0).eval env).val : ℤ)
    let R : ℤ := bucketValue env (rectangleBuckets a b 34 0 42)
    0 ≤ (2:ℤ)^34 * (A + B - R) - 2*A*B ∧
      (2:ℤ)^34 * (A + B - R) - 2*A*B ≤ 34 * (2:ℤ)^34 := by
  dsimp only
  have hr := actualRectangle34_34 env a b ha hb
  have ht := lowTail34_double_le_linear env a b
  have hd := antiDiagonal34_le_low env a b
  have hc := antiDiagonal34_popcount_bound env a b
  have hl := lowLinear34_34 (fun i => (((a.getD i 0).eval env).val : ℤ))
    (fun j => (((b.getD j 0).eval env).val : ℤ))
  have hp := weighted_rectangle_split 34 34 34
    (fun i => (((a.getD i 0).eval env).val : ℤ))
    (fun j => (((b.getD j 0).eval env).val : ℤ))
  have hh : (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
      if 34 ≤ i+j then (2:ℤ)^(i+j) * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) else 0) =
      (2:ℤ)^34 * (∑ i ∈ Finset.range 34, ∑ j ∈ Finset.range 34,
      if 34 ≤ i+j then (2:ℤ)^(i+j-34) * (((a.getD i 0).eval env).val : ℤ) *
        (((b.getD j 0).eval env).val : ℤ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : 34 ≤ i+j
    · simp only [h, if_true]
      have he : 34 + (i+j-34) = i+j := by omega
      conv_lhs => rw [← he, pow_add]
      ring
    · simp [h]
  rw [hh] at hp
  have hA : (0:ℤ) ≤ ∑ i ∈ Finset.range 34, (2:ℤ)^i * (((a.getD i 0).eval env).val : ℤ) := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (pow_nonneg (by norm_num) _) (Int.natCast_nonneg _)
  have hB : (0:ℤ) ≤ ∑ j ∈ Finset.range 34, (2:ℤ)^j * (((b.getD j 0).eval env).val : ℤ) := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (pow_nonneg (by norm_num) _) (Int.natCast_nonneg _)
  norm_num only [show (2:ℤ)^34 = 17179869184 by norm_num,
    show (2:ℤ)^33 = 8589934592 by norm_num] at *
  constructor <;> nlinarith [hr, ht, hd, hc, hl, hp]

theorem triangle34_bound (env : Environment K) (x : List Wire)
    (hx : x.length = 34) :
    let X := ∑ i ∈ Finset.range 34, (2:ℤ)^i * (((x.getD i 0).eval env).val : ℤ)
    let T : ℤ := bucketValue env (triangleBuckets x 34 42)
    0 ≤ (2:ℤ)^34 * (X - T) - X*X ∧
      (2:ℤ)^34 * (X - T) - X*X ≤ 17 * (2:ℤ)^34 := by
  dsimp only
  have hrect := actualRectangle34_34_bound env x x hx hx
  dsimp only at hrect
  have ht : (bucketValue env (rectangleBuckets x x 34 0 42) : ℤ) =
      2 * (bucketValue env (triangleBuckets x 34 42) : ℤ) := by
    exact_mod_cast rectangle_self_is_double_triangle env x 34 42
  rw [ht] at hrect
  have h2 : 0 ≤ 2 * ((2:ℤ)^34 * ((∑ i ∈ Finset.range 34, (2:ℤ)^i * (((x.getD i 0).eval env).val : ℤ)) -
      (bucketValue env (triangleBuckets x 34 42) : ℤ)) -
      (∑ i ∈ Finset.range 34, (2:ℤ)^i * (((x.getD i 0).eval env).val : ℤ)) *
      (∑ i ∈ Finset.range 34, (2:ℤ)^i * (((x.getD i 0).eval env).val : ℤ))) := by
    nlinarith [hrect.1]
  have h3 : 2 * ((2:ℤ)^34 * ((∑ i ∈ Finset.range 34, (2:ℤ)^i * (((x.getD i 0).eval env).val : ℤ)) -
      (bucketValue env (triangleBuckets x 34 42) : ℤ)) -
      (∑ i ∈ Finset.range 34, (2:ℤ)^i * (((x.getD i 0).eval env).val : ℤ)) *
      (∑ i ∈ Finset.range 34, (2:ℤ)^i * (((x.getD i 0).eval env).val : ℤ))) ≤
      34 * (2:ℤ)^34 := by
    nlinarith [hrect.2]
  constructor <;> omega

end GF2BatchTileTree.HighWindow
