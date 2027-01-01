import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.TangentSkipRep

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

/-! ## Two-row Fermat representation of the `slopeD * 3` linear term -/

/-- First row of the two-row representation of `r * (lo - hi)` with `r = 2^(w-1)-1`. -/
def fermCRowA {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) : Word w :=
  let lo := vpop x
  Vector.ofFn fun i : Fin w =>
    if h : i.val < w - 2 then (1 : Wire) + lo[i.val + 1]'(by omega)
    else if h2 : i.val = w - 2 then lo[w - 1]'(by omega)
    else lo[0]'(by omega)

/-- Second row of the two-row representation of `r * (lo - hi)` with `r = 2^(w-1)-1`. -/
def fermCRowB {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) : Word w :=
  let lo := vpop x
  let hi := x[w]'(by omega)
  Vector.ofFn fun i : Fin w =>
    if h0 : i.val = 0 then hi
    else if h1 : i.val < w - 1 then (1 : Wire) + lo[i.val]'(by omega)
    else (1 : Wire) + hi

def fermCTopBits {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) : List Wire :=
  let lo := vpop x
  [(1 : Wire) + lo[0]'(by omega), lo[w - 1]'(by omega)]

def fermCRows {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) : List (Word w) :=
  [fermCRowA hw x, fermCRowB hw x]

def fermCBias (w : ℕ) : ℤ := ((5 * 2 ^ (w - 2) : ℕ) : ℤ) - 2

theorem fermCRows_len {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) :
    (fermCRows hw x).length = 2 := rfl

theorem fermCTopBits_len {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) :
    (fermCTopBits hw x).length = 2 := rfl

private theorem affine_vpop' {w : ℕ} {x : Word (w + 1)} (hx : GF2Core.AffineW x) :
    GF2Core.AffineW (vpop x) := fun i hi => by simpa [vpop] using hx i (by omega)

private theorem reads_vpop' {n w : ℕ} {x : Word (w + 1)} (hx : ReadsW n x) :
    ReadsW n (vpop x) := fun i hi => by simpa [vpop] using hx i (by omega)

theorem affine_fermCRowA {w : ℕ} (hw : 1 ≤ w) {x : Word (w + 1)} (hx : GF2Core.AffineW x) :
    GF2Core.AffineW (fermCRowA hw x) := by
  intro i hi
  simp only [fermCRowA, Vector.getElem_ofFn]
  split_ifs with h h2
  · exact affine_add (affine_const 1) (affine_vpop' hx (i + 1) (by omega))
  · exact affine_vpop' hx (w - 1) (by omega)
  · exact affine_vpop' hx 0 (by omega)

theorem affine_fermCRowB {w : ℕ} (hw : 1 ≤ w) {x : Word (w + 1)} (hx : GF2Core.AffineW x) :
    GF2Core.AffineW (fermCRowB hw x) := by
  intro i hi
  simp only [fermCRowB, Vector.getElem_ofFn]
  split_ifs with h0 h1
  · exact hx w (by omega)
  · exact affine_add (affine_const 1) (affine_vpop' hx i (by omega))
  · exact affine_add (affine_const 1) (hx w (by omega))

theorem affine_fermCRows {w : ℕ} (hw : 1 ≤ w) {x : Word (w + 1)} (hx : GF2Core.AffineW x) :
    ∀ r ∈ fermCRows hw x, GF2Core.AffineW r := by
  intro r hr
  simp only [fermCRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact affine_fermCRowA hw hx
  · exact affine_fermCRowB hw hx

theorem affine_fermCTopBits {w : ℕ} (hw : 1 ≤ w) {x : Word (w + 1)} (hx : GF2Core.AffineW x) :
    ∀ b ∈ fermCTopBits hw x, Affine b := by
  intro b hb
  simp only [fermCTopBits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact affine_add (affine_const 1) (affine_vpop' hx 0 (by omega))
  · exact affine_vpop' hx (w - 1) (by omega)

theorem reads_fermCRowA {n w : ℕ} (hw : 1 ≤ w) {x : Word (w + 1)} (hx : ReadsW n x) :
    ReadsW n (fermCRowA hw x) := by
  intro i hi
  simp only [fermCRowA, Vector.getElem_ofFn]
  split_ifs with h h2
  · exact Reads.add (Reads.const n 1) (reads_vpop' hx (i + 1) (by omega))
  · exact reads_vpop' hx (w - 1) (by omega)
  · exact reads_vpop' hx 0 (by omega)

theorem reads_fermCRowB {n w : ℕ} (hw : 1 ≤ w) {x : Word (w + 1)} (hx : ReadsW n x) :
    ReadsW n (fermCRowB hw x) := by
  intro i hi
  simp only [fermCRowB, Vector.getElem_ofFn]
  split_ifs with h0 h1
  · exact hx w (by omega)
  · exact Reads.add (Reads.const n 1) (reads_vpop' hx i (by omega))
  · exact Reads.add (Reads.const n 1) (hx w (by omega))

theorem reads_fermCRows {n w : ℕ} (hw : 1 ≤ w) {x : Word (w + 1)} (hx : ReadsW n x) :
    ∀ r ∈ fermCRows hw x, ReadsW n r := by
  intro r hr
  simp only [fermCRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact reads_fermCRowA hw hx
  · exact reads_fermCRowB hw hx

theorem reads_fermCTopBits {n w : ℕ} (hw : 1 ≤ w) {x : Word (w + 1)} (hx : ReadsW n x) :
    ∀ b ∈ fermCTopBits hw x, Reads n b := by
  intro b hb
  simp only [fermCTopBits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact Reads.add (Reads.const n 1) (reads_vpop' hx 0 (by omega))
  · exact reads_vpop' hx (w - 1) (by omega)

private theorem geom_sum_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℤ) ^ j = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private def fermCT (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) : ℤ :=
  ∑ j ∈ Finset.range (w - 2),
    (if h : j + 1 < w then (((vpop x)[j + 1]'h).eval env).val else 0) * (2 : ℤ) ^ j

private theorem fermCT_term {env : Environment K} {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1))
    {j : ℕ} (hj : j ∈ Finset.range (w - 2)) :
    (if h : j + 1 < w then (((vpop x)[j + 1]'h).eval env).val else 0) =
      (((vpop x)[j + 1]'(by have := Finset.mem_range.mp hj; omega)).eval env).val := by
  have h : j + 1 < w := by have := Finset.mem_range.mp hj; omega
  rw [dif_pos h]

private theorem wordVal_fermCRowA (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (x : Word (w + 1)) :
    (wordVal env (fermCRowA hw x) : ℤ) =
      ((2 : ℤ) ^ (w - 2) - 1) - fermCT env hw x +
        (2 : ℤ) ^ (w - 2) * (((vpop x)[w - 1]'(by omega)).eval env).val +
        (2 : ℤ) ^ (w - 1) * (((vpop x)[0]'(by omega)).eval env).val := by
  let f : ℕ → ℤ := fun j => (((fermCRowA hw x)[j]?.getD 0 |> Expression.eval env).val) * (2 : ℤ) ^ j
  have hval : (wordVal env (fermCRowA hw x) : ℤ) = ∑ j ∈ Finset.range w, f j := by
    rw [wordVal_eq_sum]
    push_cast
    rfl
  rw [hval]
  have hsplit : ∑ j ∈ Finset.range w, f j =
      ∑ j ∈ Finset.range (w - 2), f j + ∑ j ∈ Finset.range 2, f ((w - 2) + j) := by
    rw [← Finset.sum_range_add, show w - 2 + 2 = w by omega]
  rw [hsplit]
  have hfirst : ∑ j ∈ Finset.range (w - 2), f j =
      ((2 : ℤ) ^ (w - 2) - 1) - fermCT env hw x := by
    let g : ℕ → ℤ := fun j =>
      ((1 - (if h : j + 1 < w then (((vpop x)[j + 1]'h).eval env).val else 0) : ℕ) : ℤ) * (2 : ℤ) ^ j
    have hfg : ∑ j ∈ Finset.range (w - 2), f j = ∑ j ∈ Finset.range (w - 2), g j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hjlt : j + 1 < w := by omega
      have hlt : j < w := by omega
      have hrow : (fermCRowA hw x)[j] = (1 : Wire) + (vpop x)[j + 1]'(by omega) := by
        simp only [fermCRowA, Vector.getElem_ofFn]
        rw [dif_pos (by omega)]
      simp only [f, g, Vector.getElem?_eq_getElem hlt, Option.getD_some, hrow, dif_pos hjlt]
      simp [Expression.eval, f2_not_val]
    rw [hfg]
    have hsub : ∑ j ∈ Finset.range (w - 2), g j =
        ∑ j ∈ Finset.range (w - 2), (2 : ℤ) ^ j -
        ∑ j ∈ Finset.range (w - 2),
          (if h : j + 1 < w then (((vpop x)[j + 1]'h).eval env).val else 0) * (2 : ℤ) ^ j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [g]
      have hle : (if h : j + 1 < w then (((vpop x)[j + 1]'h).eval env).val else 0) ≤ 1 := by
        split_ifs with h
        · exact Nat.le_of_lt_succ (f2_val_lt _)
        · omega
      rw [Nat.cast_sub hle, Nat.cast_one]
      ring
    rw [hsub, geom_sum_two (w - 2)]
    unfold fermCT
    ring
  have hsecond : ∑ j ∈ Finset.range 2, f ((w - 2) + j) =
      (2 : ℤ) ^ (w - 2) * (((vpop x)[w - 1]'(by omega)).eval env).val +
      (2 : ℤ) ^ (w - 1) * (((vpop x)[0]'(by omega)).eval env).val := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hrow0 : (fermCRowA hw x)[w - 2] = (vpop x)[w - 1]'(by omega) := by
      simp only [fermCRowA, Vector.getElem_ofFn]
      rw [dif_neg (by omega)]
      simp
    have hrow1 : (fermCRowA hw x)[w - 1] = (vpop x)[0]'(by omega) := by
      simp only [fermCRowA, Vector.getElem_ofFn]
      rw [dif_neg (by omega), dif_neg (by omega)]
    have h0 : (w - 2) < w := by omega
    have hlt : w - 1 < w := by omega
    change f (w - 2 + 0) + f (w - 2 + 1) = _
    rw [show w - 2 + 1 = w - 1 by omega]
    simp only [f, Nat.add_zero, Vector.getElem?_eq_getElem h0, Vector.getElem?_eq_getElem hlt,
      Option.getD_some, hrow0, hrow1]
    ring
  rw [hfirst, hsecond]
  ring


private theorem wordVal_fermCRowB (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (x : Word (w + 1)) :
    (wordVal env (fermCRowB hw x) : ℤ) =
      ((2 : ℤ) ^ w - 2) - 2 * fermCT env hw x -
        ((2 : ℤ) ^ (w - 1) - 1) * ((x[w]'(by omega)).eval env).val := by
  let f : ℕ → ℤ := fun j => (((fermCRowB hw x)[j]?.getD 0 |> Expression.eval env).val) * (2 : ℤ) ^ j
  have hval : (wordVal env (fermCRowB hw x) : ℤ) = ∑ j ∈ Finset.range w, f j := by
    rw [wordVal_eq_sum]
    push_cast
    rfl
  rw [hval]
  have hsplit : ∑ j ∈ Finset.range w, f j =
      f 0 + (∑ j ∈ Finset.range (w - 2), f (1 + j)) + f (w - 1) := by
    have hw : w = 1 + ((w - 2) + 1) := by omega
    calc ∑ j ∈ Finset.range w, f j
        = ∑ j ∈ Finset.range (1 + ((w - 2) + 1)), f j := by
          exact congrArg (fun n => ∑ j ∈ Finset.range n, f j) hw
      _ = ∑ j ∈ Finset.range 1, f j + ∑ j ∈ Finset.range ((w - 2) + 1), f (1 + j) := by
          rw [Finset.sum_range_add]
      _ = f 0 + (∑ j ∈ Finset.range (w - 2), f (1 + j) + f (1 + (w - 2))) := by
          rw [Finset.sum_range_one, Finset.sum_range_add (f := fun j => f (1 + j)), Finset.sum_range_one]
          simp only [Nat.add_zero]
      _ = f 0 + (∑ j ∈ Finset.range (w - 2), f (1 + j)) + f (w - 1) := by
          have h1 : 1 + (w - 2) = w - 1 := by omega
          rw [h1]; ring
  rw [hsplit]
  have hf0 : f 0 = ((x[w]'(by omega)).eval env).val := by
    have hrow : (fermCRowB hw x)[0] = x[w]'(by omega) := by
      simp only [fermCRowB, Vector.getElem_ofFn]
      simp
    have h0 : 0 < w := by omega
    simp only [f, Vector.getElem?_eq_getElem h0, Option.getD_some, hrow]
    simp
  have hflast : f (w - 1) = (1 - ((x[w]'(by omega)).eval env).val : ℕ) * (2 : ℤ) ^ (w - 1) := by
    have hrow : (fermCRowB hw x)[w - 1] = (1 : Wire) + x[w]'(by omega) := by
      simp only [fermCRowB, Vector.getElem_ofFn]
      rw [dif_neg (by omega), dif_neg (by omega)]
    have hlt : w - 1 < w := by omega
    simp only [f, Vector.getElem?_eq_getElem hlt, Option.getD_some, hrow]
    simp [Expression.eval, f2_not_val]
  have hfmid : ∑ j ∈ Finset.range (w - 2), f (1 + j) =
      2 * (((2 : ℤ) ^ (w - 2) - 1) - fermCT env hw x) := by
    let g : ℕ → ℤ := fun j =>
      ((1 - (if h : j + 1 < w then (((vpop x)[j + 1]'h).eval env).val else 0) : ℕ) : ℤ) * (2 : ℤ) ^ j
    have hfg : ∑ j ∈ Finset.range (w - 2), f (1 + j) =
        2 * ∑ j ∈ Finset.range (w - 2), g j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hjlt : j + 1 < w := by omega
      have hidx : 1 + j = j + 1 := by omega
      have hlt : j + 1 < w := hjlt
      have hrow : (fermCRowB hw x)[j + 1] = (1 : Wire) + (vpop x)[j + 1]'(by omega) := by
        simp only [fermCRowB, Vector.getElem_ofFn]
        rw [dif_neg (by omega), dif_pos (by omega)]
      simp only [f, g, hidx, Vector.getElem?_eq_getElem hlt, Option.getD_some, hrow, dif_pos hjlt]
      have hpow : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by rw [pow_succ]; ring
      rw [hpow]
      simp [Expression.eval, f2_not_val]
      ring
    rw [hfg]
    congr 1
    have hsub : ∑ j ∈ Finset.range (w - 2), g j =
        ∑ j ∈ Finset.range (w - 2), (2 : ℤ) ^ j -
        ∑ j ∈ Finset.range (w - 2),
          (if h : j + 1 < w then (((vpop x)[j + 1]'h).eval env).val else 0) * (2 : ℤ) ^ j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [g]
      have hle : (if h : j + 1 < w then (((vpop x)[j + 1]'h).eval env).val else 0) ≤ 1 := by
        split_ifs with h
        · exact Nat.le_of_lt_succ (f2_val_lt _)
        · omega
      rw [Nat.cast_sub hle, Nat.cast_one]
      ring
    rw [hsub, geom_sum_two (w - 2)]
    unfold fermCT
    ring
  rw [hf0, hflast, hfmid]
  have hle : ((x[w]'(by omega)).eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
  rw [Nat.cast_sub hle, Nat.cast_one]
  have hpow : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, pow_add]; norm_num; ring
  have h2 : (2 : ℤ) ^ (w - 1) = 2 * (2 : ℤ) ^ (w - 2) := by
    rw [show w - 1 = (w - 2) + 1 by omega, pow_add]; norm_num; ring
  rw [hpow, h2]
  ring

private theorem fermCT_identity (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (x : Word (w + 1)) :
    (wordVal env (vpop x) : ℤ) =
      (((vpop x)[0]'(by omega)).eval env).val + 2 * fermCT env hw x +
        (2 : ℤ) ^ (w - 1) * (((vpop x)[w - 1]'(by omega)).eval env).val := by
  let f : ℕ → ℤ := fun j => (((vpop x)[j]?.getD 0 |> Expression.eval env).val) * (2 : ℤ) ^ j
  have hval : (wordVal env (vpop x) : ℤ) = ∑ j ∈ Finset.range w, f j := by
    rw [wordVal_eq_sum]
    push_cast
    rfl
  rw [hval]
  have hsplit : ∑ j ∈ Finset.range w, f j =
      f 0 + (∑ j ∈ Finset.range (w - 2), f (1 + j)) + f (w - 1) := by
    have hw : w = 1 + ((w - 2) + 1) := by omega
    calc ∑ j ∈ Finset.range w, f j
        = ∑ j ∈ Finset.range (1 + ((w - 2) + 1)), f j := by
          exact congrArg (fun n => ∑ j ∈ Finset.range n, f j) hw
      _ = ∑ j ∈ Finset.range 1, f j + ∑ j ∈ Finset.range ((w - 2) + 1), f (1 + j) := by
          rw [Finset.sum_range_add]
      _ = f 0 + (∑ j ∈ Finset.range (w - 2), f (1 + j) + f (1 + (w - 2))) := by
          rw [Finset.sum_range_one, Finset.sum_range_add (f := fun j => f (1 + j)), Finset.sum_range_one]
          simp only [Nat.add_zero]
      _ = f 0 + (∑ j ∈ Finset.range (w - 2), f (1 + j)) + f (w - 1) := by
          have h1 : 1 + (w - 2) = w - 1 := by omega
          rw [h1]; ring
  rw [hsplit]
  have hf0 : f 0 = (((vpop x)[0]'(by omega)).eval env).val := by
    have h0 : 0 < w := by omega
    simp only [f, Vector.getElem?_eq_getElem h0, Option.getD_some]
    simp
  have hflast : f (w - 1) = (((vpop x)[w - 1]'(by omega)).eval env).val * (2 : ℤ) ^ (w - 1) := by
    have hlt : w - 1 < w := by omega
    simp only [f, Vector.getElem?_eq_getElem hlt, Option.getD_some]
  have hfmid : ∑ j ∈ Finset.range (w - 2), f (1 + j) = 2 * fermCT env hw x := by
    unfold fermCT
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hjlt : j + 1 < w := by omega
    have hidx : 1 + j = j + 1 := by omega
    have hlt : j + 1 < w := hjlt
    simp only [f, hidx, Vector.getElem?_eq_getElem hlt, Option.getD_some, dif_pos hjlt]
    have hpow : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by rw [pow_succ]; ring
    rw [hpow]
    ring
  rw [hf0, hflast, hfmid]
  ring

private theorem fermCBias_eq {w : ℕ} (h4 : 4 ≤ w) :
    fermCBias w = (2 : ℤ) ^ w + (2 : ℤ) ^ (w - 2) - 2 := by
  unfold fermCBias
  have hw2 : w = (w - 2) + 2 := by omega
  rw [hw2, pow_add]
  norm_num
  ring

private theorem fermCRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (hc1 : negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1)
    (x : Word (w + 1)) :
    listWordSum env (fermCRows hw x) +
      ((((1 : Wire) + (vpop x)[0]'(by omega)).eval env).val : ℤ) +
      ((((vpop x)[w - 1]'(by omega)).eval env).val : ℤ) ≡
      (negModConst .ferm w (slopeD * 3) : ℤ) * (wordVal env x : ℤ) + fermCBias w
      [ZMOD (modVal .ferm w : ℤ)] := by
  let lo := vpop x
  let lo0 : ℤ := (((lo)[0]'(by omega)).eval env).val
  let loL : ℤ := (((lo)[w - 1]'(by omega)).eval env).val
  let hi : ℤ := ((x[w]'(by omega)).eval env).val
  let T : ℤ := fermCT env hw x
  have hA := wordVal_fermCRowA env hw h4 x
  have hB := wordVal_fermCRowB env hw h4 x
  have hid := fermCT_identity env hw h4 x
  have hxval : (wordVal env x : ℤ) = (wordVal env (vpop x) : ℤ) + (2 : ℤ) ^ w * hi := by
    have hvpop : wordVal env (vpop x) = wordVal env x.pop := by simp [vpop, wordVal]
    rw [wordVal_pop env x, hvpop]
    push_cast
    rfl
  have hsum : listWordSum env (fermCRows hw x) = (wordVal env (fermCRowA hw x) : ℤ) + (wordVal env (fermCRowB hw x) : ℤ) := by
    simp [fermCRows, listWordSum]
  have hb0 : ((((1 : Wire) + (vpop x)[0]'(by omega)).eval env).val : ℤ) =
      (1 : ℤ) - (((vpop x)[0]'(by omega)).eval env).val := by
    have hle : (((vpop x)[0]'(by omega)).eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
    simp only [Expression.eval, f2_not_val]
    rw [Nat.cast_sub hle, Nat.cast_one]
  have hb1 : ((((vpop x)[w - 1]'(by omega)).eval env).val : ℤ) =
      (((vpop x)[w - 1]'(by omega)).eval env).val := rfl
  rw [hsum, hA, hB, hb0, hb1]
  rw [hc1]
  have hr : ((2 ^ (w - 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (w - 1) - 1 := by
    have h1 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat]
    norm_num
  rw [hr, hxval, hid, fermCBias_eq h4]
  -- now congruence
  rw [Int.modEq_iff_dvd]
  refine ⟨T + ((2 : ℤ) ^ (w - 2) - 1) * loL + ((2 : ℤ) ^ (w - 1) - 1) * hi, ?_⟩
  have hm : (modVal .ferm w : ℤ) = (2 : ℤ) ^ w + 1 := by simp [modVal]
  have hpow1 : (2 : ℤ) ^ w = 2 * (2 : ℤ) ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, pow_add]; norm_num; ring
  have hpow2 : (2 : ℤ) ^ w = 4 * (2 : ℤ) ^ (w - 2) := by
    rw [show w = (w - 2) + 2 by omega, pow_add]; norm_num; ring
  rw [hm]
  -- substitute hpow relations; use ring after replacing powers
  have h2 : (2 : ℤ) ^ (w - 1) = 2 * (2 : ℤ) ^ (w - 2) := by
    rw [show w - 1 = (w - 2) + 1 by omega, pow_add]; norm_num; ring
  rw [hpow2, h2]
  have hlo0 : lo0 = (((vpop x)[0]'(by omega)).eval env).val := rfl
  have hloL : loL = (((vpop x)[w - 1]'(by omega)).eval env).val := rfl
  have hhi : hi = ((x[w]'(by omega)).eval env).val := rfl
  have hT : T = fermCT env hw x := rfl
  simp only [hT, hlo0, hloL, hhi] at *
  norm_num at *
  ring_nf


/-! ## Per-channel specialized Fermat assertion -/

def assertFermMulQuadLinNeg2CZeroC1 {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (hc1 : negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1)
    (a b k x1 : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qNeg := negModConst .ferm w qConst
  let qr ← Combo.comboRows qNeg a b k
  let b0 := (1 : Wire) + (vpop x1)[0]'(by omega)
  let b1 := (vpop x1)[w - 1]'(by omega)
  assertZeroModRowsFerm2Bits hw (qr ++ fermCRows hw x1) b0 b1
    (Combo.comboBias w qNeg + (nafFermBias w qNeg + fermCBias w - cBias))

def assertFermMulQuadLinNeg2CZeroC1Cost (w qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .ferm w qConst
  Combo.comboCost w qNeg +
    assertZeroModRowsFerm2BitsCost w (Combo.comboCount w qNeg + 2)
      (Combo.comboBias w qNeg + (nafFermBias w qNeg + fermCBias w - cBias))

def assertFermMulQuadLinNeg2CZeroC1Elab (w qConst : ℕ) : ℕ :=
  let qNeg := negModConst .ferm w qConst
  Combo.comboElab w qNeg + assertZeroModRowsFerm2BitsElab w (Combo.comboCount w qNeg + 2)

private theorem fermCRows_append_len {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1))
    (qr : List (Word w)) :
    (qr ++ fermCRows hw x).length = qr.length + 2 := by
  rw [List.length_append, fermCRows_len]

theorem assertFermMulQuadLinNeg2CZeroC1_cost {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (hc1 : negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1)
    (a b k x1 : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) :
    CostIs (assertFermMulQuadLinNeg2CZeroC1 hw h4 hc1 a b k x1 qConst cBias)
      (assertFermMulQuadLinNeg2CZeroC1Cost w qConst cBias) := by
  unfold assertFermMulQuadLinNeg2CZeroC1 assertFermMulQuadLinNeg2CZeroC1Cost
  dsimp only
  refine costIs_eq
    (c₁ := Combo.comboCost w (negModConst .ferm w qConst) +
      assertZeroModRowsFerm2BitsCost w (Combo.comboCount w (negModConst .ferm w qConst) + 2)
        (Combo.comboBias w (negModConst .ferm w qConst) +
          (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias)))
    (c₂ := Combo.comboCost w (negModConst .ferm w qConst) +
      assertZeroModRowsFerm2BitsCost w (Combo.comboCount w (negModConst .ferm w qConst) + 2)
        (Combo.comboBias w (negModConst .ferm w qConst) +
          (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias))) ?_ ?_
  · refine costIs_bind_pred (Combo.comboRows_cost (negModConst .ferm w qConst) a b k)
      (Combo.comboRows_output_len (negModConst .ferm w qConst) a b k) fun qr hqr => ?_
    refine costIs_eq
      (c₂ := assertZeroModRowsFerm2BitsCost w (Combo.comboCount w (negModConst .ferm w qConst) + 2)
        (Combo.comboBias w (negModConst .ferm w qConst) +
          (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias)))
      (assertZeroModRowsFerm2Bits_cost hw (qr ++ fermCRows hw x1)
        ((1 : Wire) + (vpop x1)[0]'(by omega)) ((vpop x1)[w - 1]'(by omega) : Wire)
        (Combo.comboBias w (negModConst .ferm w qConst) +
          (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias))) ?_
    rw [fermCRows_append_len hw x1 qr, hqr]
  · cases Combo.comboCost w (negModConst .ferm w qConst)
    cases assertZeroModRowsFerm2BitsCost w (Combo.comboCount w (negModConst .ferm w qConst) + 2)
      (Combo.comboBias w (negModConst .ferm w qConst) +
        (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias))
    rfl

theorem assertFermMulQuadLinNeg2CZeroC1_elab {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (hc1 : negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1)
    (a b k x1 : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (assertFermMulQuadLinNeg2CZeroC1 hw h4 hc1 a b k x1 qConst cBias)
      (assertFermMulQuadLinNeg2CZeroC1Elab w qConst) := by
  unfold assertFermMulQuadLinNeg2CZeroC1 assertFermMulQuadLinNeg2CZeroC1Elab
  dsimp only
  refine elabSpec_bind_pred (Combo.comboRows_elab (negModConst .ferm w qConst) a b k)
    (Combo.comboRows_output_len (negModConst .ferm w qConst) a b k) fun qr hqr => ?_
  refine ElabSpec.eq
    (l₂ := assertZeroModRowsFerm2BitsElab w (Combo.comboCount w (negModConst .ferm w qConst) + 2))
    (assertZeroModRowsFerm2Bits_elab hw (qr ++ fermCRows hw x1)
      ((1 : Wire) + (vpop x1)[0]'(by omega)) ((vpop x1)[w - 1]'(by omega) : Wire)
      (Combo.comboBias w (negModConst .ferm w qConst) +
        (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias))) ?_
  rw [fermCRows_append_len hw x1 qr, hqr]

theorem assertFermMulQuadLinNeg2CZeroC1_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (hc1 : negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1)
    (a b k x1 : Word (w + 1)) (qConst : ℕ) (cBias : ℤ)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b)
    (hk : aff → GF2Core.AffineW k) (hx1 : aff → GF2Core.AffineW x1) :
    Checked aff (assertFermMulQuadLinNeg2CZeroC1 hw h4 hc1 a b k x1 qConst cBias) (fun _ => True) := by
  unfold assertFermMulQuadLinNeg2CZeroC1
  let qNeg := negModConst .ferm w qConst
  refine Checked.bind (Combo.comboRows_checked qNeg a b k ha hb hk) fun qr hqr => ?_
  refine assertZeroModRowsFerm2Bits_checked hw (qr ++ fermCRows hw x1)
    ((1 : Wire) + (vpop x1)[0]'(by omega)) ((vpop x1)[w - 1]'(by omega) : Wire) _ (fun h x hx => ?_)
    (fun h => affine_add (affine_const 1) (affine_vpop' (hx1 h) 0 (by omega)))
    (fun h => affine_vpop' (hx1 h) (w - 1) (by omega))
  rcases List.mem_append.mp hx with hx | hx
  · exact hqr h x hx
  · exact affine_fermCRows hw (hx1 h) x hx

theorem assertFermMulQuadLinNeg2CZeroC1_safe {n w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (hc1 : negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1)
    (a b k x1 : Word (w + 1)) (qConst : ℕ) (cBias : ℤ)
    (ha : ReadsW n a) (hb : ReadsW n b) (hk : ReadsW n k) (hx1 : ReadsW n x1) :
    Safe n (assertFermMulQuadLinNeg2CZeroC1 hw h4 hc1 a b k x1 qConst cBias) (fun _ _ => True) := by
  unfold assertFermMulQuadLinNeg2CZeroC1
  let qNeg := negModConst .ferm w qConst
  refine Safe.bind (Combo.comboRows_safe qNeg a b k ha hb hk) fun m hm qr hqr => ?_
  refine assertZeroModRowsFerm2Bits_safe hw (qr ++ fermCRows hw x1)
    ((1 : Wire) + (vpop x1)[0]'(by omega)) ((vpop x1)[w - 1]'(by omega) : Wire) _
    (fun x hx => ?_)
    (Reads.add (Reads.const m 1) ((reads_vpop' hx1 0 (by omega)).mono hm))
    ((reads_vpop' hx1 (w - 1) (by omega)).mono hm)
  rcases List.mem_append.mp hx with hx | hx
  · exact hqr x hx
  · exact (reads_fermCRows hw hx1 x hx).mono hm

private theorem fermC1_quad_congr (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (hc1 : negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1)
    {qrows : List (Word w)} {k x1 : Word (w + 1)} {qConst : ℕ} {cBias vq vk vx1 : ℤ}
    (hq : listWordSum env qrows ≡ vq + listWordSum env (nafFermRows (negModConst .ferm w qConst) k) +
      Combo.comboBias w (negModConst .ferm w qConst) [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hx1 : (wordVal env x1 : ℤ) ≡ vx1 [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (qrows ++ fermCRows hw x1) +
      ((((1 : Wire) + (vpop x1)[0]'(by omega)).eval env).val : ℤ) +
      ((((vpop x1)[w - 1]'(by omega)).eval env).val : ℤ) -
      (Combo.comboBias w (negModConst .ferm w qConst) +
        (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias)) ≡
      vq - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias
      [ZMOD (modVal .ferm w : ℤ)] := by
  have hnaf := (listWordSum_nafFermRows env hw (negModConst .ferm w qConst) k).trans
    (((negModConst_mod .ferm hw qConst).mul hk).add_right (nafFermBias w (negModConst .ferm w qConst)))
  have hrow := fermCRows_sound env hw h4 hc1 x1
  have hrow' : listWordSum env (fermCRows hw x1) +
      ((((1 : Wire) + (vpop x1)[0]'(by omega)).eval env).val : ℤ) +
      ((((vpop x1)[w - 1]'(by omega)).eval env).val : ℤ) ≡
      -(((slopeD * 3 : ℕ) : ℤ)) * vx1 + fermCBias w [ZMOD (modVal .ferm w : ℤ)] := by
    refine hrow.trans ?_
    have hc1m := (negModConst_mod .ferm hw (slopeD * 3)).mul hx1
    exact hc1m.add_right (fermCBias w)
  have hq' : listWordSum env qrows ≡ vq + (-(qConst : ℤ) * vk + nafFermBias w (negModConst .ferm w qConst)) +
      Combo.comboBias w (negModConst .ferm w qConst) [ZMOD (modVal .ferm w : ℤ)] := by
    refine hq.trans ?_
    have h := (hnaf.add_left vq).add_right (Combo.comboBias w (negModConst .ferm w qConst))
    convert h using 1 <;> ring
  have hmain := hq'.add hrow'
  have hsub := hmain.sub_right (Combo.comboBias w (negModConst .ferm w qConst) +
    (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias))
  rw [listWordSum_append]
  have hsub' : listWordSum env qrows + listWordSum env (fermCRows hw x1) +
      ((((1 : Wire) + (vpop x1)[0]'(by omega)).eval env).val : ℤ) +
      ((((vpop x1)[w - 1]'(by omega)).eval env).val : ℤ) -
      (Combo.comboBias w (negModConst .ferm w qConst) +
        (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias)) ≡
      vq - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias
      [ZMOD (modVal .ferm w : ℤ)] := by
    convert hsub using 1 <;> ring
  exact hsub'


theorem assertFermMulQuadLinNeg2CZeroC1_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (hc1 : negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1)
    (a b k x1 : Word (w + 1)) (qConst : ℕ) (cBias va vb vk vx1 : ℤ)
    (ha : (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hx1 : (wordVal env x1 : ℤ) ≡ vx1 [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge env (assertFermMulQuadLinNeg2CZeroC1 hw h4 hc1 a b k x1 qConst cBias)
      (fun _ => (modVal .ferm w : ℤ) ∣
        (va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias)) := by
  unfold assertFermMulQuadLinNeg2CZeroC1
  refine soundJudge.bind (Combo.comboRows_sound env hw (negModConst .ferm w qConst) a b k) fun qr hqr => ?_
  refine soundJudge.weaken (assertZeroModRowsFerm2Bits_sound env hw (qr ++ fermCRows hw x1)
    ((1 : Wire) + (vpop x1)[0]'(by omega)) ((vpop x1)[w - 1]'(by omega) : Wire)
    (Combo.comboBias w (negModConst .ferm w qConst) +
      (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias))) fun _ hd => ?_
  have hq : listWordSum env qr ≡ va * vb +
      listWordSum env (nafFermRows (negModConst .ferm w qConst) k) +
      Combo.comboBias w (negModConst .ferm w qConst) [ZMOD (modVal .ferm w : ℤ)] := by
    refine hqr.trans ?_
    exact ((ha.mul hb).add_right _).add_right _
  have hcongr := fermC1_quad_congr env hw h4 hc1 (qrows := qr) (k := k) (x1 := x1)
    (qConst := qConst) (cBias := cBias) (vq := va * vb) (vk := vk) (vx1 := vx1) hq hk hx1
  have hzero : listWordSum env (qr ++ fermCRows hw x1) +
      ((((1 : Wire) + (vpop x1)[0]'(by omega)).eval env).val : ℤ) +
      ((((vpop x1)[w - 1]'(by omega)).eval env).val : ℤ) -
      (Combo.comboBias w (negModConst .ferm w qConst) +
        (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias)) ≡ 0
      [ZMOD (modVal .ferm w : ℤ)] := Int.modEq_zero_iff_dvd.mpr hd
  exact Int.modEq_zero_iff_dvd.mp (hcongr.symm.trans hzero)

theorem assertFermMulQuadLinNeg2CZeroC1_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (h4 : 4 ≤ w)
    (hc1 : negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1)
    (a b k x1 : Word (w + 1)) (qConst : ℕ) (cBias va vb vk vx1 : ℤ)
    (ha : (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal env.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hx1 : (wordVal env.toEnvironment x1 : ℤ) ≡ vx1 [ZMOD (modVal .ferm w : ℤ)])
    (hzero : va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias = 0) :
    completeJudge env (assertFermMulQuadLinNeg2CZeroC1 hw h4 hc1 a b k x1 qConst cBias) (fun _ => True) := by
  unfold assertFermMulQuadLinNeg2CZeroC1
  refine completeJudge.bind (Combo.comboRows_complete env hw (negModConst .ferm w qConst) a b k) fun qr hqr => ?_
  refine assertZeroModRowsFerm2Bits_complete env hw (qr ++ fermCRows hw x1)
    ((1 : Wire) + (vpop x1)[0]'(by omega)) ((vpop x1)[w - 1]'(by omega) : Wire)
    (Combo.comboBias w (negModConst .ferm w qConst) +
      (nafFermBias w (negModConst .ferm w qConst) + fermCBias w - cBias)) ?_
  have hq : listWordSum env.toEnvironment qr ≡ va * vb +
      listWordSum env.toEnvironment (nafFermRows (negModConst .ferm w qConst) k) +
      Combo.comboBias w (negModConst .ferm w qConst) [ZMOD (modVal .ferm w : ℤ)] := by
    refine hqr.trans ?_
    exact ((ha.mul hb).add_right _).add_right _
  have hcongr := fermC1_quad_congr env.toEnvironment hw h4 hc1 (qrows := qr) (k := k) (x1 := x1)
    (qConst := qConst) (cBias := cBias) (vq := va * vb) (vk := vk) (vx1 := vx1) hq hk hx1
  have hpoly : va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias ≡ 0
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [hzero]
  exact Int.modEq_zero_iff_dvd.mp (hcongr.trans hpoly)


/-! ## List-level specialized assertions -/

def AllC1 (ws : List ℕ) : Prop :=
  ∀ w ∈ ws, 4 ≤ w ∧ negModConst .ferm w (slopeD * 3) = 2 ^ (w - 1) - 1

theorem pairWs_allC1 : AllC1 pairWs := by
  unfold AllC1; decide
theorem fermWs_allC1 : AllC1 fermWs := by
  unfold AllC1; decide

def assertFermMulQuadLinNeg2CZeroC1List : {ws : List ℕ} → AllPos ws → AllC1 ws →
    FermVec ws → FermVec ws → FermVec ws → FermVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, hc1s, .cons af ar, .cons bf br, .cons kf kr, .cons x1f x1r, qConst, cBias => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let hc := hc1s w (List.mem_cons_self ..)
    assertFermMulQuadLinNeg2CZeroC1 hw hc.1 hc.2 af bf kf x1f qConst cBias
    assertFermMulQuadLinNeg2CZeroC1List (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hc1s u (List.mem_cons_of_mem w hu)) ar br kr x1r qConst cBias

def assertFermMulQuadLinNeg2CZeroC1ListCost : List ℕ → ℕ → ℤ → Count
  | [], _, _ => Count.zero
  | w :: ws, qConst, cBias =>
    assertFermMulQuadLinNeg2CZeroC1Cost w qConst cBias +
      assertFermMulQuadLinNeg2CZeroC1ListCost ws qConst cBias

def assertFermMulQuadLinNeg2CZeroC1ListElab : List ℕ → ℕ → ℤ → ℕ
  | [], _, _ => 0
  | w :: ws, qConst, cBias =>
    assertFermMulQuadLinNeg2CZeroC1Elab w qConst +
      assertFermMulQuadLinNeg2CZeroC1ListElab ws qConst cBias

def assertPairMulQuadLinNeg2CZeroSkipC1 (skip : ℕ) : {ws : List ℕ} → AllPos ws → AllC1 ws →
    PairVec ws → PairVec ws → PairVec ws → PairVec ws → PairVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, hc1s, .cons am af ar, .cons bm bf br, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, cBias => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let hc := hc1s w (List.mem_cons_self ..)
    assertMersQuadLinNeg2CZero hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias
    let _ ← if w = skip then pure () else
      assertFermMulQuadLinNeg2CZeroC1 hw hc.1 hc.2 af bf kf x1f qConst cBias
    assertPairMulQuadLinNeg2CZeroSkipC1 skip (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hc1s u (List.mem_cons_of_mem w hu)) ar br kr x1r x2r qConst cBias

def assertPairMulQuadLinNeg2CZeroSkipC1Cost (skip : ℕ) : List ℕ → ℕ → ℤ → Count
  | [], _, _ => Count.zero
  | w :: ws, qConst, cBias =>
    assertMersQuadLinNeg2CZeroCost w .mul qConst (slopeD * 3) 0 cBias +
      (if w = skip then Count.zero else assertFermMulQuadLinNeg2CZeroC1Cost w qConst cBias) +
      assertPairMulQuadLinNeg2CZeroSkipC1Cost skip ws qConst cBias

def assertPairMulQuadLinNeg2CZeroSkipC1Elab (skip : ℕ) : List ℕ → ℕ → ℤ → ℕ
  | [], _, _ => 0
  | w :: ws, qConst, cBias =>
    assertMersQuadLinNeg2CZeroElab w .mul qConst (slopeD * 3) 0 cBias +
      (if w = skip then 0 else assertFermMulQuadLinNeg2CZeroC1Elab w qConst) +
      assertPairMulQuadLinNeg2CZeroSkipC1Elab skip ws qConst cBias


private theorem count_add_assoc' (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero' (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_zero_add' (c : Count) : Count.zero + c = c := by
  cases c; change Count.mk (0 + _) (0 + _) = Count.mk _ _; simp

theorem assertFermMulQuadLinNeg2CZeroC1List_cost :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 : FermVec ws) (qConst : ℕ) (cBias : ℤ),
      CostIs (assertFermMulQuadLinNeg2CZeroC1List hws hc1s a b k x1 qConst cBias)
        (assertFermMulQuadLinNeg2CZeroC1ListCost ws qConst cBias)
  | [], _, _, _, _, _, _, _, _ => by
    simp only [assertFermMulQuadLinNeg2CZeroC1List]
    exact costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, hc1s, .cons af ar, .cons bf br, .cons kf kr, .cons x1f x1r, qConst, cBias => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertFermMulQuadLinNeg2CZeroC1List]
    refine costIs_eq
      (CostIs.bind (assertFermMulQuadLinNeg2CZeroC1_cost hw hc.1 hc.2 af bf kf x1f qConst cBias) fun _ =>
       assertFermMulQuadLinNeg2CZeroC1List_cost _ _ ar br kr x1r qConst cBias) ?_
    simp [assertFermMulQuadLinNeg2CZeroC1ListCost, count_add_assoc']

theorem assertFermMulQuadLinNeg2CZeroC1List_elab :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 : FermVec ws) (qConst : ℕ) (cBias : ℤ),
      ElabSpec (assertFermMulQuadLinNeg2CZeroC1List hws hc1s a b k x1 qConst cBias)
        (assertFermMulQuadLinNeg2CZeroC1ListElab ws qConst cBias)
  | [], _, _, _, _, _, _, _, _ => by
    simp only [assertFermMulQuadLinNeg2CZeroC1List]
    exact ElabSpec.pure _
  | w :: ws, hws, hc1s, .cons af ar, .cons bf br, .cons kf kr, .cons x1f x1r, qConst, cBias => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertFermMulQuadLinNeg2CZeroC1List]
    refine ElabSpec.eq
      (ElabSpec.bind (assertFermMulQuadLinNeg2CZeroC1_elab hw hc.1 hc.2 af bf kf x1f qConst cBias) fun _ =>
       assertFermMulQuadLinNeg2CZeroC1List_elab _ _ ar br kr x1r qConst cBias) ?_
    simp [assertFermMulQuadLinNeg2CZeroC1ListElab, Nat.add_assoc]

theorem assertPairMulQuadLinNeg2CZeroSkipC1_cost :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 x2 : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      CostIs (assertPairMulQuadLinNeg2CZeroSkipC1 skip hws hc1s a b k x1 x2 qConst cBias)
        (assertPairMulQuadLinNeg2CZeroSkipC1Cost skip ws qConst cBias)
  | [], skip, _, _, _, _, _, _, _, _, _ => by
    simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
    exact costIs_eq (CostIs.pure _) rfl
  | w :: ws, skip, hws, hc1s, .cons am af ar, .cons bm bf br, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, cBias => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
    by_cases h : w = skip
    · rw [if_pos h]
      refine costIs_eq
        (CostIs.bind (assertMersQuadLinNeg2CZero_cost hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias) fun _ =>
         CostIs.bind (CostIs.pure ()) fun _ =>
         assertPairMulQuadLinNeg2CZeroSkipC1_cost skip _ _ ar br kr x1r x2r qConst cBias) ?_
      simp [assertPairMulQuadLinNeg2CZeroSkipC1Cost, if_pos h, mersQuadKind,
        count_add_assoc', count_add_zero', count_zero_add']
    · rw [if_neg h]
      refine costIs_eq
        (CostIs.bind (assertMersQuadLinNeg2CZero_cost hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias) fun _ =>
         CostIs.bind (assertFermMulQuadLinNeg2CZeroC1_cost hw hc.1 hc.2 af bf kf x1f qConst cBias) fun _ =>
         assertPairMulQuadLinNeg2CZeroSkipC1_cost skip _ _ ar br kr x1r x2r qConst cBias) ?_
      simp [assertPairMulQuadLinNeg2CZeroSkipC1Cost, if_neg h, mersQuadKind,
        count_add_assoc', count_add_zero', count_zero_add']

theorem assertPairMulQuadLinNeg2CZeroSkipC1_elab :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 x2 : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      ElabSpec (assertPairMulQuadLinNeg2CZeroSkipC1 skip hws hc1s a b k x1 x2 qConst cBias)
        (assertPairMulQuadLinNeg2CZeroSkipC1Elab skip ws qConst cBias)
  | [], skip, _, _, _, _, _, _, _, _, _ => by
    simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
    exact ElabSpec.pure _
  | w :: ws, skip, hws, hc1s, .cons am af ar, .cons bm bf br, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, cBias => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
    by_cases h : w = skip
    · rw [if_pos h]
      refine ElabSpec.eq
        (ElabSpec.bind (assertMersQuadLinNeg2CZero_elab hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias) fun _ =>
         ElabSpec.bind (ElabSpec.pure ()) fun _ =>
         assertPairMulQuadLinNeg2CZeroSkipC1_elab skip _ _ ar br kr x1r x2r qConst cBias) ?_
      simp [assertPairMulQuadLinNeg2CZeroSkipC1Elab, if_pos h, mersQuadKind, Nat.add_assoc]
    · rw [if_neg h]
      refine ElabSpec.eq
        (ElabSpec.bind (assertMersQuadLinNeg2CZero_elab hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias) fun _ =>
         ElabSpec.bind (assertFermMulQuadLinNeg2CZeroC1_elab hw hc.1 hc.2 af bf kf x1f qConst cBias) fun _ =>
         assertPairMulQuadLinNeg2CZeroSkipC1_elab skip _ _ ar br kr x1r x2r qConst cBias) ?_
      simp [assertPairMulQuadLinNeg2CZeroSkipC1Elab, if_neg h, mersQuadKind, Nat.add_assoc]


theorem assertFermMulQuadLinNeg2CZeroC1List_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 : FermVec ws) (qConst : ℕ) (cBias : ℤ),
      (aff → FermAffine a) → (aff → FermAffine b) → (aff → FermAffine k) → (aff → FermAffine x1) →
      Checked aff (assertFermMulQuadLinNeg2CZeroC1List hws hc1s a b k x1 qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [assertFermMulQuadLinNeg2CZeroC1List]
      exact Checked.pure _ fun _ => trivial
  | w :: ws, hws, hc1s, .cons af ar, .cons bf br, .cons kf kr, .cons x1f x1r, qConst, cBias, ha, hb, hk, hx1 => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertFermMulQuadLinNeg2CZeroC1List]
    refine Checked.bind (assertFermMulQuadLinNeg2CZeroC1_checked hw hc.1 hc.2 af bf kf x1f qConst cBias
      (fun h => (ha h).1) (fun h => (hb h).1) (fun h => (hk h).1) (fun h => (hx1 h).1)) fun _ _ => ?_
    exact assertFermMulQuadLinNeg2CZeroC1List_checked _ _ ar br kr x1r qConst cBias
      (fun h => (ha h).2) (fun h => (hb h).2) (fun h => (hk h).2) (fun h => (hx1 h).2)

theorem assertFermMulQuadLinNeg2CZeroC1List_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 : FermVec ws) (qConst : ℕ) (cBias : ℤ),
      FermReads n a → FermReads n b → FermReads n k → FermReads n x1 →
      Safe n (assertFermMulQuadLinNeg2CZeroC1List hws hc1s a b k x1 qConst cBias) (fun _ _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [assertFermMulQuadLinNeg2CZeroC1List]
      exact Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, hc1s, .cons af ar, .cons bf br, .cons kf kr, .cons x1f x1r, qConst, cBias, ha, hb, hk, hx1 => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertFermMulQuadLinNeg2CZeroC1List]
    refine Safe.bind (assertFermMulQuadLinNeg2CZeroC1_safe hw hc.1 hc.2 af bf kf x1f qConst cBias
      ha.1 hb.1 hk.1 hx1.1) fun m hm _ _ => ?_
    exact assertFermMulQuadLinNeg2CZeroC1List_safe _ _ ar br kr x1r qConst cBias
      (fermReads_mono hm ha.2) (fermReads_mono hm hb.2) (fermReads_mono hm hk.2) (fermReads_mono hm hx1.2)

theorem assertPairMulQuadLinNeg2CZeroSkipC1_checked {aff : Prop} :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 x2 : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      (aff → PairAffine a) → (aff → PairAffine b) → (aff → PairAffine k) →
      (aff → PairAffine x1) → (aff → PairAffine x2) →
      Checked aff (assertPairMulQuadLinNeg2CZeroSkipC1 skip hws hc1s a b k x1 x2 qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
      exact Checked.pure _ fun _ => trivial
  | w :: ws, skip, hws, hc1s, .cons am af ar, .cons bm bf br, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, cBias, ha, hb, hk, hx1, hx2 => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
    by_cases h : w = skip
    · rw [if_pos h]
      refine Checked.bind (assertMersQuadLinNeg2CZero_checked hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias
        (fun h' => ⟨(ha h').1, (hb h').1⟩) (fun h' => (hk h').1) (fun h' => (hx1 h').1) (fun h' => (hx2 h').1)) fun _ _ => ?_
      exact assertPairMulQuadLinNeg2CZeroSkipC1_checked skip _ _ ar br kr x1r x2r qConst cBias
        (fun h' => (ha h').2.2) (fun h' => (hb h').2.2) (fun h' => (hk h').2.2)
        (fun h' => (hx1 h').2.2) (fun h' => (hx2 h').2.2)
    · rw [if_neg h]
      refine Checked.bind (assertMersQuadLinNeg2CZero_checked hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias
        (fun h' => ⟨(ha h').1, (hb h').1⟩) (fun h' => (hk h').1) (fun h' => (hx1 h').1) (fun h' => (hx2 h').1)) fun _ _ => ?_
      refine Checked.bind (assertFermMulQuadLinNeg2CZeroC1_checked hw hc.1 hc.2 af bf kf x1f qConst cBias
        (fun h' => (ha h').2.1) (fun h' => (hb h').2.1) (fun h' => (hk h').2.1) (fun h' => (hx1 h').2.1)) fun _ _ => ?_
      exact assertPairMulQuadLinNeg2CZeroSkipC1_checked skip _ _ ar br kr x1r x2r qConst cBias
        (fun h' => (ha h').2.2) (fun h' => (hb h').2.2) (fun h' => (hk h').2.2)
        (fun h' => (hx1 h').2.2) (fun h' => (hx2 h').2.2)

theorem assertPairMulQuadLinNeg2CZeroSkipC1_safe {n : ℕ} :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 x2 : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      PairReads n a → PairReads n b → PairReads n k → PairReads n x1 → PairReads n x2 →
      Safe n (assertPairMulQuadLinNeg2CZeroSkipC1 skip hws hc1s a b k x1 x2 qConst cBias) (fun _ _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
      exact Safe.pure _ fun _ _ => trivial
  | w :: ws, skip, hws, hc1s, .cons am af ar, .cons bm bf br, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, cBias, ha, hb, hk, hx1, hx2 => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
    by_cases h : w = skip
    · rw [if_pos h]
      refine Safe.bind (assertMersQuadLinNeg2CZero_safe hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias
        ⟨ha.1, hb.1⟩ hk.1 hx1.1 hx2.1) fun _ hm1 _ _ => ?_
      exact assertPairMulQuadLinNeg2CZeroSkipC1_safe skip _ _ ar br kr x1r x2r qConst cBias
        (pairReads_mono hm1 ha.2.2) (pairReads_mono hm1 hb.2.2) (pairReads_mono hm1 hk.2.2)
        (pairReads_mono hm1 hx1.2.2) (pairReads_mono hm1 hx2.2.2)
    · rw [if_neg h]
      refine Safe.bind (assertMersQuadLinNeg2CZero_safe hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias
        ⟨ha.1, hb.1⟩ hk.1 hx1.1 hx2.1) fun _ hm1 _ _ => ?_
      refine Safe.bind (assertFermMulQuadLinNeg2CZeroC1_safe hw hc.1 hc.2 af bf kf x1f qConst cBias
        (ha.2.1.mono hm1) (hb.2.1.mono hm1) (hk.2.1.mono hm1) (hx1.2.1.mono hm1)) fun _ hm2 _ _ => ?_
      have hm12 := le_trans hm1 hm2
      exact assertPairMulQuadLinNeg2CZeroSkipC1_safe skip _ _ ar br kr x1r x2r qConst cBias
        (pairReads_mono hm12 ha.2.2) (pairReads_mono hm12 hb.2.2) (pairReads_mono hm12 hk.2.2)
        (pairReads_mono hm12 hx1.2.2) (pairReads_mono hm12 hx2.2.2)


def pairModListSkipC1 (skip : ℕ) : List ℕ → List ℕ
  | [] => []
  | w :: ws => (2 ^ w - 1) :: ((if w = skip then [] else [2 ^ w + 1]) ++ pairModListSkipC1 skip ws)

theorem assertFermMulQuadLinNeg2CZeroC1List_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 : FermVec ws) (qConst : ℕ) (cBias va vb vk vx1 : ℤ),
      FermRepresents env a va → FermRepresents env b vb →
      FermRepresents env k vk → FermRepresents env x1 vx1 →
      soundJudge env (assertFermMulQuadLinNeg2CZeroC1List hws hc1s a b k x1 qConst cBias)
        (fun _ => ∀ m ∈ fermModList ws, (m : ℤ) ∣
          (va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias))
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [assertFermMulQuadLinNeg2CZeroC1List]
      exact soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, hws, hc1s, .cons af ar, .cons bf br, .cons kf kr, .cons x1f x1r, qConst, cBias, va, vb, vk, vx1, ha, hb, hk, hx1 => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertFermMulQuadLinNeg2CZeroC1List]
    refine soundJudge.bind (assertFermMulQuadLinNeg2CZeroC1_sound env hw hc.1 hc.2 af bf kf x1f qConst cBias va vb vk vx1
      ha.1 hb.1 hk.1 hx1.1) fun _ hf => ?_
    refine soundJudge.weaken (assertFermMulQuadLinNeg2CZeroC1List_sound env _ _ ar br kr x1r qConst cBias va vb vk vx1
      ha.2 hb.2 hk.2 hx1.2) fun _ hrest m hmem => ?_
    simp only [fermModList, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simpa [modVal] using hf
    · exact hrest m hmem

theorem assertFermMulQuadLinNeg2CZeroC1List_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 : FermVec ws) (qConst : ℕ) (cBias va vb vk vx1 : ℤ),
      FermRepresents env.toEnvironment a va → FermRepresents env.toEnvironment b vb →
      FermRepresents env.toEnvironment k vk → FermRepresents env.toEnvironment x1 vx1 →
      va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias = 0 →
      completeJudge env (assertFermMulQuadLinNeg2CZeroC1List hws hc1s a b k x1 qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [assertFermMulQuadLinNeg2CZeroC1List]
      exact completeJudge.pure _ trivial
  | w :: ws, hws, hc1s, .cons af ar, .cons bf br, .cons kf kr, .cons x1f x1r, qConst, cBias, va, vb, vk, vx1, ha, hb, hk, hx1, hzero => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertFermMulQuadLinNeg2CZeroC1List]
    refine completeJudge.bind (assertFermMulQuadLinNeg2CZeroC1_complete env hw hc.1 hc.2 af bf kf x1f qConst cBias va vb vk vx1
      ha.1 hb.1 hk.1 hx1.1 hzero) fun _ _ => ?_
    exact assertFermMulQuadLinNeg2CZeroC1List_complete env _ _ ar br kr x1r qConst cBias va vb vk vx1
      ha.2 hb.2 hk.2 hx1.2 hzero

theorem assertPairMulQuadLinNeg2CZeroSkipC1_sound (env : Environment K) :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 x2 : PairVec ws) (qConst : ℕ) (cBias va vb vk vx1 vx2 : ℤ),
      PairRepresentsSkip skip env a va → PairRepresentsSkip skip env b vb → PairRepresentsSkip skip env k vk →
      PairRepresentsSkip skip env x1 vx1 → PairRepresentsSkip skip env x2 vx2 →
      soundJudge env (assertPairMulQuadLinNeg2CZeroSkipC1 skip hws hc1s a b k x1 x2 qConst cBias)
        (fun _ => ∀ m ∈ pairModListSkipC1 skip ws, (m : ℤ) ∣
          (va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias))
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
      exact soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, skip, hws, hc1s, .cons am af ar, .cons bm bf br, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, cBias, va, vb, vk, vx1, vx2, ha, hb, hk, hx1, hx2 => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
    by_cases h : w = skip
    · rw [if_pos h]
      refine soundJudge.bind (assertMersQuadLinNeg2CZero_sound env hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias (va * vb) vk vx1 vx2
        ⟨va, vb, ha.1, hb.1, rfl⟩ hk.1 hx1.1 hx2.1) fun _ hm => ?_
      refine soundJudge.weaken (assertPairMulQuadLinNeg2CZeroSkipC1_sound env skip _ _ ar br kr x1r x2r qConst cBias va vb vk vx1 vx2
        ha.2.2 hb.2.2 hk.2.2 hx1.2.2 hx2.2.2) fun _ hrest m hmem => ?_
      simp [pairModListSkipC1, if_pos h, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | hmem
      · simpa [modVal] using hm
      · exact hrest m hmem
    · rw [if_neg h]
      refine soundJudge.bind (assertMersQuadLinNeg2CZero_sound env hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias (va * vb) vk vx1 vx2
        ⟨va, vb, ha.1, hb.1, rfl⟩ hk.1 hx1.1 hx2.1) fun _ hm => ?_
      refine soundJudge.bind (assertFermMulQuadLinNeg2CZeroC1_sound env hw hc.1 hc.2 af bf kf x1f qConst cBias va vb vk vx1
        (ha.2.1.resolve_left h) (hb.2.1.resolve_left h) (hk.2.1.resolve_left h) (hx1.2.1.resolve_left h)) fun _ hf => ?_
      refine soundJudge.weaken (assertPairMulQuadLinNeg2CZeroSkipC1_sound env skip _ _ ar br kr x1r x2r qConst cBias va vb vk vx1 vx2
        ha.2.2 hb.2.2 hk.2.2 hx1.2.2 hx2.2.2) fun _ hrest m hmem => ?_
      simp [pairModListSkipC1, if_neg h, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | rfl | hmem
      · simpa [modVal] using hm
      · simpa [modVal] using hf
      · exact hrest m hmem

theorem assertPairMulQuadLinNeg2CZeroSkipC1_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (hc1s : AllC1 ws)
      (a b k x1 x2 : PairVec ws) (qConst : ℕ) (cBias va vb vk vx1 vx2 : ℤ),
      PairRepresentsSkip skip env.toEnvironment a va → PairRepresentsSkip skip env.toEnvironment b vb →
      PairRepresentsSkip skip env.toEnvironment k vk → PairRepresentsSkip skip env.toEnvironment x1 vx1 →
      PairRepresentsSkip skip env.toEnvironment x2 vx2 →
      va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias = 0 →
      completeJudge env (assertPairMulQuadLinNeg2CZeroSkipC1 skip hws hc1s a b k x1 x2 qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
      exact completeJudge.pure _ trivial
  | w :: ws, skip, hws, hc1s, .cons am af ar, .cons bm bf br, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, cBias, va, vb, vk, vx1, vx2, ha, hb, hk, hx1, hx2, hzero => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    have hc := hc1s w (List.mem_cons_self ..)
    have hzeroM : va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 - ((0 : ℕ) : ℤ) * vx2 + cBias = 0 := by
      simpa using hzero
    simp only [assertPairMulQuadLinNeg2CZeroSkipC1]
    by_cases h : w = skip
    · rw [if_pos h]
      refine completeJudge.bind (assertMersQuadLinNeg2CZero_complete env hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias (va * vb) vk vx1 vx2
        ⟨va, vb, ha.1, hb.1, rfl⟩ hk.1 hx1.1 hx2.1 hzeroM) fun _ _ => ?_
      exact assertPairMulQuadLinNeg2CZeroSkipC1_complete env skip _ _ ar br kr x1r x2r qConst cBias va vb vk vx1 vx2
        ha.2.2 hb.2.2 hk.2.2 hx1.2.2 hx2.2.2 hzero
    · rw [if_neg h]
      refine completeJudge.bind (assertMersQuadLinNeg2CZero_complete env hw (some (am, some bm)) km x1m x2m qConst (slopeD * 3) 0 cBias (va * vb) vk vx1 vx2
        ⟨va, vb, ha.1, hb.1, rfl⟩ hk.1 hx1.1 hx2.1 hzeroM) fun _ _ => ?_
      refine completeJudge.bind (assertFermMulQuadLinNeg2CZeroC1_complete env hw hc.1 hc.2 af bf kf x1f qConst cBias va vb vk vx1
        (ha.2.1.resolve_left h) (hb.2.1.resolve_left h) (hk.2.1.resolve_left h) (hx1.2.1.resolve_left h) hzero) fun _ _ => ?_
      exact assertPairMulQuadLinNeg2CZeroSkipC1_complete env skip _ _ ar br kr x1r x2r qConst cBias va vb vk vx1 vx2
        ha.2.2 hb.2.2 hk.2.2 hx1.2.2 hx2.2.2 hzero

end GF2BatchTileTree.HighWindow
