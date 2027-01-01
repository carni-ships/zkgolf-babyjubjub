import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.DiagonalSemantics
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleLinear

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators
attribute [local irreducible] highCoeffA highCoeffB
set_option maxHeartbeats 800000

private theorem stripUpper (n m h width : ℕ) (f : ℕ → ℕ → ℕ)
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

theorem actualRectangle33 (env : Environment K) (a b : List Wire)
    (ha : a.length = 33) (hb : b.length = 33) :
    (bucketValue env (rectangleBuckets a b 33 0 42) : ℤ) +
      2 * (∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
        if 33 ≤ i+j then (2:ℤ)^(i+j-33) *
          (((a.getD i 0).eval env).val : ℤ) * (((b.getD j 0).eval env).val : ℤ)
        else 0) +
      (∑ i ∈ Finset.range 33, (((a.getD i 0).eval env).val : ℤ)) +
      (∑ j ∈ Finset.range 33, (((b.getD j 0).eval env).val : ℤ)) =
    (∑ i ∈ Finset.range 33, (2:ℤ)^i * (((a.getD i 0).eval env).val : ℤ)) +
      (∑ j ∈ Finset.range 33, (2:ℤ)^j * (((b.getD j 0).eval env).val : ℤ)) := by
  have hp := rectangleBuckets_polarization env a b 33 0 42
  rw [ha,hb] at hp
  have h1 := stripUpper 33 33 33 42
    (fun i j => 2^(i+j-33) * ((a.getD i 0).eval env).val * ((b.getD j 0).eval env).val) (by omega)
  have h2 := stripUpper 33 33 33 42
    (fun i j => 2^(i+j-33) * (((a.getD i 0).eval env).val + ((b.getD j 0).eval env).val)) (by omega)
  simp only [Nat.add_zero] at hp
  rw [h1, h2] at hp
  have hpz : (bucketValue env (rectangleBuckets a b 33 0 42) : ℤ) +
      2 * (∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
        if 33 ≤ i+j then (2:ℤ)^(i+j-33) *
          (((a.getD i 0).eval env).val : ℤ) * (((b.getD j 0).eval env).val : ℤ) else 0) =
      ∑ i ∈ Finset.range 33, ∑ j ∈ Finset.range 33,
        if 33 ≤ i+j then (2:ℤ)^(i+j-33) *
          ((((a.getD i 0).eval env).val : ℤ) + (((b.getD j 0).eval env).val : ℤ)) else 0 := by
    exact_mod_cast hp
  have hl := highLinear33 (fun i => (((a.getD i 0).eval env).val : ℤ))
    (fun j => (((b.getD j 0).eval env).val : ℤ))
  rw [← hpz] at hl
  exact hl
end GF2BatchTileTree.HighWindow
