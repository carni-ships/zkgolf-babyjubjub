import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.OperandSplit
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.SquareTriangleBounds

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators

/-- A checked high square extends to a full word with a bounded discarded tail. -/
theorem square_tail_bound (M U A D F : ℤ)
    (hM : 1 ≤ M) (hU : 0 ≤ U) (hA : 0 ≤ A ∧ A ≤ M)
    (hD : 0 ≤ D ∧ D ≤ U)
    (he : 0 ≤ M*F-A*A) (he' : 2*(M*F-A*A) ≤ 33*M) :
    -3*M*U^2 ≤ M*U^2*F-(A*U+D)^2 ∧
      M*U^2*F-(A*U+D)^2 ≤ 17*M*U^2 := by
  have hu2 : 0 ≤ U^2 := sq_nonneg U
  have hd : 0 ≤ D := hD.1
  have h1 : 0 ≤ (M-A)*U*D := mul_nonneg (mul_nonneg (sub_nonneg.mpr hA.2) hU) hd
  have h2 : 0 ≤ (U-D)*D := mul_nonneg (sub_nonneg.mpr hD.2) hd
  have h3 : 0 ≤ (M-1)*U^2 := mul_nonneg (sub_nonneg.mpr hM) hu2
  have h4 : 0 ≤ (M*F-A*A)*U^2 := mul_nonneg he hu2
  have h5 : 0 ≤ (33*M-2*(M*F-A*A))*U^2 :=
    mul_nonneg (sub_nonneg.mpr he') hu2
  have h6 : 0 ≤ A*U*D := mul_nonneg (mul_nonneg hA.1 hU) hd
  have h8 : 0 ≤ M*U*(U-D) := mul_nonneg (mul_nonneg (by omega) hU) (sub_nonneg.mpr hD.2)
  have h7 : 0 ≤ D^2 := sq_nonneg D
  constructor <;> ring_nf at * <;> nlinarith

attribute [local irreducible] highValue

/-- Full split-word bound for the actual h=33 XOR triangle. -/
theorem square_split_words (env : Environment K) {lo : Nat}
    (a0 : Word lo) (a1 : Word 33) :
    let U : ℤ := (2:ℤ)^lo
    let A : ℤ := wordVal env (a0 ++ a1)
    let H := highValue env a1.toList 33
    let R : ℤ := bucketValue env (triangleBuckets a1.toList 33 42);
    -3*(2:ℤ)^33*U^2 ≤ (2:ℤ)^33*U^2*(H-R)-A^2 ∧
      (2:ℤ)^33*U^2*(H-R)-A^2 ≤ 17*(2:ℤ)^33*U^2 := by
  have hs := operand_split env a0 a1
  have hh := actualSquare33_interval env a1.toList (by simp)
  have hh' : 0 ≤ (2:ℤ)^33*(highValue env a1.toList 33 -
      (bucketValue env (triangleBuckets a1.toList 33 42) : ℤ)) -
      highValue env a1.toList 33 * highValue env a1.toList 33 ∧
      2*((2:ℤ)^33*(highValue env a1.toList 33 -
      (bucketValue env (triangleBuckets a1.toList 33 42) : ℤ)) -
      highValue env a1.toList 33 * highValue env a1.toList 33) ≤ 33*(2:ℤ)^33 := by
    simpa only [highValue] using hh
  have h := square_tail_bound ((2:ℤ)^33) ((2:ℤ)^lo) (highValue env a1.toList 33)
    (wordVal env a0) (highValue env a1.toList 33 - bucketValue env (triangleBuckets a1.toList 33 42))
    (by norm_num) (by positivity) ⟨hs.2.2.2.1, le_of_lt hs.2.2.2.2⟩
    ⟨hs.2.1, le_of_lt hs.2.2.1⟩ hh'.1 hh'.2
  dsimp only
  rw [hs.1]
  exact h
end GF2BatchTileTree.HighWindow
