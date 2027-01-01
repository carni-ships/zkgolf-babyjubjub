import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.CheckRelation
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Reduce
import Solution.BabyJubJubScalarMulGF2.ShortBits

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open GF2Witgen

abbrev Coeffs := Word 126 × Word 126 × Wire

def certificate (e : Environment K) (k : Word 254) (z : Coeffs) : Prop :=
  let n := wordVal e z.1
  let d := wordVal e z.2.1
  let s := (z.2.2.eval e).val
  0 < d ∧ ∃ c : ℕ, wordVal e k / 8 * d + n*s = order*c + n*(1-s)

theorem bit_flip (e : Environment K) (s : Wire) :
    ((1+s).eval e).val = 1 - (s.eval e).val := by
  change ((1 : K) + s.eval e).val = _
  rcases f2_cases (s.eval e) with h|h <;> rw [h] <;> decide

theorem checked_iff (e : Environment K) (k : Word 254) (n d : Word 126) (c : Word 127)
    (s : Wire) : CheckedRelation e k n d c s ↔
      0 < wordVal e d ∧ wordVal e k * wordVal e d + wordVal e n * (s.eval e).val =
        order * wordVal e c + wordVal e n * (1-(s.eval e).val) := by
  unfold CheckedRelation
  rw [bit_flip, Nat.mul_comm (wordVal e n) (s.eval e).val,
      Nat.mul_comm (wordVal e n) (1 - _)]
  rfl










def AffineCoeffs (z : Coeffs) := GF2Core.AffineW z.1 ∧ GF2Core.AffineW z.2.1 ∧ Affine z.2.2
def ReadsCoeffs (m : ℕ) (z : Coeffs) := ReadsW m z.1 ∧ ReadsW m z.2.1 ∧ Reads m z.2.2

theorem readsCoeffs_mono {m j : ℕ} {z : Coeffs} (hz : ReadsCoeffs m z) (h : m ≤ j) :
    ReadsCoeffs j z := ⟨readsW_mono hz.1 h, readsW_mono hz.2.1 h, hz.2.2.mono h⟩









end Solution.BabyJubJubScalarMulGF2.Short
