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
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TangentWindow

open Challenge.CostR1CS
open Solution.BabyJubJubScalarMulGF2
open GF2RnsVec GF2RnsExtra GF2Arith GF2RnsMul GF2RnsNaf GF2RnsKara
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

-- This is only the numerical CRT basis, not a selective RNS circuit.
def retainedWithoutPlus31 : ℕ :=
  listLcm ((rnsModListTrunc 32).erase (2^31+1))

-- The old broad residual range alone cannot recover an integer from the
-- remaining congruences: the nonzero remaining LCM is already below 2^508.
theorem retained_modulus_range : 0 < retainedWithoutPlus31 ∧
    retainedWithoutPlus31 < 2^508 := by
  norm_num [retainedWithoutPlus31, rnsModListTrunc, pairModList, fermModList,
    listLcm]

theorem retained_congruence_not_unique :
    ∃ n : ℕ, 0 < n ∧ n < 2^508 ∧ retainedWithoutPlus31 ∣ n := by
  exact ⟨retainedWithoutPlus31, retained_modulus_range.1,
    retained_modulus_range.2, dvd_refl _⟩







