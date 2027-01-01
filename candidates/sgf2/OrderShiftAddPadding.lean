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
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace OptOrderShiftAddPadding
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderShiftAddAccumulator

set_option maxRecDepth 8192

/-- Pad an accumulator to the next step's slice boundary without gates. -/
def paddedAccumulator {n s : ℕ} (acc : Word n) (h : n ≤ s + 127) : Word (s + 127) :=
  (by have heq : n + (s + 127 - n) = s + 127 := by omega
      exact heq ▸ zextWord acc (s + 127 - n))

theorem zext_cast_value {n k t : ℕ} (env : Environment K) (acc : Word n)
    (heq : n + k = t) : wordVal env (heq ▸ zextWord acc k) = wordVal env acc := by
  cases heq
  exact wordVal_zextWord env acc k

theorem zext_cast_affine {n k t : ℕ} (acc : Word n) (heq : n + k = t)
    (ha : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW acc) :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (heq ▸ zextWord acc k) := by
  cases heq
  exact affine_zextWord ha k

theorem zext_cast_reads {n k t m : ℕ} (acc : Word n) (heq : n + k = t)
    (ha : ReadsW m acc) : ReadsW m (heq ▸ zextWord acc k) := by
  cases heq
  exact reads_zextWord ha k

theorem paddedAccumulator_value {n s : ℕ} (env : Environment K) (acc : Word n)
    (h : n ≤ s + 127) : wordVal env (paddedAccumulator acc h) = wordVal env acc :=
  zext_cast_value env acc _

theorem paddedAccumulator_affine {n s : ℕ} (acc : Word n) (h : n ≤ s + 127)
    (ha : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW acc) :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (paddedAccumulator acc h) :=
  zext_cast_affine acc _ ha

theorem paddedAccumulator_reads {n s m : ℕ} (acc : Word n) (h : n ≤ s + 127)
    (ha : ReadsW m acc) : ReadsW m (paddedAccumulator acc h) :=
  zext_cast_reads acc _ ha















end OptOrderShiftAddPadding











