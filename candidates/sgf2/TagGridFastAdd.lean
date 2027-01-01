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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagGridFastMath


section



namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Witgen GF2WitgenRns GF2RnsExtra WeierWitgen
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


















end Solution.BabyJubJubScalarMulGF2.Short

end

section


namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Witgen GF2WitgenRns GF2RnsExtra WeierWitgen
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def fastOrder2 : MontRnsWire :=
  (constWord 254 A3_nat, constWord 254 0, 0, constRns A3_nat, constRns 0)

theorem fastOrder2_affine : AffineMR fastOrder2 :=
  ⟨affine_constWord _ _, affine_constWord _ _, affine_const 0, constRns_affine _, constRns_affine _⟩

theorem fastOrder2_reads (k : ℕ) : ReadsMR k fastOrder2 :=
  ⟨reads_constWord k _ _, reads_constWord k _ _, Reads.const _ 0, constRns_reads k _, constRns_reads k _⟩

theorem fastOrder2_valid (e : Environment K) : WeierRnsWireValid e order2 fastOrder2 := by
  have hu : wordVal e (constWord 254 A3_nat) = A3_nat := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt (by unfold A3_nat; decide)]
  have hv : wordVal e (constWord 254 0) = 0 := by simp [wordVal_constWord]
  simp only [WeierRnsWireValid, fastOrder2, montRepOfEnv, hu, hv]
  refine ⟨by unfold A3_nat; decide, by exact q_pos, ?_, constRns_represents e _, constRns_represents e _⟩
  simpa [WeierRepValid, A3, A3_nat, Expression.eval] using montRepValid_order2

end Solution.BabyJubJubScalarMulGF2.Short

end
