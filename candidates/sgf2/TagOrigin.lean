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
import Solution.BabyJubJubScalarMulGF2.TagMath

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Witgen GF2WitgenRns GF2RnsExtra WeierWitgen

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def tagU : ℕ :=
  16844677244244390442524007062882072103043144410301043074654172183949743209193

private def tagV : ℕ :=
  19553075982901636850519498366719937102255167747525213524582543231311411567050

def tagOrigin : MontRnsWire :=
  (constWord 254 tagU, constWord 254 tagV, 0, constRns tagU, constRns tagV)

theorem tagOrigin_affine : AffineMR tagOrigin :=
  ⟨affine_constWord _ _, affine_constWord _ _, affine_const 0, constRns_affine _, constRns_affine _⟩

theorem tagOrigin_reads (k : ℕ) : ReadsMR k tagOrigin :=
  ⟨reads_constWord k _ _, reads_constWord k _ _, Reads.const _ 0, constRns_reads k _, constRns_reads k _⟩

private theorem tagRep : WeierRepValid tagT ⟨tagU, tagV, false⟩ := by
  have hn : tagT ≠ zero := by unfold tagT zero; decide
  have ho : tagT ≠ order2 := by unfold tagT order2; decide
  simp only [WeierRepValid, MontRepValid, hn, ho, if_false, edToMont]
  refine ⟨True.intro, ?_, ?_⟩
  · apply (eq_div_iff (by unfold tagT; decide)).mpr
    unfold tagT tagU A3 A3_nat
    decide
  · apply (eq_div_iff (by unfold tagT; decide)).mpr
    unfold tagT tagV
    decide

theorem tagOrigin_valid (e : Environment K) : WeierRnsWireValid e tagT tagOrigin := by
  have hu : wordVal e (constWord 254 tagU) = tagU := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt (by unfold tagU; decide)]
  have hv : wordVal e (constWord 254 tagV) = tagV := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt (by unfold tagV; decide)]
  simp only [WeierRnsWireValid, tagOrigin, montRepOfEnv, hu, hv]
  exact ⟨by unfold tagU; decide, by unfold tagV; decide, tagRep,
    constRns_represents e _, constRns_represents e _⟩

end Solution.BabyJubJubScalarMulGF2.Short

