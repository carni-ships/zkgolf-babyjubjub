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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.TagMath


section



namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open GF2Signed5Witgen

theorem undoSign {P : Point} (hP : OnCurve P) (s k : ℕ) :
    signedBase s (smul k (signedBase s P)) = smul k P := by
  unfold signedBase
  by_cases hs : s = 1
  · rw [if_pos hs, if_pos hs]
  rw [if_neg hs, if_neg hs, smul_edNeg hP]
  simp [edNeg]

theorem signedValue (e : Environment K) (s : Wire) (P : Point) :
    (if (1+s).eval e = 1 then edNeg P else P) = signedBase (s.eval e).val P := by
  change (if (1:K) + s.eval e = 1 then edNeg P else P) = _
  unfold signedBase
  rcases f2_cases (s.eval e) with h | h <;> rw [h] <;> simp [show (1:K).val = 1 by decide, show (1:K)+1 ≠ 1 by decide]

attribute [local irreducible] condNegMont jointMux

def signPoint (s : Wire) (m : MontWire) : Circuit K MontWire := condNegMont (1+s) m

theorem signPoint_cost (s : Wire) (m : MontWire) :
    CostIs (signPoint s m) ⟨condNegMontCost, condNegMontCost⟩ := condNegMont_cost _ m

theorem signPoint_elab (s : Wire) (m : MontWire) :
    ElabSpec (signPoint s m) condNegMontCost := condNegMont_elab _ m

theorem signPoint_checked {aff : Prop} (s : Wire) (m : MontWire)
    (hs : aff → Affine s) (hm : aff → AffineM m) :
    Checked aff (signPoint s m) AffineM :=
  condNegMont_checked _ _ (fun h => affine_add (affine_const 1) (hs h)) hm

theorem signPoint_safe {k : ℕ} (s : Wire) (m : MontWire)
    (hs : Reads k s) (hm : ReadsM k m) : Safe k (signPoint s m) ReadsM :=
  condNegMont_safe _ _ (Reads.add (Reads.const k 1) hs) hm

theorem signPoint_sound (e : Environment K) (s : Wire) (P : Point) (m : MontWire)
    (hm : WeierWireValid e P m) :
    soundJudge e (signPoint s m) (WeierWireValid e (signedBase (s.eval e).val P)) := by
  rw [← signedValue]
  exact condNegWeier_sound e _ _ _ hm

theorem signPoint_complete (e : ProverEnvironment K) (s : Wire) (P : Point) (m : MontWire)
    (hm : WeierWireValid e.toEnvironment P m) :
    completeJudge e (signPoint s m) (WeierWireValid e.toEnvironment (signedBase (s.eval e.toEnvironment).val P)) := by
  rw [← signedValue]
  exact condNegWeier_complete e _ _ _ hm

end Solution.BabyJubJubScalarMulGF2.Short

end

section


namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem joint_plus {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (i j a : ℕ) :
    add (joint P Q i j) (smul a P) = joint P Q (i+a) j := by
  have h := joint_add hP hQ i j a 0
  rw [show joint P Q a 0 = smul a P by rw [joint, smul, GroupLaw.add_zero], Nat.add_zero] at h
  exact h

end Solution.BabyJubJubScalarMulGF2.Short

end
