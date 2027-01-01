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
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section


namespace OptOther
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def ca : ℕ := 16844677244244390442524007062882072103043144410301043074654172183949743209193
def cb : ℕ := 5207167245944361550688922101840675726116230069291695210849463345244271118934

def tagFinishXor (m : MontRnsWire) : Circuit K Unit := do
  let a ← isEqWord m.1 (constWord 254 ca)
  let b ← isEqWord m.1 (constWord 254 cb)
  assertEqWire (a + b) 1

theorem tagFinishXor_cost (m : MontRnsWire) : CostIs (tagFinishXor m) ⟨508,509⟩ := by
  unfold tagFinishXor
  exact costIs_eq (CostIs.bind (isEqWord_cost _ _) fun a =>
    CostIs.bind (isEqWord_cost _ _) fun b => assertEqWire_cost (a+b) 1) rfl


end OptOther

end

section

namespace OptOther
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem constants_differ (e : Environment K) :
    wordVal e (constWord 254 ca) ≠ wordVal e (constWord 254 cb) := by
  rw [wordVal_constWord, wordVal_constWord]
  decide

theorem xor_finish_sound (e : Environment K) (m : MontRnsWire) :
    soundJudge e (tagFinishXor m) (fun _ =>
      wordVal e m.1 = wordVal e (constWord 254 ca) ∨
      wordVal e m.1 = wordVal e (constWord 254 cb)) := by
  unfold tagFinishXor
  refine soundJudge.bind (isEqWord_sound e _ _) fun a ha => ?_
  refine soundJudge.bind (isEqWord_sound e _ _) fun b hb => ?_
  refine soundJudge.weaken (assertEqWire_sound e (a+b) 1) fun _ h => ?_
  have hsum : a.eval e + b.eval e = 1 := by simpa [Expression.eval] using h
  rcases f2_cases (a.eval e) with h0 | h1
  · right
    apply hb.mp
    simpa [h0] using hsum
  · exact Or.inl (ha.mp h1)

theorem xor_finish_complete (e : ProverEnvironment K) (m : MontRnsWire)
    (h : wordVal e.toEnvironment m.1 = wordVal e.toEnvironment (constWord 254 ca) ∨
      wordVal e.toEnvironment m.1 = wordVal e.toEnvironment (constWord 254 cb)) :
    completeJudge e (tagFinishXor m) (fun _ => True) := by
  unfold tagFinishXor
  refine completeJudge.bind (isEqWord_complete e _ _) fun a ha => ?_
  refine completeJudge.bind (isEqWord_complete e _ _) fun b hb => ?_
  have hd := constants_differ e.toEnvironment
  have hsum : a.eval e.toEnvironment + b.eval e.toEnvironment = 1 := by
    rcases h with h | h
    · have aa := ha.mpr h
      have bn : b.eval e.toEnvironment ≠ 1 := by
        intro bb
        exact hd (h.symm.trans (hb.mp bb))
      rcases f2_cases (b.eval e.toEnvironment) with bb | bb
      · simp [aa, bb]
      · exact False.elim (bn bb)
    · have bb := hb.mpr h
      have an : a.eval e.toEnvironment ≠ 1 := by
        intro aa
        exact hd ((ha.mp aa).symm.trans h)
      rcases f2_cases (a.eval e.toEnvironment) with aa | aa
      · simp [aa, bb]
      · exact False.elim (an aa)
  exact assertEqWire_complete e (a+b) 1 (by simpa [Expression.eval] using hsum)




end OptOther

end
