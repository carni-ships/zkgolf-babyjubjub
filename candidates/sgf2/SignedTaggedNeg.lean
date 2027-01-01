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
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Solution.BabyJubJubScalarMulGF2.MontComplete
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.WeierCurve
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd

/-- A tagged cell has a canonical nonzero y for every satisfying assignment. -/
theorem tagged_y_pos {e : Environment K} {Z A : Point} {m : MontWire}
    (hZ : OnCurve Z) (ha : Tagged Z A) (ann : TagAnn)
    (hm : WeierWireValid e A m) : 0 < wordVal e m.2.1 := by
  have hv := (tag_regular ha.on hm.2.2 (ha.nonzero2 hZ ann)).2
  change (wordVal e m.2.1 : Fq) ≠ 0 at hv
  have hne := hv
  by_contra h
  have heq : wordVal e m.2.1 = 0 := by omega
  exact hne (by rw [heq]; simp)

/-- Canonical integer negation for a known positive field representative. -/
theorem positive_sub_word_value (env : Environment K) (a : Word 254)
    (r : Word 254 × Wire) (hpos : 0 < wordVal env a)
    (hlt : wordVal env a < q)
    (hsub : wordVal env (constWord 254 q) + 2 ^ 254 =
      wordVal env r.1 + wordVal env a + 2 ^ 254 * (r.2.eval env).val) :
    wordVal env r.1 = q - wordVal env a ∧ 0 < wordVal env r.1 ∧
      wordVal env r.1 < q := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt q_lt_254] at hsub
  have hc := f2_val_lt (r.2.eval env)
  have hr := wordVal_lt env r.1
  have hq := q_lt_254
  have hc0 : (r.2.eval env).val = 0 ∨ (r.2.eval env).val = 1 := by omega
  rcases hc0 with h0 | h1
  · rw [h0, Nat.mul_zero, Nat.add_zero] at hsub
    omega
  · rw [h1, Nat.mul_one] at hsub
    omega

theorem positive_sub_word_sound (env : Environment K) (a : Word 254)
    (hpos : 0 < wordVal env a) (hlt : wordVal env a < q) :
    soundJudge env (subConstLeft q a) (fun r =>
      wordVal env r.1 = q - wordVal env a ∧ 0 < wordVal env r.1 ∧
        wordVal env r.1 < q) :=
  soundJudge.weaken (subConstLeft_sound env q a) fun r hr =>
    positive_sub_word_value env a r hpos hlt hr

theorem positive_sub_word_complete (env : ProverEnvironment K) (a : Word 254)
    (hpos : 0 < wordVal env.toEnvironment a) (hlt : wordVal env.toEnvironment a < q) :
    completeJudge env (subConstLeft q a) (fun r =>
      wordVal env.toEnvironment r.1 = q - wordVal env.toEnvironment a ∧
        0 < wordVal env.toEnvironment r.1 ∧ wordVal env.toEnvironment r.1 < q) :=
  completeJudge.weaken (subConstLeft_complete env q a) fun r hr =>
    positive_sub_word_value env.toEnvironment a r hpos hlt hr

/-- Negate the y-coordinate when the input's canonical y is known nonzero. -/
def positiveNeg (m : MontWire) : Circuit K MontWire := do
  let y ← subConstLeft q m.2.1
  pure (m.1, y.1, m.2.2)

theorem positiveNeg_cost (m : MontWire) : CostIs (positiveNeg m) ⟨253, 253⟩ := by
  exact costIs_eq (CostIs.bind (subConstLeft_cost q m.2.1) fun y =>
    CostIs.pure (m.1, y.1, m.2.2)) rfl

theorem positiveNeg_elab (m : MontWire) : ElabSpec (positiveNeg m) 253 := by
  exact (ElabSpec.bind (subConstLeft_elab q m.2.1) fun y =>
    ElabSpec.pure (m.1, y.1, m.2.2)).eq (by omega)

theorem positiveNeg_checked {aff : Prop} (m : MontWire) (hm : aff → AffineM m) :
    Checked aff (positiveNeg m) AffineM :=
  Checked.bind (subConstLeft_checked q m.2.1 (fun h => (hm h).2.1)) fun y hy =>
  Checked.pure (m.1, y.1, m.2.2) fun h => ⟨(hm h).1, (hy h).1, (hm h).2.2⟩

theorem positiveNeg_safe {n : ℕ} (m : MontWire) (hm : ReadsM n m) :
    Safe n (positiveNeg m) ReadsM := by
  refine Safe.bind (subConstLeft_safe q m.2.1 hm.2.1)
    fun k hk y hy => ?_
  have hmk := readsM_mono hm hk
  exact Safe.pure (m.1, y.1, m.2.2) fun _ ht =>
    ⟨readsW_mono hmk.1 ht, readsW_mono hy.1 ht, hmk.2.2.mono ht⟩

theorem positiveNeg_valid (env : Environment K) (P : Point) (m : MontWire)
    (y : Word 254) (hm : WeierWireValid env P m)
    (hy : wordVal env y = q - wordVal env m.2.1)
    (hylt : wordVal env y < q) :
    WeierWireValid env (edNeg P) (m.1, y, m.2.2) := by
  refine ⟨hm.1, hylt, ?_⟩
  have hc : (wordVal env y : Fq) = -(wordVal env m.2.1 : Fq) := by
    rw [hy, Nat.cast_sub (Nat.le_of_lt hm.2.1), ZMod.natCast_self, zero_sub]
  have hn := weierRepValid_neg hm.2.2
  change WeierRepValid (edNeg P)
    ⟨(wordVal env m.1 : Fq), (wordVal env y : Fq),
      decide (m.2.2.eval env = 1)⟩
  rw [hc]
  exact hn

theorem positiveNeg_sound (env : Environment K) (P : Point) (m : MontWire)
    (hm : WeierWireValid env P m) (hpos : 0 < wordVal env m.2.1) :
    soundJudge env (positiveNeg m) (WeierWireValid env (edNeg P)) :=
  soundJudge.bind (positive_sub_word_sound env m.2.1 hpos hm.2.1) fun r hr =>
    soundJudge.pure _ (positiveNeg_valid env P m r.1 hm hr.1 hr.2.2)

theorem positiveNeg_complete (env : ProverEnvironment K) (P : Point) (m : MontWire)
    (hm : WeierWireValid env.toEnvironment P m)
    (hpos : 0 < wordVal env.toEnvironment m.2.1) :
    completeJudge env (positiveNeg m) (WeierWireValid env.toEnvironment (edNeg P)) :=
  completeJudge.bind (positive_sub_word_complete env m.2.1 hpos hm.2.1) fun r hr =>
    completeJudge.pure _ (positiveNeg_valid env.toEnvironment P m r.1 hm hr.1 hr.2.2)

end Solution.BabyJubJubScalarMulGF2.Short
