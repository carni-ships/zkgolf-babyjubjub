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
import Solution.BabyJubJubScalarMulGF2.ShortBits

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Select the point or infinity by changing only the infinity bit. -/
def tagCond (b : Wire) (p : MontRnsWire) : Circuit K MontRnsWire := do
  let t ← andGate b (1 + p.2.2.1)
  pure (p.1, p.2.1, 1 + t, p.2.2.2.1, p.2.2.2.2)

theorem tagCond_cost (b : Wire) (p : MontRnsWire) : CostIs (tagCond b p) ⟨1,1⟩ :=
  costIs_eq (CostIs.bind (andGate_cost b _) fun _ => CostIs.pure _) (count_add_zero _)

theorem tagCond_elab (b : Wire) (p : MontRnsWire) : ElabSpec (tagCond b p) 1 :=
  ElabSpec.eq (ElabSpec.bind (andGate_elab b _) fun _ => ElabSpec.pure _) (by omega)

theorem tagCond_checked {aff : Prop} (b : Wire) (p : MontRnsWire)
    (hb : aff → Affine b) (hp : aff → AffineMR p) : Checked aff (tagCond b p) AffineMR :=
  Checked.bind (andGate_checked b _ hb (fun h => affine_add (affine_const 1) (hp h).2.2.1)) fun t ht =>
  Checked.pure _ fun h => ⟨(hp h).1, (hp h).2.1, affine_add (affine_const 1) (ht h), (hp h).2.2.2.1, (hp h).2.2.2.2⟩

theorem tagCond_safe {n : ℕ} (b : Wire) (p : MontRnsWire)
    (hb : Reads n b) (hp : ReadsMR n p) : Safe n (tagCond b p) ReadsMR :=
  Safe.bind (andGate_safe b _ hb (Reads.add (Reads.const n 1) hp.2.2.1)) fun _ h t ht =>
  Safe.pure _ fun _ h' => ⟨readsW_mono hp.1 (le_trans h h'), readsW_mono hp.2.1 (le_trans h h'),
    Reads.add (Reads.const _ 1) (ht.mono h'), rnsReads_mono (le_trans h h') hp.2.2.2.1,
    rnsReads_mono (le_trans h h') hp.2.2.2.2⟩

theorem tagCond_valid (e : Environment K) (P : Point) (b t : Wire) (p : MontRnsWire)
    (hp : WeierRnsWireValid e P p) (ht : t.eval e = (b.eval e) * ((1 + p.2.2.1).eval e)) :
    WeierRnsWireValid e (smul (b.eval e).val P) (p.1, p.2.1, 1 + t, p.2.2.2.1, p.2.2.2.2) := by
  rcases f2_cases (b.eval e) with hb | hb
  · have ht0 : t.eval e = 0 := by simp [ht, hb]
    refine ⟨hp.1, hp.2.1, ?_, hp.2.2.2.1, hp.2.2.2.2⟩
    rw [hb]
    change WeierRepValid zero ⟨(wordVal e p.1 : Fq), (wordVal e p.2.1 : Fq), decide ((1 + t).eval e = 1)⟩
    simp only [Expression.eval, ht0, add_zero, decide_true]
    exact weierRepValid_zero _ _
  · have ht1 : (1 + t).eval e = p.2.2.1.eval e := by
      have hh (x : K) : 1 + (1 + x) = x := by
        rcases f2_cases x with hx | hx <;> rw [hx] <;> decide
      simp only [Expression.eval, ht, hb, one_mul]
      exact hh _
    refine ⟨hp.1, hp.2.1, ?_, hp.2.2.2.1, hp.2.2.2.2⟩
    rw [hb]
    change WeierRepValid (smul 1 P) ⟨(wordVal e p.1 : Fq), (wordVal e p.2.1 : Fq), decide ((1 + t).eval e = 1)⟩
    rw [ht1]
    simpa only [smul, GroupLaw.zero_add, montRepOfEnv] using hp.2.2.1

theorem tagCond_sound (e : Environment K) (P : Point) (b : Wire) (p : MontRnsWire)
    (hp : WeierRnsWireValid e P p) :
    soundJudge e (tagCond b p) (WeierRnsWireValid e (smul (b.eval e).val P)) :=
  soundJudge.bind (andGate_sound e b _) fun t ht =>
  soundJudge.pure _ (tagCond_valid e P b t p hp ht)

theorem tagCond_complete (e : ProverEnvironment K) (P : Point) (b : Wire) (p : MontRnsWire)
    (hp : WeierRnsWireValid e.toEnvironment P p) :
    completeJudge e (tagCond b p) (WeierRnsWireValid e.toEnvironment (smul (b.eval e.toEnvironment).val P)) :=
  completeJudge.bind (andGate_complete e b _) fun t ht =>
  completeJudge.pure _ (tagCond_valid e.toEnvironment P b t p hp ht)










































attribute [local irreducible] toMontRns weierDblRns













end Solution.BabyJubJubScalarMulGF2.Short






