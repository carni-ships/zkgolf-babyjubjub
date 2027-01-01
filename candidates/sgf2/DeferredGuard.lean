import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Mathlib.Tactic.LinearCombination

namespace Solution.BabyJubJubScalarMulGF2.DeferredGuard
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core

private def requireMulZero (a b : Wire) : Circuit K Unit :=
  Circuit.assertZero (a*b + 0)

private theorem requireMulZero_cost (a b : Wire) : CostIs (requireMulZero a b) ⟨0,1⟩ := fun _ => rfl
private theorem requireMulZero_elab (a b : Wire) : ElabSpec (requireMulZero a b) 0 := ⟨fun _ => rfl, fun _ => trivial⟩
private theorem requireMulZero_checked {aff : Prop} (a b : Wire) (ha : aff → Affine a) (hb : aff → Affine b) :
    Checked aff (requireMulZero a b) (fun _ => True) where
  rank h := fun _ => ⟨isR1CSRow_mul_add (ha h) (hb h) (affine_const 0), trivial⟩
  ir _ := trivial
  output _ _ := trivial
private theorem requireMulZero_safe (k : ℕ) (a b : Wire) : Safe k (requireMulZero a b) (fun _ _ => True) :=
  fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩
private theorem requireMulZero_sound (env : Environment K) (a b : Wire) :
    soundJudge env (requireMulZero a b) (fun _ => a.eval env * b.eval env = 0) := by
  intro _ hs
  exact ⟨by simpa [Expression.eval] using hs.1, trivial, trivial⟩
private theorem requireMulZero_complete (env : ProverEnvironment K) (a b : Wire)
    (h : a.eval env.toEnvironment * b.eval env.toEnvironment = 0) :
    completeJudge env (requireMulZero a b) (fun _ => True) := by
  intro _ _
  exact ⟨trivial, by simpa [Expression.eval] using h, trivial⟩

def guard (a b c d : Wire) : Circuit K Unit := do
  let u ← andGate (1+a+b) (1+b+c)
  requireMulZero u (1+c+d)

theorem guard_cost (a b c d : Wire) : CostIs (guard a b c d) ⟨1,2⟩ :=
  CostIs.bind (andGate_cost _ _) fun _ => requireMulZero_cost _ _
theorem guard_elab (a b c d : Wire) : ElabSpec (guard a b c d) 1 :=
  (ElabSpec.bind (andGate_elab _ _) fun _ => requireMulZero_elab _ _).eq rfl

theorem guard_checked {aff : Prop} (a b c d : Wire)
    (ha : aff → Affine a) (hb : aff → Affine b) (hc : aff → Affine c) (hd : aff → Affine d) :
    Checked aff (guard a b c d) (fun _ => True) :=
  Checked.bind (andGate_checked _ _ (fun h => affine_add (affine_add (affine_const _) (ha h)) (hb h))
    (fun h => affine_add (affine_add (affine_const _) (hb h)) (hc h))) fun _ hu =>
  requireMulZero_checked _ _ hu (fun h => affine_add (affine_add (affine_const _) (hc h)) (hd h))

theorem guard_safe {n : ℕ} (a b c d : Wire) (ha : Reads n a) (hb : Reads n b) (hc : Reads n c) (hd : Reads n d) :
    Safe n (guard a b c d) (fun _ _ => True) :=
  Safe.bind (andGate_safe _ _ (Reads.add (Reads.add (Reads.const _ _) ha) hb)
    (Reads.add (Reads.add (Reads.const _ _) hb) hc)) fun k _ _ _ => requireMulZero_safe k _ _

private theorem truth (a b c d : K) :
    ((1+a+b)*(1+b+c))*(1+c+d) = 0 ↔ ¬ (a=b ∧ b=c ∧ c=d) := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
  rcases f2_cases c with rfl | rfl <;> rcases f2_cases d with rfl | rfl <;> decide

theorem guard_sound (env : Environment K) (a b c d : Wire) :
    soundJudge env (guard a b c d) (fun _ => ¬ (a.eval env=b.eval env ∧ b.eval env=c.eval env ∧ c.eval env=d.eval env)) := by
  refine soundJudge.bind (andGate_sound env _ _) fun u hu =>
    soundJudge.weaken (requireMulZero_sound env u _) fun _ hz => ?_
  apply (truth _ _ _ _).mp
  simpa [Expression.eval, hu] using hz

theorem guard_complete (env : ProverEnvironment K) (a b c d : Wire)
    (h : ¬ (a.eval env.toEnvironment=b.eval env.toEnvironment ∧ b.eval env.toEnvironment=c.eval env.toEnvironment ∧ c.eval env.toEnvironment=d.eval env.toEnvironment)) :
    completeJudge env (guard a b c d) (fun _ => True) := by
  refine completeJudge.bind (andGate_complete env _ _) fun u hu => requireMulZero_complete env u _ ?_
  simpa [Expression.eval, hu] using (truth _ _ _ _).mpr h

private theorem four_bit_range (a b c d : K) (lo v : ℕ)
    (hlo : lo < 2^253)
    (heq : v = lo + 2^253*a.val + 2^254*b.val + 2^255*c.val + 2^256*d.val) :
    (¬ (a=b ∧ b=c ∧ c=d)) ↔ 2^253 ≤ v ∧ v < 15*2^253 := by
  have hv : (1 : K).val = 1 := by decide
  rcases f2_cases a with rfl | rfl <;>
  rcases f2_cases b with rfl | rfl <;>
  rcases f2_cases c with rfl | rfl <;>
  rcases f2_cases d with rfl | rfl <;>
  simp only [ZMod.val_zero, hv] at heq <;>
  norm_num at heq hlo ⊢ <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem word_guard_iff (env : Environment K) (w : Word 257) :
    (¬ (w[253].eval env=w[254].eval env ∧ w[254].eval env=w[255].eval env ∧
       w[255].eval env=w[256].eval env)) ↔
    2^253 ≤ wordVal env w ∧ wordVal env w < 15*2^253 := by
  have heq := wordVal_pop env w
  rw [wordVal_pop env w.pop, wordVal_pop env w.pop.pop,
    wordVal_pop env w.pop.pop.pop] at heq
  simp only [Vector.getElem_pop'] at heq
  have hlo := wordVal_lt env w.pop.pop.pop.pop
  exact four_bit_range _ _ _ _ _ _ hlo heq
private theorem three_bit_range (a b c : K) (lo v : ℕ)
    (hlo : lo < 2^253)
    (heq : v = lo + 2^253*a.val + 2^254*b.val + 2^255*c.val) :
    (¬ (a=b ∧ b=c ∧ c=(0:K))) ↔ 2^253 ≤ v := by
  have hv : (1 : K).val = 1 := by decide
  have hz : (0 : K).val = 0 := by decide
  rcases f2_cases a with rfl | rfl <;>
  rcases f2_cases b with rfl | rfl <;>
  rcases f2_cases c with rfl | rfl <;>
  simp only [ZMod.val_zero, ZMod.val_one, hv, hz] at heq hlo ⊢ <;>
  norm_num at heq hlo ⊢ <;> omega

theorem word_guard256_iff (env : Environment K) (w : Word 256) :
    (¬ (w[253].eval env = w[254].eval env ∧ w[254].eval env = w[255].eval env ∧
       w[255].eval env = ((0 : Wire).eval env))) ↔
    2^253 ≤ wordVal env w := by
  have heq := wordVal_pop env w
  rw [wordVal_pop env w.pop, wordVal_pop env w.pop.pop] at heq
  simp only [Vector.getElem_pop'] at heq
  have hlo := wordVal_lt env w.pop.pop.pop
  have h0 : ((0 : Wire).eval env) = (0 : K) := rfl
  rw [h0]
  exact three_bit_range _ _ _ _ _ hlo heq

private theorem four_bit_range252 (a b c d : K) (lo v : ℕ)
    (hlo : lo < 2^252)
    (heq : v = lo + 2^252*a.val + 2^253*b.val + 2^254*c.val + 2^255*d.val) :
    (¬ (a=b ∧ b=c ∧ c=d)) ↔ 2^252 ≤ v ∧ v < 15*2^252 := by
  have hv : (1 : K).val = 1 := by decide
  rcases f2_cases a with rfl | rfl <;>
  rcases f2_cases b with rfl | rfl <;>
  rcases f2_cases c with rfl | rfl <;>
  rcases f2_cases d with rfl | rfl <;>
  simp only [ZMod.val_zero, hv] at heq hlo ⊢ <;>
  norm_num at heq hlo ⊢ <;> omega

private theorem four_bit_range251 (a b c d : K) (lo v : ℕ)
    (hlo : lo < 2^251)
    (heq : v = lo + 2^251*a.val + 2^252*b.val + 2^253*c.val + 2^254*d.val) :
    (¬ (a=b ∧ b=c ∧ c=d)) ↔ 2^251 ≤ v ∧ v < 15*2^251 := by
  have hv : (1 : K).val = 1 := by decide
  rcases f2_cases a with rfl | rfl <;>
  rcases f2_cases b with rfl | rfl <;>
  rcases f2_cases c with rfl | rfl <;>
  rcases f2_cases d with rfl | rfl <;>
  simp only [ZMod.val_zero, hv] at heq hlo ⊢ <;>
  norm_num at heq hlo ⊢ <;> omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem word_guard256_top_iff (env : Environment K) (w : Word 256) :
    (¬ (w[252].eval env=w[253].eval env ∧ w[253].eval env=w[254].eval env ∧
       w[254].eval env=w[255].eval env)) ↔
    2^252 ≤ wordVal env w ∧ wordVal env w < 15*2^252 := by
  have heq := wordVal_pop env w
  rw [wordVal_pop env w.pop, wordVal_pop env w.pop.pop,
    wordVal_pop env w.pop.pop.pop] at heq
  simp only [Vector.getElem_pop'] at heq
  have hlo := wordVal_lt env w.pop.pop.pop.pop
  exact four_bit_range252 _ _ _ _ _ _ hlo heq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem word_guard255_top_iff (env : Environment K) (w : Word 255) :
    (¬ (w[251].eval env=w[252].eval env ∧ w[252].eval env=w[253].eval env ∧
       w[253].eval env=w[254].eval env)) ↔
    2^251 ≤ wordVal env w ∧ wordVal env w < 15*2^251 := by
  have heq := wordVal_pop env w
  rw [wordVal_pop env w.pop, wordVal_pop env w.pop.pop,
    wordVal_pop env w.pop.pop.pop] at heq
  simp only [Vector.getElem_pop'] at heq
  have hlo := wordVal_lt env w.pop.pop.pop.pop
  exact four_bit_range251 _ _ _ _ _ _ hlo heq

end Solution.BabyJubJubScalarMulGF2.DeferredGuard
