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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwap
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- The XOR-recovered word is the other input when the first has the selected value. -/
theorem oddSwap_recover_word (e : Environment K) {n : ℕ} (v b a : Word n)
    (keep : Prop) [Decidable keep]
    (ha : wordVal e a = if keep then wordVal e v else wordVal e b) :
    wordVal e (xorWord (xorWord v b) a) = if keep then wordVal e b else wordVal e v := by
  by_cases hk : keep
  · simp only [hk, if_true] at ha ⊢
    apply wordVal_ext
    intro i hi
    have hv := wordVal_testBit e v i hi
    have haa := wordVal_testBit e a i hi
    rw [ha] at haa
    have hbit : a[i].eval e = v[i].eval e := by
      rcases f2_cases (a[i].eval e) with h0 | h1 <;>
        rcases f2_cases (v[i].eval e) with h2 | h3 <;> simp_all [f2_add_self]
    simp only [xorWord, Vector.getElem_ofFn, Expression.eval, hbit]
    rcases f2_cases (v[i].eval e) with h0 | h1 <;>
      rcases f2_cases (b[i].eval e) with h2 | h3 <;> simp_all [f2_add_self]
  · simp only [hk, if_false] at ha ⊢
    apply wordVal_ext
    intro i hi
    have hv := wordVal_testBit e b i hi
    have haa := wordVal_testBit e a i hi
    rw [ha] at haa
    have hbit : a[i].eval e = b[i].eval e := by
      rcases f2_cases (a[i].eval e) with h0 | h1 <;>
        rcases f2_cases (b[i].eval e) with h2 | h3 <;> simp_all [f2_add_self]
    simp only [xorWord, Vector.getElem_ofFn, Expression.eval, hbit]
    rcases f2_cases (v[i].eval e) with h0 | h1 <;>
      rcases f2_cases (b[i].eval e) with h2 | h3 <;> simp_all [f2_add_self]

theorem oddSwapWords_sound (e : Environment K) (v b : Word 126) :
    soundJudge e (oddSwapWords v b) (fun r =>
      wordVal e r.1 = (if v[0].eval e = 1 then wordVal e v else wordVal e b) ∧
      wordVal e r.2 = (if v[0].eval e = 1 then wordVal e b else wordVal e v)) := by
  unfold oddSwapWords
  refine soundJudge.bind (muxWord_sound e v[0] v b) fun a ha => ?_
  exact soundJudge.pure _ ⟨ha, oddSwap_recover_word e v b a _ ha⟩

theorem oddSwapWords_complete (e : ProverEnvironment K) (v b : Word 126) :
    completeJudge e (oddSwapWords v b) (fun r =>
      wordVal e.toEnvironment r.1 = (if v[0].eval e.toEnvironment = 1 then wordVal e.toEnvironment v else wordVal e.toEnvironment b) ∧
      wordVal e.toEnvironment r.2 = (if v[0].eval e.toEnvironment = 1 then wordVal e.toEnvironment b else wordVal e.toEnvironment v)) := by
  unfold oddSwapWords
  refine completeJudge.bind (muxWord_complete e v[0] v b) fun a ha => ?_
  exact completeJudge.pure _ ⟨ha, oddSwap_recover_word e.toEnvironment v b a _ ha⟩

/-- Semantic values of both complete points, including the infinity bit. -/
def OddSwapPointValues (e : Environment K) (s : Wire) (p q : MontWire)
    (r : MontWire × MontWire) : Prop :=
  wordVal e r.1.1 = (if s.eval e = 1 then wordVal e p.1 else wordVal e q.1) ∧
  wordVal e r.1.2.1 = (if s.eval e = 1 then wordVal e p.2.1 else wordVal e q.2.1) ∧
  r.1.2.2.eval e = (if s.eval e = 1 then p.2.2.eval e else q.2.2.eval e) ∧
  wordVal e r.2.1 = (if s.eval e = 1 then wordVal e q.1 else wordVal e p.1) ∧
  wordVal e r.2.2.1 = (if s.eval e = 1 then wordVal e q.2.1 else wordVal e p.2.1) ∧
  r.2.2.2.eval e = (if s.eval e = 1 then q.2.2.eval e else p.2.2.eval e)

theorem oddSwapPointValues_of_mux (e : Environment K) (s : Wire) (p q a : MontWire)
    (ha : wordVal e a.1 = (if s.eval e = 1 then wordVal e p.1 else wordVal e q.1) ∧
      wordVal e a.2.1 = (if s.eval e = 1 then wordVal e p.2.1 else wordVal e q.2.1) ∧
      a.2.2.eval e = (if s.eval e = 1 then p.2.2.eval e else q.2.2.eval e)) :
    OddSwapPointValues e s p q (a, (xorWord (xorWord p.1 q.1) a.1,
      xorWord (xorWord p.2.1 q.2.1) a.2.1, p.2.2 + q.2.2 + a.2.2)) := by
  refine ⟨ha.1, ha.2.1, ha.2.2, oddSwap_recover_word e p.1 q.1 a.1 _ ha.1,
    oddSwap_recover_word e p.2.1 q.2.1 a.2.1 _ ha.2.1, ?_⟩
  simp only [Expression.eval]
  by_cases h : s.eval e = 1
  · simp only [h, if_true] at ha ⊢
    rw [ha.2.2]
    rcases f2_cases (p.2.2.eval e) with h0 | h1 <;>
      rcases f2_cases (q.2.2.eval e) with h2 | h3 <;> simp_all [f2_add_self]
  · simp only [h, if_false] at ha ⊢
    rw [ha.2.2]
    rcases f2_cases (p.2.2.eval e) with h0 | h1 <;>
      rcases f2_cases (q.2.2.eval e) with h2 | h3 <;> simp_all [f2_add_self]

theorem oddSwapPoints_sound (e : Environment K) (s : Wire) (p q : MontWire) :
    soundJudge e (oddSwapPoints s p q) (OddSwapPointValues e s p q) := by
  unfold oddSwapPoints
  refine soundJudge.bind (muxMont_sound e s p q) fun a ha => ?_
  exact soundJudge.pure _ (oddSwapPointValues_of_mux e s p q a ha)

theorem oddSwapPoints_complete (e : ProverEnvironment K) (s : Wire) (p q : MontWire) :
    completeJudge e (oddSwapPoints s p q) (OddSwapPointValues e.toEnvironment s p q) := by
  unfold oddSwapPoints
  refine completeJudge.bind (muxMont_complete e s p q) fun a ha => ?_
  exact completeJudge.pure _ (oddSwapPointValues_of_mux e.toEnvironment s p q a ha)



/-- If either input is odd, honest selection supplies an odd first axis. -/
theorem oddSwap_selected_odd (e : Environment K) (v b a : Word 126)
    (ha : wordVal e a = if v[0].eval e = 1 then wordVal e v else wordVal e b)
    (hodd : v[0].eval e = 1 ∨ b[0].eval e = 1) : a[0].eval e = 1 := by
  have ht := wordVal_testBit e a 0 (by omega)
  by_cases hv : v[0].eval e = 1
  · rw [if_pos hv] at ha
    rw [ha, wordVal_testBit e v 0 (by omega), hv] at ht
    simpa using ht.symm
  · rw [if_neg hv] at ha
    have hb : b[0].eval e = 1 := hodd.resolve_left hv
    rw [ha, wordVal_testBit e b 0 (by omega), hb] at ht
    simpa using ht.symm

/-- If both original high bits vanish, so does the selected even-axis high bit. -/
theorem oddSwap_even_high_zero (e : Environment K) (v b a : Word 126)
    (ha : wordVal e a = if v[0].eval e = 1 then wordVal e b else wordVal e v)
    (hv : v[125].eval e = 0) (hb : b[125].eval e = 0) :
    a[125].eval e = 0 := by
  have ht := wordVal_testBit e a 125 (by omega)
  by_cases hs : v[0].eval e = 1
  · rw [if_pos hs] at ha
    rw [ha, wordVal_testBit e b 125 (by omega), hb] at ht
    rcases f2_cases (a[125].eval e) with h0 | h1
    · exact h0
    · simp [h1] at ht
  · rw [if_neg hs] at ha
    rw [ha, wordVal_testBit e v 125 (by omega), hv] at ht
    rcases f2_cases (a[125].eval e) with h0 | h1
    · exact h0
    · simp [h1] at ht



/-- The odd assertion accepts any honest selected word whose low bit is one. -/
theorem oddParity_assert_complete (e : ProverEnvironment K) (a : Word 126)
    (h : a[0].eval e.toEnvironment = 1) :
    completeJudge e (assertEqWire a[0] 1) (fun _ => True) := by
  apply assertEqWire_complete
  simpa [Expression.eval] using h












end GF2BatchTileTree
