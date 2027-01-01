import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BChain
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

namespace OptOrderWindow7BTrunc
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderWindow7 OptOrderWindow7B

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev AffW {n : ℕ} (w : Word n) := Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW w

private theorem affine_pop {m : ℕ} {w : Word (m + 1)} (hw : AffW w) : AffW w.pop :=
  fun i hi => by simpa [Vector.getElem_pop] using hw i (Nat.lt_succ_of_lt hi)

private theorem reads_pop {m k : ℕ} {w : Word (m + 1)} (hw : ReadsW k w) : ReadsW k w.pop :=
  fun i hi => by simpa [Vector.getElem_pop] using hw i (Nat.lt_succ_of_lt hi)

private theorem affine_push {m : ℕ} {w : Word m} {x : Wire}
    (hw : AffW w) (hx : Affine x) : AffW (w.push x) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_push_lt h]; exact hw i h
  · have heq : i = m := by omega
    subst heq; rw [Vector.getElem_push_eq]; exact hx

private theorem reads_push {m k : ℕ} {w : Word m} {x : Wire}
    (hw : ReadsW k w) (hx : Reads k x) : ReadsW k (w.push x) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_push_lt h]; exact hw i h
  · have heq : i = m := by omega
    subst heq; rw [Vector.getElem_push_eq]; exact hx

private theorem f2_three_sum_val (x y z : K)
    (h : x.val + y.val + z.val < 2) :
    (x + y + z).val = x.val + y.val + z.val := by
  have hv := f2_fullAdder_val x y z
  have hq : 0 ≤ (((x + z) * (y + z) + z).val) := Nat.zero_le _
  omega

/-- Addition of two `n`-bit words returning the low `n` sum bits only. Cost `⟨n - 1, n - 1⟩`.
    Exact when the natural-number sum is below `2^n`. -/
def addWordTrunc : {n : ℕ} → Word n → Word n → Circuit K (Word n)
  | 0, _, _ => pure #v[]
  | m + 1, a, b => do
      let r ← rippleAddCin a.pop b.pop 0
      pure (r.1.push (a[m] + b[m] + r.2))

theorem addWordTrunc_cost : {n : ℕ} → (a b : Word n) →
    CostIs (addWordTrunc a b) ⟨n - 1, n - 1⟩
  | 0, _, _ => CostIs.pure #v[]
  | m + 1, a, b => by
      apply costIs_eq
        (CostIs.bind (rippleAddCin_cost a.pop b.pop 0) fun r => CostIs.pure _)
      simp [Count.add_zero]

theorem addWordTrunc_elab : {n : ℕ} → (a b : Word n) →
    ElabSpec (addWordTrunc a b) (n - 1)
  | 0, _, _ => ElabSpec.pure #v[]
  | m + 1, a, b => by
      apply ElabSpec.eq
        (ElabSpec.bind (rippleAddCin_elab a.pop b.pop 0) fun r => ElabSpec.pure _)
      simp

theorem addWordTrunc_checked {aff : Prop} : {n : ℕ} → (a b : Word n) →
    (aff → AffW a) → (aff → AffW b) →
    Checked aff (addWordTrunc a b) (fun out => AffW out)
  | 0, _, _, _, _ => Checked.pure #v[] (fun _ => by
      intro i hi; exact absurd hi (by omega))
  | m + 1, a, b, ha, hb => by
      apply Checked.bind
        (rippleAddCin_checked a.pop b.pop 0
          (fun h => affine_pop (ha h)) (fun h => affine_pop (hb h))
          (fun _ => affine_const 0))
      intro r hr
      apply Checked.pure
      intro h
      exact affine_push (hr h).1
        (affine_add (affine_add (ha h m (by omega)) (hb h m (by omega))) (hr h).2)

theorem addWordTrunc_safe : {n : ℕ} → (a b : Word n) → {k : ℕ} →
    ReadsW k a → ReadsW k b →
    Safe k (addWordTrunc a b) (fun k' out => ReadsW k' out)
  | 0, _, _, _, _, _ => Safe.pure #v[] (fun k' _ i hi => absurd hi (by omega))
  | m + 1, a, b, k, ha, hb => by
      apply Safe.bind
        (rippleAddCin_safe a.pop b.pop 0 (reads_pop ha) (reads_pop hb) (Reads.const k 0))
      intro k1 hk1 r hr
      apply Safe.pure
      intro k' hk' i hi
      by_cases h : i < m
      · rw [Vector.getElem_push_lt h]
        exact (hr.1 i h).mono hk'
      · have heq : i = m := by omega
        subst heq
        rw [Vector.getElem_push (by omega)]
        rw [dif_neg (by omega)]
        exact (((ha i (by omega)).mono (le_trans hk1 hk')).add
          ((hb i (by omega)).mono (le_trans hk1 hk'))).add ((hr.2).mono hk')

theorem addWordTrunc_sound (env : Environment K) : {n : ℕ} → (a b : Word n) →
    wordVal env a + wordVal env b < 2^n →
    soundJudge env (addWordTrunc a b) (fun out =>
      wordVal env out = wordVal env a + wordVal env b)
  | 0, a, b, _ => soundJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, a, b, hbound => by
      apply soundJudge.bind (rippleAddCin_sound env a.pop b.pop 0) fun r hr =>
        soundJudge.pure _ ?_
      simp only [Expression.eval] at hr
      have h0 : (0 : K).val = 0 := rfl
      simp only [Nat.add_sub_cancel, h0, Nat.add_zero] at hr
      have hr' : wordVal env a.pop + wordVal env b.pop =
          wordVal env r.1 + 2^m * (r.2.eval env).val := by omega
      rw [wordVal_pop env a, wordVal_pop env b] at hbound
      have htot : wordVal env r.1 +
          2^m * ((r.2.eval env).val + (a[m].eval env).val + (b[m].eval env).val) < 2^(m+1) := by
        nlinarith [hbound, hr']
      have hS : (r.2.eval env).val + (a[m].eval env).val + (b[m].eval env).val < 2 := by
        by_contra hge
        have h2 : 2 ≤ (r.2.eval env).val + (a[m].eval env).val + (b[m].eval env).val := by omega
        have hpow : 2^(m + 1) = 2^m * 2 := by rw [pow_succ']; ring
        have hmul : 2^m * 2 ≤ 2^m * ((r.2.eval env).val + (a[m].eval env).val + (b[m].eval env).val) :=
          Nat.mul_le_mul_left _ h2
        have hrlt : wordVal env r.1 < 2^m := wordVal_lt env r.1
        omega
      have hfield : ((a[m].eval env) + (b[m].eval env) + (r.2.eval env)).val =
          (a[m].eval env).val + (b[m].eval env).val + (r.2.eval env).val :=
        f2_three_sum_val _ _ _ (by omega)
      rw [wordVal_push]
      have hfield' : ((a[m] + b[m] + r.2).eval env).val =
          (a[m].eval env).val + (b[m].eval env).val + (r.2.eval env).val := by
        simpa only [Expression.eval] using hfield
      rw [hfield', wordVal_pop env a, wordVal_pop env b]
      simp only [Nat.add_sub_cancel]
      nlinarith [hr']

theorem addWordTrunc_complete (env : ProverEnvironment K) : {n : ℕ} → (a b : Word n) →
    wordVal env.toEnvironment a + wordVal env.toEnvironment b < 2^n →
    completeJudge env (addWordTrunc a b) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment a + wordVal env.toEnvironment b)
  | 0, a, b, _ => completeJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, a, b, hbound => by
      apply completeJudge.bind (rippleAddCin_complete env a.pop b.pop 0) fun r hr =>
        completeJudge.pure _ ?_
      simp only [Expression.eval] at hr
      have h0 : (0 : K).val = 0 := rfl
      simp only [Nat.add_sub_cancel, h0, Nat.add_zero] at hr
      have hr' : wordVal env.toEnvironment a.pop + wordVal env.toEnvironment b.pop =
          wordVal env.toEnvironment r.1 + 2^m * (r.2.eval env.toEnvironment).val := by omega
      rw [wordVal_pop env.toEnvironment a, wordVal_pop env.toEnvironment b] at hbound
      have htot : wordVal env.toEnvironment r.1 +
          2^m * ((r.2.eval env.toEnvironment).val + (a[m].eval env.toEnvironment).val +
            (b[m].eval env.toEnvironment).val) < 2^(m+1) := by
        nlinarith [hbound, hr']
      have hS : (r.2.eval env.toEnvironment).val +
          (a[m].eval env.toEnvironment).val + (b[m].eval env.toEnvironment).val < 2 := by
        by_contra hge
        have h2 : 2 ≤ (r.2.eval env.toEnvironment).val +
            (a[m].eval env.toEnvironment).val + (b[m].eval env.toEnvironment).val := by omega
        have hpow : 2^(m + 1) = 2^m * 2 := by rw [pow_succ']; ring
        have hmul : 2^m * 2 ≤ 2^m * ((r.2.eval env.toEnvironment).val +
            (a[m].eval env.toEnvironment).val + (b[m].eval env.toEnvironment).val) :=
          Nat.mul_le_mul_left _ h2
        have hrlt : wordVal env.toEnvironment r.1 < 2^m := wordVal_lt env.toEnvironment r.1
        omega
      have hfield : ((a[m].eval env.toEnvironment) + (b[m].eval env.toEnvironment) +
          (r.2.eval env.toEnvironment)).val =
          (a[m].eval env.toEnvironment).val + (b[m].eval env.toEnvironment).val +
            (r.2.eval env.toEnvironment).val :=
        f2_three_sum_val _ _ _ (by omega)
      rw [wordVal_push]
      have hfield' : ((a[m] + b[m] + r.2).eval env.toEnvironment).val =
          (a[m].eval env.toEnvironment).val + (b[m].eval env.toEnvironment).val +
            (r.2.eval env.toEnvironment).val := by
        simpa only [Expression.eval] using hfield
      rw [hfield', wordVal_pop env.toEnvironment a, wordVal_pop env.toEnvironment b]
      simp only [Nat.add_sub_cancel]
      nlinarith [hr']

/-- A truncated shift/add step: adds `a` to the high part above `s` with a `w`-bit
    no-carry-out adder, producing `s + w` bits. Cost `⟨w - 1, w - 1⟩`. -/
def shiftAddStepTrunc {s w : ℕ} (low : Word s) (high a : Word w) :
    Circuit K (Word (s + w)) := do
  let upper ← addWordTrunc high a
  pure (low ++ upper)

theorem shiftAddStepTrunc_cost {s w : ℕ} (low : Word s) (high a : Word w) :
    CostIs (shiftAddStepTrunc low high a) ⟨w - 1, w - 1⟩ := by
  apply costIs_eq
    (CostIs.bind (addWordTrunc_cost high a) fun upper => CostIs.pure (low ++ upper))
  rfl

theorem shiftAddStepTrunc_elab {s w : ℕ} (low : Word s) (high a : Word w) :
    ElabSpec (shiftAddStepTrunc low high a) (w - 1) := by
  apply ElabSpec.eq
    (ElabSpec.bind (addWordTrunc_elab high a) fun upper => ElabSpec.pure (low ++ upper))
  omega

theorem shiftAddStepTrunc_checked {s w : ℕ} {aff : Prop} (low : Word s) (high a : Word w)
    (hlow : aff → AffW low) (hhigh : aff → AffW high) (ha : aff → AffW a) :
    Checked aff (shiftAddStepTrunc low high a) (fun out => AffW out) := by
  apply Checked.bind (addWordTrunc_checked high a hhigh ha)
  intro upper hupper
  apply Checked.pure
  intro h i hi
  by_cases hlt : i < s
  · rw [Vector.getElem_append_left hlt]
    exact hlow h i hlt
  · have hle : s ≤ i := Nat.le_of_not_lt hlt
    have hidx : i - s < w := by omega
    rw [Vector.getElem_append_right (n := s) (m := w) (i := i)
      (xs := low) (ys := upper) hi hle]
    exact hupper h (i - s) hidx

theorem shiftAddStepTrunc_safe {s w m : ℕ} (low : Word s) (high a : Word w)
    (hlow : ReadsW m low) (hhigh : ReadsW m high) (ha : ReadsW m a) :
    Safe m (shiftAddStepTrunc low high a) (fun m' out => ReadsW m' out) := by
  apply Safe.bind (addWordTrunc_safe high a hhigh ha); intro m1 hm1 upper hupper
  apply Safe.pure
  intro m' hm' i hi
  by_cases hlt : i < s
  · rw [Vector.getElem_append_left hlt]
    exact readsW_mono hlow (le_trans hm1 hm') i hlt
  · have hle : s ≤ i := Nat.le_of_not_lt hlt
    have hidx : i - s < w := by omega
    rw [Vector.getElem_append_right (n := s) (m := w) (i := i)
      (xs := low) (ys := upper) hi hle]
    exact readsW_mono hupper hm' (i - s) hidx

theorem shiftAddStepTrunc_sound {s w : ℕ} (env : Environment K) (low : Word s) (high a : Word w)
    (hbound : wordVal env high + wordVal env a < 2^w) :
    soundJudge env (shiftAddStepTrunc low high a) (fun out =>
      wordVal env out = wordVal env low + 2^s * (wordVal env high + wordVal env a)) :=
  soundJudge.bind (addWordTrunc_sound env high a hbound) fun upper hu =>
    soundJudge.pure _ (by rw [wordVal_append, hu])

theorem shiftAddStepTrunc_complete {s w : ℕ} (env : ProverEnvironment K) (low : Word s)
    (high a : Word w)
    (hbound : wordVal env.toEnvironment high + wordVal env.toEnvironment a < 2^w) :
    completeJudge env (shiftAddStepTrunc low high a) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment low + 2^s * (wordVal env.toEnvironment high +
          wordVal env.toEnvironment a)) :=
  completeJudge.bind (addWordTrunc_complete env high a hbound) fun upper hu =>
    completeJudge.pure _ (by rw [wordVal_append, hu])

/-- A variable-width truncated shift/add step. -/
def stepVarTrunc {n s w : ℕ} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (_hw134 : w ≤ 134) : Circuit K (Word (s + w)) :=
  shiftAddStepTrunc (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a)

theorem stepVarTrunc_cost {n s w : ℕ} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134) :
    CostIs (stepVarTrunc acc a hs hw hw134) ⟨w - 1, w - 1⟩ :=
  shiftAddStepTrunc_cost _ _ _

theorem stepVarTrunc_elab {n s w : ℕ} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134) :
    ElabSpec (stepVarTrunc acc a hs hw hw134) (w - 1) :=
  shiftAddStepTrunc_elab _ _ _

theorem stepVarTrunc_checked {n s w : ℕ} {aff : Prop} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
    (ha : aff → AffW acc) (hb : aff → AffW a) :
    Checked aff (stepVarTrunc acc a hs hw hw134) (fun out => AffW out) :=
  shiftAddStepTrunc_checked (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a)
    (fun h => affine_sliceWord 0 s (ha h))
    (fun h => paddedHigh_affine acc hs hw (ha h))
    (fun h => affine_sliceWord 0 w (hb h))

theorem stepVarTrunc_safe {n s w m : ℕ} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
    (ha : ReadsW m acc) (hb : ReadsW m a) :
    Safe m (stepVarTrunc acc a hs hw hw134) (fun m' out => ReadsW m' out) :=
  shiftAddStepTrunc_safe (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a)
    (reads_sliceWord 0 s ha) (paddedHigh_reads acc hs hw ha) (reads_sliceWord 0 w hb)

theorem stepVarTrunc_sound {n s w : ℕ} (env : Environment K) (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
    (ha : wordVal env a < 2^w)
    (hbound : wordVal env (paddedHigh acc hs hw) + wordVal env (sliceWord 0 w a) < 2^w) :
    soundJudge env (stepVarTrunc acc a hs hw hw134) (fun out =>
      wordVal env out = wordVal env acc + 2^s * wordVal env a) := by
  apply soundJudge.weaken
    (shiftAddStepTrunc_sound env (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a)
      hbound)
  intro out h
  rw [h, paddedHigh_value, sliceWord_zero_value env a hw134 ha]
  have hsplit := congrArg (wordVal env) (sliceSplit acc hs)
  rw [wordVal_append, wordVal_cast] at hsplit
  rw [← hsplit]
  ring

theorem stepVarTrunc_complete {n s w : ℕ} (env : ProverEnvironment K) (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
    (ha : wordVal env.toEnvironment a < 2^w)
    (hbound : wordVal env.toEnvironment (paddedHigh acc hs hw) +
        wordVal env.toEnvironment (sliceWord 0 w a) < 2^w) :
    completeJudge env (stepVarTrunc acc a hs hw hw134) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment acc + 2^s * wordVal env.toEnvironment a) := by
  apply completeJudge.weaken
    (shiftAddStepTrunc_complete env (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a)
      hbound)
  intro out h
  rw [h, paddedHigh_value, sliceWord_zero_value env.toEnvironment a hw134 ha]
  have hsplit := congrArg (wordVal env.toEnvironment) (sliceSplit acc hs)
  rw [wordVal_append, wordVal_cast] at hsplit
  rw [← hsplit]
  ring

end OptOrderWindow7BTrunc
