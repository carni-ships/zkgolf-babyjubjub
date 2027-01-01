import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
private theorem count_add_zero_fast (c : Count) : c + Count.zero = c := by cases c; rfl
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ## Ripple addition when the low bit of the second operand is zero -/

def rippleAddCinLowZero : {n : ℕ} → Word n → Word n → Circuit K (Word n × Wire)
  | 0, _, _ => pure (#v[], (0 : Wire))
  | 1, a, _ => pure (a, (0 : Wire))
  | m + 2, a, b => do
      let (sLo, cMid) ← rippleAddCinLowZero (vpop a) (vpop b)
      let (sHi, cout) ← fullAdder a[m+1] b[m+1] cMid
      return (sLo.push sHi, cout)

theorem rippleAddCinLowZero_cost : ∀ {n : ℕ} (a b : Word n),
    CostIs (rippleAddCinLowZero a b) ⟨n - 1, n - 1⟩
  | 0, _, _ => CostIs.pure _
  | 1, _, _ => CostIs.pure _
  | m + 2, a, b =>
    costIs_eq
      (CostIs.bind (rippleAddCinLowZero_cost (vpop a) (vpop b)) fun r =>
       CostIs.bind (fullAdder_cost a[m+1] b[m+1] r.2) fun _ => CostIs.pure _) (by
        change (⟨m + 1 - 1, m + 1 - 1⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) =
          ⟨m + 2 - 1, m + 2 - 1⟩
        congr 1 <;> omega)

theorem rippleAddCinLowZero_elab : ∀ {n : ℕ} (a b : Word n),
    ElabSpec (rippleAddCinLowZero a b) (n - 1)
  | 0, _, _ => ElabSpec.pure _
  | 1, _, _ => ElabSpec.pure _
  | m + 2, a, b =>
    ElabSpec.eq
      (ElabSpec.bind (rippleAddCinLowZero_elab (vpop a) (vpop b)) fun r =>
       ElabSpec.bind (fullAdder_elab a[m+1] b[m+1] r.2) fun _ => ElabSpec.pure _) (by omega)

theorem rippleAddCinLowZero_checked {aff : Prop} :
    ∀ {n : ℕ} (a b : Word n),
      (aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW a) → (aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW b) →
      Checked aff (rippleAddCinLowZero a b) (fun r => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW r.1 ∧ Affine r.2)
  | 0, _, _, _, _ =>
    Checked.pure _ fun _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), affine_const 0⟩
  | 1, a, _, ha, _ => Checked.pure _ fun h => ⟨ha h, affine_const 0⟩
  | m + 2, a, b, ha, hb =>
    Checked.bind (rippleAddCinLowZero_checked (vpop a) (vpop b)
      (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))
      (fun h i hi => by simpa using hb h i (Nat.lt_succ_of_lt hi))) fun r hr =>
    Checked.bind (fullAdder_checked a[m+1] b[m+1] r.2
      (fun h => ha h (m + 1) (by omega))
      (fun h => hb h (m + 1) (by omega)) (fun h => (hr h).2)) fun r2 hr2 =>
    Checked.pure (r.1.push r2.1, r2.2) fun h => by
      constructor
      · intro i hi
        by_cases him : i < m + 1
        · rw [Vector.getElem_push_lt him]; exact (hr h).1 i him
        · have heq : i = m + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).1
      · exact (hr2 h).2

theorem rippleAddCinLowZero_safe :
    ∀ {n k : ℕ} (a b : Word n), ReadsW k a → ReadsW k b →
      Safe k (rippleAddCinLowZero a b) (fun m r => ReadsW m r.1 ∧ Reads m r.2)
  | 0, k, _, _, _, _ => Safe.pure _ fun _ _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), Reads.const _ 0⟩
  | 1, k, a, _, ha, _ => Safe.pure _ fun m hm => ⟨fun i hi => (ha i hi).mono hm, Reads.const m 0⟩
  | m + 2, k, a, b, ha, hb =>
    Safe.bind (rippleAddCinLowZero_safe (vpop a) (vpop b)
      (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))
      (fun i hi => by simpa using hb i (Nat.lt_succ_of_lt hi))) fun _ hm1 r hr =>
    Safe.bind (fullAdder_safe a[m+1] b[m+1] r.2
      ((ha (m + 1) (by omega)).mono hm1) ((hb (m + 1) (by omega)).mono hm1) hr.2) fun _ hm2 r2 hr2 =>
    Safe.pure (r.1.push r2.1, r2.2) fun _ hm3 => by
      constructor
      · intro i hi
        by_cases him : i < m + 1
        · rw [Vector.getElem_push_lt him]
          exact (hr.1 i him).mono (le_trans hm2 hm3)
        · have heq : i = m + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2.1.mono hm3)
      · exact hr2.2.mono hm3

theorem rippleAddCinLowZero_sound (env : Environment K) :
    ∀ {n : ℕ} (a b : Word n) (hpos : 0 < n),
      ((b[0]'(by omega)).eval env) = 0 →
      soundJudge env (rippleAddCinLowZero a b) (fun r =>
        wordVal env a + wordVal env b = wordVal env r.1 + 2 ^ n * (r.2.eval env).val)
  | 0, _, _, hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | 1, a, b, _, hb0 => by
      refine soundJudge.pure (a, (0 : Wire)) ?_
      have hzero : ((0 : Wire).eval env).val = 0 := rfl
      rw [wordVal_pop env b, wordVal_zero_n, hb0]
      simp [hzero]
  | m + 2, a, b, _, hb0 => by
      have hb0' : ((vpop b)[0]'(by omega)).eval env = 0 := by simpa [vpop] using hb0
      refine soundJudge.bind (rippleAddCinLowZero_sound env (vpop a) (vpop b) (by omega) hb0') fun r hr => ?_
      refine soundJudge.bind (fullAdder_sound env a[m+1] b[m+1] r.2) fun r2 hr2 => ?_
      refine soundJudge.pure (r.1.push r2.1, r2.2) ?_
      rw [wordVal_pop env a, wordVal_pop env b, wordVal_push env r.1 r2.1, pow_succ']
      have hmul := congrArg (fun t => 2 ^ (m + 1) * t) hr2
      linear_combination hr + hmul

theorem rippleAddCinLowZero_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (a b : Word n) (hpos : 0 < n),
      ((b[0]'(by omega)).eval env.toEnvironment) = 0 →
      completeJudge env (rippleAddCinLowZero a b) (fun r =>
        wordVal env.toEnvironment a + wordVal env.toEnvironment b =
          wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val)
  | 0, _, _, hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | 1, a, b, _, hb0 => by
      refine completeJudge.pure (a, (0 : Wire)) ?_
      have hzero : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
      rw [wordVal_pop env.toEnvironment b, wordVal_zero_n, hb0]
      simp [hzero]
  | m + 2, a, b, _, hb0 => by
      have hb0' : ((vpop b)[0]'(by omega)).eval env.toEnvironment = 0 := by simpa [vpop] using hb0
      refine completeJudge.bind (rippleAddCinLowZero_complete env (vpop a) (vpop b) (by omega) hb0') fun r hr => ?_
      refine completeJudge.bind (fullAdder_complete env a[m+1] b[m+1] r.2) fun r2 hr2 => ?_
      refine completeJudge.pure (r.1.push r2.1, r2.2) ?_
      rw [wordVal_pop env.toEnvironment a, wordVal_pop env.toEnvironment b,
          wordVal_push env.toEnvironment r.1 r2.1, pow_succ']
      have hmul := congrArg (fun t => 2 ^ (m + 1) * t) hr2
      linear_combination hr + hmul

/-! ## Faster Fermat doubling -/

def fermMul2StepFast {w : ℕ} (af : Word (w + 1)) : Circuit K (Word (w + 1)) := do
  let lo := vpop af
  let hi := af[w]
  let row0 := negRotl1 lo
  let row1 := fermMul2Row1 w hi
  let (sum, cout) ← rippleAddCinLowZero row0 row1
  return sum.push (cout + ((1 : Wire) + hi))

theorem fermMul2StepFast_cost {w : ℕ} (af : Word (w + 1)) :
    CostIs (fermMul2StepFast af) ⟨w - 1, w - 1⟩ := by
  unfold fermMul2StepFast
  refine costIs_eq (CostIs.bind (rippleAddCinLowZero_cost (negRotl1 (vpop af))
    (fermMul2Row1 w af[w])) fun _ => CostIs.pure _) ?_
  simp [count_add_zero_fast]

theorem fermMul2StepFast_elab {w : ℕ} (af : Word (w + 1)) :
    ElabSpec (fermMul2StepFast af) (w - 1) := by
  unfold fermMul2StepFast
  exact ElabSpec.eq (ElabSpec.bind (rippleAddCinLowZero_elab (negRotl1 (vpop af))
    (fermMul2Row1 w af[w])) fun _ => ElabSpec.pure _) rfl

theorem fermMul2StepFast_checked {aff : Prop} {w : ℕ} (af : Word (w + 1))
    (haf : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW af) :
    Checked aff (fermMul2StepFast af) Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW := by
  unfold fermMul2StepFast
  refine Checked.bind (rippleAddCinLowZero_checked (negRotl1 (vpop af)) (fermMul2Row1 w af[w])
    (fun h => affine_negRotl1 (fun i hi => by simpa [vpop] using haf h i (by omega)))
    (fun h => affine_fermMul2Row1 w (haf h w (by omega)))) fun _ hq => ?_
  exact Checked.pure _ fun h i hi => by
    by_cases hlt : i < w
    · simpa [Vector.getElem_push_lt hlt] using (hq h).1 i hlt
    · have heq : i = w := by omega
      subst heq; simp only [Vector.getElem_push_eq]
      exact affine_add (hq h).2 (affine_add (affine_const 1) (haf h _ (by omega)))

theorem fermMul2StepFast_safe {n w : ℕ} (af : Word (w + 1)) (haf : ReadsW n af) :
    Safe n (fermMul2StepFast af) (fun m r => ReadsW m r) := by
  unfold fermMul2StepFast
  refine Safe.bind (rippleAddCinLowZero_safe (negRotl1 (vpop af)) (fermMul2Row1 w af[w])
    (reads_negRotl1 (fun i hi => by simpa [vpop] using haf i (by omega)))
    (reads_fermMul2Row1 w (haf w (by omega)))) fun _ hm q hq => ?_
  exact Safe.pure _ fun _ hm2 i hi => by
    by_cases hlt : i < w
    · simpa [Vector.getElem_push_lt hlt] using (hq.1 i hlt).mono hm2
    · have heq : i = w := by omega
      subst heq; simp only [Vector.getElem_push_eq]
      exact Reads.add (hq.2.mono hm2) (Reads.add (Reads.const _ 1) ((haf _ (by omega)).mono (le_trans hm hm2)))

private theorem wordVal_fermMul2Row1_zero' (env : Environment K) (w : ℕ) {hi : Wire}
    (h0 : hi.eval env = 0) : wordVal env (fermMul2Row1 w hi) = 0 := by
  rw [wordVal_eq_sum_fin]
  apply Finset.sum_eq_zero; intro j _
  simp only [fermMul2Row1, Vector.getElem_ofFn]
  split_ifs <;> simp [h0, Expression.eval]

private theorem wordVal_fermMul2Row1_one' (env : Environment K) {w : ℕ} (hw : 1 ≤ w) {hi : Wire}
    (h1 : hi.eval env = 1) : wordVal env (fermMul2Row1 w hi) = 2 ^ w - 2 := by
  rw [wordVal_eq_sum_fin]
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp only [fermMul2Row1, Vector.getElem_ofFn, Fin.val_zero, ↓reduceIte, Expression.eval,
    ZMod.val_zero, zero_mul, zero_add, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, h1]
  have h1v : (1 : K).val = 1 := rfl
  simp only [h1v, one_mul]
  have hgeom : ∀ m, ∑ j : Fin m, 2 ^ (j.val + 1) = 2 ^ (m + 1) - 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      have hp : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  exact hgeom n

private theorem fermMul2StepFast_arith (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (af : Word (w + 1)) {sum : Word w} {cout : Wire}
    (hadd : wordVal env sum + 2 ^ w * (cout.eval env).val =
      wordVal env (negRotl1 (vpop af)) + wordVal env (fermMul2Row1 w af[w])) :
    (wordVal env (sum.push (cout + ((1 : Wire) + af[w]))) : ℤ) ≡
      2 * (wordVal env af : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hpush : wordVal env (sum.push (cout + ((1 : Wire) + af[w]))) =
      wordVal env sum + 2 ^ w * ((cout + ((1 : Wire) + af[w])).eval env).val :=
    wordVal_push env sum _
  have hneg := wordVal_negRotl1 env hw (vpop af)
  have haf_pop : wordVal env af = wordVal env (vpop af) + 2 ^ w * (af[w].eval env).val := by
    rw [wordVal_pop env af]
  rcases f2_cases (af[w].eval env) with h0 | h1
  · have hr1 : wordVal env (fermMul2Row1 w af[w]) = 0 := wordVal_fermMul2Row1_zero' env w h0
    rw [hr1, add_zero] at hadd
    have hlt : wordVal env (negRotl1 (vpop af)) < 2 ^ w := wordVal_lt env _
    have hcout0 : cout.eval env = 0 := by
      have hcv : (cout.eval env).val = 0 := by nlinarith
      exact (ZMod.val_eq_zero _).mp hcv
    have hbit1 : ((cout + ((1 : Wire) + af[w])).eval env) = 1 := by
      simp [Expression.eval, hcout0, h0]
    have h1v : (1 : K).val = 1 := rfl
    rw [hpush, hbit1, h1v, mul_one]
    have hsum0 : wordVal env sum = wordVal env (negRotl1 (vpop af)) := by
      rw [hcout0] at hadd; simp at hadd; exact hadd
    rw [hsum0]
    rw [h0] at haf_pop
    simp only [ZMod.val_zero, mul_zero, add_zero] at haf_pop
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    refine ⟨(((vpop af)[w - 1]'(by omega)).eval env).val - 1, ?_⟩
    zify at hneg ⊢
    rw [haf_pop]; linarith
  · have hr1 : wordVal env (fermMul2Row1 w af[w]) = 2 ^ w - 2 := wordVal_fermMul2Row1_one' env hw h1
    rw [hr1] at hadd
    have hbitc : ((cout + ((1 : Wire) + af[w])).eval env) = cout.eval env := by
      simp only [Expression.eval, h1]
      have h2 : (1 : K) + 1 = 0 := by decide
      rw [h2, add_zero]
    rw [hpush, hbitc, hadd]
    have h1v : (1 : K).val = 1 := rfl
    rw [h1, h1v, mul_one] at haf_pop
    have hpow2 : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    refine ⟨1 + (((vpop af)[w - 1]'(by omega)).eval env).val, ?_⟩
    rw [haf_pop]
    zify [hpow2] at hneg ⊢
    linarith

theorem fermMul2StepFast_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (af : Word (w + 1)) :
    soundJudge env (fermMul2StepFast af) (fun r =>
      (wordVal env r : ℤ) ≡ 2 * (wordVal env af : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold fermMul2StepFast
  have hb0 : ((fermMul2Row1 w af[w])[0]'(by omega)).eval env = 0 := by
    simp [fermMul2Row1, Expression.eval]
  refine soundJudge.bind (rippleAddCinLowZero_sound env (negRotl1 (vpop af))
    (fermMul2Row1 w af[w]) hw hb0) fun q hq => ?_
  refine soundJudge.pure _ ?_
  have hq' : wordVal env q.1 + 2 ^ w * (q.2.eval env).val =
      wordVal env (negRotl1 (vpop af)) + wordVal env (fermMul2Row1 w af[w]) := hq.symm
  exact fermMul2StepFast_arith env hw af hq'

theorem fermMul2StepFast_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (af : Word (w + 1)) :
    completeJudge env (fermMul2StepFast af) (fun r =>
      (wordVal env.toEnvironment r : ℤ) ≡ 2 * (wordVal env.toEnvironment af : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold fermMul2StepFast
  have hb0 : ((fermMul2Row1 w af[w])[0]'(by omega)).eval env.toEnvironment = 0 := by
    simp [fermMul2Row1, Expression.eval]
  refine completeJudge.bind (rippleAddCinLowZero_complete env (negRotl1 (vpop af))
    (fermMul2Row1 w af[w]) hw hb0) fun q hq => ?_
  refine completeJudge.pure _ ?_
  have hq' : wordVal env.toEnvironment q.1 + 2 ^ w * (q.2.eval env.toEnvironment).val =
      wordVal env.toEnvironment (negRotl1 (vpop af)) + wordVal env.toEnvironment (fermMul2Row1 w af[w]) := hq.symm
  exact fermMul2StepFast_arith env.toEnvironment hw af hq'

end GF2BatchTileTree.HighWindow
