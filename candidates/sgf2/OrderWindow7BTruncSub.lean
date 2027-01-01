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
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncBase

namespace OptOrderWindow7BTrunc
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderWindow7 OptOrderWindow7B

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem affine_push' {m : ℕ} {w : Word m} {x : Wire}
    (hw : AffW w) (hx : Affine x) : AffW (w.push x) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_push_lt h]; exact hw i h
  · have heq : i = m := by omega
    subst heq; rw [Vector.getElem_push_eq]; exact hx

private theorem reads_push' {m k : ℕ} {w : Word m} {x : Wire}
    (hw : ReadsW k w) (hx : Reads k x) : ReadsW k (w.push x) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_push_lt h]; exact hw i h
  · have heq : i = m := by omega
    subst heq; rw [Vector.getElem_push_eq]; exact hx

private theorem notWord_pop {n : ℕ} (w : Word (n + 1)) :
    (notWord w).pop = notWord w.pop := by
  ext i hi; simp [notWord]

/-- Truncated subtraction `a - b` via `a + (~b) + 1` returning the low `n` bits only.
Cost `⟨n - 1, n - 1⟩`. Exact when `b ≤ a`. -/
def subWordTrunc : {n : ℕ} → Word n → Word n → Circuit K (Word n)
  | 0, _, _ => pure #v[]
  | m + 1, a, b => do
      let r ← rippleAddCin a.pop (notWord b.pop) 1
      pure (r.1.push (a[m] + (notWord b)[m] + r.2))

theorem subWordTrunc_cost : {n : ℕ} → (a b : Word n) →
    CostIs (subWordTrunc a b) ⟨n - 1, n - 1⟩
  | 0, _, _ => CostIs.pure #v[]
  | m + 1, a, b => by
      apply costIs_eq
        (CostIs.bind (rippleAddCin_cost a.pop (notWord b.pop) 1) fun r => CostIs.pure _)
      simp [Count.add_zero]

theorem subWordTrunc_elab : {n : ℕ} → (a b : Word n) →
    ElabSpec (subWordTrunc a b) (n - 1)
  | 0, _, _ => ElabSpec.pure #v[]
  | m + 1, a, b => by
      apply ElabSpec.eq
        (ElabSpec.bind (rippleAddCin_elab a.pop (notWord b.pop) 1) fun r => ElabSpec.pure _)
      simp

theorem subWordTrunc_checked {aff : Prop} : {n : ℕ} → (a b : Word n) →
    (aff → AffW a) → (aff → AffW b) →
    Checked aff (subWordTrunc a b) (fun out => AffW out)
  | 0, _, _, _, _ => Checked.pure #v[] (fun _ => by
      intro i hi; exact absurd hi (by omega))
  | m + 1, a, b, ha, hb => by
      apply Checked.bind
        (rippleAddCin_checked a.pop (notWord b.pop) 1
          (fun h i hi => by simpa [Vector.getElem_pop] using ha h i (Nat.lt_succ_of_lt hi))
          (fun h i hi => by
            simpa [Vector.getElem_pop, notWord] using
              affine_notWord (hb h) i (Nat.lt_succ_of_lt hi))
          (fun _ => affine_const 1))
      intro r hr
      apply Checked.pure
      intro h
      exact affine_push' (hr h).1
        (affine_add (affine_add (ha h m (by omega))
          (affine_notWord (hb h) m (by omega))) (hr h).2)

theorem subWordTrunc_safe : {n : ℕ} → (a b : Word n) → {k : ℕ} →
    ReadsW k a → ReadsW k b →
    Safe k (subWordTrunc a b) (fun k' out => ReadsW k' out)
  | 0, _, _, _, _, _ => Safe.pure #v[] (fun k' _ i hi => absurd hi (by omega))
  | m + 1, a, b, k, ha, hb => by
      apply Safe.bind
        (rippleAddCin_safe a.pop (notWord b.pop) 1
          (fun i hi => by simpa [Vector.getElem_pop] using ha i (Nat.lt_succ_of_lt hi))
          (fun i hi => by
            simpa [Vector.getElem_pop, notWord] using reads_notWord hb i (Nat.lt_succ_of_lt hi))
          (Reads.const k 1))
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
          ((reads_notWord hb i (by omega)).mono (le_trans hk1 hk'))).add ((hr.2).mono hk')

private theorem trunc_sub_arith {P x y z s q bm A0 B0 A B Rlo R NB0 : ℕ}
    (_hP : 0 < P)
    (hx : x < 2) (hy : y < 2) (hz : z < 2) (hs : s < 2) (hq : q < 2) (hbm : bm < 2)
    (htop : y + bm = 1)
    (hfa : x + y + z = s + 2 * q)
    (hlow : A0 + NB0 + 1 = Rlo + P * z)
    (hNB0 : NB0 + B0 + 1 = P)
    (hA : A = A0 + P * x)
    (hB : B = B0 + P * bm)
    (hR : R = Rlo + P * s)
    (hRlt : R < 2 * P)
    (hge : B ≤ A) :
    R + B = A := by
  have hx' : x = 0 ∨ x = 1 := by omega
  have hy' : y = 0 ∨ y = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hs' : s = 0 ∨ s = 1 := by omega
  have hq' : q = 0 ∨ q = 1 := by omega
  have hbm' : bm = 0 ∨ bm = 1 := by omega
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    rcases hz' with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    rcases hq' with rfl | rfl <;> rcases hbm' with rfl | rfl <;> omega

private theorem subWordTrunc_result (env : Environment K) {m : ℕ} (a b : Word (m + 1))
    (r : Word m × Wire)
    (hr : wordVal env a.pop + wordVal env (notWord b.pop) + 1 =
      wordVal env r.1 + 2^m * (r.2.eval env).val)
    (hge : wordVal env b ≤ wordVal env a) :
    wordVal env (r.1.push (a[m] + (notWord b)[m] + r.2)) + wordVal env b =
      wordVal env a := by
  have hNB0 : wordVal env (notWord b.pop) + wordVal env b.pop + 1 = 2^m :=
    wordVal_notWord env b.pop
  have hA := wordVal_pop env a
  have hB := wordVal_pop env b
  have htop : ((notWord b)[m].eval env).val + (b[m].eval env).val = 1 := by
    simp only [notWord, Vector.getElem_map, Expression.eval]
    have hv := f2_not_val (b[m].eval env)
    have hlt := f2_val_lt (b[m].eval env)
    omega
  have hfa := f2_fullAdder_val (a[m].eval env) ((notWord b)[m].eval env) (r.2.eval env)
  have hs_lt : ((a[m] + (notWord b)[m] + r.2).eval env).val < 2 := f2_val_lt _
  have hq_lt :
      (((a[m].eval env + r.2.eval env) * ((notWord b)[m].eval env + r.2.eval env) +
        r.2.eval env)).val < 2 := f2_val_lt _
  have hfa' : (a[m].eval env).val + ((notWord b)[m].eval env).val +
        (r.2.eval env).val =
      ((a[m] + (notWord b)[m] + r.2).eval env).val +
      2 * (((a[m].eval env + r.2.eval env) * ((notWord b)[m].eval env + r.2.eval env) +
        r.2.eval env)).val := by
    simpa only [Expression.eval] using hfa
  have hR := wordVal_push env r.1 (a[m] + (notWord b)[m] + r.2)
  have hRlt := wordVal_lt env (r.1.push (a[m] + (notWord b)[m] + r.2))
  have hpow : 2^(m + 1) = 2 * 2^m := by rw [pow_succ']
  rw [hpow] at hRlt
  exact trunc_sub_arith (P := 2^m) (Nat.pow_pos (by decide : 0 < 2))
    (f2_val_lt _) (f2_val_lt _) (f2_val_lt _) hs_lt hq_lt (f2_val_lt _)
    htop hfa' hr hNB0 hA hB hR hRlt hge

theorem subWordTrunc_sound (env : Environment K) : {n : ℕ} → (a b : Word n) →
    wordVal env b ≤ wordVal env a →
    soundJudge env (subWordTrunc a b) (fun out =>
      wordVal env out = wordVal env a - wordVal env b)
  | 0, a, b, _ => soundJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, a, b, hge => by
      apply soundJudge.bind (rippleAddCin_sound env a.pop (notWord b.pop) 1) fun r hr =>
        soundJudge.pure _ ?_
      simp only [Expression.eval] at hr
      have h1 : (1 : K).val = 1 := by decide
      rw [h1] at hr
      have hres := subWordTrunc_result env a b r hr hge
      omega

theorem subWordTrunc_complete (env : ProverEnvironment K) : {n : ℕ} → (a b : Word n) →
    wordVal env.toEnvironment b ≤ wordVal env.toEnvironment a →
    completeJudge env (subWordTrunc a b) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment a - wordVal env.toEnvironment b)
  | 0, a, b, _ => completeJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, a, b, hge => by
      apply completeJudge.bind
        (rippleAddCin_complete env a.pop (notWord b.pop) 1) fun r hr =>
        completeJudge.pure _ ?_
      simp only [Expression.eval] at hr
      have h1 : (1 : K).val = 1 := by decide
      rw [h1] at hr
      have hres := subWordTrunc_result env.toEnvironment a b r hr hge
      omega

end OptOrderWindow7BTrunc







