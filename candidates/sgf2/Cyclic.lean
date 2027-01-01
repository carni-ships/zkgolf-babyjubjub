import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsMod
import Mathlib.Tactic.LinearCombination
namespace Solution.BabyJubJubScalarMulGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod

/- Witness the carry across the word boundary once. Only the witness
   generator computes the carry from scratch. Inside the circuit the
   last column checks it against the incoming carry and the high bits. -/
private def wrapExpr : {n : ℕ} → Word n → Word n → Wire
  | 0, _, _ => 0
  | n+1, a, b => a[n] * b[n] + (a[n]+b[n]) * wrapExpr (vpop a) (vpop b)

private theorem carry_val (x y z : K) :
    x.val+y.val+z.val = (x+y+z).val + 2 * (x*y+(x+y)*z).val := by
  rcases f2_cases x with rfl|rfl <;> rcases f2_cases y with rfl|rfl <;>
    rcases f2_cases z with rfl|rfl <;> decide

private theorem wrapRange (env : Environment K) :
    ∀ {n : ℕ} (a b : Word n), ∃ lo : ℕ, lo < 2^n ∧
      wordVal env a + wordVal env b = lo + 2^n*((wrapExpr a b).eval env).val
  | 0, a, b => ⟨0, by decide, by simp [wrapExpr, wordVal_zero_n, Expression.eval]⟩
  | n+1, a, b => by
    obtain ⟨lo,hlo,hr⟩ := wrapRange env (vpop a) (vpop b)
    let z := (wrapExpr (vpop a) (vpop b)).eval env
    refine ⟨lo + 2^n * (a[n].eval env+b[n].eval env+z).val, ?_, ?_⟩
    · have hh := Nat.mul_le_mul_left (2^n)
        (Nat.le_of_lt_succ (f2_val_lt (a[n].eval env+b[n].eval env+z)))
      rw [pow_succ]
      omega
    · rw [wordVal_pop env a, wordVal_pop env b, pow_succ', wrapExpr]
      have hmul := congrArg (fun t => 2^n * t) (carry_val (a[n].eval env) (b[n].eval env) z)
      change wordVal env (vpop a) + 2^n * (a[n].eval env).val +
        (wordVal env (vpop b) + 2^n * (b[n].eval env).val) = _ +
        2 * 2^n * (a[n].eval env*b[n].eval env+(a[n].eval env+b[n].eval env)*z).val
      linear_combination hr + hmul

private theorem wrapReads {k : ℕ} :
    ∀ {n : ℕ} {a b : Word n}, ReadsW k a → ReadsW k b → Reads k (wrapExpr a b)
  | 0, _, _, _, _ => Reads.const _ _
  | n+1, a, b, ha, hb =>
    let x := ha n (Nat.lt_succ_self n)
    let y := hb n (Nat.lt_succ_self n)
    (x.mul y).add ((x.add y).mul (wrapReads (a := vpop a) (b := vpop b)
       (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))
       (fun i hi => by simpa using hb i (Nat.lt_succ_of_lt hi))))

private def guessWrap {n : ℕ} (a b : Word n) : Circuit K Wire :=
  Circuit.witnessField (.expr (wrapExpr a b))

private theorem guessWrap_cost {n : ℕ} (a b : Word n) :
    CostIs (guessWrap a b) ⟨1,0⟩ := fun _ => rfl

private theorem guessWrap_elab {n : ℕ} (a b : Word n) :
    ElabSpec (guessWrap a b) 1 := ⟨fun _ => rfl, fun _ => trivial⟩

private theorem guessWrap_safe {n k : ℕ} {a b : Word n} (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (guessWrap a b) Reads := by
  apply witnessField_safe _ (fun j hj env env' h => by
    simp only [Witgen.WitgenIR.eval_ofFExpr,Witgen.FExpr.eval]
    exact congrArg (fun x : K => #v[x]) ((wrapReads ha hb).mono hj env env' h))

private theorem guessWrap_checked {aff : Prop} {n : ℕ} (a b : Word n) :
    Checked aff (guessWrap a b) Affine where
  rank _ _ := trivial
  ir _ := ⟨trivial,trivial⟩
  output k _ := affine_var k

private theorem guessWrap_sound (env : Environment K) {n : ℕ} (a b : Word n) :
    soundJudge env (guessWrap a b) (fun _ => True) := fun _ _ => ⟨trivial,trivial,trivial⟩

private theorem guessWrap_complete (env : ProverEnvironment K) {n : ℕ} (a b : Word n) :
    completeJudge env (guessWrap a b) (fun t => t.eval env.toEnvironment =
      (wrapExpr a b).eval env.toEnvironment) := by
  intro k hw
  refine ⟨?_,trivial,trivial⟩
  have h1 := hw.1 ⟨0,by omega⟩
  change (Expression.var ⟨k⟩).eval env.toEnvironment = (wrapExpr a b).eval env.toEnvironment
  simpa [Witgen.WitgenIR.eval_ofFExpr,Witgen.FExpr.eval,Expression.eval,guessWrap,
    Circuit.witnessField] using h1

def cyclicMers : {w : ℕ} → Word w → Word w → Circuit K (Word w)
  | 0, _, _ => pure #v[]
  | n+1, a, b => do
    let t ← guessWrap a b
    let r ← rippleAddCin (vpop a) (vpop b) t
    let d := a[n]+b[n]+r.2
    requireColumn a[n] b[n] d t
    return r.1.push d

theorem cyclicMers_cost : ∀ {w : ℕ} (a b : Word w), CostIs (cyclicMers a b) ⟨w,w⟩
  | 0, _, _ => CostIs.pure _
  | n+1, a, b =>
    costIs_eq (CostIs.bind (guessWrap_cost a b) fun t =>
      CostIs.bind (rippleAddCin_cost (vpop a) (vpop b) t) fun r =>
      CostIs.bind (requireColumn_cost a[n] b[n] (a[n]+b[n]+r.2) t) fun _ =>
      CostIs.pure _) (by
        change (⟨1,0⟩ : Count) + (⟨n,n⟩ + (⟨0,1⟩ + ⟨0,0⟩)) = ⟨n+1,n+1⟩
        change (⟨1+(n+(0+0)), 0+(n+(1+0))⟩ : Count) = ⟨n+1,n+1⟩
        congr 1 <;> omega)

theorem cyclicMers_elab : ∀ {w : ℕ} (a b : Word w), ElabSpec (cyclicMers a b) w
  | 0, _, _ => ElabSpec.pure _
  | n+1, a, b =>
    (ElabSpec.bind (guessWrap_elab a b) fun t =>
      ElabSpec.bind (rippleAddCin_elab (vpop a) (vpop b) t) fun r =>
      ElabSpec.bind (requireColumn_elab a[n] b[n] (a[n]+b[n]+r.2) t) fun _ =>
      ElabSpec.pure _).eq (by omega)

theorem cyclicMers_checked {aff : Prop} :
    ∀ {w : ℕ} (a b : Word w), (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW b) →
      Checked aff (cyclicMers a b) GF2Core.AffineW
  | 0, _, _, _, _ => Checked.pure #v[] fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  | n+1, a, b, ha, hb =>
    Checked.bind (guessWrap_checked a b) fun t ht =>
    Checked.bind (rippleAddCin_checked (vpop a) (vpop b) t
      (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))
      (fun h i hi => by simpa using hb h i (Nat.lt_succ_of_lt hi)) ht) fun r hr =>
    let hx := fun h => ha h n (Nat.lt_succ_self n)
    let hy := fun h => hb h n (Nat.lt_succ_self n)
    let hd := fun h => affine_add (affine_add (hx h) (hy h)) (hr h).2
    Checked.bind (requireColumn_checked a[n] b[n] (a[n]+b[n]+r.2) t hx hy hd ht) fun _ _ =>
    Checked.pure (r.1.push (a[n]+b[n]+r.2)) fun h i hi => by
      by_cases him : i < n
      · rw [Vector.getElem_push_lt him]; exact (hr h).1 i him
      · have heq : i = n := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hd h

theorem cyclicMers_safe {w k : ℕ} (a b : Word w) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (cyclicMers a b) (fun m r => ReadsW m r) := by
  cases w with
  | zero => exact Safe.pure #v[] fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | succ n =>
    refine Safe.bind (guessWrap_safe ha hb) fun j hj t ht => ?_
    refine Safe.bind (rippleAddCin_safe (vpop a) (vpop b) t
      (fun i hi => by simpa using (ha i (Nat.lt_succ_of_lt hi)).mono hj)
      (fun i hi => by simpa using (hb i (Nat.lt_succ_of_lt hi)).mono hj) ht) fun l hl r hr => ?_
    refine Safe.bind (requireColumn_safe l a[n] b[n] (a[n]+b[n]+r.2) t) fun u hu _ _ => ?_
    refine Safe.pure (r.1.push (a[n]+b[n]+r.2)) fun v hv i hi => ?_
    have hkv := le_trans (le_trans hj hl) (le_trans hu hv)
    by_cases him : i < n
    · rw [Vector.getElem_push_lt him]; exact (hr.1 i him).mono (le_trans hu hv)
    · have heq : i = n := by omega
      subst i; rw [Vector.getElem_push_eq]
      exact (((ha n (Nat.lt_succ_self n)).add (hb n (Nat.lt_succ_self n))).mono hkv).add
        (hr.2.mono (le_trans hu hv))

private theorem joinColumn (env : Environment K) {n : ℕ} (a b : Word (n+1))
    (r : Word n × Wire) (t d : Wire) (u : K)
    (hr : wordVal env (vpop a)+wordVal env (vpop b)+(t.eval env).val =
      wordVal env r.1 + 2^n * (r.2.eval env).val)
    (hu : (a[n].eval env).val + (b[n].eval env).val + (r.2.eval env).val =
      (d.eval env).val + 2*u.val) :
    wordVal env a+wordVal env b+(t.eval env).val =
      wordVal env (r.1.push d)+2^(n+1)*u.val := by
  rw [wordVal_pop env a, wordVal_pop env b, wordVal_push, pow_succ']
  have hmul := congrArg (fun t => 2^n * t) hu
  linear_combination hr + hmul

private theorem joinCongr {A B C t w : ℕ} (hr : A+B+t=C+2^w*t) :
    (C : ℤ) ≡ (A : ℤ) + (B : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hpow : 1 ≤ 2^w := Nat.one_le_two_pow
  rw [show (modVal .mers w : ℤ) = (2^w-1 : ℤ) by simp [modVal, hpow], Int.modEq_iff_dvd]
  refine ⟨(t : ℤ), ?_⟩
  zify at hr
  linarith

private theorem colMid (env : Environment K) (x y z : Wire) :
    (x+y+(x+y+z)).eval env = z.eval env := by
  change x.eval env + y.eval env + (x.eval env + y.eval env + z.eval env) = _
  rw [← add_assoc, f2_add_self, zero_add]

theorem cyclicMers_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word w) :
    soundJudge env (cyclicMers a b) (fun r =>
      (wordVal env r : ℤ) ≡ (wordVal env a : ℤ) + (wordVal env b : ℤ)
        [ZMOD (modVal .mers w : ℤ)]) := by
  cases w with
  | zero => omega
  | succ n =>
    refine soundJudge.bind (guessWrap_sound env a b) fun t _ => ?_
    refine soundJudge.bind (rippleAddCin_sound env (vpop a) (vpop b) t) fun r hr => ?_
    refine soundJudge.bind (requireColumn_sound env a[n] b[n] (a[n]+b[n]+r.2) t) fun _ hh => ?_
    rw [colMid] at hh
    exact soundJudge.pure (r.1.push (a[n]+b[n]+r.2))
      (joinCongr (joinColumn env a b r t (a[n]+b[n]+r.2) (t.eval env) hr hh))

private theorem honestCarry {A B C q M : ℕ} {u t : K}
    (hA : A < M) (hB : B < M) (hC : C < M) (hq : q < M)
    (ht : A+B=q+M*t.val) (hu : A+B+t.val=C+M*u.val) : u.val = t.val := by
  rcases f2_cases u with rfl|rfl <;> rcases f2_cases t with rfl|rfl <;>
    simp [ZMod.val_one] at * <;> omega

theorem cyclicMers_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word w) :
    completeJudge env (cyclicMers a b) (fun r =>
      (wordVal env.toEnvironment r : ℤ) ≡
        (wordVal env.toEnvironment a : ℤ) + (wordVal env.toEnvironment b : ℤ)
        [ZMOD (modVal .mers w : ℤ)]) := by
  cases w with
  | zero => omega
  | succ n =>
    refine completeJudge.bind (guessWrap_complete env a b) fun t ht => ?_
    refine completeJudge.bind (rippleAddCin_complete env (vpop a) (vpop b) t) fun r hr => ?_
    let e := env.toEnvironment
    let d := a[n]+b[n]+r.2
    let x := a[n].eval e
    let y := b[n].eval e
    let z := r.2.eval e
    let u := x*y+(x+y)*z
    have hh : x.val+y.val+z.val=(d.eval e).val+2*u.val := carry_val x y z
    have hj := joinColumn e a b r t d u hr hh
    obtain ⟨q,hq,hs⟩ := wrapRange e a b
    rw [← ht] at hs
    have hu := honestCarry (wordVal_lt e a) (wordVal_lt e b) (wordVal_lt e (r.1.push d)) hq hs hj
    rw [hu] at hj hh
    refine completeJudge.bind (requireColumn_complete env a[n] b[n] d t ?_) fun _ _ =>
      completeJudge.pure (r.1.push d) (joinCongr hj)
    unfold d
    rw [colMid]
    exact hh

end Solution.BabyJubJubScalarMulGF2.GF2RnsOps
