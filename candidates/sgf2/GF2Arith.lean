import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section



/-!
# GF(2) R1CS Word Arithmetic, Constant-`q` Windowed Multiplier, and Binary Decoder Tree

All gadgets come with exact `CostIs`, `ElabSpec`, `Checked` (R1CS + WitgenIR + GF2Core.AffineW),
`Safe` (ComputableWitnesses), `soundJudge`, and `completeJudge` proofs.
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2Arith

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core

/-- Pop the MSB of a `Word (m + 1)` returning exact type `Word m`. -/
abbrev vpop {m : ℕ} (w : Word (m + 1)) : Word m := Vector.pop w

/-! ## Helper: `padWord` (zero-extend a word) and `shlWord` (prepend zeros) -/

def zeroWord (n : ℕ) : Word n := Vector.replicate n (0 : Wire)

theorem wordVal_zeroWord (env : Environment K) (n : ℕ) :
    wordVal env (zeroWord n) = 0 := by
  induction n with
  | zero => exact wordVal_zero_n env _
  | succ m ih =>
    rw [wordVal_pop]
    have hpop : (zeroWord (m + 1)).pop = zeroWord m := by
      ext i hi; simp [zeroWord]
    rw [hpop, ih]
    simp [zeroWord, Expression.eval]

theorem affine_zeroWord (n : ℕ) : GF2Core.AffineW (zeroWord n) := fun _ _ => by simp [zeroWord]; exact affine_const 0

theorem reads_zeroWord (k n : ℕ) : ReadsW k (zeroWord n) := fun _ _ => by simp [zeroWord]; exact Reads.const k 0

/-- Zero-extend `w : Word n` to `Word (n + k)`. -/
def zextWord {n : ℕ} (w : Word n) (k : ℕ) : Word (n + k) := w ++ zeroWord k

theorem wordVal_zextWord (env : Environment K) {n : ℕ} (w : Word n) (k : ℕ) :
    wordVal env (zextWord w k) = wordVal env w := by
  rw [zextWord, wordVal_append, wordVal_zeroWord, Nat.mul_zero, Nat.add_zero]

theorem affine_zextWord {n : ℕ} {w : Word n} (hw : GF2Core.AffineW w) (k : ℕ) :
    GF2Core.AffineW (zextWord w k) := by
  intro i hi
  unfold zextWord
  by_cases h : i < n
  · rw [Vector.getElem_append_left h]; exact hw i h
  · rw [Vector.getElem_append_right hi (by omega)]; simp [zeroWord]; exact affine_const 0

theorem reads_zextWord {m n : ℕ} {w : Word n} (hw : ReadsW m w) (k : ℕ) :
    ReadsW m (zextWord w k) := by
  intro i hi
  unfold zextWord
  by_cases h : i < n
  · rw [Vector.getElem_append_left h]; exact hw i h
  · rw [Vector.getElem_append_right hi (by omega)]; simp [zeroWord]; exact Reads.const m 0

/-- Shift left by `s` bits: `zeroWord s ++ w`, value `2^s * wordVal w`. -/
def shlWord {n : ℕ} (s : ℕ) (w : Word n) : Word (s + n) := zeroWord s ++ w

theorem wordVal_shlWord (env : Environment K) {n : ℕ} (s : ℕ) (w : Word n) :
    wordVal env (shlWord s w) = 2 ^ s * wordVal env w := by
  rw [shlWord, wordVal_append, wordVal_zeroWord, Nat.zero_add]

theorem affine_shlWord {n : ℕ} (s : ℕ) {w : Word n} (hw : GF2Core.AffineW w) :
    GF2Core.AffineW (shlWord s w) := by
  intro i hi
  unfold shlWord
  by_cases h : i < s
  · rw [Vector.getElem_append_left h]; simp [zeroWord]; exact affine_const 0
  · rw [Vector.getElem_append_right hi (by omega)]; exact hw (i - s) (by omega)

theorem reads_shlWord {m n : ℕ} (s : ℕ) {w : Word n} (hw : ReadsW m w) :
    ReadsW m (shlWord s w) := by
  intro i hi
  unfold shlWord
  by_cases h : i < s
  · rw [Vector.getElem_append_left h]; simp [zeroWord]; exact Reads.const m 0
  · rw [Vector.getElem_append_right hi (by omega)]; exact hw (i - s) (by omega)

/-- Bitwise NOT of an `n`-bit word: `wordVal (notWord w) + wordVal w = 2^n - 1`. -/
def notWord {n : ℕ} (w : Word n) : Word n := w.map (fun x => (1 : Wire) + x)

theorem wordVal_notWord (env : Environment K) {n : ℕ} (w : Word n) :
    wordVal env (notWord w) + wordVal env w + 1 = 2 ^ n := by
  induction n with
  | zero => simp [wordVal_zero_n]
  | succ m ih =>
    rw [wordVal_pop env (notWord w), wordVal_pop env w]
    have hpop : (notWord w).pop = notWord w.pop := by
      ext i hi; simp [notWord]
    rw [hpop]
    have hprev := ih w.pop
    have htop : ((notWord w)[m].eval env).val + (w[m].eval env).val = 1 := by
      simp only [notWord, Vector.getElem_map, Expression.eval]
      have hv := f2_not_val (w[m].eval env)
      have hlt := f2_val_lt (w[m].eval env)
      omega
    have hmul : 2 ^ m * ((notWord w)[m].eval env).val + 2 ^ m * (w[m].eval env).val = 2 ^ m := by
      rw [← Nat.mul_add, htop, Nat.mul_one]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']
    omega

theorem affine_notWord {n : ℕ} {w : Word n} (hw : GF2Core.AffineW w) : GF2Core.AffineW (notWord w) := by
  intro i hi
  simp only [notWord, Vector.getElem_map]
  exact affine_add (affine_const 1) (hw i hi)

theorem reads_notWord {m n : ℕ} {w : Word n} (hw : ReadsW m w) : ReadsW m (notWord w) := by
  intro i hi
  simp only [notWord, Vector.getElem_map]
  exact (Reads.const m 1).add (hw i hi)

/-! ## Ripple-carry adder with carry-in -/

/-- `rippleAddCin a b cin` returns `(sum, cout)` with
`wordVal a + wordVal b + cin = wordVal sum + 2^n * cout`. Cost: `⟨n, n⟩`. -/
def rippleAddCin : {n : ℕ} → Word n → Word n → Wire → Circuit K (Word n × Wire)
  | 0, _, _, cin => pure (#v[], cin)
  | m + 1, a, b, cin => do
    let (sLo, cMid) ← rippleAddCin (vpop a) (vpop b) cin
    let (sHi, cout) ← fullAdder a[m] b[m] cMid
    return (sLo.push sHi, cout)

theorem rippleAddCin_cost : ∀ {n : ℕ} (a b : Word n) (cin : Wire),
    CostIs (rippleAddCin a b cin) ⟨n, n⟩
  | 0, _, _, _ => CostIs.pure _
  | m + 1, a, b, cin =>
    costIs_eq (CostIs.bind (rippleAddCin_cost (vpop a) (vpop b) cin) fun r =>
      CostIs.bind (fullAdder_cost a[m] b[m] r.2) fun _ => CostIs.pure _) (by
        change (⟨m, m⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) = ⟨m + 1, m + 1⟩
        rfl)

theorem rippleAddCin_elab : ∀ {n : ℕ} (a b : Word n) (cin : Wire),
    ElabSpec (rippleAddCin a b cin) n
  | 0, _, _, _ => ElabSpec.pure _
  | m + 1, a, b, cin =>
    (ElabSpec.bind (rippleAddCin_elab (vpop a) (vpop b) cin) fun r =>
      ElabSpec.bind (fullAdder_elab a[m] b[m] r.2) fun _ => ElabSpec.pure _).eq (by omega)

theorem rippleAddCin_checked {aff : Prop} :
    ∀ {n : ℕ} (a b : Word n) (cin : Wire),
      (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW b) → (aff → Affine cin) →
      Checked aff (rippleAddCin a b cin) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2)
  | 0, _, _, cin, _, _, hc =>
    Checked.pure (#v[], cin) fun h => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), hc h⟩
  | m + 1, a, b, cin, ha, hb, hc =>
    Checked.bind (rippleAddCin_checked (vpop a) (vpop b) cin
      (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))
      (fun h i hi => by simpa using hb h i (Nat.lt_succ_of_lt hi)) hc) fun r hr =>
    Checked.bind (fullAdder_checked a[m] b[m] r.2
      (fun h => ha h m (Nat.lt_succ_self m))
      (fun h => hb h m (Nat.lt_succ_self m)) (fun h => (hr h).2)) fun r2 hr2 =>
    Checked.pure (r.1.push r2.1, r2.2) fun h => ⟨by
      intro i hi
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]; exact (hr h).1 i him
      · have heq : i = m := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).1,
      (hr2 h).2⟩

theorem rippleAddCin_safe : ∀ {n : ℕ} {k : ℕ} (a b : Word n) (cin : Wire),
    ReadsW k a → ReadsW k b → Reads k cin →
    Safe k (rippleAddCin a b cin) (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2)
  | 0, k, _, _, cin, _, _, hc =>
    Safe.pure (#v[], cin) fun k' hk' =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), hc.mono hk'⟩
  | m + 1, k, a, b, cin, ha, hb, hc =>
    Safe.bind (rippleAddCin_safe (vpop a) (vpop b) cin
      (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))
      (fun i hi => by simpa using hb i (Nat.lt_succ_of_lt hi)) hc) fun k1 hk1 r hr =>
    Safe.bind (fullAdder_safe a[m] b[m] r.2
      ((ha m (Nat.lt_succ_self m)).mono hk1)
      ((hb m (Nat.lt_succ_self m)).mono hk1) hr.2) fun k2 hk2 r2 hr2 =>
    Safe.pure (r.1.push r2.1, r2.2) fun k3 hk3 => ⟨by
      intro i hi
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]; exact (hr.1 i him).mono (le_trans hk2 hk3)
      · have heq : i = m := by omega
        subst heq; dsimp only; rw [Vector.getElem_push_eq]; exact hr2.1.mono hk3,
      hr2.2.mono hk3⟩

theorem rippleAddCin_sound (env : Environment K) :
    ∀ {n : ℕ} (a b : Word n) (cin : Wire),
      soundJudge env (rippleAddCin a b cin) (fun r =>
        wordVal env a + wordVal env b + (cin.eval env).val =
          wordVal env r.1 + 2 ^ n * (r.2.eval env).val)
  | 0, a, b, cin => soundJudge.pure (#v[], cin) (by simp [wordVal_zero_n])
  | m + 1, a, b, cin =>
    soundJudge.bind (rippleAddCin_sound env (vpop a) (vpop b) cin) fun r hr =>
    soundJudge.bind (fullAdder_sound env a[m] b[m] r.2) fun r2 hr2 =>
    soundJudge.pure (r.1.push r2.1, r2.2) (by
      rw [wordVal_pop env a, wordVal_pop env b, wordVal_push env r.1 r2.1, pow_succ']
      have hmul := congrArg (fun t => 2 ^ m * t) hr2
      linear_combination hr + hmul)

theorem rippleAddCin_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (a b : Word n) (cin : Wire),
      completeJudge env (rippleAddCin a b cin) (fun r =>
        wordVal env.toEnvironment a + wordVal env.toEnvironment b + (cin.eval env.toEnvironment).val =
          wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val)
  | 0, a, b, cin => completeJudge.pure (#v[], cin) (by simp [wordVal_zero_n])
  | m + 1, a, b, cin =>
    completeJudge.bind (rippleAddCin_complete env (vpop a) (vpop b) cin) fun r hr =>
    completeJudge.bind (fullAdder_complete env a[m] b[m] r.2) fun r2 hr2 =>
    completeJudge.pure (r.1.push r2.1, r2.2) (by
      rw [wordVal_pop env.toEnvironment a, wordVal_pop env.toEnvironment b,
          wordVal_push env.toEnvironment r.1 r2.1, pow_succ']
      have hmul := congrArg (fun t => 2 ^ m * t) hr2
      linear_combination hr + hmul)

/-- Full `(n+1)`-bit addition `a + b`. Cost: `⟨n, n⟩`. -/
def addWord {n : ℕ} (a b : Word n) : Circuit K (Word (n + 1)) := do
  let (s, c) ← rippleAddCin a b 0
  return s.push c

theorem addWord_cost {n : ℕ} (a b : Word n) : CostIs (addWord a b) ⟨n, n⟩ :=
  costIs_eq (CostIs.bind (rippleAddCin_cost a b 0) fun _ => CostIs.pure _) (by
    change (⟨n + 0, n + 0⟩ : Count) = ⟨n, n⟩; simp)

theorem addWord_elab {n : ℕ} (a b : Word n) : ElabSpec (addWord a b) n :=
  (ElabSpec.bind (rippleAddCin_elab a b 0) fun _ => ElabSpec.pure _).eq (by omega)

theorem addWord_checked {aff : Prop} {n : ℕ} (a b : Word n)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (addWord a b) GF2Core.AffineW :=
  Checked.bind (rippleAddCin_checked a b 0 ha hb fun _ => affine_const 0) fun r hr =>
    Checked.pure (r.1.push r.2) fun h i hi => by
      by_cases hin : i < n
      · rw [Vector.getElem_push_lt hin]; exact (hr h).1 i hin
      · have heq : i = n := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact (hr h).2

theorem addWord_safe {n k : ℕ} (a b : Word n) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (addWord a b) (fun k' w => ReadsW k' w) :=
  Safe.bind (rippleAddCin_safe a b 0 ha hb (Reads.const k 0)) fun _ _ r hr =>
    Safe.pure (r.1.push r.2) fun _ hm i hi => by
      by_cases hin : i < n
      · rw [Vector.getElem_push_lt hin]; exact (hr.1 i hin).mono hm
      · have heq : i = n := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hr.2.mono hm

theorem addWord_sound (env : Environment K) {n : ℕ} (a b : Word n) :
    soundJudge env (addWord a b) (fun s => wordVal env s = wordVal env a + wordVal env b) :=
  soundJudge.bind (rippleAddCin_sound env a b 0) fun r hr =>
    soundJudge.pure (r.1.push r.2) (by
      rw [wordVal_push]
      simp only [Expression.eval] at hr
      have h0 : (0 : K).val = 0 := rfl
      omega)

theorem addWord_complete (env : ProverEnvironment K) {n : ℕ} (a b : Word n) :
    completeJudge env (addWord a b) (fun s =>
      wordVal env.toEnvironment s = wordVal env.toEnvironment a + wordVal env.toEnvironment b) :=
  completeJudge.bind (rippleAddCin_complete env a b 0) fun r hr =>
    completeJudge.pure (r.1.push r.2) (by
      rw [wordVal_push]
      simp only [Expression.eval] at hr
      have h0 : (0 : K).val = 0 := rfl
      omega)

/-- Subtraction `a - b` via `a + (~b) + 1`.
Returns `(diff, cout)` with `wordVal a + 2^n = wordVal diff + wordVal b + 2^n * cout`.
In particular `cout = 1 ↔ a ≥ b`, and when `a ≥ b`, `wordVal diff = wordVal a - wordVal b`.
Cost: `⟨n, n⟩`. -/
def subWord {n : ℕ} (a b : Word n) : Circuit K (Word n × Wire) :=
  rippleAddCin a (notWord b) 1

theorem subWord_cost {n : ℕ} (a b : Word n) : CostIs (subWord a b) ⟨n, n⟩ :=
  rippleAddCin_cost a (notWord b) 1

theorem subWord_elab {n : ℕ} (a b : Word n) : ElabSpec (subWord a b) n :=
  rippleAddCin_elab a (notWord b) 1

theorem subWord_checked {aff : Prop} {n : ℕ} (a b : Word n)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (subWord a b) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) :=
  rippleAddCin_checked a (notWord b) 1 ha (fun h => affine_notWord (hb h)) (fun _ => affine_const 1)

theorem subWord_safe {n k : ℕ} (a b : Word n) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (subWord a b) (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2) :=
  rippleAddCin_safe a (notWord b) 1 ha (reads_notWord hb) (Reads.const k 1)

theorem subWord_sound (env : Environment K) {n : ℕ} (a b : Word n) :
    soundJudge env (subWord a b) (fun r =>
      wordVal env a + 2 ^ n = wordVal env r.1 + wordVal env b + 2 ^ n * (r.2.eval env).val) :=
  soundJudge.weaken (rippleAddCin_sound env a (notWord b) 1) fun r hr => by
    have hnot := wordVal_notWord env b
    have h1 : ((1 : Wire).eval env).val = 1 := by change (1 : K).val = 1; decide
    rw [h1] at hr
    omega

theorem subWord_complete (env : ProverEnvironment K) {n : ℕ} (a b : Word n) :
    completeJudge env (subWord a b) (fun r =>
      wordVal env.toEnvironment a + 2 ^ n =
        wordVal env.toEnvironment r.1 + wordVal env.toEnvironment b + 2 ^ n * (r.2.eval env.toEnvironment).val) :=
  completeJudge.weaken (rippleAddCin_complete env a (notWord b) 1) fun r hr => by
    have hnot := wordVal_notWord env.toEnvironment b
    have h1 : ((1 : Wire).eval env.toEnvironment).val = 1 := by change (1 : K).val = 1; decide
    rw [h1] at hr
    omega

/-! ## Word-level MUX and Mask -/

/-- `muxWord s x y` returns `x` if `s = 1`, `y` if `s = 0`. Cost: `⟨n, n⟩`. -/
def muxWord : {n : ℕ} → Wire → Word n → Word n → Circuit K (Word n)
  | 0, _, _, _ => pure #v[]
  | m + 1, s, x, y => do
    let lo ← muxWord s (vpop x) (vpop y)
    let hi ← muxGate s x[m] y[m]
    return lo.push hi

theorem muxWord_cost : ∀ {n : ℕ} (s : Wire) (x y : Word n), CostIs (muxWord s x y) ⟨n, n⟩
  | 0, _, _, _ => CostIs.pure _
  | m + 1, s, x, y =>
    costIs_eq (CostIs.bind (muxWord_cost s (vpop x) (vpop y)) fun _ =>
      CostIs.bind (muxGate_cost s x[m] y[m]) fun _ => CostIs.pure _) (by
        change (⟨m, m⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) = ⟨m + 1, m + 1⟩; rfl)

theorem muxWord_elab : ∀ {n : ℕ} (s : Wire) (x y : Word n), ElabSpec (muxWord s x y) n
  | 0, _, _, _ => ElabSpec.pure _
  | m + 1, s, x, y =>
    (ElabSpec.bind (muxWord_elab s (vpop x) (vpop y)) fun _ =>
      ElabSpec.bind (muxGate_elab s x[m] y[m]) fun _ => ElabSpec.pure _).eq (by omega)

theorem muxWord_checked {aff : Prop} :
    ∀ {n : ℕ} (s : Wire) (x y : Word n),
      (aff → Affine s) → (aff → GF2Core.AffineW x) → (aff → GF2Core.AffineW y) →
      Checked aff (muxWord s x y) GF2Core.AffineW
  | 0, _, _, _, _, _, _ => Checked.pure #v[] fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, s, x, y, hs, hx, hy =>
    Checked.bind (muxWord_checked s (vpop x) (vpop y) hs
      (fun h i hi => by simpa using hx h i (Nat.lt_succ_of_lt hi))
      (fun h i hi => by simpa using hy h i (Nat.lt_succ_of_lt hi))) fun lo hlo =>
    Checked.bind (muxGate_checked s x[m] y[m] hs
      (fun h => hx h m (Nat.lt_succ_self m)) (fun h => hy h m (Nat.lt_succ_self m))) fun hi hhi =>
    Checked.pure (lo.push hi) fun h i hit => by
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]; exact hlo h i him
      · have heq : i = m := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hhi h

theorem muxWord_safe : ∀ {n k : ℕ} (s : Wire) (x y : Word n),
    Reads k s → ReadsW k x → ReadsW k y → Safe k (muxWord s x y) (fun k' w => ReadsW k' w)
  | 0, k, _, _, _, _, _, _ => Safe.pure #v[] fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, k, s, x, y, hs, hx, hy =>
    Safe.bind (muxWord_safe s (vpop x) (vpop y) hs
      (fun i hi => by simpa using hx i (Nat.lt_succ_of_lt hi))
      (fun i hi => by simpa using hy i (Nat.lt_succ_of_lt hi))) fun k1 hk1 lo hlo =>
    Safe.bind (muxGate_safe s x[m] y[m] (hs.mono hk1)
      ((hx m (Nat.lt_succ_self m)).mono hk1) ((hy m (Nat.lt_succ_self m)).mono hk1)) fun _ hk2 hi hhi =>
    Safe.pure (lo.push hi) fun _ hk3 i hit => by
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]; exact (hlo i him).mono (le_trans hk2 hk3)
      · have heq : i = m := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hhi.mono hk3

theorem muxWord_sound (env : Environment K) :
    ∀ {n : ℕ} (s : Wire) (x y : Word n),
      soundJudge env (muxWord s x y) (fun out =>
        wordVal env out = if s.eval env = 1 then wordVal env x else wordVal env y)
  | 0, _, x, y => soundJudge.pure #v[] (by split_ifs <;> simp [wordVal_zero_n])
  | m + 1, s, x, y =>
    soundJudge.bind (muxWord_sound env s (vpop x) (vpop y)) fun lo hlo =>
    soundJudge.bind (muxGate_sound env s x[m] y[m]) fun hi hhi =>
    soundJudge.pure (lo.push hi) (by
      rw [wordVal_push, hlo, hhi]
      split_ifs <;> rw [wordVal_pop])

theorem muxWord_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (s : Wire) (x y : Word n),
      completeJudge env (muxWord s x y) (fun out =>
        wordVal env.toEnvironment out =
          if s.eval env.toEnvironment = 1 then wordVal env.toEnvironment x else wordVal env.toEnvironment y)
  | 0, _, x, y => completeJudge.pure #v[] (by split_ifs <;> simp [wordVal_zero_n])
  | m + 1, s, x, y =>
    completeJudge.bind (muxWord_complete env s (vpop x) (vpop y)) fun lo hlo =>
    completeJudge.bind (muxGate_complete env s x[m] y[m]) fun hi hhi =>
    completeJudge.pure (lo.push hi) (by
      rw [wordVal_push, hlo, hhi]
      split_ifs <;> rw [wordVal_pop])

/-- `maskWord s a` returns `a` if `s = 1`, `0` if `s = 0`. Cost: `⟨n, n⟩`. -/
def maskWord : {n : ℕ} → Wire → Word n → Circuit K (Word n)
  | 0, _, _ => pure #v[]
  | m + 1, s, a => do
    let lo ← maskWord s (vpop a)
    let hi ← andGate s a[m]
    return lo.push hi

theorem maskWord_cost : ∀ {n : ℕ} (s : Wire) (a : Word n), CostIs (maskWord s a) ⟨n, n⟩
  | 0, _, _ => CostIs.pure _
  | m + 1, s, a =>
    costIs_eq (CostIs.bind (maskWord_cost s (vpop a)) fun _ =>
      CostIs.bind (andGate_cost s a[m]) fun _ => CostIs.pure _) (by
        change (⟨m, m⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) = ⟨m + 1, m + 1⟩; rfl)

theorem maskWord_elab : ∀ {n : ℕ} (s : Wire) (a : Word n), ElabSpec (maskWord s a) n
  | 0, _, _ => ElabSpec.pure _
  | m + 1, s, a =>
    (ElabSpec.bind (maskWord_elab s (vpop a)) fun _ =>
      ElabSpec.bind (andGate_elab s a[m]) fun _ => ElabSpec.pure _).eq (by omega)

theorem maskWord_checked {aff : Prop} :
    ∀ {n : ℕ} (s : Wire) (a : Word n), (aff → Affine s) → (aff → GF2Core.AffineW a) →
      Checked aff (maskWord s a) GF2Core.AffineW
  | 0, _, _, _, _ => Checked.pure #v[] fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, s, a, hs, ha =>
    Checked.bind (maskWord_checked s (vpop a) hs
      (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))) fun lo hlo =>
    Checked.bind (andGate_checked s a[m] hs (fun h => ha h m (Nat.lt_succ_self m))) fun hi hhi =>
    Checked.pure (lo.push hi) fun h i hit => by
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]; exact hlo h i him
      · have heq : i = m := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hhi h

theorem maskWord_safe : ∀ {n k : ℕ} (s : Wire) (a : Word n),
    Reads k s → ReadsW k a → Safe k (maskWord s a) (fun k' w => ReadsW k' w)
  | 0, k, _, _, _, _ => Safe.pure #v[] fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, k, s, a, hs, ha =>
    Safe.bind (maskWord_safe s (vpop a) hs
      (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))) fun k1 hk1 lo hlo =>
    Safe.bind (andGate_safe s a[m] (hs.mono hk1) ((ha m (Nat.lt_succ_self m)).mono hk1)) fun _ hk2 hi hhi =>
    Safe.pure (lo.push hi) fun _ hk3 i hit => by
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]; exact (hlo i him).mono (le_trans hk2 hk3)
      · have heq : i = m := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hhi.mono hk3

theorem maskWord_sound (env : Environment K) :
    ∀ {n : ℕ} (s : Wire) (a : Word n),
      soundJudge env (maskWord s a) (fun out =>
        wordVal env out = (s.eval env).val * wordVal env a)
  | 0, _, a => soundJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, s, a =>
    soundJudge.bind (maskWord_sound env s (vpop a)) fun lo hlo =>
    soundJudge.bind (andGate_sound env s a[m]) fun hi hhi =>
    soundJudge.pure (lo.push hi) (by
      rw [wordVal_push, wordVal_pop env a, hlo, hhi, f2_and_val]; ring)

theorem maskWord_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (s : Wire) (a : Word n),
      completeJudge env (maskWord s a) (fun out =>
        wordVal env.toEnvironment out = (s.eval env.toEnvironment).val * wordVal env.toEnvironment a)
  | 0, _, a => completeJudge.pure #v[] (by simp [wordVal_zero_n])
  | m + 1, s, a =>
    completeJudge.bind (maskWord_complete env s (vpop a)) fun lo hlo =>
    completeJudge.bind (andGate_complete env s a[m]) fun hi hhi =>
    completeJudge.pure (lo.push hi) (by
      rw [wordVal_push, wordVal_pop env.toEnvironment a, hlo, hhi, f2_and_val]; ring)

/-! ## Constant-carry first-gate specializations -/

private theorem affine_constBit (b : Bool) : Affine (constBit b) := by
  cases b <;> exact affine_const _

private theorem reads_constBit (k : ℕ) (b : Bool) : Reads k (constBit b) := by
  cases b <;> exact Reads.const _ _

private theorem constBit_val (env : Environment K) (b : Bool) :
    ((constBit b).eval env).val = if b then 1 else 0 := by
  cases b <;> simp [constBit, Expression.eval, show (1 : K).val = 1 by decide]

private theorem wordVal_one (env : Environment K) (a : Wire) :
    wordVal env (#v[a]) = (a.eval env).val := by
  simp [wordVal, toNat, wordAt, bitAt]

private theorem wordVal_constWord_succ (env : Environment K) (m v : ℕ) :
    wordVal env (constWord (m + 1) v) =
      wordVal env (constWord m v) + 2 ^ m * (if v.testBit m then 1 else 0) := by
  rw [wordVal_pop env (constWord (m + 1) v)]
  have hpop : wordVal env (constWord (m + 1) v).pop = wordVal env (constWord m v) := by
    apply congrArg (wordVal env)
    ext i hi
    simp [constWord]
  rw [hpop]
  congr 1
  simp only [constWord, Vector.getElem_ofFn, constBit_val]

/-- Add the constant word `constWord n v` and the constant bit `cin` to `a`.
    The first full-adder constraint is affine, so the cost is `n - 1`. -/
def addConstCin : {n : ℕ} → Word n → (v : ℕ) → Bool → Circuit K (Word n × Wire)
  | 0, _, _, cin => pure (#v[], constBit cin)
  | 1, a, v, cin =>
      let b0 := v.testBit 0
      let s0 : Wire := a[0] + constBit b0 + constBit cin
      let c1 : Wire :=
        if b0 then (if cin then (1 : Wire) else a[0])
        else (if cin then a[0] else (0 : Wire))
      pure (#v[s0], c1)
  | n + 2, a, v, cin => do
      let (lo, c) ← addConstCin (vpop a) v cin
      let (hi, cout) ← fullAdder a[n + 1] (constBit (v.testBit (n + 1))) c
      return (lo.push hi, cout)

theorem addConstCin_cost : ∀ {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool),
    CostIs (addConstCin a v cin) ⟨n - 1, n - 1⟩
  | 0, _, _, _ => CostIs.pure _
  | 1, _, _, _ => CostIs.pure _
  | n + 2, a, v, cin =>
    costIs_eq
      (CostIs.bind (addConstCin_cost (vpop a) v cin) fun r =>
       CostIs.bind (fullAdder_cost a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun _ =>
         CostIs.pure _)
      (by
        change (⟨n + 1 - 1, n + 1 - 1⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) =
          ⟨n + 2 - 1, n + 2 - 1⟩
        congr 1 <;> omega)

theorem addConstCin_elab : ∀ {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool),
    ElabSpec (addConstCin a v cin) (n - 1)
  | 0, _, _, _ => ElabSpec.pure _
  | 1, _, _, _ => ElabSpec.pure _
  | n + 2, a, v, cin =>
    ElabSpec.eq
      (ElabSpec.bind (addConstCin_elab (vpop a) v cin) fun r =>
       ElabSpec.bind (fullAdder_elab a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun _ =>
         ElabSpec.pure _)
      (by omega)

theorem addConstCin_checked {aff : Prop} :
    ∀ {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool), (aff → GF2Core.AffineW a) →
      Checked aff (addConstCin a v cin) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2)
  | 0, _, _, _, _ => Checked.pure _ fun _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), affine_constBit _⟩
  | 1, a, v, cin, ha => Checked.pure _ fun h => by
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact affine_add (affine_add (ha h 0 (by decide)) (affine_constBit _)) (affine_constBit _)
      · by_cases hb : v.testBit 0 = true <;> by_cases hc : cin = true <;>
          simp [hb, hc] <;> first | exact ha h 0 (by decide) | exact affine_const _
  | n + 2, a, v, cin, ha =>
    Checked.bind (addConstCin_checked (vpop a) v cin
      (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))) fun r hr =>
    Checked.bind (fullAdder_checked a[n + 1] (constBit (v.testBit (n + 1))) r.2
      (fun h => ha h (n + 1) (by omega))
      (fun _ => affine_constBit _) (fun h => (hr h).2)) fun r2 hr2 =>
    Checked.pure (r.1.push r2.1, r2.2) fun h => by
      constructor
      · intro i hi
        by_cases him : i < n + 1
        · rw [Vector.getElem_push_lt him]; exact (hr h).1 i him
        · have heq : i = n + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).1
      · exact (hr2 h).2

theorem addConstCin_safe {k : ℕ} :
    ∀ {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool), ReadsW k a →
      Safe k (addConstCin a v cin) (fun m r => ReadsW m r.1 ∧ Reads m r.2)
  | 0, _, _, _, _ => Safe.pure _ fun _ _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), reads_constBit _ _⟩
  | 1, a, v, cin, ha => Safe.pure _ fun m hm => by
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ((ha 0 (by decide)).mono hm).add (reads_constBit m _) |>.add (reads_constBit m _)
      · by_cases hb : v.testBit 0 = true <;> by_cases hc : cin = true <;>
          simp [hb, hc] <;> first | exact (ha 0 (by decide)).mono hm | exact Reads.const m _
  | n + 2, a, v, cin, ha =>
    Safe.bind (addConstCin_safe (vpop a) v cin
      (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))) fun _ hm1 r hr =>
    Safe.bind (fullAdder_safe a[n + 1] (constBit (v.testBit (n + 1))) r.2
      ((ha (n + 1) (by omega)).mono hm1) (reads_constBit _ _) hr.2) fun _ hm2 r2 hr2 =>
    Safe.pure (r.1.push r2.1, r2.2) fun _ hm3 => by
      constructor
      · intro i hi
        by_cases him : i < n + 1
        · rw [Vector.getElem_push_lt him]
          exact (hr.1 i him).mono (le_trans hm2 hm3)
        · have heq : i = n + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2.1.mono hm3)
      · exact hr2.2.mono hm3

private theorem first_bit_const (env : Environment K) (a : Wire) (b c : Bool) :
    (a.eval env).val + (if b then 1 else 0) + (if c then 1 else 0) =
      ((a + constBit b + constBit c).eval env).val +
      2 * ((if b then (if c then (1 : Wire) else a)
             else (if c then a else (0 : Wire))).eval env).val := by
  have h11 : (1 : K) + 1 = 0 := by decide
  have h1v : (1 : K).val = 1 := by decide
  rcases f2_cases (a.eval env) with ha0 | ha1
  · cases b <;> cases c <;> simp [constBit, Expression.eval, ha0, h11, h1v]
  · cases b <;> cases c <;> simp [constBit, Expression.eval, ha1, h11, h1v]

private theorem addConstCin_step_exact {W C wr c A B r21 r22 Bpow cin : ℕ}
    (hih : W + C + cin = wr + Bpow * c)
    (hfa : A + B + c = r21 + 2 * r22) :
    W + Bpow * A + (C + Bpow * B) + cin = wr + Bpow * r21 + (Bpow * 2) * r22 := by
  calc W + Bpow * A + (C + Bpow * B) + cin
      = (W + C + cin) + Bpow * (A + B) := by ring
    _ = (wr + Bpow * c) + Bpow * (A + B) := by rw [hih]
    _ = wr + Bpow * (A + B + c) := by ring
    _ = wr + Bpow * (r21 + 2 * r22) := by rw [hfa]
    _ = wr + Bpow * r21 + (Bpow * 2) * r22 := by ring

theorem addConstCin_sound (env : Environment K) :
    ∀ {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool),
      soundJudge env (addConstCin a v cin) (fun r =>
        wordVal env a + wordVal env (constWord n v) + (if cin then 1 else 0) =
          wordVal env r.1 + 2 ^ n * (r.2.eval env).val)
  | 0, a, v, cin => soundJudge.pure _ (by
      have hcv : wordVal env (constWord 0 v) = 0 := by simp [wordVal_zero_n]
      have hci := constBit_val env cin
      simp [wordVal_zero_n, hcv, hci])
  | 1, a, v, cin => soundJudge.pure _ (by
      have hcv : wordVal env (constWord 1 v) = if v.testBit 0 then 1 else 0 := by
        have h := wordVal_constWord_succ env 0 v
        simpa [wordVal_zero_n] using h
      have hw : wordVal env a = (a[0].eval env).val := by
        have hx := wordVal_pop env a
        have hzero : wordVal env a.pop = 0 := wordVal_zero_n env _
        rw [hx, hzero]; simp
      rw [hw, hcv]
      have hbits := first_bit_const env a[0] (v.testBit 0) cin
      rw [wordVal_one]
      simpa [pow_one] using hbits)
  | n + 2, a, v, cin =>
    soundJudge.bind (addConstCin_sound env (vpop a) v cin) fun r hr =>
    soundJudge.bind (fullAdder_sound env a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun r2 hr2 =>
    soundJudge.pure _ (by
      have hpop := wordVal_pop env a
      have hcw := wordVal_constWord_succ env (n + 1) v
      have hr2' : (a[n + 1].eval env).val +
          ((constBit (v.testBit (n + 1))).eval env).val + (r.2.eval env).val =
          (r2.1.eval env).val + 2 * (r2.2.eval env).val := hr2
      have hcv : ((constBit (v.testBit (n + 1))).eval env).val =
          if v.testBit (n + 1) then 1 else 0 := constBit_val env _
      rw [hcw, wordVal_push, hpop]
      exact addConstCin_step_exact hr (by simpa [hcv] using hr2'))

theorem addConstCin_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool),
      completeJudge env (addConstCin a v cin) (fun r =>
        wordVal env.toEnvironment a + wordVal env.toEnvironment (constWord n v) + (if cin then 1 else 0) =
          wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val)
  | 0, a, v, cin => completeJudge.pure _ (by
      have hcv : wordVal env.toEnvironment (constWord 0 v) = 0 := by simp [wordVal_zero_n]
      have hci := constBit_val env.toEnvironment cin
      simp [wordVal_zero_n, hcv, hci])
  | 1, a, v, cin => completeJudge.pure _ (by
      have hcv : wordVal env.toEnvironment (constWord 1 v) = if v.testBit 0 then 1 else 0 := by
        have h := wordVal_constWord_succ env.toEnvironment 0 v
        simpa [wordVal_zero_n] using h
      have hw : wordVal env.toEnvironment a = (a[0].eval env.toEnvironment).val := by
        have hx := wordVal_pop env.toEnvironment a
        have hzero : wordVal env.toEnvironment a.pop = 0 := wordVal_zero_n env.toEnvironment _
        rw [hx, hzero]; simp
      rw [hw, hcv]
      have hbits := first_bit_const env.toEnvironment a[0] (v.testBit 0) cin
      rw [wordVal_one]
      simpa [pow_one] using hbits)
  | n + 2, a, v, cin =>
    completeJudge.bind (addConstCin_complete env (vpop a) v cin) fun r hr =>
    completeJudge.bind (fullAdder_complete env a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun r2 hr2 =>
    completeJudge.pure _ (by
      have hpop := wordVal_pop env.toEnvironment a
      have hcw := wordVal_constWord_succ env.toEnvironment (n + 1) v
      have hr2' : (a[n + 1].eval env.toEnvironment).val +
          ((constBit (v.testBit (n + 1))).eval env.toEnvironment).val + (r.2.eval env.toEnvironment).val =
          (r2.1.eval env.toEnvironment).val + 2 * (r2.2.eval env.toEnvironment).val := hr2
      have hcv : ((constBit (v.testBit (n + 1))).eval env.toEnvironment).val =
          if v.testBit (n + 1) then 1 else 0 := constBit_val env.toEnvironment _
      rw [hcw, wordVal_push, hpop]
      exact addConstCin_step_exact hr (by simpa [hcv] using hr2'))

private theorem wordVal_constWord_comp (env : Environment K) (n v : ℕ) :
    wordVal env (constWord n ((2 ^ n - 1) - (v % 2 ^ n))) =
      2 ^ n - 1 - wordVal env (constWord n v) := by
  rw [wordVal_constWord, wordVal_constWord]
  have hlt : v % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hmod : ((2 ^ n - 1) - v % 2 ^ n) % 2 ^ n = (2 ^ n - 1) - (v % 2 ^ n) :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod]

/-- Subtract a constant word from `a`, omitting the affine first full-adder gate.
    Cost `n - 1` instead of `n`. -/
def subConstRight {n : ℕ} (a : Word n) (v : ℕ) : Circuit K (Word n × Wire) :=
  addConstCin a ((2 ^ n - 1) - (v % 2 ^ n)) true

theorem subConstRight_cost {n : ℕ} (a : Word n) (v : ℕ) :
    CostIs (subConstRight a v) ⟨n - 1, n - 1⟩ :=
  addConstCin_cost a _ true

theorem subConstRight_elab {n : ℕ} (a : Word n) (v : ℕ) :
    ElabSpec (subConstRight a v) (n - 1) :=
  addConstCin_elab a _ true

theorem subConstRight_checked {aff : Prop} {n : ℕ} (a : Word n) (v : ℕ)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (subConstRight a v) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) :=
  addConstCin_checked a _ true ha

theorem subConstRight_safe {n k : ℕ} (a : Word n) (v : ℕ) (ha : ReadsW k a) :
    Safe k (subConstRight a v) (fun m r => ReadsW m r.1 ∧ Reads m r.2) :=
  addConstCin_safe a _ true ha

theorem subConstRight_sound (env : Environment K) {n : ℕ} (a : Word n) (v : ℕ) :
    soundJudge env (subConstRight a v) (fun r =>
      wordVal env a + 2 ^ n = wordVal env r.1 + wordVal env (constWord n v) +
        2 ^ n * (r.2.eval env).val) := by
  refine soundJudge.weaken (addConstCin_sound env a _ true) fun r hr => ?_
  rw [wordVal_constWord_comp] at hr
  have hC := wordVal_lt env (constWord n v)
  calc wordVal env a + 2 ^ n
      = wordVal env a + (2 ^ n - 1 - wordVal env (constWord n v)) + 1 +
          wordVal env (constWord n v) := by omega
    _ = (wordVal env r.1 + 2 ^ n * (r.2.eval env).val) + wordVal env (constWord n v) := by
          simpa using congrArg (fun t => t + wordVal env (constWord n v)) hr
    _ = wordVal env r.1 + wordVal env (constWord n v) + 2 ^ n * (r.2.eval env).val := by ring

theorem subConstRight_complete (env : ProverEnvironment K) {n : ℕ} (a : Word n) (v : ℕ) :
    completeJudge env (subConstRight a v) (fun r =>
      wordVal env.toEnvironment a + 2 ^ n = wordVal env.toEnvironment r.1 +
        wordVal env.toEnvironment (constWord n v) + 2 ^ n * (r.2.eval env.toEnvironment).val) := by
  refine completeJudge.weaken (addConstCin_complete env a _ true) fun r hr => ?_
  rw [wordVal_constWord_comp env.toEnvironment] at hr
  have hC := wordVal_lt env.toEnvironment (constWord n v)
  calc wordVal env.toEnvironment a + 2 ^ n
      = wordVal env.toEnvironment a + (2 ^ n - 1 - wordVal env.toEnvironment (constWord n v)) + 1 +
          wordVal env.toEnvironment (constWord n v) := by omega
    _ = (wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val) +
          wordVal env.toEnvironment (constWord n v) := by
          simpa using congrArg (fun t => t + wordVal env.toEnvironment (constWord n v)) hr
    _ = wordVal env.toEnvironment r.1 + wordVal env.toEnvironment (constWord n v) +
          2 ^ n * (r.2.eval env.toEnvironment).val := by ring

/-- `constWord n v - b`, omitting the affine first full-adder gate. Cost `n - 1`. -/
def subConstLeft {n : ℕ} (v : ℕ) (b : Word n) : Circuit K (Word n × Wire) :=
  addConstCin (notWord b) v true

theorem subConstLeft_cost {n : ℕ} (v : ℕ) (b : Word n) :
    CostIs (subConstLeft v b) ⟨n - 1, n - 1⟩ :=
  addConstCin_cost (notWord b) v true

theorem subConstLeft_elab {n : ℕ} (v : ℕ) (b : Word n) :
    ElabSpec (subConstLeft v b) (n - 1) :=
  addConstCin_elab (notWord b) v true

theorem subConstLeft_checked {aff : Prop} {n : ℕ} (v : ℕ) (b : Word n)
    (hb : aff → GF2Core.AffineW b) :
    Checked aff (subConstLeft v b) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) :=
  addConstCin_checked (notWord b) v true (fun h => affine_notWord (hb h))

theorem subConstLeft_safe {n k : ℕ} (v : ℕ) (b : Word n) (hb : ReadsW k b) :
    Safe k (subConstLeft v b) (fun m r => ReadsW m r.1 ∧ Reads m r.2) :=
  addConstCin_safe (notWord b) v true (reads_notWord hb)

theorem subConstLeft_sound (env : Environment K) {n : ℕ} (v : ℕ) (b : Word n) :
    soundJudge env (subConstLeft v b) (fun r =>
      wordVal env (constWord n v) + 2 ^ n =
        wordVal env r.1 + wordVal env b + 2 ^ n * (r.2.eval env).val) := by
  refine soundJudge.weaken (addConstCin_sound env (notWord b) v true) fun r hr => ?_
  have hnot := wordVal_notWord env b
  calc wordVal env (constWord n v) + 2 ^ n
      = wordVal env (constWord n v) + (wordVal env (notWord b) + wordVal env b + 1) := by
          rw [hnot]
    _ = (wordVal env (notWord b) + wordVal env (constWord n v) + 1) + wordVal env b := by ring
    _ = (wordVal env r.1 + 2 ^ n * (r.2.eval env).val) + wordVal env b := by
          simpa using congrArg (fun t => t + wordVal env b) hr
    _ = wordVal env r.1 + wordVal env b + 2 ^ n * (r.2.eval env).val := by ring

theorem subConstLeft_complete (env : ProverEnvironment K) {n : ℕ} (v : ℕ) (b : Word n) :
    completeJudge env (subConstLeft v b) (fun r =>
      wordVal env.toEnvironment (constWord n v) + 2 ^ n =
        wordVal env.toEnvironment r.1 + wordVal env.toEnvironment b +
          2 ^ n * (r.2.eval env.toEnvironment).val) := by
  refine completeJudge.weaken (addConstCin_complete env (notWord b) v true) fun r hr => ?_
  have hnot := wordVal_notWord env.toEnvironment b
  calc wordVal env.toEnvironment (constWord n v) + 2 ^ n
      = wordVal env.toEnvironment (constWord n v) +
          (wordVal env.toEnvironment (notWord b) + wordVal env.toEnvironment b + 1) := by
          rw [hnot]
    _ = (wordVal env.toEnvironment (notWord b) + wordVal env.toEnvironment (constWord n v) + 1) +
          wordVal env.toEnvironment b := by ring
    _ = (wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val) +
          wordVal env.toEnvironment b := by
          simpa using congrArg (fun t => t + wordVal env.toEnvironment b) hr
    _ = wordVal env.toEnvironment r.1 + wordVal env.toEnvironment b +
          2 ^ n * (r.2.eval env.toEnvironment).val := by ring

/-- Add a constant word with zero carry-in and return the `(n+1)`-bit sum.
    Cost `n - 1` instead of `n`. -/
def addWordConst {n : ℕ} (a : Word n) (v : ℕ) : Circuit K (Word (n + 1)) := do
  let r ← addConstCin a v false
  pure (r.1.push r.2)

theorem addWordConst_cost {n : ℕ} (a : Word n) (v : ℕ) :
    CostIs (addWordConst a v) ⟨n - 1, n - 1⟩ :=
  costIs_eq (CostIs.bind (addConstCin_cost a v false) fun _ => CostIs.pure _)
    (by change (⟨n - 1, n - 1⟩ : Count) + Count.zero = ⟨n - 1, n - 1⟩; rfl)

theorem addWordConst_elab {n : ℕ} (a : Word n) (v : ℕ) :
    ElabSpec (addWordConst a v) (n - 1) :=
  (ElabSpec.bind (addConstCin_elab a v false) fun _ => ElabSpec.pure _).eq (by omega)

theorem addWordConst_checked {aff : Prop} {n : ℕ} (a : Word n) (v : ℕ)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (addWordConst a v) GF2Core.AffineW :=
  Checked.bind (addConstCin_checked a v false ha) fun r hr =>
    Checked.pure (r.1.push r.2) fun h i hi => by
      by_cases hin : i < n
      · rw [Vector.getElem_push_lt hin]; exact (hr h).1 i hin
      · have heq : i = n := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact (hr h).2

theorem addWordConst_safe {k : ℕ} {n : ℕ} (a : Word n) (v : ℕ) (ha : ReadsW k a) :
    Safe k (addWordConst a v) (fun m w => ReadsW m w) :=
  Safe.bind (addConstCin_safe a v false ha) fun _ _ r hr =>
    Safe.pure (r.1.push r.2) fun _ hm i hi => by
      by_cases hin : i < n
      · rw [Vector.getElem_push_lt hin]; exact (hr.1 i hin).mono hm
      · have heq : i = n := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hr.2.mono hm

theorem addWordConst_sound (env : Environment K) {n : ℕ} (a : Word n) (v : ℕ) :
    soundJudge env (addWordConst a v) (fun s =>
      wordVal env s = wordVal env a + wordVal env (constWord n v)) :=
  soundJudge.bind (addConstCin_sound env a v false) fun r hr =>
    soundJudge.pure (r.1.push r.2) (by
      rw [wordVal_push]
      have hr' : wordVal env a + wordVal env (constWord n v) =
          wordVal env r.1 + 2 ^ n * (r.2.eval env).val := by simpa using hr
      rw [← hr'])

theorem addWordConst_complete (env : ProverEnvironment K) {n : ℕ} (a : Word n) (v : ℕ) :
    completeJudge env (addWordConst a v) (fun s =>
      wordVal env.toEnvironment s =
        wordVal env.toEnvironment a + wordVal env.toEnvironment (constWord n v)) :=
  completeJudge.bind (addConstCin_complete env a v false) fun r hr =>
    completeJudge.pure (r.1.push r.2) (by
      rw [wordVal_push]
      have hr' : wordVal env.toEnvironment a + wordVal env.toEnvironment (constWord n v) =
          wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val := by
        simpa using hr
      rw [← hr'])


private theorem wordVal_eq_sum_dite (env : Environment K) {k : ℕ} (a : Word k) :
    wordVal env a = ∑ i ∈ Finset.range k,
      (if h : i < k then ((a[i]'h).eval env).val else 0) * 2 ^ i := by
  unfold wordVal toNat wordAt
  simp only [Nat.mul_zero, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  simp [bitAt, hik, Vector.getElem?_eq_getElem, Vector.getElem_map]

private theorem wordVal_tailWord (env : Environment K) {n : ℕ} (a : Word (n + 1)) :
    wordVal env a = ((a[0]'(by omega)).eval env).val + 2 * wordVal env
      (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) := by
  rw [wordVal_eq_sum_dite env a, wordVal_eq_sum_dite env _, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, show 0 < n + 1 by omega, ↓reduceDIte]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i < n := Finset.mem_range.mp hi
  have hin1 : i + 1 < n + 1 := by omega
  simp only [hin, hin1, ↓reduceDIte, Vector.getElem_ofFn, pow_succ']
  ring

/-- Add `a + 2 * b` (i.e. `a` plus `b` shifted left one bit), omitting the affine
    bit-zero full-adder gate. Cost `n` for a total word length `n + 1`. -/
def addLowZero {n : ℕ} (a : Word (n + 1)) (b : Word n) : Circuit K (Word (1 + n) × Wire) := do
  let (lo, cout) ← rippleAddCin (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) b 0
  pure (#v[a[0]'(by omega)] ++ lo, cout)

theorem addLowZero_cost {n : ℕ} (a : Word (n + 1)) (b : Word n) :
    CostIs (addLowZero a b) ⟨n, n⟩ :=
  costIs_eq (CostIs.bind (rippleAddCin_cost _ b 0) fun r => CostIs.pure _) rfl

theorem addLowZero_elab {n : ℕ} (a : Word (n + 1)) (b : Word n) :
    ElabSpec (addLowZero a b) n :=
  (ElabSpec.bind (rippleAddCin_elab _ b 0) fun _ => ElabSpec.pure _).eq (by omega)

theorem addLowZero_checked {aff : Prop} {n : ℕ} (a : Word (n + 1)) (b : Word n)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (addLowZero a b) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) :=
  Checked.bind (rippleAddCin_checked (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) b 0
    (fun h i hi => by
      simp only [Vector.getElem_ofFn]
      exact ha h (i + 1) (by omega))
    hb (fun _ => affine_const 0)) fun r hr =>
  Checked.pure (#v[a[0]'(by omega)] ++ r.1, r.2) fun h => by
    constructor
    · intro i hi
      by_cases h0 : i < 1
      · have hi0 : i = 0 := by omega
        subst hi0
        simpa using ha h 0 (by omega)
      · rw [Vector.getElem_append_right (by omega) (by omega)]
        exact (hr h).1 (i - 1) (by omega)
    · exact (hr h).2

theorem addLowZero_safe {n k : ℕ} (a : Word (n + 1)) (b : Word n)
    (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (addLowZero a b) (fun m r => ReadsW m r.1 ∧ Reads m r.2) :=
  Safe.bind (rippleAddCin_safe (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) b 0
    (fun i hi => by
      simp only [Vector.getElem_ofFn]
      exact ha (i + 1) (by omega))
    hb (Reads.const k 0)) fun _ hm1 r hr =>
  Safe.pure (#v[a[0]'(by omega)] ++ r.1, r.2) fun _ hm => by
    constructor
    · intro i hi
      by_cases h0 : i < 1
      · have hi0 : i = 0 := by omega
        subst hi0
        simpa using (ha 0 (by omega)).mono (le_trans hm1 hm)
      · rw [Vector.getElem_append_right (by omega) (by omega)]
        exact (hr.1 (i - 1) (by omega)).mono hm
    · exact hr.2.mono hm

theorem addLowZero_sound (env : Environment K) {n : ℕ} (a : Word (n + 1)) (b : Word n) :
    soundJudge env (addLowZero a b) (fun r =>
      wordVal env a + 2 * wordVal env b =
        wordVal env r.1 + 2 ^ (n + 1) * (r.2.eval env).val) :=
  soundJudge.bind (rippleAddCin_sound env (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) b 0) fun r hr =>
    soundJudge.pure _ (by
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hr
      have ha0 : wordVal env (#v[a[0]'(by omega)]) = ((a[0]'(by omega)).eval env).val :=
        wordVal_one env _
      have happ : wordVal env (#v[a[0]'(by omega)] ++ r.1) =
          ((a[0]'(by omega)).eval env).val + 2 * wordVal env r.1 := by
        rw [wordVal_append, ha0]; norm_num
      rw [wordVal_tailWord env a, happ, pow_succ]
      calc ((a[0]'(by omega)).eval env).val + 2 * wordVal env
              (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) + 2 * wordVal env b
          = ((a[0]'(by omega)).eval env).val +
              2 * (wordVal env (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) +
                wordVal env b) := by ring
        _ = ((a[0]'(by omega)).eval env).val +
              2 * (wordVal env r.1 + 2 ^ n * (r.2.eval env).val) := by rw [hr]
        _ = ((a[0]'(by omega)).eval env).val + 2 * wordVal env r.1 +
              (2 ^ n * 2) * (r.2.eval env).val := by ring
        _ = ((a[0]'(by omega)).eval env).val + 2 * wordVal env r.1 +
              (2 ^ (n + 1)) * (r.2.eval env).val := by ring_nf)

theorem addLowZero_complete (env : ProverEnvironment K) {n : ℕ} (a : Word (n + 1)) (b : Word n) :
    completeJudge env (addLowZero a b) (fun r =>
      wordVal env.toEnvironment a + 2 * wordVal env.toEnvironment b =
        wordVal env.toEnvironment r.1 + 2 ^ (n + 1) * (r.2.eval env.toEnvironment).val) :=
  completeJudge.bind (rippleAddCin_complete env (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) b 0) fun r hr =>
    completeJudge.pure _ (by
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hr
      have ha0 : wordVal env.toEnvironment (#v[a[0]'(by omega)]) =
          ((a[0]'(by omega)).eval env.toEnvironment).val := wordVal_one env.toEnvironment _
      have happ : wordVal env.toEnvironment (#v[a[0]'(by omega)] ++ r.1) =
          ((a[0]'(by omega)).eval env.toEnvironment).val +
            2 * wordVal env.toEnvironment r.1 := by
        rw [wordVal_append, ha0]; norm_num
      rw [wordVal_tailWord env.toEnvironment a, happ, pow_succ]
      calc ((a[0]'(by omega)).eval env.toEnvironment).val + 2 * wordVal env.toEnvironment
              (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) +
            2 * wordVal env.toEnvironment b
          = ((a[0]'(by omega)).eval env.toEnvironment).val +
              2 * (wordVal env.toEnvironment (Vector.ofFn fun i : Fin n => a[i.val + 1]'(by omega)) +
                wordVal env.toEnvironment b) := by ring
        _ = ((a[0]'(by omega)).eval env.toEnvironment).val +
              2 * (wordVal env.toEnvironment r.1 +
                2 ^ n * (r.2.eval env.toEnvironment).val) := by rw [hr]
        _ = ((a[0]'(by omega)).eval env.toEnvironment).val + 2 * wordVal env.toEnvironment r.1 +
              (2 ^ n * 2) * (r.2.eval env.toEnvironment).val := by ring
        _ = ((a[0]'(by omega)).eval env.toEnvironment).val + 2 * wordVal env.toEnvironment r.1 +
              (2 ^ (n + 1)) * (r.2.eval env.toEnvironment).val := by ring_nf)

/-! ## Canonical `< q` assertion and modular subtraction `modSubQ` -/

theorem q_lt_254 : q < 2 ^ 254 := by decide

/-- Assert `wordVal a < q`. Cost: `⟨254, 255⟩`. -/
def assertLtQ (a : Word 254) : Circuit K Unit := do
  let (_, cout) ← subConstRight a q
  assertEqWire cout 0

theorem assertLtQ_cost (a : Word 254) : CostIs (assertLtQ a) ⟨253, 254⟩ :=
  costIs_eq (CostIs.bind (subConstRight_cost a q) fun r =>
    assertEqWire_cost r.2 0) (by change (⟨254 - 1 + 0, 254 - 1 + 1⟩ : Count) = ⟨253, 254⟩; rfl)

theorem assertLtQ_elab (a : Word 254) : ElabSpec (assertLtQ a) 253 :=
  (ElabSpec.bind (subConstRight_elab a q) fun r =>
    assertEqWire_elab r.2 0).eq (by omega)

theorem assertLtQ_checked {aff : Prop} (a : Word 254) (ha : aff → GF2Core.AffineW a) :
    Checked aff (assertLtQ a) (fun _ => True) :=
  Checked.bind (subConstRight_checked a q ha) fun r hr =>
    assertEqWire_checked r.2 0 (fun h => (hr h).2) (fun _ => affine_const 0)

theorem assertLtQ_safe {k : ℕ} (a : Word 254) (ha : ReadsW k a) :
    Safe k (assertLtQ a) (fun _ _ => True) :=
  Safe.bind (subConstRight_safe a q ha) fun k1 _ r _ =>
    assertEqWire_safe k1 r.2 0

theorem assertLtQ_sound (env : Environment K) (a : Word 254) :
    soundJudge env (assertLtQ a) (fun _ => wordVal env a < q) :=
  soundJudge.bind (subConstRight_sound env a q) fun r hr =>
    soundJudge.weaken (assertEqWire_sound env r.2 0) fun _ h0 => by
      rw [wordVal_constWord, Nat.mod_eq_of_lt q_lt_254] at hr
      have hc0 : (r.2.eval env).val = 0 := by rw [h0]; rfl
      rw [hc0, Nat.mul_zero, Nat.add_zero] at hr
      have hlt := wordVal_lt env r.1
      omega

theorem assertLtQ_complete (env : ProverEnvironment K) (a : Word 254)
    (hlt : wordVal env.toEnvironment a < q) :
    completeJudge env (assertLtQ a) (fun _ => True) :=
  completeJudge.bind (subConstRight_complete env a q) fun r hr =>
    assertEqWire_complete env r.2 0 (by
      rw [wordVal_constWord, Nat.mod_eq_of_lt q_lt_254] at hr
      have hcv := f2_val_lt (r.2.eval env.toEnvironment)
      have hlt1 := wordVal_lt env.toEnvironment r.1
      have hc0 : (r.2.eval env.toEnvironment).val = 0 := by
        rcases (by omega : (r.2.eval env.toEnvironment).val = 0 ∨ (r.2.eval env.toEnvironment).val = 1) with h0 | h1
        · exact h0
        · rw [h1, Nat.mul_one] at hr; omega
      exact (ZMod.val_eq_zero _).mp hc0)

/-- Mask a constant `v` by wire `s`: `0` AND gates (pure affine!). -/
def maskConst (n : ℕ) (s : Wire) (v : ℕ) : Word n :=
  Vector.ofFn fun i : Fin n => if v.testBit i.val then s else (0 : Wire)

theorem wordVal_maskConst (env : Environment K) (n : ℕ) (s : Wire) (v : ℕ) :
    wordVal env (maskConst n s v) = (s.eval env).val * (v % 2 ^ n) := by
  rcases f2_cases (s.eval env) with h0 | h1
  · have hval0 : (s.eval env).val = 0 := by rw [h0]; rfl
    rw [hval0, Nat.zero_mul]
    rw [← wordVal_zeroWord env n]
    apply wordVal_ext
    intro i hi
    simp only [maskConst, zeroWord, Vector.getElem_ofFn, Vector.getElem_replicate]
    split_ifs <;> simp [h0, Expression.eval]
  · have hval1 : (s.eval env).val = 1 := by rw [h1]; decide
    rw [hval1, Nat.one_mul, ← wordVal_constWord env n v]
    apply wordVal_ext
    intro i hi
    simp only [maskConst, constWord, constBit, Vector.getElem_ofFn]
    split_ifs <;> simp [h1, Expression.eval]

theorem affine_maskConst (n : ℕ) {s : Wire} (hs : Affine s) (v : ℕ) :
    GF2Core.AffineW (maskConst n s v) := by
  intro i hi
  simp only [maskConst, Vector.getElem_ofFn]
  split_ifs
  · exact hs
  · exact affine_const 0

theorem reads_maskConst {k : ℕ} (n : ℕ) {s : Wire} (hs : Reads k s) (v : ℕ) :
    ReadsW k (maskConst n s v) := by
  intro i hi
  simp only [maskConst, Vector.getElem_ofFn]
  split_ifs
  · exact hs
  · exact Reads.const k 0

/-- Modular subtraction `a - b mod q` for `a, b < q`. Cost: `⟨508, 508⟩`! -/
def modSubQ (a b : Word 254) : Circuit K (Word 254) := do
  let (d, cout) ← subWord a b
  let (res, _) ← rippleAddCin d (maskConst 254 (1 + cout) q) 0
  return res

theorem modSubQ_cost (a b : Word 254) : CostIs (modSubQ a b) ⟨508, 508⟩ :=
  costIs_eq (CostIs.bind (subWord_cost a b) fun r =>
    CostIs.bind (rippleAddCin_cost r.1 _ 0) fun _ => CostIs.pure _) (by
      change (⟨254, 254⟩ : Count) + (⟨254, 254⟩ + ⟨0, 0⟩) = ⟨508, 508⟩; rfl)

theorem modSubQ_elab (a b : Word 254) : ElabSpec (modSubQ a b) 508 :=
  (ElabSpec.bind (subWord_elab a b) fun r =>
    ElabSpec.bind (rippleAddCin_elab r.1 _ 0) fun _ => ElabSpec.pure _).eq (by omega)

theorem modSubQ_checked {aff : Prop} (a b : Word 254)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (modSubQ a b) GF2Core.AffineW :=
  Checked.bind (subWord_checked a b ha hb) fun r hr =>
  Checked.bind (rippleAddCin_checked r.1 (maskConst 254 (1 + r.2) q) 0
    (fun h => (hr h).1) (fun h => affine_maskConst 254 (affine_add (affine_const 1) (hr h).2) q)
    (fun _ => affine_const 0)) fun r2 hr2 =>
  Checked.pure r2.1 fun h => (hr2 h).1

theorem modSubQ_safe {k : ℕ} (a b : Word 254) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (modSubQ a b) (fun k' w => ReadsW k' w) :=
  Safe.bind (subWord_safe a b ha hb) fun k1 _ r hr =>
  Safe.bind (rippleAddCin_safe r.1 (maskConst 254 (1 + r.2) q) 0
    hr.1 (reads_maskConst 254 ((Reads.const k1 1).add hr.2) q) (Reads.const k1 0)) fun _ _ r2 hr2 =>
  Safe.pure r2.1 fun _ hm => hr2.1.mono hm

private theorem modSubQ_math {va vb vd vr c1 c2 : ℕ}
    (ha : va < q) (hb : vb < q) (hvd : vd < 2 ^ 254) (hvr : vr < 2 ^ 254)
    (hc1 : c1 = 0 ∨ c1 = 1) (hc2 : c2 = 0 ∨ c2 = 1)
    (h1 : va + 2 ^ 254 = vd + vb + 2 ^ 254 * c1)
    (h2 : vd + (1 - c1) * q = vr + 2 ^ 254 * c2) :
    vr = (if va ≥ vb then va - vb else va + q - vb) ∧ vr < q := by
  have hq : q < 2 ^ 254 := q_lt_254
  rcases hc1 with rfl | rfl
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.one_mul] at h1 h2
    have hlt : va < vb := by omega
    rcases hc2 with rfl | rfl
    · simp at h2; omega
    · simp only [Nat.mul_one] at h2
      have hvr_eq : vr = va + q - vb := by omega
      rw [if_neg (by omega)]
      exact ⟨hvr_eq, by omega⟩
  · simp only [Nat.mul_one, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h1 h2
    have hge : va ≥ vb := by omega
    rcases hc2 with rfl | rfl
    · simp only [Nat.mul_zero, Nat.add_zero] at h2
      rw [if_pos hge]
      exact ⟨by omega, by omega⟩
    · simp only [Nat.mul_one] at h2; omega

theorem modSubQ_sound (env : Environment K) (a b : Word 254)
    (ha : wordVal env a < q) (hb : wordVal env b < q) :
    soundJudge env (modSubQ a b) (fun res =>
      wordVal env res < q ∧
      wordVal env res = if wordVal env a ≥ wordVal env b
        then wordVal env a - wordVal env b
        else wordVal env a + q - wordVal env b) :=
  soundJudge.bind (subWord_sound env a b) fun r hr =>
  soundJudge.bind (rippleAddCin_sound env r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 =>
  soundJudge.pure r2.1 (by
    rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254] at hr2
    have h0 : ((0 : Wire).eval env).val = 0 := rfl
    have hnot : ((1 + r.2).eval env).val = 1 - (r.2.eval env).val := f2_not_val _
    rw [h0, Nat.add_zero, hnot] at hr2
    have hc1 : (r.2.eval env).val = 0 ∨ (r.2.eval env).val = 1 := by have := f2_val_lt (r.2.eval env); omega
    have hc2 : (r2.2.eval env).val = 0 ∨ (r2.2.eval env).val = 1 := by have := f2_val_lt (r2.2.eval env); omega
    have hm := modSubQ_math ha hb (wordVal_lt env r.1) (wordVal_lt env r2.1) hc1 hc2 hr hr2
    exact ⟨hm.2, hm.1⟩)

theorem modSubQ_complete (env : ProverEnvironment K) (a b : Word 254)
    (ha : wordVal env.toEnvironment a < q) (hb : wordVal env.toEnvironment b < q) :
    completeJudge env (modSubQ a b) (fun res =>
      wordVal env.toEnvironment res < q ∧
      wordVal env.toEnvironment res = if wordVal env.toEnvironment a ≥ wordVal env.toEnvironment b
        then wordVal env.toEnvironment a - wordVal env.toEnvironment b
        else wordVal env.toEnvironment a + q - wordVal env.toEnvironment b) :=
  completeJudge.bind (subWord_complete env a b) fun r hr =>
  completeJudge.bind (rippleAddCin_complete env r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 =>
  completeJudge.pure r2.1 (by
    rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254] at hr2
    have h0 : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
    have hnot : ((1 + r.2).eval env.toEnvironment).val = 1 - (r.2.eval env.toEnvironment).val := f2_not_val _
    rw [h0, Nat.add_zero, hnot] at hr2
    have hc1 : (r.2.eval env.toEnvironment).val = 0 ∨ (r.2.eval env.toEnvironment).val = 1 := by
      have := f2_val_lt (r.2.eval env.toEnvironment); omega
    have hc2 : (r2.2.eval env.toEnvironment).val = 0 ∨ (r2.2.eval env.toEnvironment).val = 1 := by
      have := f2_val_lt (r2.2.eval env.toEnvironment); omega
    have hm := modSubQ_math ha hb (wordVal_lt env.toEnvironment r.1) (wordVal_lt env.toEnvironment r2.1) hc1 hc2 hr hr2
    exact ⟨hm.2, hm.1⟩)

/-! ## Carry-Save Adder (3-to-2 compressor) -/

/-- `csaWord a b c` compresses 3 `n`-bit words into `(s, carry)` with
`wordVal a + wordVal b + wordVal c = wordVal s + 2 * wordVal carry`. Cost: `⟨n, n⟩`. -/
def csaWord : {n : ℕ} → Word n → Word n → Word n → Circuit K (Word n × Word n)
  | 0, _, _, _ => pure (#v[], #v[])
  | m + 1, a, b, c => do
    let (sLo, cLo) ← csaWord (vpop a) (vpop b) (vpop c)
    let (sHi, cHi) ← fullAdder a[m] b[m] c[m]
    return (sLo.push sHi, cLo.push cHi)

theorem csaWord_cost : ∀ {n : ℕ} (a b c : Word n), CostIs (csaWord a b c) ⟨n, n⟩
  | 0, _, _, _ => CostIs.pure _
  | m + 1, a, b, c =>
    costIs_eq (CostIs.bind (csaWord_cost (vpop a) (vpop b) (vpop c)) fun _ =>
      CostIs.bind (fullAdder_cost a[m] b[m] c[m]) fun _ => CostIs.pure _) (by
        change (⟨m, m⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) = ⟨m + 1, m + 1⟩; rfl)

theorem csaWord_elab : ∀ {n : ℕ} (a b c : Word n), ElabSpec (csaWord a b c) n
  | 0, _, _, _ => ElabSpec.pure _
  | m + 1, a, b, c =>
    (ElabSpec.bind (csaWord_elab (vpop a) (vpop b) (vpop c)) fun _ =>
      ElabSpec.bind (fullAdder_elab a[m] b[m] c[m]) fun _ => ElabSpec.pure _).eq (by omega)

theorem csaWord_checked {aff : Prop} :
    ∀ {n : ℕ} (a b c : Word n),
      (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW b) → (aff → GF2Core.AffineW c) →
      Checked aff (csaWord a b c) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2)
  | 0, _, _, _, _, _, _ =>
    Checked.pure (#v[], #v[]) fun _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, a, b, c, ha, hb, hc =>
    Checked.bind (csaWord_checked (vpop a) (vpop b) (vpop c)
      (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))
      (fun h i hi => by simpa using hb h i (Nat.lt_succ_of_lt hi))
      (fun h i hi => by simpa using hc h i (Nat.lt_succ_of_lt hi))) fun r hr =>
    Checked.bind (fullAdder_checked a[m] b[m] c[m]
      (fun h => ha h m (Nat.lt_succ_self m))
      (fun h => hb h m (Nat.lt_succ_self m))
      (fun h => hc h m (Nat.lt_succ_self m))) fun r2 hr2 =>
    Checked.pure (r.1.push r2.1, r.2.push r2.2) fun h =>
      ⟨fun i hi => by
          by_cases him : i < m
          · rw [Vector.getElem_push_lt him]; exact (hr h).1 i him
          · have heq : i = m := by omega
            subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).1,
       fun i hi => by
          by_cases him : i < m
          · rw [Vector.getElem_push_lt him]; exact (hr h).2 i him
          · have heq : i = m := by omega
            subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).2⟩

theorem csaWord_safe : ∀ {n k : ℕ} (a b c : Word n),
    ReadsW k a → ReadsW k b → ReadsW k c →
    Safe k (csaWord a b c) (fun k' r => ReadsW k' r.1 ∧ ReadsW k' r.2)
  | 0, k, _, _, _, _, _, _ =>
    Safe.pure (#v[], #v[]) fun _ _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, k, a, b, c, ha, hb, hc =>
    Safe.bind (csaWord_safe (vpop a) (vpop b) (vpop c)
      (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))
      (fun i hi => by simpa using hb i (Nat.lt_succ_of_lt hi))
      (fun i hi => by simpa using hc i (Nat.lt_succ_of_lt hi))) fun k1 hk1 r hr =>
    Safe.bind (fullAdder_safe a[m] b[m] c[m]
      ((ha m (Nat.lt_succ_self m)).mono hk1)
      ((hb m (Nat.lt_succ_self m)).mono hk1)
      ((hc m (Nat.lt_succ_self m)).mono hk1)) fun _ hk2 r2 hr2 =>
    Safe.pure (r.1.push r2.1, r.2.push r2.2) fun _ hk3 =>
      ⟨fun i hi => by
          by_cases him : i < m
          · rw [Vector.getElem_push_lt him]; exact (hr.1 i him).mono (le_trans hk2 hk3)
          · have heq : i = m := by omega
            subst heq; dsimp only; rw [Vector.getElem_push_eq]; exact hr2.1.mono hk3,
       fun i hi => by
          by_cases him : i < m
          · rw [Vector.getElem_push_lt him]; exact (hr.2 i him).mono (le_trans hk2 hk3)
          · have heq : i = m := by omega
            subst heq; dsimp only; rw [Vector.getElem_push_eq]; exact hr2.2.mono hk3⟩

theorem csaWord_sound (env : Environment K) :
    ∀ {n : ℕ} (a b c : Word n),
      soundJudge env (csaWord a b c) (fun r =>
        wordVal env a + wordVal env b + wordVal env c =
          wordVal env r.1 + 2 * wordVal env r.2)
  | 0, a, b, c => soundJudge.pure (#v[], #v[]) (by simp [wordVal_zero_n])
  | m + 1, a, b, c =>
    soundJudge.bind (csaWord_sound env (vpop a) (vpop b) (vpop c)) fun r hr =>
    soundJudge.bind (fullAdder_sound env a[m] b[m] c[m]) fun r2 hr2 =>
    soundJudge.pure (r.1.push r2.1, r.2.push r2.2) (by
      rw [wordVal_pop env a, wordVal_pop env b, wordVal_pop env c,
          wordVal_push env r.1 r2.1, wordVal_push env r.2 r2.2]
      have hmul := congrArg (fun t => 2 ^ m * t) hr2
      linear_combination hr + hmul)

theorem csaWord_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (a b c : Word n),
      completeJudge env (csaWord a b c) (fun r =>
        wordVal env.toEnvironment a + wordVal env.toEnvironment b + wordVal env.toEnvironment c =
          wordVal env.toEnvironment r.1 + 2 * wordVal env.toEnvironment r.2)
  | 0, a, b, c => completeJudge.pure (#v[], #v[]) (by simp [wordVal_zero_n])
  | m + 1, a, b, c =>
    completeJudge.bind (csaWord_complete env (vpop a) (vpop b) (vpop c)) fun r hr =>
    completeJudge.bind (fullAdder_complete env a[m] b[m] c[m]) fun r2 hr2 =>
    completeJudge.pure (r.1.push r2.1, r.2.push r2.2) (by
      rw [wordVal_pop env.toEnvironment a, wordVal_pop env.toEnvironment b, wordVal_pop env.toEnvironment c,
          wordVal_push env.toEnvironment r.1 r2.1, wordVal_push env.toEnvironment r.2 r2.2]
      have hmul := congrArg (fun t => 2 ^ m * t) hr2
      linear_combination hr + hmul)

/-! ## Binary Decoder Tree (`2^d - 1` AND gates, 0 AND gates for constant table selection!) -/

/-- Decodes `d` bits into `2^d` one-hot indicators scaled by `en`.
`out[idx] = en` if `idx = wordVal bits`, else `0`. Cost: `⟨2^d - 1, 2^d - 1⟩`! -/
def decodeTree : {d : ℕ} → Wire → Word d → Circuit K (Word (2 ^ d))
  | 0, en, _ => pure #v[en]
  | d + 1, en, bits => do
    let hi ← andGate en bits[d]
    let lo := en + hi
    let left ← decodeTree lo (vpop bits)
    let right ← decodeTree hi (vpop bits)
    return (left ++ right).cast (by rw [pow_succ', Nat.two_mul])

theorem decodeTree_cost : ∀ {d : ℕ} (en : Wire) (bits : Word d),
    CostIs (decodeTree en bits) ⟨2 ^ d - 1, 2 ^ d - 1⟩
  | 0, _, _ => CostIs.pure _
  | d + 1, en, bits =>
    costIs_eq (CostIs.bind (andGate_cost en bits[d]) fun hi =>
      CostIs.bind (decodeTree_cost (en + hi) (vpop bits)) fun _ =>
      CostIs.bind (decodeTree_cost hi (vpop bits)) fun _ => CostIs.pure _) (by
        have hp := Nat.two_pow_pos d
        change (⟨1 + ((2 ^ d - 1) + ((2 ^ d - 1) + 0)),
                 1 + ((2 ^ d - 1) + ((2 ^ d - 1) + 0))⟩ : Count) =
          ⟨2 ^ (d + 1) - 1, 2 ^ (d + 1) - 1⟩
        rw [pow_succ']
        congr 1 <;> omega)

theorem decodeTree_elab : ∀ {d : ℕ} (en : Wire) (bits : Word d),
    ElabSpec (decodeTree en bits) (2 ^ d - 1)
  | 0, _, _ => ElabSpec.pure _
  | d + 1, en, bits =>
    (ElabSpec.bind (andGate_elab en bits[d]) fun hi =>
      ElabSpec.bind (decodeTree_elab (en + hi) (vpop bits)) fun _ =>
      ElabSpec.bind (decodeTree_elab hi (vpop bits)) fun _ => ElabSpec.pure _).eq (by
        have hp := Nat.two_pow_pos d; rw [pow_succ']; omega)

theorem decodeTree_checked {aff : Prop} :
    ∀ {d : ℕ} (en : Wire) (bits : Word d),
      (aff → Affine en) → (aff → GF2Core.AffineW bits) →
      Checked aff (decodeTree en bits) GF2Core.AffineW
  | 0, en, _, hen, _ =>
    Checked.pure #v[en] fun h i hi => by
      have : i = 0 := by omega
      subst this; exact hen h
  | d + 1, en, bits, hen, hbits =>
    Checked.bind (andGate_checked en bits[d] hen (fun h => hbits h d (Nat.lt_succ_self d))) fun hi hhi =>
    Checked.bind (decodeTree_checked (en + hi) (vpop bits) (fun h => affine_add (hen h) (hhi h))
      (fun h i hlt => by simpa using hbits h i (Nat.lt_succ_of_lt hlt))) fun left hleft =>
    Checked.bind (decodeTree_checked hi (vpop bits) hhi
      (fun h i hlt => by simpa using hbits h i (Nat.lt_succ_of_lt hlt))) fun right hright =>
    Checked.pure ((left ++ right).cast _) fun h i hlt => by
      simp only [Vector.getElem_cast]
      by_cases hl : i < 2 ^ d
      · rw [Vector.getElem_append_left hl]; exact hleft h i hl
      · rw [Vector.getElem_append_right (by rw [pow_succ'] at hlt; omega) (by omega)]
        exact hright h (i - 2 ^ d) (by rw [pow_succ'] at hlt; omega)

theorem decodeTree_safe : ∀ {d k : ℕ} (en : Wire) (bits : Word d),
    Reads k en → ReadsW k bits → Safe k (decodeTree en bits) (fun k' w => ReadsW k' w)
  | 0, k, en, _, hen, _ =>
    Safe.pure #v[en] fun _ hk i hi => by
      have : i = 0 := by omega
      subst this; exact hen.mono hk
  | d + 1, k, en, bits, hen, hbits =>
    Safe.bind (andGate_safe en bits[d] hen (hbits d (Nat.lt_succ_self d))) fun k1 hk1 hi hhi =>
    Safe.bind (decodeTree_safe (en + hi) (vpop bits) ((hen.mono hk1).add hhi)
      (fun i hlt => by simpa using (hbits i (Nat.lt_succ_of_lt hlt)).mono hk1)) fun k2 hk2 left hleft =>
    Safe.bind (decodeTree_safe hi (vpop bits) (hhi.mono hk2)
      (fun i hlt => by simpa using (hbits i (Nat.lt_succ_of_lt hlt)).mono (le_trans hk1 hk2))) fun _ hk3 right hright =>
    Safe.pure ((left ++ right).cast _) fun _ hk4 i hlt => by
      simp only [Vector.getElem_cast]
      by_cases hl : i < 2 ^ d
      · rw [Vector.getElem_append_left hl]; exact (hleft i hl).mono (le_trans hk3 hk4)
      · rw [Vector.getElem_append_right (by rw [pow_succ'] at hlt; omega) (by omega)]
        exact (hright (i - 2 ^ d) (by rw [pow_succ'] at hlt; omega)).mono hk4

private theorem decodeTree_step_eval (env : Environment K) {d : ℕ}
    (en hi : Wire) (bits : Word (d + 1)) (left right : Word (2 ^ d))
    (hhi : hi.eval env = en.eval env * bits[d].eval env)
    (hleft : ∀ i (hlt : i < 2 ^ d),
      left[i].eval env = if i = wordVal env (vpop bits) then (en + hi).eval env else 0)
    (hright : ∀ i (hlt : i < 2 ^ d),
      right[i].eval env = if i = wordVal env (vpop bits) then hi.eval env else 0) :
    ∀ i (hlt : i < 2 ^ (d + 1)),
      ((left ++ right).cast (by rw [pow_succ', Nat.two_mul] : 2 ^ d + 2 ^ d = 2 ^ (d + 1)))[i].eval env =
        if i = wordVal env bits then en.eval env else 0 := by
  intro i hlt
  simp only [Vector.getElem_cast]
  rw [wordVal_pop env bits]
  have hpop_lt := wordVal_lt env (vpop bits)
  by_cases hl : i < 2 ^ d
  · rw [Vector.getElem_append_left hl, hleft i hl]
    rcases f2_cases (bits[d].eval env) with hb0 | hb1
    · have hbv : (bits[d].eval env).val = 0 := by rw [hb0]; rfl
      simp only [hbv, Nat.mul_zero, Nat.add_zero]
      change (if i = wordVal env (vpop bits) then en.eval env + hi.eval env else 0) = _
      rw [hhi, hb0, mul_zero, add_zero]
    · have hbv : (bits[d].eval env).val = 1 := by rw [hb1]; decide
      simp only [hbv, Nat.mul_one]
      have hne : i ≠ wordVal env (vpop bits) + 2 ^ d := by omega
      rw [if_neg hne]
      change (if i = wordVal env (vpop bits) then en.eval env + hi.eval env else 0) = 0
      rw [hhi, hb1, mul_one, f2_add_self]; split_ifs <;> rfl
  · have hi_ge : 2 ^ d ≤ i := by omega
    have hi_sub : i - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hlt; omega
    rw [Vector.getElem_append_right (by rw [pow_succ'] at hlt; omega) hi_ge, hright (i - 2 ^ d) hi_sub]
    rcases f2_cases (bits[d].eval env) with hb0 | hb1
    · have hbv : (bits[d].eval env).val = 0 := by rw [hb0]; rfl
      simp only [hbv, Nat.mul_zero, Nat.add_zero]
      have hne : i ≠ wordVal env (vpop bits) := by omega
      rw [if_neg hne, hhi, hb0, mul_zero]; split_ifs <;> rfl
    · have hbv : (bits[d].eval env).val = 1 := by rw [hb1]; decide
      rw [hbv, Nat.mul_one, hhi, hb1, mul_one]
      have hiff : i - 2 ^ d = wordVal env (vpop bits) ↔ i = wordVal env (vpop bits) + 2 ^ d := by omega
      by_cases heq : i = wordVal env (vpop bits) + 2 ^ d
      · rw [if_pos (hiff.mpr heq), if_pos heq]
      · rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]

theorem decodeTree_sound (env : Environment K) :
    ∀ {d : ℕ} (en : Wire) (bits : Word d),
      soundJudge env (decodeTree en bits) (fun out =>
        ∀ i (hlt : i < 2 ^ d), out[i].eval env = if i = wordVal env bits then en.eval env else 0)
  | 0, en, bits => soundJudge.pure #v[en] (by
      intro i hi
      have : i = 0 := by omega
      subst this
      rw [wordVal_zero_n]; simp)
  | d + 1, en, bits =>
    soundJudge.bind (andGate_sound env en bits[d]) fun hi hhi =>
    soundJudge.bind (decodeTree_sound env (en + hi) (vpop bits)) fun left hleft =>
    soundJudge.bind (decodeTree_sound env hi (vpop bits)) fun right hright =>
    soundJudge.pure ((left ++ right).cast _) (decodeTree_step_eval env en hi bits left right hhi hleft hright)

theorem decodeTree_complete (env : ProverEnvironment K) :
    ∀ {d : ℕ} (en : Wire) (bits : Word d),
      completeJudge env (decodeTree en bits) (fun out =>
        ∀ i (hlt : i < 2 ^ d),
          out[i].eval env.toEnvironment =
            if i = wordVal env.toEnvironment bits then en.eval env.toEnvironment else 0)
  | 0, en, bits => completeJudge.pure #v[en] (by
      intro i hi
      have : i = 0 := by omega
      subst this
      rw [wordVal_zero_n]; simp)
  | d + 1, en, bits =>
    completeJudge.bind (andGate_complete env en bits[d]) fun hi hhi =>
    completeJudge.bind (decodeTree_complete env (en + hi) (vpop bits)) fun left hleft =>
    completeJudge.bind (decodeTree_complete env hi (vpop bits)) fun right hright =>
    completeJudge.pure ((left ++ right).cast _)
      (decodeTree_step_eval env.toEnvironment en hi bits left right hhi hleft hright)

/-! ## Pure-XOR constant table selector (`0` AND gates!) -/

/-- Combines a one-hot vector `oh : Word m` with a constant table `table : Fin m → ℕ`
to produce an `n`-bit word using **0 AND gates** (pure XOR!). -/
def selectConstTable {m : ℕ} (n : ℕ) (oh : Word m) (table : Fin m → ℕ) : Word n :=
  Vector.ofFn fun bit : Fin n =>
    Fin.foldl m (fun acc idx => if (table idx).testBit bit.val then acc + oh[idx.val] else acc) (0 : Wire)

private theorem foldl_affine {m : ℕ} (f : Wire → Fin m → Wire) (init : Wire)
    (hinit : Affine init) (hf : ∀ acc i, Affine acc → Affine (f acc i)) :
    Affine (Fin.foldl m f init) := by
  induction m with
  | zero => exact hinit
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    exact hf _ _ (ih (fun a i => f a i.castSucc) (fun a i ha => hf a i.castSucc ha))

private theorem foldl_reads {k m : ℕ} (f : Wire → Fin m → Wire) (init : Wire)
    (hinit : Reads k init) (hf : ∀ acc i, Reads k acc → Reads k (f acc i)) :
    Reads k (Fin.foldl m f init) := by
  induction m with
  | zero => exact hinit
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    exact hf _ _ (ih (fun a i => f a i.castSucc) (fun a i ha => hf a i.castSucc ha))

theorem affine_selectConstTable {m : ℕ} (n : ℕ) {oh : Word m} (hoh : GF2Core.AffineW oh)
    (table : Fin m → ℕ) : GF2Core.AffineW (selectConstTable n oh table) := by
  intro bit hbit
  simp only [selectConstTable, Vector.getElem_ofFn]
  apply foldl_affine _ _ (affine_const 0)
  intro acc idx hacc
  split_ifs
  · exact affine_add hacc (hoh idx.val idx.isLt)
  · exact hacc

theorem reads_selectConstTable {k m : ℕ} (n : ℕ) {oh : Word m} (hoh : ReadsW k oh)
    (table : Fin m → ℕ) : ReadsW k (selectConstTable n oh table) := by
  intro bit hbit
  simp only [selectConstTable, Vector.getElem_ofFn]
  apply foldl_reads _ _ (Reads.const k 0)
  intro acc idx hacc
  split_ifs
  · exact hacc.add (hoh idx.val idx.isLt)
  · exact hacc

private theorem foldl_eval_onehot (env : Environment K) {m : ℕ} (oh : Word m)
    (p : Fin m → Bool) (target : ℕ) (ht : target < m)
    (hoh : ∀ i (hi : i < m), oh[i].eval env = if i = target then 1 else 0) :
    (Fin.foldl m (fun acc idx => if p idx then acc + oh[idx.val] else acc) (0 : Wire)).eval env =
      if p ⟨target, ht⟩ then 1 else 0 := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      (Fin.foldl k (fun acc (idx : Fin k) =>
        if p ⟨idx.val, lt_of_lt_of_le idx.isLt hk⟩ then acc + oh[idx.val] else acc) (0 : Wire)).eval env =
      if target < k then (if p ⟨target, ht⟩ then 1 else 0) else 0 := by
    intro k hk
    induction k with
    | zero => simp [Fin.foldl_zero, Expression.eval]
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hprev := ih (Nat.le_of_succ_le hk)
      have hstep : oh[k].eval env = if k = target then 1 else 0 := hoh k hk
      by_cases htk : target < k
      · have hne : k ≠ target := by omega
        have htk' : target < k + 1 := by omega
        rw [if_pos htk']
        rw [if_pos htk] at hprev
        rw [if_neg hne] at hstep
        by_cases hp : p ⟨k, hk⟩ = true
        · rw [if_pos hp]; change _ + oh[k].eval env = _; rw [hprev, hstep, add_zero]
        · rw [if_neg hp]; exact hprev
      · by_cases hteq : target = k
        · subst hteq
          rw [if_pos (Nat.lt_succ_self _)]
          rw [if_neg htk] at hprev
          rw [if_pos rfl] at hstep
          by_cases hp : p ⟨target, hk⟩ = true
          · rw [if_pos hp, if_pos hp]; change _ + oh[target].eval env = 1; rw [hprev, hstep, zero_add]
          · rw [if_neg hp, if_neg hp]; exact hprev
        · have hne : k ≠ target := by omega
          have hnot : ¬ target < k + 1 := by omega
          rw [if_neg hnot]
          rw [if_neg htk] at hprev
          rw [if_neg hne] at hstep
          by_cases hp : p ⟨k, hk⟩ = true
          · rw [if_pos hp]; change _ + oh[k].eval env = 0; rw [hprev, hstep, add_zero]
          · rw [if_neg hp]; exact hprev
  simpa [ht] using hgen m (le_refl m)

theorem wordVal_selectConstTable (env : Environment K) {m : ℕ} (n : ℕ) (oh : Word m)
    (table : Fin m → ℕ) (target : ℕ) (ht : target < m)
    (hoh : ∀ i (hi : i < m), oh[i].eval env = if i = target then 1 else 0) :
    wordVal env (selectConstTable n oh table) = table ⟨target, ht⟩ % 2 ^ n := by
  rw [← wordVal_constWord env n (table ⟨target, ht⟩)]
  apply wordVal_ext
  intro bit hbit
  simp only [selectConstTable, constWord, constBit, Vector.getElem_ofFn]
  rw [foldl_eval_onehot env oh (fun idx => (table idx).testBit bit) target ht hoh]
  cases (table ⟨target, ht⟩).testBit bit <;> simp [Expression.eval]

end Solution.BabyJubJubScalarMulGF2.GF2Arith

end

section


/-!
# Range-Mask Wallace CSA Tree & 6-bit Windowed Constant-`q` Multiplier (`constMulQ`)

Uses O(1) `RangeMask` intervals `[lo, hi)` (indicating which bit positions may be nonzero) so that
`smartCSA` skips all statically-zero / single-input positions with 0 AND gates while having an
O(1) closed-form cost `min n c.hi - min n c.lo`.

For `k : Word 255`, `constMulQ k` computes `k * q : Word 509` using 42 6-bit windows + 1 3-bit
window, pure-XOR `selectConstTable`, a Wallace tree of `smartCSA`, and a final `rippleAdd`.
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

private theorem count_add_mk (a b c d : ℕ) :
    (⟨a, b⟩ : Count) + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; rfl

private theorem wordVal_cast (env : Environment K) {n m : ℕ} (w : Word n) (h : n = m) :
    wordVal env (w.cast h) = wordVal env w := by
  subst h; rfl

private theorem wordVal_singleton (env : Environment K) (x : Wire) :
    wordVal env #v[x] = (x.eval env).val := by
  rw [wordVal_pop]; simp [wordVal_zero_n]

/-! ## 1. `RangeMask`: O(1) interval mask `[lo, hi)` -/

structure RangeMask where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def RangeMask.has (m : RangeMask) (i : ℕ) : Bool :=
  decide (m.lo ≤ i ∧ i < m.hi)

theorem RangeMask.has_eq_false (m : RangeMask) (i : ℕ) :
    m.has i = false ↔ ¬ (m.lo ≤ i ∧ i < m.hi) :=
  decide_eq_false_iff_not

/-- A word `w` respects `RangeMask` `m` under `env` if every bit outside `[m.lo, m.hi)` is `0`. -/
def Masked (env : Environment K) {n : ℕ} (m : RangeMask) (w : Word n) : Prop :=
  ∀ i (hi : i < n), m.has i = false → w[i].eval env = 0

theorem masked_vpop {env : Environment K} {n : ℕ} {m : RangeMask} {w : Word (n + 1)}
    (h : Masked env m w) : Masked env m (vpop w) := by
  intro i hi hm
  simpa using h i (Nat.lt_succ_of_lt hi) hm

/-- Sum mask of 3 intervals. -/
def csaSumMask (m1 m2 m3 : RangeMask) : RangeMask :=
  ⟨min m1.lo (min m2.lo m3.lo), max m1.hi (max m2.hi m3.hi)⟩

/-- Carry-out mask of 3 intervals (covers every bit where ≥ 2 inputs are active). -/
def csaCoutMask (m1 m2 m3 : RangeMask) : RangeMask :=
  ⟨min (max m1.lo m2.lo) (min (max m1.lo m3.lo) (max m2.lo m3.lo)),
   max (min m1.hi m2.hi) (max (min m1.hi m3.hi) (min m2.hi m3.hi))⟩

/-- Shifted-left-by-1 interval mask. -/
def shl1Mask (m : RangeMask) : RangeMask := ⟨m.lo + 1, m.hi + 1⟩

/-- Closed-form number of indices `i < n` with `m.has i = true`. -/
def RangeMask.countBelow (m : RangeMask) (n : ℕ) : ℕ :=
  min n m.hi - min n m.lo

theorem RangeMask.countBelow_zero (m : RangeMask) : m.countBelow 0 = 0 := by
  simp [RangeMask.countBelow]

theorem RangeMask.countBelow_succ (m : RangeMask) (n : ℕ) :
    m.countBelow (n + 1) = m.countBelow n + if m.has n then 1 else 0 := by
  simp only [RangeMask.countBelow, RangeMask.has, decide_eq_true_eq]
  split_ifs with h <;> omega

theorem csaSumMask_sound (m1 m2 m3 : RangeMask) (i : ℕ)
    (h : (csaSumMask m1 m2 m3).has i = false) :
    m1.has i = false ∧ m2.has i = false ∧ m3.has i = false := by
  simp only [RangeMask.has_eq_false, csaSumMask] at h ⊢
  refine ⟨fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩,
          fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩,
          fun ⟨h1, h2⟩ => h ⟨by omega, by omega⟩⟩

theorem csaCoutMask_sound (m1 m2 m3 : RangeMask) (i : ℕ)
    (h : (csaCoutMask m1 m2 m3).has i = false) :
    (m1.has i = false ∧ m2.has i = false) ∨
    (m1.has i = false ∧ m3.has i = false) ∨
    (m2.has i = false ∧ m3.has i = false) := by
  simp only [RangeMask.has_eq_false, csaCoutMask] at h ⊢
  by_cases h1 : m1.lo ≤ i ∧ i < m1.hi
  · by_cases h2 : m2.lo ≤ i ∧ i < m2.hi
    · exfalso; exact h ⟨by omega, by omega⟩
    · by_cases h3 : m3.lo ≤ i ∧ i < m3.hi
      · exfalso; exact h ⟨by omega, by omega⟩
      · exact Or.inr (Or.inr ⟨h2, h3⟩)
  · by_cases h2 : m2.lo ≤ i ∧ i < m2.hi
    · by_cases h3 : m3.lo ≤ i ∧ i < m3.hi
      · exfalso; exact h ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨h1, h3⟩)
    · exact Or.inl ⟨h1, h2⟩

/-! ## 2. `rangeFA` and `rangeCSA`: O(1)-cost range-masked 3→2 compressor -/

/-- Single-bit range-masked compressor at position `i`.
    Emits `fullAdder` (cost `⟨1, 1⟩`) iff `(csaCoutMask m1 m2 m3).has i = true`; otherwise `0` ANDs. -/
def rangeFA (m1 m2 m3 : RangeMask) (i : ℕ) (a b c : Wire) : Circuit K (Wire × Wire) :=
  if (csaCoutMask m1 m2 m3).has i then
    fullAdder a b c
  else
    pure (if m1.has i then a else if m2.has i then b else if m3.has i then c else 0, 0)

def rangeFACost (m1 m2 m3 : RangeMask) (i : ℕ) : ℕ :=
  if (csaCoutMask m1 m2 m3).has i then 1 else 0

theorem rangeFA_cost (m1 m2 m3 : RangeMask) (i : ℕ) (a b c : Wire) :
    CostIs (rangeFA m1 m2 m3 i a b c) ⟨rangeFACost m1 m2 m3 i, rangeFACost m1 m2 m3 i⟩ := by
  unfold rangeFA rangeFACost
  cases (csaCoutMask m1 m2 m3).has i
  · exact costIs_eq (CostIs.pure _) rfl
  · exact fullAdder_cost a b c

theorem rangeFA_elab (m1 m2 m3 : RangeMask) (i : ℕ) (a b c : Wire) :
    ElabSpec (rangeFA m1 m2 m3 i a b c) (rangeFACost m1 m2 m3 i) := by
  unfold rangeFA rangeFACost
  cases (csaCoutMask m1 m2 m3).has i
  · exact ElabSpec.pure _
  · exact fullAdder_elab a b c

theorem rangeFA_checked {aff : Prop} (m1 m2 m3 : RangeMask) (i : ℕ) (a b c : Wire)
    (ha : aff → Affine a) (hb : aff → Affine b) (hc : aff → Affine c) :
    Checked aff (rangeFA m1 m2 m3 i a b c) (fun r => Affine r.1 ∧ Affine r.2) := by
  unfold rangeFA
  cases (csaCoutMask m1 m2 m3).has i
  · exact Checked.pure _ fun h => ⟨by
      dsimp only
      split_ifs
      · exact ha h
      · exact hb h
      · exact hc h
      · exact affine_const 0, affine_const 0⟩
  · exact fullAdder_checked a b c ha hb hc

theorem rangeFA_safe {k : ℕ} (m1 m2 m3 : RangeMask) (i : ℕ) (a b c : Wire)
    (ha : Reads k a) (hb : Reads k b) (hc : Reads k c) :
    Safe k (rangeFA m1 m2 m3 i a b c) (fun k' r => Reads k' r.1 ∧ Reads k' r.2) := by
  unfold rangeFA
  cases (csaCoutMask m1 m2 m3).has i
  · exact Safe.pure _ fun _ hk => ⟨by
      dsimp only
      split_ifs
      · exact ha.mono hk
      · exact hb.mono hk
      · exact hc.mono hk
      · exact Reads.const _ 0, Reads.const _ 0⟩
  · exact fullAdder_safe a b c ha hb hc

private theorem rangeFA_pure_spec (env : Environment K) (m1 m2 m3 : RangeMask) (i : ℕ)
    (a b c : Wire)
    (hcout : (csaCoutMask m1 m2 m3).has i = false)
    (ha : m1.has i = false → a.eval env = 0)
    (hb : m2.has i = false → b.eval env = 0)
    (hc : m3.has i = false → c.eval env = 0) :
    let s := if m1.has i then a else if m2.has i then b else if m3.has i then c else 0
    (a.eval env).val + (b.eval env).val + (c.eval env).val = (s.eval env).val + 2 * ((0 : Wire).eval env).val ∧
    ((csaSumMask m1 m2 m3).has i = false → s.eval env = 0) ∧
    ((csaCoutMask m1 m2 m3).has i = false → (0 : Wire).eval env = 0) := by
  dsimp only
  have h2 := csaCoutMask_sound m1 m2 m3 i hcout
  refine ⟨?_, ?_, fun _ => by simp [Expression.eval]⟩
  · rcases h2 with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ha h1, hb h2, Expression.eval, ZMod.val_zero,
        zero_add, mul_zero, add_zero]
      cases h3 : m3.has i
      · simp [hc h3, Expression.eval]
      · simp
    · simp only [h1, h3, Bool.false_eq_true, ↓reduceIte, ha h1, hc h3, Expression.eval, ZMod.val_zero,
        zero_add, mul_zero, add_zero]
      cases h2 : m2.has i
      · simp [hb h2, Expression.eval]
      · simp
    · simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, hb h2, hc h3, Expression.eval, ZMod.val_zero,
        mul_zero, add_zero]
      cases h1 : m1.has i
      · simp [ha h1, Expression.eval]
      · simp
  · intro hsum
    rcases csaSumMask_sound m1 m2 m3 i hsum with ⟨h1, h2, h3⟩
    simp [h1, h2, h3, Expression.eval]

theorem rangeFA_sound (env : Environment K) (m1 m2 m3 : RangeMask) (i : ℕ) (a b c : Wire)
    (ha : m1.has i = false → a.eval env = 0)
    (hb : m2.has i = false → b.eval env = 0)
    (hc : m3.has i = false → c.eval env = 0) :
    soundJudge env (rangeFA m1 m2 m3 i a b c) (fun r =>
      (a.eval env).val + (b.eval env).val + (c.eval env).val =
        (r.1.eval env).val + 2 * (r.2.eval env).val ∧
      ((csaSumMask m1 m2 m3).has i = false → r.1.eval env = 0) ∧
      ((csaCoutMask m1 m2 m3).has i = false → r.2.eval env = 0)) := by
  unfold rangeFA
  cases h : (csaCoutMask m1 m2 m3).has i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact soundJudge.pure _ (by simpa [h] using rangeFA_pure_spec env m1 m2 m3 i a b c h ha hb hc)
  · simp only [↓reduceIte]
    exact soundJudge.weaken (fullAdder_sound env a b c) fun r hr =>
      ⟨hr, fun hsum => by
        rcases csaSumMask_sound m1 m2 m3 i hsum with ⟨h1, h2, h3⟩
        have ha0 := ha h1; have hb0 := hb h2; have hc0 := hc h3
        rw [ha0, hb0, hc0] at hr
        simp only [ZMod.val_zero, add_zero] at hr
        have hv : (r.1.eval env).val = 0 := by omega
        rcases f2_cases (r.1.eval env) with h0 | h1'
        · exact h0
        · rw [h1'] at hv; exact absurd hv (by decide),
       fun hfalse => Bool.noConfusion hfalse⟩

theorem rangeFA_complete (env : ProverEnvironment K) (m1 m2 m3 : RangeMask) (i : ℕ) (a b c : Wire)
    (ha : m1.has i = false → a.eval env.toEnvironment = 0)
    (hb : m2.has i = false → b.eval env.toEnvironment = 0)
    (hc : m3.has i = false → c.eval env.toEnvironment = 0) :
    completeJudge env (rangeFA m1 m2 m3 i a b c) (fun r =>
      (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val + (c.eval env.toEnvironment).val =
        (r.1.eval env.toEnvironment).val + 2 * (r.2.eval env.toEnvironment).val ∧
      ((csaSumMask m1 m2 m3).has i = false → r.1.eval env.toEnvironment = 0) ∧
      ((csaCoutMask m1 m2 m3).has i = false → r.2.eval env.toEnvironment = 0)) := by
  unfold rangeFA
  cases h : (csaCoutMask m1 m2 m3).has i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact completeJudge.pure _ (by simpa [h] using rangeFA_pure_spec env.toEnvironment m1 m2 m3 i a b c h ha hb hc)
  · simp only [↓reduceIte]
    exact completeJudge.weaken (fullAdder_complete env a b c) fun r hr =>
      ⟨hr, fun hsum => by
        rcases csaSumMask_sound m1 m2 m3 i hsum with ⟨h1, h2, h3⟩
        have ha0 := ha h1; have hb0 := hb h2; have hc0 := hc h3
        rw [ha0, hb0, hc0] at hr
        simp only [ZMod.val_zero, add_zero] at hr
        have hv : (r.1.eval env.toEnvironment).val = 0 := by omega
        rcases f2_cases (r.1.eval env.toEnvironment) with h0 | h1'
        · exact h0
        · rw [h1'] at hv; exact absurd hv (by decide),
       fun hfalse => Bool.noConfusion hfalse⟩

/-- Word-level range-masked 3→2 CSA with exact O(1) cost `(csaCoutMask m1 m2 m3).countBelow n`. -/
def rangeCSA : ∀ {n : ℕ}, RangeMask → RangeMask → RangeMask →
    Word n → Word n → Word n → Circuit K (Word n × Word n)
  | 0, _, _, _, _, _, _ => pure (#v[], #v[])
  | m + 1, m1, m2, m3, a, b, c => do
    let (s, co) ← rangeCSA m1 m2 m3 (vpop a) (vpop b) (vpop c)
    let (sb, cb) ← rangeFA m1 m2 m3 m a[m] b[m] c[m]
    pure (s.push sb, co.push cb)

def rangeCSACost (n : ℕ) (m1 m2 m3 : RangeMask) : ℕ :=
  (csaCoutMask m1 m2 m3).countBelow n

theorem rangeCSA_cost : ∀ {n : ℕ} (m1 m2 m3 : RangeMask) (a b c : Word n),
    CostIs (rangeCSA m1 m2 m3 a b c) ⟨rangeCSACost n m1 m2 m3, rangeCSACost n m1 m2 m3⟩
  | 0, m1, m2, m3, _, _, _ =>
    costIs_eq (CostIs.pure _) (by simp [rangeCSACost, RangeMask.countBelow_zero]; rfl)
  | m + 1, m1, m2, m3, a, b, c =>
    costIs_eq
      (CostIs.bind (rangeCSA_cost m1 m2 m3 (vpop a) (vpop b) (vpop c)) fun _ =>
       CostIs.bind (rangeFA_cost m1 m2 m3 m a[m] b[m] c[m]) fun _ =>
       CostIs.pure _)
      (by
        have h := (csaCoutMask m1 m2 m3).countBelow_succ m
        simp only [rangeCSACost, rangeFACost, count_add_zero, count_add_mk, h])

theorem rangeCSA_elab : ∀ {n : ℕ} (m1 m2 m3 : RangeMask) (a b c : Word n),
    ElabSpec (rangeCSA m1 m2 m3 a b c) (rangeCSACost n m1 m2 m3)
  | 0, m1, m2, m3, _, _, _ =>
    ElabSpec.eq (ElabSpec.pure _) (by simp [rangeCSACost, RangeMask.countBelow_zero])
  | m + 1, m1, m2, m3, a, b, c =>
    ElabSpec.eq
      (ElabSpec.bind (rangeCSA_elab m1 m2 m3 (vpop a) (vpop b) (vpop c)) fun _ =>
       ElabSpec.bind (rangeFA_elab m1 m2 m3 m a[m] b[m] c[m]) fun _ =>
       ElabSpec.pure _)
      (by
        have h := (csaCoutMask m1 m2 m3).countBelow_succ m
        simp only [rangeCSACost, rangeFACost, h]
        split_ifs <;> omega)

theorem rangeCSA_checked {aff : Prop} : ∀ {n : ℕ} (m1 m2 m3 : RangeMask) (a b c : Word n),
    (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW b) → (aff → GF2Core.AffineW c) →
    Checked aff (rangeCSA m1 m2 m3 a b c) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2)
  | 0, _, _, _, _, _, _, _, _, _ =>
    Checked.pure _ fun _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, m1, m2, m3, a, b, c, ha, hb, hc =>
    Checked.bind (rangeCSA_checked m1 m2 m3 (vpop a) (vpop b) (vpop c)
      (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))
      (fun h i hi => by simpa using hb h i (Nat.lt_succ_of_lt hi))
      (fun h i hi => by simpa using hc h i (Nat.lt_succ_of_lt hi))) fun r hr =>
    Checked.bind (rangeFA_checked m1 m2 m3 m a[m] b[m] c[m]
      (fun h => ha h m (Nat.lt_succ_self m))
      (fun h => hb h m (Nat.lt_succ_self m))
      (fun h => hc h m (Nat.lt_succ_self m))) fun r2 hr2 =>
    Checked.pure (r.1.push r2.1, r.2.push r2.2) fun h =>
      ⟨fun i hi => by
          by_cases him : i < m
          · rw [Vector.getElem_push_lt him]; exact (hr h).1 i him
          · have heq : i = m := by omega
            subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).1,
       fun i hi => by
          by_cases him : i < m
          · rw [Vector.getElem_push_lt him]; exact (hr h).2 i him
          · have heq : i = m := by omega
            subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).2⟩

theorem rangeCSA_safe : ∀ {n k : ℕ} (m1 m2 m3 : RangeMask) (a b c : Word n),
    ReadsW k a → ReadsW k b → ReadsW k c →
    Safe k (rangeCSA m1 m2 m3 a b c) (fun k' r => ReadsW k' r.1 ∧ ReadsW k' r.2)
  | 0, _, _, _, _, _, _, _, _, _, _ =>
    Safe.pure _ fun _ _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, k, m1, m2, m3, a, b, c, ha, hb, hc =>
    Safe.bind (rangeCSA_safe m1 m2 m3 (vpop a) (vpop b) (vpop c)
      (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))
      (fun i hi => by simpa using hb i (Nat.lt_succ_of_lt hi))
      (fun i hi => by simpa using hc i (Nat.lt_succ_of_lt hi))) fun k1 hk1 r hr =>
    Safe.bind (rangeFA_safe m1 m2 m3 m a[m] b[m] c[m]
      ((ha m (Nat.lt_succ_self m)).mono hk1)
      ((hb m (Nat.lt_succ_self m)).mono hk1)
      ((hc m (Nat.lt_succ_self m)).mono hk1)) fun _ hk2 r2 hr2 =>
    Safe.pure (r.1.push r2.1, r.2.push r2.2) fun _ hk3 =>
      ⟨fun i hi => by
          by_cases him : i < m
          · rw [Vector.getElem_push_lt him]; exact (hr.1 i him).mono (le_trans hk2 hk3)
          · have heq : i = m := by omega
            subst heq; dsimp only; rw [Vector.getElem_push_eq]; exact hr2.1.mono hk3,
       fun i hi => by
          by_cases him : i < m
          · rw [Vector.getElem_push_lt him]; exact (hr.2 i him).mono (le_trans hk2 hk3)
          · have heq : i = m := by omega
            subst heq; dsimp only; rw [Vector.getElem_push_eq]; exact hr2.2.mono hk3⟩

theorem rangeCSA_sound (env : Environment K) :
    ∀ {n : ℕ} (m1 m2 m3 : RangeMask) (a b c : Word n),
      Masked env m1 a → Masked env m2 b → Masked env m3 c →
      soundJudge env (rangeCSA m1 m2 m3 a b c) (fun r =>
        wordVal env a + wordVal env b + wordVal env c =
          wordVal env r.1 + 2 * wordVal env r.2 ∧
        Masked env (csaSumMask m1 m2 m3) r.1 ∧
        Masked env (csaCoutMask m1 m2 m3) r.2)
  | 0, _, _, _, _, _, _, _, _, _ =>
    soundJudge.pure _ ⟨by simp [wordVal_zero_n],
      fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, m1, m2, m3, a, b, c, hm1, hm2, hm3 =>
    soundJudge.bind (rangeCSA_sound env m1 m2 m3 (vpop a) (vpop b) (vpop c)
      (masked_vpop hm1) (masked_vpop hm2) (masked_vpop hm3)) fun r hr =>
    soundJudge.bind (rangeFA_sound env m1 m2 m3 m a[m] b[m] c[m]
      (hm1 m (Nat.lt_succ_self m)) (hm2 m (Nat.lt_succ_self m)) (hm3 m (Nat.lt_succ_self m)))
      fun r2 hr2 =>
    soundJudge.pure (r.1.push r2.1, r.2.push r2.2) ⟨by
      rw [wordVal_pop env a, wordVal_pop env b, wordVal_pop env c, wordVal_push, wordVal_push]
      have h1 := hr.1; have h2 := hr2.1
      have h3 : 2 ^ m * ((a[m].eval env).val + (b[m].eval env).val + (c[m].eval env).val) =
          2 ^ m * ((r2.1.eval env).val + 2 * (r2.2.eval env).val) := by rw [h2]
      linarith,
      fun i hi hm => by
        by_cases him : i < m
        · rw [Vector.getElem_push_lt him]; exact hr.2.1 i him hm
        · have heq : i = m := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact hr2.2.1 hm,
      fun i hi hm => by
        by_cases him : i < m
        · rw [Vector.getElem_push_lt him]; exact hr.2.2 i him hm
        · have heq : i = m := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact hr2.2.2 hm⟩

theorem rangeCSA_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (m1 m2 m3 : RangeMask) (a b c : Word n),
      Masked env.toEnvironment m1 a →
      Masked env.toEnvironment m2 b →
      Masked env.toEnvironment m3 c →
      completeJudge env (rangeCSA m1 m2 m3 a b c) (fun r =>
        wordVal env.toEnvironment a + wordVal env.toEnvironment b + wordVal env.toEnvironment c =
          wordVal env.toEnvironment r.1 + 2 * wordVal env.toEnvironment r.2 ∧
        Masked env.toEnvironment (csaSumMask m1 m2 m3) r.1 ∧
        Masked env.toEnvironment (csaCoutMask m1 m2 m3) r.2)
  | 0, _, _, _, _, _, _, _, _, _ =>
    completeJudge.pure _ ⟨by simp [wordVal_zero_n],
      fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, m1, m2, m3, a, b, c, hm1, hm2, hm3 =>
    completeJudge.bind (rangeCSA_complete env m1 m2 m3 (vpop a) (vpop b) (vpop c)
      (masked_vpop hm1) (masked_vpop hm2) (masked_vpop hm3)) fun r hr =>
    completeJudge.bind (rangeFA_complete env m1 m2 m3 m a[m] b[m] c[m]
      (hm1 m (Nat.lt_succ_self m)) (hm2 m (Nat.lt_succ_self m)) (hm3 m (Nat.lt_succ_self m)))
      fun r2 hr2 =>
    completeJudge.pure (r.1.push r2.1, r.2.push r2.2) ⟨by
      rw [wordVal_pop env.toEnvironment a, wordVal_pop env.toEnvironment b,
          wordVal_pop env.toEnvironment c, wordVal_push, wordVal_push]
      have h1 := hr.1; have h2 := hr2.1
      have h3 : 2 ^ m * ((a[m].eval env.toEnvironment).val + (b[m].eval env.toEnvironment).val +
            (c[m].eval env.toEnvironment).val) =
          2 ^ m * ((r2.1.eval env.toEnvironment).val + 2 * (r2.2.eval env.toEnvironment).val) := by
        rw [h2]
      linarith,
      fun i hi hm => by
        by_cases him : i < m
        · rw [Vector.getElem_push_lt him]; exact hr.2.1 i him hm
        · have heq : i = m := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact hr2.2.1 hm,
      fun i hi hm => by
        by_cases him : i < m
        · rw [Vector.getElem_push_lt him]; exact hr.2.2 i him hm
        · have heq : i = m := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact hr2.2.2 hm⟩

/-! ## 3. Shift-left-by-1 truncating top bit (`shl1Word`) -/

def shl1Word {n : ℕ} (w : Word (n + 1)) : Word (n + 1) :=
  ((#v[(0 : Wire)] ++ vpop w).cast (by omega))

theorem affine_shl1Word {n : ℕ} {w : Word (n + 1)} (hw : GF2Core.AffineW w) :
    GF2Core.AffineW (shl1Word w) := by
  intro i hi
  simp only [shl1Word, Vector.getElem_cast]
  by_cases h0 : i = 0
  · subst h0; rw [Vector.getElem_append_left (by omega)]; exact affine_const 0
  · rw [Vector.getElem_append_right (by omega) (by omega)]
    simpa using hw (i - 1) (by omega)

theorem reads_shl1Word {k n : ℕ} {w : Word (n + 1)} (hw : ReadsW k w) :
    ReadsW k (shl1Word w) := by
  intro i hi
  simp only [shl1Word, Vector.getElem_cast]
  by_cases h0 : i = 0
  · subst h0; rw [Vector.getElem_append_left (by omega)]; exact Reads.const k 0
  · rw [Vector.getElem_append_right (by omega) (by omega)]
    simpa using hw (i - 1) (by omega)

theorem masked_shl1Word {env : Environment K} {n : ℕ} {m : RangeMask} {w : Word (n + 1)}
    (h : Masked env m w) : Masked env (shl1Mask m) (shl1Word w) := by
  intro i hi hm
  simp only [shl1Word, Vector.getElem_cast]
  by_cases h0 : i = 0
  · subst h0; rw [Vector.getElem_append_left (by omega)]; simp [Expression.eval]
  · rw [Vector.getElem_append_right (by omega) (by omega)]
    have h1 : m.has (i - 1) = false := by
      simp only [RangeMask.has_eq_false, shl1Mask] at hm ⊢
      intro ⟨ha, hb⟩; exact hm ⟨by omega, by omega⟩
    simpa using h (i - 1) (by omega) h1

theorem wordVal_shl1Word (env : Environment K) {n : ℕ} (w : Word (n + 1))
    (htop : (w[n].eval env).val = 0) :
    wordVal env (shl1Word w) = 2 * wordVal env w := by
  have h1 : wordVal env (shl1Word w) = wordVal env (#v[(0 : Wire)] ++ vpop w) := by
    simp only [shl1Word, wordVal_cast]
  rw [h1, wordVal_append, wordVal_singleton, wordVal_pop env w, htop]
  simp [Expression.eval]

theorem csa_cout_top_zero {env : Environment K} {n : ℕ} {a b c s co : Word (n + 1)}
    (heq : wordVal env a + wordVal env b + wordVal env c = wordVal env s + 2 * wordVal env co)
    (hlt : wordVal env a + wordVal env b + wordVal env c < 2 ^ (n + 1)) :
    (co[n].eval env).val = 0 := by
  rw [wordVal_pop env co] at heq
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  have hlt2 : 2 * (2 ^ n * (co[n].eval env).val) < 2 ^ (n + 1) := by omega
  rw [hpow] at hlt2
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have : (co[n].eval env).val < 1 := by nlinarith
  omega

/-! ## 4. Wallace Tree Reduction (`wallaceReduce`) with O(1) `RangeMask` -/

/-- One pass of 3→2 Wallace reduction over `RangeMask`s (width `n + 1`). -/
def wallacePassMasks (w : ℕ) : List RangeMask → List RangeMask × ℕ
  | [] => ([], 0)
  | [m1] => ([m1], 0)
  | [m1, m2] => ([m1, m2], 0)
  | m1 :: m2 :: m3 :: rest =>
    let ms := csaSumMask m1 m2 m3
    let mc := shl1Mask (csaCoutMask m1 m2 m3)
    let (tail, ctail) := wallacePassMasks w rest
    (ms :: mc :: tail, rangeCSACost w m1 m2 m3 + ctail)

/-- Fuel-bounded Wallace reduction cost (uses `rippleAddCin` at the 2-word base case). -/
def wallaceCost (w : ℕ) : ℕ → List RangeMask → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [_] => 0
  | _ + 1, [_, _] => w
  | fuel + 1, ms =>
    let (next, c) := wallacePassMasks w ms
    c + wallaceCost w fuel next

/-- Length-matched word list subtype. -/
abbrev WordListFor {n : ℕ} (ms : List RangeMask) :=
  { ws : List (Word (n + 1)) // ms.length = ws.length }

/-- One pass of 3→2 Wallace reduction returning a length-matched list. -/
def wallacePass {n : ℕ} :
    (ms : List RangeMask) → WordListFor (n := n) ms →
    Circuit K (WordListFor (n := n) (wallacePassMasks (n + 1) ms).1)
  | [], ⟨[], _⟩ => pure ⟨[], rfl⟩
  | [_], ⟨[w1], _⟩ => pure ⟨[w1], rfl⟩
  | [_, _], ⟨[w1, w2], _⟩ => pure ⟨[w1, w2], rfl⟩
  | m1 :: m2 :: m3 :: mrest, ⟨w1 :: w2 :: w3 :: wrest, hlen⟩ => do
    let (s, co) ← rangeCSA m1 m2 m3 w1 w2 w3
    let tail ← wallacePass mrest ⟨wrest, by simp at hlen; omega⟩
    pure ⟨s :: shl1Word co :: tail.1, by simp [wallacePassMasks, tail.2]⟩
  | [], ⟨_ :: _, h⟩ => absurd h (by simp)
  | [_], ⟨[], h⟩ => absurd h (by simp)
  | [_], ⟨_ :: _ :: _, h⟩ => absurd h (by simp)
  | [_, _], ⟨[], h⟩ => absurd h (by simp)
  | [_, _], ⟨[_], h⟩ => absurd h (by simp)
  | [_, _], ⟨_ :: _ :: _ :: _, h⟩ => absurd h (by simp)
  | _ :: _ :: _ :: _, ⟨[], h⟩ => absurd h (by simp)
  | _ :: _ :: _ :: _, ⟨[_], h⟩ => absurd h (by simp)
  | _ :: _ :: _ :: _, ⟨[_, _], h⟩ => absurd h (by simp)

/-- Fuel-bounded Wallace reduction into a single `Word (n + 1)`. -/
def wallaceReduce {n : ℕ} :
    ℕ → (ms : List RangeMask) → WordListFor (n := n) ms → Circuit K (Word (n + 1))
  | 0, _, _ => pure (zeroWord (n + 1))
  | _ + 1, [], _ => pure (zeroWord (n + 1))
  | _ + 1, [_], ⟨[w1], _⟩ => pure w1
  | _ + 1, [_, _], ⟨[w1, w2], _⟩ => do
    let (s, _) ← rippleAddCin w1 w2 0
    pure s
  | fuel + 1, m1 :: m2 :: m3 :: mrest, ws => do
    let next ← wallacePass (m1 :: m2 :: m3 :: mrest) ws
    wallaceReduce fuel (wallacePassMasks (n + 1) (m1 :: m2 :: m3 :: mrest)).1 next
  | _ + 1, [_], ⟨[], h⟩ => absurd h (by simp)
  | _ + 1, [_], ⟨_ :: _ :: _, h⟩ => absurd h (by simp)
  | _ + 1, [_, _], ⟨[], h⟩ => absurd h (by simp)
  | _ + 1, [_, _], ⟨[_], h⟩ => absurd h (by simp)
  | _ + 1, [_, _], ⟨_ :: _ :: _ :: _, h⟩ => absurd h (by simp)

def listWordVal (env : Environment K) {n : ℕ} : List (Word n) → ℕ
  | [] => 0
  | w :: ws => wordVal env w + listWordVal env ws

def ListMasked (env : Environment K) {n : ℕ} : List RangeMask → List (Word n) → Prop
  | [], [] => True
  | m :: ms, w :: ws => Masked env m w ∧ ListMasked env ms ws
  | _, _ => False

def wallaceReachesEnd (w : ℕ) : ℕ → List RangeMask → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | _ + 1, [_] => true
  | _ + 1, [_, _] => true
  | fuel + 1, ms => wallaceReachesEnd w fuel (wallacePassMasks w ms).1

theorem wallacePass_cost {n : ℕ} :
    ∀ (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      CostIs (wallacePass ms ws) ⟨(wallacePassMasks (n + 1) ms).2, (wallacePassMasks (n + 1) ms).2⟩
  | [], ⟨[], _⟩ => CostIs.pure _
  | [_], ⟨[_], _⟩ => CostIs.pure _
  | [_, _], ⟨[_, _], _⟩ => CostIs.pure _
  | m1 :: m2 :: m3 :: mrest, ⟨w1 :: w2 :: w3 :: wrest, hlen⟩ => by
    simp only [wallacePass, wallacePassMasks]
    exact costIs_eq
      (CostIs.bind (rangeCSA_cost m1 m2 m3 w1 w2 w3) fun _ =>
       CostIs.bind (wallacePass_cost mrest ⟨wrest, by simp at hlen; omega⟩) fun _ =>
       CostIs.pure _)
      (by simp [count_add_zero, count_add_mk])

theorem wallacePass_elab {n : ℕ} :
    ∀ (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      ElabSpec (wallacePass ms ws) (wallacePassMasks (n + 1) ms).2
  | [], ⟨[], _⟩ => ElabSpec.pure _
  | [_], ⟨[_], _⟩ => ElabSpec.pure _
  | [_, _], ⟨[_, _], _⟩ => ElabSpec.pure _
  | m1 :: m2 :: m3 :: mrest, ⟨w1 :: w2 :: w3 :: wrest, hlen⟩ => by
    simp only [wallacePass, wallacePassMasks]
    exact ElabSpec.eq
      (ElabSpec.bind (rangeCSA_elab m1 m2 m3 w1 w2 w3) fun _ =>
       ElabSpec.bind (wallacePass_elab mrest ⟨wrest, by simp at hlen; omega⟩) fun _ =>
       ElabSpec.pure _)
      (by omega)

theorem wallacePass_checked {aff : Prop} {n : ℕ} :
    ∀ (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      (aff → ∀ w ∈ ws.1, GF2Core.AffineW w) →
      Checked aff (wallacePass ms ws) (fun out => ∀ w ∈ out.1, GF2Core.AffineW w)
  | [], ⟨[], _⟩, _ => Checked.pure _ fun _ _ h => by simp at h
  | [_], ⟨[w1], _⟩, hw => Checked.pure _ fun h w hmem => hw h w hmem
  | [_, _], ⟨[w1, w2], _⟩, hw => Checked.pure _ fun h w hmem => hw h w hmem
  | m1 :: m2 :: m3 :: mrest, ⟨w1 :: w2 :: w3 :: wrest, hlen⟩, hw => by
    simp only [wallacePass]
    exact Checked.bind (rangeCSA_checked m1 m2 m3 w1 w2 w3
      (fun h => hw h w1 (by simp)) (fun h => hw h w2 (by simp)) (fun h => hw h w3 (by simp)))
      fun r hr =>
    Checked.bind (wallacePass_checked mrest ⟨wrest, by simp at hlen; omega⟩
      (fun h w hmem => hw h w (by simp [hmem]))) fun tail htail =>
    Checked.pure _ fun h w hmem => by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | rfl | hmem
      · exact (hr h).1
      · exact affine_shl1Word (hr h).2
      · exact htail h w hmem

theorem wallacePass_safe {n : ℕ} :
    ∀ {k : ℕ} (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      (∀ w ∈ ws.1, ReadsW k w) →
      Safe k (wallacePass ms ws) (fun k' out => ∀ w ∈ out.1, ReadsW k' w)
  | _, [], ⟨[], _⟩, _ => Safe.pure _ fun _ _ _ h => by simp at h
  | _, [_], ⟨[w1], _⟩, hw => Safe.pure _ fun _ hk w hmem i hi => (hw w hmem i hi).mono hk
  | _, [_, _], ⟨[w1, w2], _⟩, hw => Safe.pure _ fun _ hk w hmem i hi => (hw w hmem i hi).mono hk
  | k, m1 :: m2 :: m3 :: mrest, ⟨w1 :: w2 :: w3 :: wrest, hlen⟩, hw => by
    simp only [wallacePass]
    exact Safe.bind (rangeCSA_safe m1 m2 m3 w1 w2 w3
      (hw w1 (by simp)) (hw w2 (by simp)) (hw w3 (by simp))) fun k1 hk1 r hr =>
    Safe.bind (wallacePass_safe mrest ⟨wrest, by simp at hlen; omega⟩
      (fun w hmem i hi => (hw w (by simp [hmem]) i hi).mono hk1)) fun _ hk2 tail htail =>
    Safe.pure _ fun _ hk3 w hmem => by
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | rfl | hmem
      · exact fun i hi => (hr.1 i hi).mono (le_trans hk2 hk3)
      · exact fun i hi => (reads_shl1Word hr.2 i hi).mono (le_trans hk2 hk3)
      · exact fun i hi => (htail w hmem i hi).mono hk3

theorem wallacePass_sound (env : Environment K) {n : ℕ} :
    ∀ (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      ListMasked env ms ws.1 →
      listWordVal env ws.1 < 2 ^ (n + 1) →
      soundJudge env (wallacePass ms ws) (fun out =>
        listWordVal env out.1 = listWordVal env ws.1 ∧
        ListMasked env (wallacePassMasks (n + 1) ms).1 out.1)
  | [], ⟨[], _⟩, _, _ => soundJudge.pure _ ⟨rfl, trivial⟩
  | [_], ⟨[_], _⟩, hm, _ => soundJudge.pure _ ⟨rfl, hm⟩
  | [_, _], ⟨[_, _], _⟩, hm, _ => soundJudge.pure _ ⟨rfl, hm⟩
  | m1 :: m2 :: m3 :: mrest, ⟨w1 :: w2 :: w3 :: wrest, hlen⟩, hm, hlt => by
    rcases hm with ⟨hm1, hm2, hm3, hmr⟩
    simp only [wallacePass, wallacePassMasks]
    have h3lt : wordVal env w1 + wordVal env w2 + wordVal env w3 < 2 ^ (n + 1) := by
      simp only [listWordVal] at hlt; omega
    have hrlt : listWordVal env wrest < 2 ^ (n + 1) := by
      simp only [listWordVal] at hlt; omega
    exact soundJudge.bind (rangeCSA_sound env m1 m2 m3 w1 w2 w3 hm1 hm2 hm3) fun r hr =>
      soundJudge.bind (wallacePass_sound env mrest ⟨wrest, by simp at hlen; omega⟩ hmr hrlt)
        fun tail htail =>
      soundJudge.pure _ ⟨by
        have htop := csa_cout_top_zero hr.1 h3lt
        simp only [listWordVal, wordVal_shl1Word env r.2 htop, htail.1]
        linarith [hr.1],
        ⟨hr.2.1, masked_shl1Word hr.2.2, htail.2⟩⟩

theorem wallacePass_complete (env : ProverEnvironment K) {n : ℕ} :
    ∀ (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      ListMasked env.toEnvironment ms ws.1 →
      listWordVal env.toEnvironment ws.1 < 2 ^ (n + 1) →
      completeJudge env (wallacePass ms ws) (fun out =>
        listWordVal env.toEnvironment out.1 = listWordVal env.toEnvironment ws.1 ∧
        ListMasked env.toEnvironment (wallacePassMasks (n + 1) ms).1 out.1)
  | [], ⟨[], _⟩, _, _ => completeJudge.pure _ ⟨rfl, trivial⟩
  | [_], ⟨[_], _⟩, hm, _ => completeJudge.pure _ ⟨rfl, hm⟩
  | [_, _], ⟨[_, _], _⟩, hm, _ => completeJudge.pure _ ⟨rfl, hm⟩
  | m1 :: m2 :: m3 :: mrest, ⟨w1 :: w2 :: w3 :: wrest, hlen⟩, hm, hlt => by
    rcases hm with ⟨hm1, hm2, hm3, hmr⟩
    simp only [wallacePass, wallacePassMasks]
    have h3lt : wordVal env.toEnvironment w1 + wordVal env.toEnvironment w2 +
        wordVal env.toEnvironment w3 < 2 ^ (n + 1) := by
      simp only [listWordVal] at hlt; omega
    have hrlt : listWordVal env.toEnvironment wrest < 2 ^ (n + 1) := by
      simp only [listWordVal] at hlt; omega
    exact completeJudge.bind (rangeCSA_complete env m1 m2 m3 w1 w2 w3 hm1 hm2 hm3) fun r hr =>
      completeJudge.bind (wallacePass_complete env mrest ⟨wrest, by simp at hlen; omega⟩ hmr hrlt)
        fun tail htail =>
      completeJudge.pure _ ⟨by
        have htop := csa_cout_top_zero hr.1 h3lt
        simp only [listWordVal, wordVal_shl1Word env.toEnvironment r.2 htop, htail.1]
        linarith [hr.1],
        ⟨hr.2.1, masked_shl1Word hr.2.2, htail.2⟩⟩

theorem wallaceReduce_cost {n : ℕ} :
    ∀ (fuel : ℕ) (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      CostIs (wallaceReduce fuel ms ws) ⟨wallaceCost (n + 1) fuel ms, wallaceCost (n + 1) fuel ms⟩
  | 0, _, _ => CostIs.pure _
  | _ + 1, [], _ => CostIs.pure _
  | _ + 1, [_], ⟨[_], _⟩ => CostIs.pure _
  | _ + 1, [_, _], ⟨[w1, w2], _⟩ =>
    costIs_eq (CostIs.bind (rippleAddCin_cost w1 w2 0) fun _ => CostIs.pure _)
      (by simp [wallaceCost, count_add_zero, count_add_mk])
  | fuel + 1, m1 :: m2 :: m3 :: mrest, ws => by
    simp only [wallaceReduce, wallaceCost]
    exact costIs_eq
      (CostIs.bind (wallacePass_cost (m1 :: m2 :: m3 :: mrest) ws) fun next =>
       wallaceReduce_cost fuel (wallacePassMasks (n + 1) (m1 :: m2 :: m3 :: mrest)).1 next)
      (by simp [count_add_zero, count_add_mk])

theorem wallaceReduce_elab {n : ℕ} :
    ∀ (fuel : ℕ) (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      ElabSpec (wallaceReduce fuel ms ws) (wallaceCost (n + 1) fuel ms)
  | 0, _, _ => ElabSpec.pure _
  | _ + 1, [], _ => ElabSpec.pure _
  | _ + 1, [_], ⟨[_], _⟩ => ElabSpec.pure _
  | _ + 1, [_, _], ⟨[w1, w2], _⟩ =>
    ElabSpec.eq (ElabSpec.bind (rippleAddCin_elab w1 w2 0) fun _ => ElabSpec.pure _) (by simp [wallaceCost])
  | fuel + 1, m1 :: m2 :: m3 :: mrest, ws => by
    simp only [wallaceReduce, wallaceCost]
    exact ElabSpec.bind (wallacePass_elab (m1 :: m2 :: m3 :: mrest) ws) fun next =>
      wallaceReduce_elab fuel (wallacePassMasks (n + 1) (m1 :: m2 :: m3 :: mrest)).1 next

theorem wallaceReduce_checked {aff : Prop} {n : ℕ} :
    ∀ (fuel : ℕ) (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      (aff → ∀ w ∈ ws.1, GF2Core.AffineW w) →
      Checked aff (wallaceReduce fuel ms ws) GF2Core.AffineW
  | 0, _, _, _ => Checked.pure _ fun _ => affine_zeroWord (n + 1)
  | _ + 1, [], _, _ => Checked.pure _ fun _ => affine_zeroWord (n + 1)
  | _ + 1, [_], ⟨[w1], _⟩, hw => Checked.pure _ fun h => hw h w1 (by simp)
  | _ + 1, [_, _], ⟨[w1, w2], _⟩, hw =>
    Checked.bind (rippleAddCin_checked w1 w2 0
      (fun h => hw h w1 (by simp)) (fun h => hw h w2 (by simp)) (fun _ => affine_const 0)) fun r hr =>
    Checked.pure r.1 fun h => (hr h).1
  | fuel + 1, m1 :: m2 :: m3 :: mrest, ws, hw =>
    Checked.bind (wallacePass_checked (m1 :: m2 :: m3 :: mrest) ws hw) fun next hnext =>
    wallaceReduce_checked fuel (wallacePassMasks (n + 1) (m1 :: m2 :: m3 :: mrest)).1 next hnext

theorem wallaceReduce_safe {n : ℕ} :
    ∀ (fuel : ℕ) {k : ℕ} (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      (∀ w ∈ ws.1, ReadsW k w) →
      Safe k (wallaceReduce fuel ms ws) (fun k' out => ReadsW k' out)
  | 0, k, _, _, _ => Safe.pure _ fun _ _ => reads_zeroWord _ (n + 1)
  | _ + 1, k, [], _, _ => Safe.pure _ fun _ _ => reads_zeroWord _ (n + 1)
  | _ + 1, k, [_], ⟨[w1], _⟩, hw => Safe.pure _ fun _ hk i hi => (hw w1 (by simp) i hi).mono hk
  | _ + 1, k, [_, _], ⟨[w1, w2], _⟩, hw =>
    Safe.bind (rippleAddCin_safe w1 w2 0
      (hw w1 (by simp)) (hw w2 (by simp)) (Reads.const k 0)) fun _ _ r hr =>
    Safe.pure r.1 fun _ hk2 i hi => (hr.1 i hi).mono hk2
  | fuel + 1, _, m1 :: m2 :: m3 :: mrest, ws, hw =>
    Safe.bind (wallacePass_safe (m1 :: m2 :: m3 :: mrest) ws hw) fun _ _ next hnext =>
    wallaceReduce_safe fuel (wallacePassMasks (n + 1) (m1 :: m2 :: m3 :: mrest)).1 next hnext

theorem wallaceReduce_sound (env : Environment K) {n : ℕ} :
    ∀ (fuel : ℕ) (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      wallaceReachesEnd (n + 1) fuel ms = true →
      ListMasked env ms ws.1 →
      listWordVal env ws.1 < 2 ^ (n + 1) →
      soundJudge env (wallaceReduce fuel ms ws) (fun out =>
        wordVal env out = listWordVal env ws.1)
  | 0, _, _, hok, _, _ => by simp [wallaceReachesEnd] at hok
  | _ + 1, [], ⟨[], _⟩, _, _, _ =>
    soundJudge.pure _ (by simp [wordVal_zeroWord, listWordVal])
  | _ + 1, [_], ⟨[w1], _⟩, _, _, _ =>
    soundJudge.pure _ (by simp [listWordVal])
  | _ + 1, [_, _], ⟨[w1, w2], _⟩, _, _, hlt =>
    soundJudge.bind (rippleAddCin_sound env w1 w2 0) fun r hr =>
      soundJudge.pure r.1 (by
        simp only [Expression.eval, ZMod.val_zero, add_zero] at hr
        simp only [listWordVal, add_zero] at hlt ⊢
        have hc : (r.2.eval env).val = 0 := by
          by_contra hne
          have hge : 1 ≤ (r.2.eval env).val := by omega
          have : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * (r.2.eval env).val :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        rw [hc, Nat.mul_zero, add_zero] at hr
        exact hr.symm)
  | fuel + 1, m1 :: m2 :: m3 :: mrest, ws, hok, hm, hlt => by
    simp only [wallaceReachesEnd] at hok
    exact soundJudge.bind (wallacePass_sound env (m1 :: m2 :: m3 :: mrest) ws hm hlt) fun next hnext =>
      soundJudge.weaken (wallaceReduce_sound env fuel
        (wallacePassMasks (n + 1) (m1 :: m2 :: m3 :: mrest)).1 next hok hnext.2
        (by rw [hnext.1]; exact hlt)) fun out hout => by rw [hout, hnext.1]

theorem wallaceReduce_complete (env : ProverEnvironment K) {n : ℕ} :
    ∀ (fuel : ℕ) (ms : List RangeMask) (ws : WordListFor (n := n) ms),
      wallaceReachesEnd (n + 1) fuel ms = true →
      ListMasked env.toEnvironment ms ws.1 →
      listWordVal env.toEnvironment ws.1 < 2 ^ (n + 1) →
      completeJudge env (wallaceReduce fuel ms ws) (fun out =>
        wordVal env.toEnvironment out = listWordVal env.toEnvironment ws.1)
  | 0, _, _, hok, _, _ => by simp [wallaceReachesEnd] at hok
  | _ + 1, [], ⟨[], _⟩, _, _, _ =>
    completeJudge.pure _ (by simp [wordVal_zeroWord, listWordVal])
  | _ + 1, [_], ⟨[w1], _⟩, _, _, _ =>
    completeJudge.pure _ (by simp [listWordVal])
  | _ + 1, [_, _], ⟨[w1, w2], _⟩, _, _, hlt =>
    completeJudge.bind (rippleAddCin_complete env w1 w2 0) fun r hr =>
      completeJudge.pure r.1 (by
        simp only [Expression.eval, ZMod.val_zero, add_zero] at hr
        simp only [listWordVal, add_zero] at hlt ⊢
        have hc : (r.2.eval env.toEnvironment).val = 0 := by
          by_contra hne
          have hge : 1 ≤ (r.2.eval env.toEnvironment).val := by omega
          have : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * (r.2.eval env.toEnvironment).val :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        rw [hc, Nat.mul_zero, add_zero] at hr
        exact hr.symm)
  | fuel + 1, m1 :: m2 :: m3 :: mrest, ws, hok, hm, hlt => by
    simp only [wallaceReachesEnd] at hok
    exact completeJudge.bind (wallacePass_complete env (m1 :: m2 :: m3 :: mrest) ws hm hlt)
      fun next hnext =>
      completeJudge.weaken (wallaceReduce_complete env fuel
        (wallacePassMasks (n + 1) (m1 :: m2 :: m3 :: mrest)).1 next hok hnext.2
        (by rw [hnext.1]; exact hlt)) fun out hout => by rw [hout, hnext.1]

/-! ## 5. Window slicing and shifted placement helpers -/

def sliceWord {n : ℕ} (w : Word n) (off len : ℕ) (h : off + len ≤ n) : Word len :=
  Vector.ofFn fun i : Fin len => w[off + i.val]'(by omega)

theorem affine_sliceWord {n : ℕ} {w : Word n} (hw : GF2Core.AffineW w)
    (off len : ℕ) (h : off + len ≤ n) : GF2Core.AffineW (sliceWord w off len h) := by
  intro i hi; simp only [sliceWord, Vector.getElem_ofFn]; exact hw (off + i) (by omega)

theorem reads_sliceWord {k n : ℕ} {w : Word n} (hw : ReadsW k w)
    (off len : ℕ) (h : off + len ≤ n) : ReadsW k (sliceWord w off len h) := by
  intro i hi; simp only [sliceWord, Vector.getElem_ofFn]; exact hw (off + i) (by omega)

theorem wordVal_slice_split (env : Environment K) {n : ℕ} (w : Word n)
    (off a b : ℕ) (h : off + (a + b) ≤ n) :
    wordVal env (sliceWord w off (a + b) h) =
      wordVal env (sliceWord w off a (by omega)) +
      2 ^ a * wordVal env (sliceWord w (off + a) b (by omega)) := by
  have heq : sliceWord w off (a + b) h =
      sliceWord w off a (by omega) ++ sliceWord w (off + a) b (by omega) := by
    ext i hi
    simp only [sliceWord, Vector.getElem_ofFn]
    by_cases hia : i < a
    · rw [Vector.getElem_append_left hia]; simp
    · rw [Vector.getElem_append_right hi (by omega)]; simp only [Vector.getElem_ofFn]
      congr 1; omega
  rw [heq, wordVal_append]

theorem wordVal_slice_full (env : Environment K) {n : ℕ} (w : Word n) :
    wordVal env (sliceWord w 0 n (by omega)) = wordVal env w := by
  apply wordVal_ext
  intro i hi; simp [sliceWord]

def placeWord (tot off : ℕ) {len : ℕ} (w : Word len) (h : off + len ≤ tot) : Word tot :=
  Vector.ofFn fun i : Fin tot =>
    if hi : off ≤ i.val ∧ i.val < off + len then w[i.val - off]'(by omega) else 0

def placeMask (off len : ℕ) : RangeMask := ⟨off, off + len⟩

theorem affine_placeWord (tot off : ℕ) {len : ℕ} {w : Word len} (hw : GF2Core.AffineW w)
    (h : off + len ≤ tot) : GF2Core.AffineW (placeWord tot off w h) := by
  intro i hi
  simp only [placeWord, Vector.getElem_ofFn]
  split_ifs with h1
  · exact hw (i - off) (by omega)
  · exact affine_const 0

theorem reads_placeWord {k : ℕ} (tot off : ℕ) {len : ℕ} {w : Word len} (hw : ReadsW k w)
    (h : off + len ≤ tot) : ReadsW k (placeWord tot off w h) := by
  intro i hi
  simp only [placeWord, Vector.getElem_ofFn]
  split_ifs with h1
  · exact hw (i - off) (by omega)
  · exact Reads.const k 0

theorem masked_placeWord (env : Environment K) (tot off : ℕ) {len : ℕ}
    (w : Word len) (h : off + len ≤ tot) :
    Masked env (placeMask off len) (placeWord tot off w h) := by
  intro i hi hm
  rw [RangeMask.has_eq_false] at hm; dsimp only [placeMask] at hm
  simp only [placeWord, Vector.getElem_ofFn]
  rw [dif_neg hm]; rfl

theorem wordVal_placeWord (env : Environment K) (tot off : ℕ) {len : ℕ}
    (w : Word len) (h : off + len ≤ tot) :
    wordVal env (placeWord tot off w h) = 2 ^ off * wordVal env w := by
  have heq : placeWord tot off w h =
      ((zeroWord off ++ w ++ zeroWord (tot - (off + len))).cast (by omega)) := by
    ext i hi
    simp only [placeWord, Vector.getElem_ofFn, Vector.getElem_cast]
    by_cases h1 : i < off
    · have hnot : ¬ (off ≤ i ∧ i < off + len) := by omega
      rw [dif_neg hnot, Vector.getElem_append_left (by omega), Vector.getElem_append_left h1]
      simp [zeroWord]
    · by_cases h2 : i < off + len
      · have hyes : off ≤ i ∧ i < off + len := by omega
        rw [dif_pos hyes, Vector.getElem_append_left h2, Vector.getElem_append_right h2 (by omega)]
      · have hnot : ¬ (off ≤ i ∧ i < off + len) := by omega
        rw [dif_neg hnot, Vector.getElem_append_right (by omega) (by omega)]
        simp [zeroWord]
  rw [heq, wordVal_cast, wordVal_append, wordVal_append, wordVal_zeroWord, wordVal_zeroWord]
  ring

/-! ## 6. `constMulQ`: 6-bit Windowed Constant-`q` Multiplier (`Word 255 → Word 509`) -/

def qWindowTerm (k : Word 255) (off d w : ℕ) (hd : off + d ≤ 255) (hw : off + w ≤ 509) :
    Circuit K (Word 509) := do
  let oh ← decodeTree 1 (sliceWord k off d hd)
  let prod := selectConstTable w oh (fun idx => idx.val * q)
  pure (placeWord 509 off prod hw)

def qWindowMasks : List RangeMask :=
  (List.range 42).map (fun j => placeMask (6 * j) 260) ++ [placeMask 252 257]

def qWindow6Terms (k : Word 255) : (j : ℕ) → j ≤ 42 →
    Circuit K (WordListFor (n := 508) ((List.range j).map (fun i => placeMask (6 * i) 260)))
  | 0, _ => pure ⟨[], rfl⟩
  | j + 1, hj => do
    let prev ← qWindow6Terms k j (by omega)
    let term ← qWindowTerm k (6 * j) 6 260 (by omega) (by omega)
    pure ⟨prev.1 ++ [term], by
      have hp := prev.2
      simp only [List.range_succ, List.map_append, List.length_append, List.length_map,
        List.length_singleton, List.length_range] at hp ⊢
      omega⟩

def qAllTerms (k : Word 255) : Circuit K (WordListFor (n := 508) qWindowMasks) := do
  let first42 ← qWindow6Terms k 42 (le_refl 42)
  let last ← qWindowTerm k 252 3 257 (by omega) (by omega)
  pure ⟨first42.1 ++ [last], by
    have hf := first42.2
    simp only [qWindowMasks, List.length_append, List.length_map, List.length_range,
      List.length_singleton] at hf ⊢
    omega⟩

/-- Exact AND-gate cost of `constMulQ` (decoders + Wallace CSA tree + final ripple add). -/
def constMulQCost : ℕ := 42 * 63 + 7 + wallaceCost 509 10 qWindowMasks

/-- Constant-`q` multiplier: `wordVal env out = wordVal env k * q`. -/
def constMulQ (k : Word 255) : Circuit K (Word 509) := do
  let terms ← qAllTerms k
  wallaceReduce 10 qWindowMasks terms

/-! ### Proofs for `qWindowTerm`, `qWindow6Terms`, `qAllTerms`, and `constMulQ` -/

theorem qWindowTerm_cost (k : Word 255) (off d w : ℕ) (hd : off + d ≤ 255) (hw : off + w ≤ 509) :
    CostIs (qWindowTerm k off d w hd hw) ⟨2 ^ d - 1, 2 ^ d - 1⟩ :=
  costIs_eq (CostIs.bind (decodeTree_cost 1 (sliceWord k off d hd)) fun _ => CostIs.pure _)
    (by simp [count_add_zero])

theorem qWindowTerm_elab (k : Word 255) (off d w : ℕ) (hd : off + d ≤ 255) (hw : off + w ≤ 509) :
    ElabSpec (qWindowTerm k off d w hd hw) (2 ^ d - 1) :=
  ElabSpec.eq (ElabSpec.bind (decodeTree_elab 1 (sliceWord k off d hd)) fun _ => ElabSpec.pure _)
    (by omega)

theorem qWindowTerm_checked {aff : Prop} (k : Word 255) (off d w : ℕ) (hd : off + d ≤ 255)
    (hw : off + w ≤ 509) (hk : aff → GF2Core.AffineW k) :
    Checked aff (qWindowTerm k off d w hd hw) GF2Core.AffineW :=
  Checked.bind (decodeTree_checked 1 (sliceWord k off d hd) (fun _ => affine_const 1)
    (fun h => affine_sliceWord (hk h) off d hd)) fun oh hoh =>
  Checked.pure _ fun h => affine_placeWord 509 off (affine_selectConstTable w (hoh h) _) hw

theorem qWindowTerm_safe {m : ℕ} (k : Word 255) (off d w : ℕ) (hd : off + d ≤ 255)
    (hw : off + w ≤ 509) (hk : ReadsW m k) :
    Safe m (qWindowTerm k off d w hd hw) (fun m' out => ReadsW m' out) :=
  Safe.bind (decodeTree_safe 1 (sliceWord k off d hd) (Reads.const m 1)
    (reads_sliceWord hk off d hd)) fun _ _ oh hoh =>
  Safe.pure _ fun _ hk2 => reads_placeWord 509 off
    (reads_selectConstTable w (fun i hi => (hoh i hi).mono hk2) _) hw

theorem qWindowTerm_sound (env : Environment K) (k : Word 255) (off d w : ℕ)
    (hd : off + d ≤ 255) (hw : off + w ≤ 509) (hfit : (2 ^ d - 1) * q < 2 ^ w) :
    soundJudge env (qWindowTerm k off d w hd hw) (fun out =>
      wordVal env out = 2 ^ off * (wordVal env (sliceWord k off d hd) * q) ∧
      Masked env (placeMask off w) out) :=
  soundJudge.bind (decodeTree_sound env 1 (sliceWord k off d hd)) fun oh hoh =>
  soundJudge.pure _ ⟨by
    rw [wordVal_placeWord]
    have hlt := wordVal_lt env (sliceWord k off d hd)
    have hsel := wordVal_selectConstTable env w oh (fun idx => idx.val * q)
      (wordVal env (sliceWord k off d hd)) hlt (fun i hi => by
        simpa [Expression.eval] using hoh i hi)
    have hprod_lt : wordVal env (sliceWord k off d hd) * q < 2 ^ w := by
      have hle : wordVal env (sliceWord k off d hd) ≤ 2 ^ d - 1 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right q hle) hfit
    rw [hsel, Nat.mod_eq_of_lt hprod_lt],
    masked_placeWord env 509 off _ hw⟩

theorem qWindowTerm_complete (env : ProverEnvironment K) (k : Word 255) (off d w : ℕ)
    (hd : off + d ≤ 255) (hw : off + w ≤ 509) (hfit : (2 ^ d - 1) * q < 2 ^ w) :
    completeJudge env (qWindowTerm k off d w hd hw) (fun out =>
      wordVal env.toEnvironment out =
        2 ^ off * (wordVal env.toEnvironment (sliceWord k off d hd) * q) ∧
      Masked env.toEnvironment (placeMask off w) out) :=
  completeJudge.bind (decodeTree_complete env 1 (sliceWord k off d hd)) fun oh hoh =>
  completeJudge.pure _ ⟨by
    rw [wordVal_placeWord]
    have hlt := wordVal_lt env.toEnvironment (sliceWord k off d hd)
    have hsel := wordVal_selectConstTable env.toEnvironment w oh (fun idx => idx.val * q)
      (wordVal env.toEnvironment (sliceWord k off d hd)) hlt (fun i hi => by
        simpa [Expression.eval] using hoh i hi)
    have hprod_lt : wordVal env.toEnvironment (sliceWord k off d hd) * q < 2 ^ w := by
      have hle : wordVal env.toEnvironment (sliceWord k off d hd) ≤ 2 ^ d - 1 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right q hle) hfit
    rw [hsel, Nat.mod_eq_of_lt hprod_lt],
    masked_placeWord env.toEnvironment 509 off _ hw⟩

theorem qWindow6Terms_cost (k : Word 255) :
    ∀ (j : ℕ) (hj : j ≤ 42), CostIs (qWindow6Terms k j hj) ⟨j * 63, j * 63⟩
  | 0, _ => CostIs.pure _
  | j + 1, hj =>
    costIs_eq (CostIs.bind (qWindow6Terms_cost k j (by omega)) fun _ =>
      CostIs.bind (qWindowTerm_cost k (6 * j) 6 260 (by omega) (by omega)) fun _ =>
      CostIs.pure _) (by simp [count_add_zero, count_add_mk]; ring)

theorem qWindow6Terms_elab (k : Word 255) :
    ∀ (j : ℕ) (hj : j ≤ 42), ElabSpec (qWindow6Terms k j hj) (j * 63)
  | 0, _ => ElabSpec.pure _
  | j + 1, hj =>
    ElabSpec.eq (ElabSpec.bind (qWindow6Terms_elab k j (by omega)) fun _ =>
      ElabSpec.bind (qWindowTerm_elab k (6 * j) 6 260 (by omega) (by omega)) fun _ =>
      ElabSpec.pure _) (by omega)

theorem qWindow6Terms_checked {aff : Prop} (k : Word 255) (hk : aff → GF2Core.AffineW k) :
    ∀ (j : ℕ) (hj : j ≤ 42),
      Checked aff (qWindow6Terms k j hj) (fun out => ∀ w ∈ out.1, GF2Core.AffineW w)
  | 0, _ => Checked.pure _ fun _ _ h => by simp at h
  | j + 1, hj =>
    Checked.bind (qWindow6Terms_checked k hk j (by omega)) fun prev hprev =>
    Checked.bind (qWindowTerm_checked k (6 * j) 6 260 (by omega) (by omega) hk) fun term hterm =>
    Checked.pure _ fun h w hmem => by
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact hprev h w h1
      · exact hterm h

theorem qWindow6Terms_safe {m : ℕ} (k : Word 255) (hk : ReadsW m k) :
    ∀ (j : ℕ) (hj : j ≤ 42),
      Safe m (qWindow6Terms k j hj) (fun m' out => ∀ w ∈ out.1, ReadsW m' w)
  | 0, _ => Safe.pure _ fun _ _ _ h => by simp at h
  | j + 1, hj =>
    Safe.bind (qWindow6Terms_safe k hk j (by omega)) fun m1 hm1 prev hprev =>
    Safe.bind (qWindowTerm_safe k (6 * j) 6 260 (by omega) (by omega)
      (fun i hi => (hk i hi).mono hm1)) fun _ hm2 term hterm =>
    Safe.pure _ fun _ hm3 w hmem => by
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact fun i hi => (hprev w h1 i hi).mono (le_trans hm2 hm3)
      · exact fun i hi => (hterm i hi).mono hm3

private theorem listWordVal_append (env : Environment K) {n : ℕ} (a b : List (Word n)) :
    listWordVal env (a ++ b) = listWordVal env a + listWordVal env b := by
  induction a with
  | nil => simp [listWordVal]
  | cons x xs ih => simp [listWordVal, ih, Nat.add_assoc]

private theorem listMasked_append (env : Environment K) {n : ℕ}
    (m1 m2 : List RangeMask) (w1 w2 : List (Word n))
    (h1 : ListMasked env m1 w1) (h2 : ListMasked env m2 w2) :
    ListMasked env (m1 ++ m2) (w1 ++ w2) := by
  induction m1 generalizing w1 with
  | nil =>
    cases w1 with
    | nil => exact h2
    | cons _ _ => exact False.elim h1
  | cons ma ms ih =>
    cases w1 with
    | nil => exact False.elim h1
    | cons wa ws => exact ⟨h1.1, ih ws h1.2⟩

private theorem q_lt_2_254 : q < 2 ^ 254 := by norm_num [Specs.BabyJubJub.q]

private theorem fit_6bit_q : (2 ^ 6 - 1) * q < 2 ^ 260 := by
  calc (2 ^ 6 - 1) * q < 2 ^ 6 * 2 ^ 254 := Nat.mul_lt_mul'' (by norm_num) q_lt_2_254
    _ = 2 ^ 260 := by rw [← pow_add]

private theorem fit_3bit_q : (2 ^ 3 - 1) * q < 2 ^ 257 := by
  calc (2 ^ 3 - 1) * q < 2 ^ 3 * 2 ^ 254 := Nat.mul_lt_mul'' (by norm_num) q_lt_2_254
    _ = 2 ^ 257 := by rw [← pow_add]

theorem qWindow6Terms_sound (env : Environment K) (k : Word 255) :
    ∀ (j : ℕ) (hj : j ≤ 42),
      soundJudge env (qWindow6Terms k j hj) (fun out =>
        listWordVal env out.1 = wordVal env (sliceWord k 0 (6 * j) (by omega)) * q ∧
        ListMasked env ((List.range j).map (fun i => placeMask (6 * i) 260)) out.1)
  | 0, _ => soundJudge.pure _ ⟨by simp [listWordVal, wordVal_zero_n], trivial⟩
  | j + 1, hj =>
    soundJudge.bind (qWindow6Terms_sound env k j (by omega)) fun prev hprev =>
    soundJudge.bind (qWindowTerm_sound env k (6 * j) 6 260 (by omega) (by omega) fit_6bit_q)
      fun term hterm =>
    soundJudge.pure _ ⟨by
      rw [listWordVal_append, hprev.1]
      simp only [listWordVal, add_zero, hterm.1]
      have hsp := wordVal_slice_split env k 0 (6 * j) 6 (by omega)
      have hcast : wordVal env (sliceWord k 0 (6 * (j + 1)) (by omega)) =
          wordVal env (sliceWord k 0 (6 * j + 6) (by omega)) := rfl
      rw [hcast, hsp]; simp only [zero_add]; ring,
      by
        dsimp only
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact listMasked_append env _ _ _ _ hprev.2 ⟨hterm.2, trivial⟩⟩

theorem qWindow6Terms_complete (env : ProverEnvironment K) (k : Word 255) :
    ∀ (j : ℕ) (hj : j ≤ 42),
      completeJudge env (qWindow6Terms k j hj) (fun out =>
        listWordVal env.toEnvironment out.1 =
          wordVal env.toEnvironment (sliceWord k 0 (6 * j) (by omega)) * q ∧
        ListMasked env.toEnvironment ((List.range j).map (fun i => placeMask (6 * i) 260)) out.1)
  | 0, _ => completeJudge.pure _ ⟨by simp [listWordVal, wordVal_zero_n], trivial⟩
  | j + 1, hj =>
    completeJudge.bind (qWindow6Terms_complete env k j (by omega)) fun prev hprev =>
    completeJudge.bind (qWindowTerm_complete env k (6 * j) 6 260 (by omega) (by omega) fit_6bit_q)
      fun term hterm =>
    completeJudge.pure _ ⟨by
      rw [listWordVal_append, hprev.1]
      simp only [listWordVal, add_zero, hterm.1]
      have hsp := wordVal_slice_split env.toEnvironment k 0 (6 * j) 6 (by omega)
      have hcast : wordVal env.toEnvironment (sliceWord k 0 (6 * (j + 1)) (by omega)) =
          wordVal env.toEnvironment (sliceWord k 0 (6 * j + 6) (by omega)) := rfl
      rw [hcast, hsp]; simp only [zero_add]; ring,
      by
        dsimp only
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact listMasked_append env.toEnvironment _ _ _ _ hprev.2 ⟨hterm.2, trivial⟩⟩

theorem qAllTerms_cost (k : Word 255) :
    CostIs (qAllTerms k) ⟨42 * 63 + 7, 42 * 63 + 7⟩ :=
  costIs_eq (CostIs.bind (qWindow6Terms_cost k 42 (le_refl 42)) fun _ =>
    CostIs.bind (qWindowTerm_cost k 252 3 257 (by omega) (by omega)) fun _ =>
    CostIs.pure _) (by simp [count_add_zero, count_add_mk])

theorem qAllTerms_elab (k : Word 255) :
    ElabSpec (qAllTerms k) (42 * 63 + 7) :=
  ElabSpec.eq (ElabSpec.bind (qWindow6Terms_elab k 42 (le_refl 42)) fun _ =>
    ElabSpec.bind (qWindowTerm_elab k 252 3 257 (by omega) (by omega)) fun _ =>
    ElabSpec.pure _) (by norm_num)

theorem qAllTerms_checked {aff : Prop} (k : Word 255) (hk : aff → GF2Core.AffineW k) :
    Checked aff (qAllTerms k) (fun out => ∀ w ∈ out.1, GF2Core.AffineW w) :=
  Checked.bind (qWindow6Terms_checked k hk 42 (le_refl 42)) fun prev hprev =>
  Checked.bind (qWindowTerm_checked k 252 3 257 (by omega) (by omega) hk) fun last hlast =>
  Checked.pure _ fun h w hmem => by
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | rfl
    · exact hprev h w h1
    · exact hlast h

theorem qAllTerms_safe {m : ℕ} (k : Word 255) (hk : ReadsW m k) :
    Safe m (qAllTerms k) (fun m' out => ∀ w ∈ out.1, ReadsW m' w) :=
  Safe.bind (qWindow6Terms_safe k hk 42 (le_refl 42)) fun m1 hm1 prev hprev =>
  Safe.bind (qWindowTerm_safe k 252 3 257 (by omega) (by omega)
    (fun i hi => (hk i hi).mono hm1)) fun _ hm2 last hlast =>
  Safe.pure _ fun _ hm3 w hmem => by
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | rfl
    · exact fun i hi => (hprev w h1 i hi).mono (le_trans hm2 hm3)
    · exact fun i hi => (hlast i hi).mono hm3

theorem qAllTerms_sound (env : Environment K) (k : Word 255) :
    soundJudge env (qAllTerms k) (fun out =>
      listWordVal env out.1 = wordVal env k * q ∧
      ListMasked env qWindowMasks out.1) :=
  soundJudge.bind (qWindow6Terms_sound env k 42 (le_refl 42)) fun prev hprev =>
  soundJudge.bind (qWindowTerm_sound env k 252 3 257 (by omega) (by omega) fit_3bit_q)
    fun last hlast =>
  soundJudge.pure _ ⟨by
    rw [listWordVal_append, hprev.1]
    simp only [listWordVal, add_zero, hlast.1]
    have hsp := wordVal_slice_split env k 0 252 3 (by omega)
    have hfull := wordVal_slice_full env k
    have h255 : wordVal env (sliceWord k 0 (252 + 3) (by omega)) = wordVal env k := hfull
    rw [← h255, hsp]; simp only [zero_add]; ring,
    listMasked_append env _ _ _ _ hprev.2 ⟨hlast.2, trivial⟩⟩

theorem qAllTerms_complete (env : ProverEnvironment K) (k : Word 255) :
    completeJudge env (qAllTerms k) (fun out =>
      listWordVal env.toEnvironment out.1 = wordVal env.toEnvironment k * q ∧
      ListMasked env.toEnvironment qWindowMasks out.1) :=
  completeJudge.bind (qWindow6Terms_complete env k 42 (le_refl 42)) fun prev hprev =>
  completeJudge.bind (qWindowTerm_complete env k 252 3 257 (by omega) (by omega) fit_3bit_q)
    fun last hlast =>
  completeJudge.pure _ ⟨by
    rw [listWordVal_append, hprev.1]
    simp only [listWordVal, add_zero, hlast.1]
    have hsp := wordVal_slice_split env.toEnvironment k 0 252 3 (by omega)
    have hfull := wordVal_slice_full env.toEnvironment k
    have h255 : wordVal env.toEnvironment (sliceWord k 0 (252 + 3) (by omega)) =
        wordVal env.toEnvironment k := hfull
    rw [← h255, hsp]; simp only [zero_add]; ring,
    listMasked_append env.toEnvironment _ _ _ _ hprev.2 ⟨hlast.2, trivial⟩⟩

private theorem wallaceReachesEnd_q : wallaceReachesEnd 509 10 qWindowMasks = true := by decide

private theorem kq_lt_2_509 (env : Environment K) (k : Word 255) :
    wordVal env k * q < 2 ^ 509 := by
  have hk := wordVal_lt env k
  have hq : q < 2 ^ 254 := by norm_num [Specs.BabyJubJub.q]
  calc wordVal env k * q < 2 ^ 255 * 2 ^ 254 := Nat.mul_lt_mul'' hk hq
    _ = 2 ^ 509 := by rw [← pow_add]

theorem constMulQ_cost (k : Word 255) :
    CostIs (constMulQ k) ⟨constMulQCost, constMulQCost⟩ :=
  costIs_eq (CostIs.bind (qAllTerms_cost k) fun terms =>
    wallaceReduce_cost 10 qWindowMasks terms) (by simp [constMulQCost, count_add_mk])

theorem constMulQ_elab (k : Word 255) :
    ElabSpec (constMulQ k) constMulQCost :=
  ElabSpec.bind (qAllTerms_elab k) fun terms => wallaceReduce_elab 10 qWindowMasks terms

theorem constMulQ_checked {aff : Prop} (k : Word 255) (hk : aff → GF2Core.AffineW k) :
    Checked aff (constMulQ k) GF2Core.AffineW :=
  Checked.bind (qAllTerms_checked k hk) fun terms hterms =>
    wallaceReduce_checked 10 qWindowMasks terms hterms

theorem constMulQ_safe {m : ℕ} (k : Word 255) (hk : ReadsW m k) :
    Safe m (constMulQ k) (fun m' out => ReadsW m' out) :=
  Safe.bind (qAllTerms_safe k hk) fun _ _ terms hterms =>
    wallaceReduce_safe 10 qWindowMasks terms hterms

theorem constMulQ_sound (env : Environment K) (k : Word 255) :
    soundJudge env (constMulQ k) (fun out => wordVal env out = wordVal env k * q) :=
  soundJudge.bind (qAllTerms_sound env k) fun terms hterms =>
    soundJudge.weaken (wallaceReduce_sound env 10 qWindowMasks terms
      wallaceReachesEnd_q hterms.2 (by rw [hterms.1]; exact kq_lt_2_509 env k))
      fun out hout => by rw [hout, hterms.1]

theorem constMulQ_complete (env : ProverEnvironment K) (k : Word 255) :
    completeJudge env (constMulQ k) (fun out =>
      wordVal env.toEnvironment out = wordVal env.toEnvironment k * q) :=
  completeJudge.bind (qAllTerms_complete env k) fun terms hterms =>
    completeJudge.weaken (wallaceReduce_complete env 10 qWindowMasks terms
      wallaceReachesEnd_q hterms.2 (by rw [hterms.1]; exact kq_lt_2_509 env.toEnvironment k))
      fun out hout => by rw [hout, hterms.1]

end Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ

end
