import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
import Challenge.Specs.BabyJubJub

/-!
# GF(2) R1CS Word Arithmetic, Constant-`q` Windowed Multiplier, and Binary Decoder Tree

All gadgets come with exact `CostIs`, `ElabSpec`, `Checked` (R1CS + WitgenIR + GF2Core.AffineW),
`Safe` (ComputableWitnesses), `soundJudge`, and `completeJudge` proofs.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core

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

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
