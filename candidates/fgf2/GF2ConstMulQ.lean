import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith

/-!
# Range-Mask Wallace CSA Tree & 6-bit Windowed Constant-`q` Multiplier (`constMulQ`)

Uses O(1) `RangeMask` intervals `[lo, hi)` (indicating which bit positions may be nonzero) so that
`smartCSA` skips all statically-zero / single-input positions with 0 AND gates while having an
O(1) closed-form cost `min n c.hi - min n c.lo`.

For `k : Word 255`, `constMulQ k` computes `k * q : Word 509` using 42 6-bit windows + 1 3-bit
window, pure-XOR `selectConstTable`, a Wallace tree of `smartCSA`, and a final `rippleAdd`.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2ConstMulQ

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith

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

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2ConstMulQ
