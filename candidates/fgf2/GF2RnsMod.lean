import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2ConstMulQ

/-!
# Generic GF(2) Single-Modulus RNS Primitives

Provides verified GF(2) R1CS arithmetic for three fast modulus families:
- `pow2 w`  (`2^w`):      truncated carry-save reduction (`0`-gate input reduction)
- `mers w`  (`2^w - 1`):  cyclic carry-save reduction (`notWord` negation = `0` gates)
- `ferm w`  (`2^w + 1`):  negacyclic carry-save reduction (`Word (w + 1)` residues)
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2ConstMulQ

/-! ## 1. Modulus kinds and integer modulus values -/

inductive ModKind where
  | pow2
  | mers
  | ferm
  deriving DecidableEq, Repr

def modVal : ModKind → ℕ → ℕ
  | .pow2, w => 2 ^ w
  | .mers, w => 2 ^ w - 1
  | .ferm, w => 2 ^ w + 1

theorem modVal_pos (k : ModKind) {w : ℕ} (hw : 1 ≤ w) : 0 < modVal k w := by
  cases k with
  | pow2 => simp [modVal]
  | mers =>
    simp only [modVal]
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2))
  | ferm => simp [modVal]

/-! ## 2. Zero-gate wire permutations: `shl1Trunc`, `rotl1`, `negRotl1`, `carryShift` -/

def shl1Trunc {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun i : Fin w =>
    if h : i.val = 0 then (0 : Wire) else a[i.val - 1]'(by omega)

def rotl1 {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun i : Fin w =>
    if h : i.val = 0 then a[w - 1]'(by omega) else a[i.val - 1]'(by omega)

def negRotl1 {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun i : Fin w =>
    if h : i.val = 0 then (1 : Wire) + a[w - 1]'(by omega) else a[i.val - 1]'(by omega)

def carryShift : ModKind → {w : ℕ} → Word w → Word w
  | .pow2, _, a => shl1Trunc a
  | .mers, _, a => rotl1 a
  | .ferm, _, a => negRotl1 a

def csaBias : ModKind → ℕ
  | .pow2 => 0
  | .mers => 0
  | .ferm => 1

theorem affine_shl1Trunc {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (shl1Trunc a) := by
  intro i hi; simp only [shl1Trunc, Vector.getElem_ofFn]
  split_ifs with h0
  · exact affine_const 0
  · exact ha (i - 1) (by omega)

theorem reads_shl1Trunc {m w : ℕ} {a : Word w} (ha : ReadsW m a) : ReadsW m (shl1Trunc a) := by
  intro i hi; simp only [shl1Trunc, Vector.getElem_ofFn]
  split_ifs with h0
  · exact Reads.const m 0
  · exact ha (i - 1) (by omega)

theorem affine_rotl1 {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (rotl1 a) := by
  intro i hi; simp only [rotl1, Vector.getElem_ofFn]
  split_ifs with h0
  · exact ha (w - 1) (by omega)
  · exact ha (i - 1) (by omega)

theorem reads_rotl1 {m w : ℕ} {a : Word w} (ha : ReadsW m a) : ReadsW m (rotl1 a) := by
  intro i hi; simp only [rotl1, Vector.getElem_ofFn]
  split_ifs with h0
  · exact ha (w - 1) (by omega)
  · exact ha (i - 1) (by omega)

theorem affine_negRotl1 {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (negRotl1 a) := by
  intro i hi; simp only [negRotl1, Vector.getElem_ofFn]
  split_ifs with h0
  · exact affine_add (affine_const 1) (ha (w - 1) (by omega))
  · exact ha (i - 1) (by omega)

theorem reads_negRotl1 {m w : ℕ} {a : Word w} (ha : ReadsW m a) : ReadsW m (negRotl1 a) := by
  intro i hi; simp only [negRotl1, Vector.getElem_ofFn]
  split_ifs with h0
  · exact Reads.add (Reads.const m 1) (ha (w - 1) (by omega))
  · exact ha (i - 1) (by omega)

theorem affine_carryShift (k : ModKind) {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (carryShift k a) := by
  cases k
  · exact affine_shl1Trunc ha
  · exact affine_rotl1 ha
  · exact affine_negRotl1 ha

theorem reads_carryShift (k : ModKind) {m w : ℕ} {a : Word w} (ha : ReadsW m a) :
    ReadsW m (carryShift k a) := by
  cases k
  · exact reads_shl1Trunc ha
  · exact reads_rotl1 ha
  · exact reads_negRotl1 ha

theorem wordVal_eq_sum_fin (env : Environment K) {w : ℕ} (a : Word w) :
    wordVal env a = ∑ j : Fin w, (a[j.val].eval env).val * 2 ^ j.val := by
  rw [wordVal_eq_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _; simp [j.isLt]

private theorem sum_shl_core (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    ∑ j : Fin w, (if j.val = 0 then 0 else ((a[j.val - 1]'(by omega)).eval env).val) * 2 ^ j.val +
      2 ^ w * ((a[w - 1]'(by omega)).eval env).val =
    2 * wordVal env a := by
  rw [wordVal_eq_sum_fin, Finset.mul_sum]
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, ↓reduceIte, zero_mul, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last]
  have h1 : ∑ x : Fin n, ((a[x.val]'(by omega)).eval env).val * 2 ^ (x.val + 1) =
      ∑ x : Fin n, 2 * (((a[x.val]'(by omega)).eval env).val * 2 ^ x.val) := by
    apply Finset.sum_congr rfl; intro x _; rw [pow_succ]; ring
  rw [h1, pow_succ]; ring

theorem wordVal_shl1Trunc (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    wordVal env (shl1Trunc a) + 2 ^ w * ((a[w - 1]'(by omega)).eval env).val = 2 * wordVal env a := by
  have h1 : wordVal env (shl1Trunc a) =
      ∑ j : Fin w, (if j.val = 0 then 0 else ((a[j.val - 1]'(by omega)).eval env).val) * 2 ^ j.val := by
    rw [wordVal_eq_sum_fin]
    apply Finset.sum_congr rfl; intro j _
    simp only [shl1Trunc, Vector.getElem_ofFn]
    split_ifs with h0 <;> simp [Expression.eval]
  rw [h1]
  exact sum_shl_core env hw a

theorem wordVal_rotl1 (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    wordVal env (rotl1 a) + (2 ^ w - 1) * ((a[w - 1]'(by omega)).eval env).val = 2 * wordVal env a := by
  have h1 : wordVal env (rotl1 a) =
      ((a[w - 1]'(by omega)).eval env).val +
      ∑ j : Fin w, (if j.val = 0 then 0 else ((a[j.val - 1]'(by omega)).eval env).val) * 2 ^ j.val := by
    rw [wordVal_eq_sum_fin]
    obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [rotl1, Vector.getElem_ofFn, Fin.val_zero, ↓reduceIte, ↓reduceDIte, pow_zero, mul_one,
      zero_add, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  rw [h1]
  have hcore := sum_shl_core env hw a
  have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  zify [hpow] at hcore ⊢
  linarith

theorem wordVal_negRotl1 (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    wordVal env (negRotl1 a) + (2 ^ w + 1) * ((a[w - 1]'(by omega)).eval env).val =
      2 * wordVal env a + 1 := by
  have h1 : wordVal env (negRotl1 a) =
      (1 - ((a[w - 1]'(by omega)).eval env).val) +
      ∑ j : Fin w, (if j.val = 0 then 0 else ((a[j.val - 1]'(by omega)).eval env).val) * 2 ^ j.val := by
    rw [wordVal_eq_sum_fin]
    obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [negRotl1, Vector.getElem_ofFn, Fin.val_zero, ↓reduceIte, ↓reduceDIte, pow_zero, mul_one,
      zero_add, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
      Expression.eval, f2_not_val]
  rw [h1]
  have hcore := sum_shl_core env hw a
  have hle : ((a[w - 1]'(by omega)).eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
  zify [hle] at hcore ⊢
  linarith

theorem wordVal_carryShift_mod (k : ModKind) (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    (wordVal env (carryShift k a) : ℤ) ≡ 2 * (wordVal env a : ℤ) + (csaBias k : ℤ) [ZMOD (modVal k w : ℤ)] := by
  cases k with
  | pow2 =>
    have h := wordVal_shl1Trunc env hw a
    rw [Int.modEq_iff_dvd, show (modVal .pow2 w : ℤ) = (2 ^ w : ℤ) by simp [modVal]]
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero]
    exact ⟨(((a[w - 1]'(by omega)).eval env).val : ℤ), by zify at h; linarith⟩
  | mers =>
    have h := wordVal_rotl1 env hw a
    have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    rw [Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow]]
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero]
    exact ⟨(((a[w - 1]'(by omega)).eval env).val : ℤ), by zify [hpow] at h; linarith⟩
  | ferm =>
    have h := wordVal_negRotl1 env hw a
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    simp only [carryShift, csaBias, Nat.cast_one]
    exact ⟨(((a[w - 1]'(by omega)).eval env).val : ℤ), by zify at h; linarith⟩

/-! ## 3. Raw bit-by-bit CSA (`csaRaw`) and generic modular CSA (`csaMod`) -/

private theorem wordVal_vpop_eq (env : Environment K) {m : ℕ} (u : Word (m + 1)) :
    wordVal env (vpop u) = wordVal env u.pop :=
  wordVal_ext env fun i hi => by simp [vpop]

def csaRaw : {w : ℕ} → Word w → Word w → Word w → Circuit K (Word w × Word w)
  | 0, _, _, _ => pure (#v[], #v[])
  | m + 1, a, b, c => do
    let (s, cy) ← csaRaw (vpop a) (vpop b) (vpop c)
    let (sb, cb) ← fullAdder a[m] b[m] c[m]
    return (s.push sb, cy.push cb)

theorem csaRaw_cost : ∀ {w : ℕ} (a b c : Word w), CostIs (csaRaw a b c) ⟨w, w⟩
  | 0, _, _, _ => CostIs.pure _
  | m + 1, a, b, c =>
    costIs_eq
      (CostIs.bind (csaRaw_cost (vpop a) (vpop b) (vpop c)) fun _ =>
       CostIs.bind (fullAdder_cost a[m] b[m] c[m]) fun _ =>
       CostIs.pure _)
      (by change (⟨m, m⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) = ⟨m + 1, m + 1⟩; rfl)

theorem csaRaw_elab : ∀ {w : ℕ} (a b c : Word w), ElabSpec (csaRaw a b c) w
  | 0, _, _, _ => ElabSpec.pure _
  | m + 1, a, b, c =>
    ElabSpec.eq
      (ElabSpec.bind (csaRaw_elab (vpop a) (vpop b) (vpop c)) fun _ =>
       ElabSpec.bind (fullAdder_elab a[m] b[m] c[m]) fun _ =>
       ElabSpec.pure _)
      (by omega)

theorem csaRaw_checked {aff : Prop} :
    ∀ {w : ℕ} (a b c : Word w),
      (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW b) → (aff → GF2Core.AffineW c) →
      Checked aff (csaRaw a b c) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2)
  | 0, _, _, _, _, _, _ => Checked.pure _ fun _ => ⟨fun _ h => by omega, fun _ h => by omega⟩
  | m + 1, a, b, c, ha, hb, hc =>
    Checked.bind (csaRaw_checked (vpop a) (vpop b) (vpop c)
      (fun h i hi => by simpa [vpop] using ha h i (by omega))
      (fun h i hi => by simpa [vpop] using hb h i (by omega))
      (fun h i hi => by simpa [vpop] using hc h i (by omega))) fun _ hr =>
    Checked.bind (fullAdder_checked a[m] b[m] c[m]
      (fun h => ha h m (by omega)) (fun h => hb h m (by omega)) (fun h => hc h m (by omega))) fun _ hfb =>
    Checked.pure _ fun h =>
      ⟨fun i hi => by
        rw [Vector.getElem_push]
        split_ifs with hlt
        · exact (hr h).1 i hlt
        · exact (hfb h).1,
       fun i hi => by
        rw [Vector.getElem_push]
        split_ifs with hlt
        · exact (hr h).2 i hlt
        · exact (hfb h).2⟩

theorem csaRaw_safe : ∀ {w k : ℕ} (a b c : Word w),
    ReadsW k a → ReadsW k b → ReadsW k c →
    Safe k (csaRaw a b c) (fun n r => ReadsW n r.1 ∧ ReadsW n r.2)
  | 0, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => ⟨fun _ h => by omega, fun _ h => by omega⟩
  | m + 1, k, a, b, c, ha, hb, hc =>
    Safe.bind (csaRaw_safe (vpop a) (vpop b) (vpop c)
      (fun i hi => by simpa [vpop] using ha i (by omega))
      (fun i hi => by simpa [vpop] using hb i (by omega))
      (fun i hi => by simpa [vpop] using hc i (by omega))) fun _ hk1 _ hr =>
    Safe.bind (fullAdder_safe a[m] b[m] c[m]
      ((ha m (by omega)).mono hk1) ((hb m (by omega)).mono hk1) ((hc m (by omega)).mono hk1)) fun _ hk2 _ hfb =>
    Safe.pure _ fun _ hn =>
      ⟨fun i hi => by
        rw [Vector.getElem_push]
        split_ifs with hlt
        · exact (hr.1 i hlt).mono (hk2.trans hn)
        · exact hfb.1.mono hn,
       fun i hi => by
        rw [Vector.getElem_push]
        split_ifs with hlt
        · exact (hr.2 i hlt).mono (hk2.trans hn)
        · exact hfb.2.mono hn⟩

theorem csaRaw_sound (env : Environment K) :
    ∀ {w : ℕ} (a b c : Word w),
      soundJudge env (csaRaw a b c) (fun r =>
        wordVal env r.1 + 2 * wordVal env r.2 = wordVal env a + wordVal env b + wordVal env c)
  | 0, a, b, c => soundJudge.pure _ (by simp [wordVal_zero_n])
  | m + 1, a, b, c =>
    soundJudge.bind (csaRaw_sound env (vpop a) (vpop b) (vpop c)) fun r hr =>
    soundJudge.bind (fullAdder_sound env a[m] b[m] c[m]) fun fb hfb =>
    soundJudge.pure _ (by
      rw [wordVal_vpop_eq env a, wordVal_vpop_eq env b, wordVal_vpop_eq env c] at hr
      rw [wordVal_push, wordVal_push, wordVal_pop env a, wordVal_pop env b, wordVal_pop env c]
      have hmul := congrArg (2 ^ m * ·) hfb; linarith)

theorem csaRaw_complete (env : ProverEnvironment K) :
    ∀ {w : ℕ} (a b c : Word w),
      completeJudge env (csaRaw a b c) (fun r =>
        wordVal env.toEnvironment r.1 + 2 * wordVal env.toEnvironment r.2 =
          wordVal env.toEnvironment a + wordVal env.toEnvironment b + wordVal env.toEnvironment c)
  | 0, a, b, c => completeJudge.pure _ (by simp [wordVal_zero_n])
  | m + 1, a, b, c =>
    completeJudge.bind (csaRaw_complete env (vpop a) (vpop b) (vpop c)) fun r hr =>
    completeJudge.bind (fullAdder_complete env a[m] b[m] c[m]) fun fb hfb =>
    completeJudge.pure _ (by
      rw [wordVal_vpop_eq env.toEnvironment a, wordVal_vpop_eq env.toEnvironment b, wordVal_vpop_eq env.toEnvironment c] at hr
      rw [wordVal_push, wordVal_push, wordVal_pop env.toEnvironment a,
        wordVal_pop env.toEnvironment b, wordVal_pop env.toEnvironment c]
      have hmul := congrArg (2 ^ m * ·) hfb; linarith)

def csaMod (k : ModKind) {w : ℕ} (a b c : Word w) : Circuit K (Word w × Word w) := do
  let (s, cy) ← csaRaw a b c
  return (s, carryShift k cy)

theorem csaMod_cost (k : ModKind) {w : ℕ} (a b c : Word w) :
    CostIs (csaMod k a b c) ⟨w, w⟩ :=
  costIs_eq (CostIs.bind (csaRaw_cost a b c) fun _ => CostIs.pure _)
    (by change (⟨w + 0, w + 0⟩ : Count) = ⟨w, w⟩; simp)

theorem csaMod_elab (k : ModKind) {w : ℕ} (a b c : Word w) :
    ElabSpec (csaMod k a b c) w :=
  ElabSpec.eq (ElabSpec.bind (csaRaw_elab a b c) fun _ => ElabSpec.pure _) (by omega)

theorem csaMod_checked {aff : Prop} (k : ModKind) {w : ℕ} (a b c : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hc : aff → GF2Core.AffineW c) :
    Checked aff (csaMod k a b c) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (csaRaw_checked a b c ha hb hc) fun _ hr =>
  Checked.pure _ fun h => ⟨(hr h).1, affine_carryShift k (hr h).2⟩

theorem csaMod_safe (k : ModKind) {w n : ℕ} (a b c : Word w)
    (ha : ReadsW n a) (hb : ReadsW n b) (hc : ReadsW n c) :
    Safe n (csaMod k a b c) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) :=
  Safe.bind (csaRaw_safe a b c ha hb hc) fun _ _ _ hr =>
  Safe.pure _ fun _ hm => ⟨hr.1.mono hm, (reads_carryShift k hr.2).mono hm⟩

theorem csaMod_sound (k : ModKind) (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b c : Word w) :
    soundJudge env (csaMod k a b c) (fun r =>
      (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
        (wordVal env a : ℤ) + (wordVal env b : ℤ) + (wordVal env c : ℤ) + (csaBias k : ℤ)
          [ZMOD (modVal k w : ℤ)]) :=
  soundJudge.bind (csaRaw_sound env a b c) fun r hr =>
  soundJudge.pure _ (by
    have hsh := wordVal_carryShift_mod k env hw r.2
    have h1 := hsh.add_left (wordVal env r.1 : ℤ)
    have hr' : (wordVal env r.1 : ℤ) + 2 * (wordVal env r.2 : ℤ) =
        (wordVal env a : ℤ) + (wordVal env b : ℤ) + (wordVal env c : ℤ) := by exact_mod_cast hr
    have hr'' : (wordVal env r.1 : ℤ) + (2 * (wordVal env r.2 : ℤ) + (csaBias k : ℤ)) =
        (wordVal env a : ℤ) + (wordVal env b : ℤ) + (wordVal env c : ℤ) + (csaBias k : ℤ) := by linarith
    rw [hr''] at h1
    exact h1)

theorem csaMod_complete (k : ModKind) (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a b c : Word w) :
    completeJudge env (csaMod k a b c) (fun r =>
      (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) ≡
        (wordVal env.toEnvironment a : ℤ) + (wordVal env.toEnvironment b : ℤ) +
          (wordVal env.toEnvironment c : ℤ) + (csaBias k : ℤ) [ZMOD (modVal k w : ℤ)]) :=
  completeJudge.bind (csaRaw_complete env a b c) fun r hr =>
  completeJudge.pure _ (by
    have hsh := wordVal_carryShift_mod k env.toEnvironment hw r.2
    have h1 := hsh.add_left (wordVal env.toEnvironment r.1 : ℤ)
    have hr' : (wordVal env.toEnvironment r.1 : ℤ) + 2 * (wordVal env.toEnvironment r.2 : ℤ) =
        (wordVal env.toEnvironment a : ℤ) + (wordVal env.toEnvironment b : ℤ) +
          (wordVal env.toEnvironment c : ℤ) := by exact_mod_cast hr
    have hr'' : (wordVal env.toEnvironment r.1 : ℤ) +
        (2 * (wordVal env.toEnvironment r.2 : ℤ) + (csaBias k : ℤ)) =
        (wordVal env.toEnvironment a : ℤ) + (wordVal env.toEnvironment b : ℤ) +
          (wordVal env.toEnvironment c : ℤ) + (csaBias k : ℤ) := by linarith
    rw [hr''] at h1
    exact h1)

/-! ## 4. Generic Wallace Reduction (`wallaceMod`) -/

def wallaceMod (k : ModKind) {w : ℕ} : List (Word w) → Circuit K (Word w × Word w)
  | [] => pure (zeroWord w, zeroWord w)
  | [a] => pure (a, zeroWord w)
  | [a, b] => pure (a, b)
  | a :: b :: c :: rest => do
    let (s, cy) ← csaMod k a b c
    wallaceMod k (rest ++ [s, cy])
termination_by rows => rows.length
decreasing_by simp

theorem wallaceMod_cost (k : ModKind) {w : ℕ} :
    ∀ (rows : List (Word w)),
      CostIs (wallaceMod k rows) ⟨(rows.length - 2) * w, (rows.length - 2) * w⟩
  | [] => by simp only [wallaceMod]; exact costIs_eq (CostIs.pure _) (by simp [Count.zero])
  | [a] => by simp only [wallaceMod]; exact costIs_eq (CostIs.pure _) (by simp [Count.zero])
  | [a, b] => by simp only [wallaceMod]; exact costIs_eq (CostIs.pure _) (by simp [Count.zero])
  | a :: b :: c :: rest => by
    simp only [wallaceMod]
    refine costIs_eq
      (CostIs.bind (csaMod_cost k a b c) fun r =>
        costIs_eq (c₂ := ⟨rest.length * w, rest.length * w⟩) (wallaceMod_cost k (rest ++ [r.1, r.2])) (by simp)) ?_
    change (⟨w + rest.length * w, w + rest.length * w⟩ : Count) =
      ⟨((a :: b :: c :: rest).length - 2) * w, ((a :: b :: c :: rest).length - 2) * w⟩
    simp only [List.length_cons]
    have h2 : rest.length + 1 + 1 + 1 - 2 = rest.length + 1 := by omega
    rw [h2]; congr 1 <;> ring
termination_by rows => rows.length
decreasing_by simp

theorem wallaceMod_elab (k : ModKind) {w : ℕ} :
    ∀ (rows : List (Word w)), ElabSpec (wallaceMod k rows) ((rows.length - 2) * w)
  | [] => by simp only [wallaceMod]; exact ElabSpec.eq (ElabSpec.pure _) (by simp)
  | [a] => by simp only [wallaceMod]; exact ElabSpec.eq (ElabSpec.pure _) (by simp)
  | [a, b] => by simp only [wallaceMod]; exact ElabSpec.eq (ElabSpec.pure _) (by simp)
  | a :: b :: c :: rest => by
    simp only [wallaceMod]
    refine ElabSpec.eq
      (ElabSpec.bind (csaMod_elab k a b c) fun r =>
        ElabSpec.eq (l₂ := rest.length * w) (wallaceMod_elab k (rest ++ [r.1, r.2])) (by simp)) ?_
    simp only [List.length_cons]
    have h2 : rest.length + 1 + 1 + 1 - 2 = rest.length + 1 := by omega
    rw [h2]; ring
termination_by rows => rows.length
decreasing_by simp

theorem wallaceMod_checked {aff : Prop} (k : ModKind) {w : ℕ} :
    ∀ (rows : List (Word w)), (aff → ∀ x ∈ rows, GF2Core.AffineW x) →
      Checked aff (wallaceMod k rows) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2)
  | [], _ => by simp only [wallaceMod]; exact Checked.pure _ fun _ => ⟨affine_zeroWord w, affine_zeroWord w⟩
  | [a], hrows => by simp only [wallaceMod]; exact Checked.pure _ fun h => ⟨hrows h a (by simp), affine_zeroWord w⟩
  | [a, b], hrows => by
    simp only [wallaceMod]; exact Checked.pure _ fun h => ⟨hrows h a (by simp), hrows h b (by simp)⟩
  | a :: b :: c :: rest, hrows => by
    simp only [wallaceMod]
    refine Checked.bind (csaMod_checked k a b c
      (fun h => hrows h a (by simp)) (fun h => hrows h b (by simp)) (fun h => hrows h c (by simp))) fun r hr => ?_
    refine wallaceMod_checked k (rest ++ [r.1, r.2]) fun h x hx => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hrows h x (by simp [hx])
    · exact (hr h).1
    · exact (hr h).2
termination_by rows => rows.length
decreasing_by simp

theorem wallaceMod_safe (k : ModKind) {w : ℕ} :
    ∀ {n : ℕ} (rows : List (Word w)), (∀ x ∈ rows, ReadsW n x) →
      Safe n (wallaceMod k rows) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2)
  | _, [], _ => by simp only [wallaceMod]; exact Safe.pure _ fun m _ => ⟨reads_zeroWord m w, reads_zeroWord m w⟩
  | _, [a], hrows => by
    simp only [wallaceMod]
    exact Safe.pure _ fun m hm => ⟨(hrows a (by simp)).mono hm, reads_zeroWord m w⟩
  | _, [a, b], hrows => by
    simp only [wallaceMod]
    exact Safe.pure _ fun m hm => ⟨(hrows a (by simp)).mono hm, (hrows b (by simp)).mono hm⟩
  | _, a :: b :: c :: rest, hrows => by
    simp only [wallaceMod]
    refine Safe.bind (csaMod_safe k a b c (hrows a (by simp)) (hrows b (by simp)) (hrows c (by simp)))
      fun _ hk1 r hr => ?_
    refine wallaceMod_safe k (rest ++ [r.1, r.2]) fun x hx => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact (hrows x (by simp [hx])).mono hk1
    · exact hr.1
    · exact hr.2
termination_by _ rows _ => rows.length
decreasing_by simp

def listWordSum (env : Environment K) {w : ℕ} : List (Word w) → ℤ
  | [] => 0
  | x :: xs => (wordVal env x : ℤ) + listWordSum env xs

theorem listWordSum_append (env : Environment K) {w : ℕ} (l1 l2 : List (Word w)) :
    listWordSum env (l1 ++ l2) = listWordSum env l1 + listWordSum env l2 := by
  induction l1 with
  | nil => simp [listWordSum]
  | cons x xs ih => simp [listWordSum, ih, add_assoc]

theorem wallaceMod_sound (k : ModKind) (env : Environment K) {w : ℕ} (hw : 1 ≤ w) :
    ∀ (rows : List (Word w)),
      soundJudge env (wallaceMod k rows) (fun r =>
        (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
          listWordSum env rows + (((rows.length - 2) * csaBias k : ℕ) : ℤ) [ZMOD (modVal k w : ℤ)])
  | [] => by simp only [wallaceMod]; exact soundJudge.pure _ (by simp [listWordSum, wordVal_zeroWord])
  | [a] => by simp only [wallaceMod]; exact soundJudge.pure _ (by simp [listWordSum, wordVal_zeroWord])
  | [a, b] => by simp only [wallaceMod]; exact soundJudge.pure _ (by simp [listWordSum])
  | a :: b :: c :: rest => by
    simp only [wallaceMod]
    refine soundJudge.bind (csaMod_sound k env hw a b c) fun r hr => ?_
    refine soundJudge.weaken (wallaceMod_sound k env hw (rest ++ [r.1, r.2])) fun out hout => ?_
    have hlen1 : (rest ++ [r.1, r.2]).length - 2 = rest.length := by simp
    have hlen2 : (a :: b :: c :: rest).length - 2 = rest.length + 1 := by simp
    rw [hlen1, listWordSum_append] at hout
    rw [hlen2]
    have hsum : listWordSum env [r.1, r.2] = (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) := by
      simp [listWordSum]
    rw [hsum] at hout
    have hstep : listWordSum env rest + ((wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ)) +
        (((rest.length * csaBias k : ℕ) : ℤ)) ≡
        listWordSum env (a :: b :: c :: rest) + ((((rest.length + 1) * csaBias k : ℕ) : ℤ))
          [ZMOD (modVal k w : ℤ)] := by
      have h1 := (hr.add_left (listWordSum env rest)).add_right ((rest.length : ℤ) * (csaBias k : ℤ))
      convert h1 using 1 <;> (simp only [listWordSum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; try ring)
    exact hout.trans hstep
termination_by rows => rows.length
decreasing_by simp

theorem wallaceMod_complete (k : ModKind) (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) :
    ∀ (rows : List (Word w)),
      completeJudge env (wallaceMod k rows) (fun r =>
        (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) ≡
          listWordSum env.toEnvironment rows + (((rows.length - 2) * csaBias k : ℕ) : ℤ) [ZMOD (modVal k w : ℤ)])
  | [] => by simp only [wallaceMod]; exact completeJudge.pure _ (by simp [listWordSum, wordVal_zeroWord])
  | [a] => by simp only [wallaceMod]; exact completeJudge.pure _ (by simp [listWordSum, wordVal_zeroWord])
  | [a, b] => by simp only [wallaceMod]; exact completeJudge.pure _ (by simp [listWordSum])
  | a :: b :: c :: rest => by
    simp only [wallaceMod]
    refine completeJudge.bind (csaMod_complete k env hw a b c) fun r hr => ?_
    refine completeJudge.weaken (wallaceMod_complete k env hw (rest ++ [r.1, r.2])) fun out hout => ?_
    have hlen1 : (rest ++ [r.1, r.2]).length - 2 = rest.length := by simp
    have hlen2 : (a :: b :: c :: rest).length - 2 = rest.length + 1 := by simp
    rw [hlen1, listWordSum_append] at hout
    rw [hlen2]
    have hsum : listWordSum env.toEnvironment [r.1, r.2] =
        (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) := by
      simp [listWordSum]
    rw [hsum] at hout
    have hstep : listWordSum env.toEnvironment rest +
        ((wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ)) +
        (((rest.length * csaBias k : ℕ) : ℤ)) ≡
        listWordSum env.toEnvironment (a :: b :: c :: rest) +
          ((((rest.length + 1) * csaBias k : ℕ) : ℤ)) [ZMOD (modVal k w : ℤ)] := by
      have h1 := (hr.add_left (listWordSum env.toEnvironment rest)).add_right ((rest.length : ℤ) * (csaBias k : ℤ))
      convert h1 using 1 <;> (simp only [listWordSum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; try ring)
    exact hout.trans hstep
termination_by rows => rows.length
decreasing_by simp

/-! ## 5. Final Zero-Assertions for All Three Modulus Kinds -/

def assertAllEqAux {w : ℕ} (a : Word w) (b0 : Wire) : (i : ℕ) → i ≤ w → Circuit K Unit
  | 0, _ => pure ()
  | i + 1, hi => do
    assertAllEqAux a b0 i (by omega)
    assertEqWire a[i] b0

theorem assertAllEqAux_cost {w : ℕ} (a : Word w) (b0 : Wire) :
    ∀ (i : ℕ) (hi : i ≤ w), CostIs (assertAllEqAux a b0 i hi) ⟨0, i⟩
  | 0, _ => CostIs.pure ()
  | i + 1, hi =>
    costIs_eq (CostIs.bind (assertAllEqAux_cost a b0 i (by omega)) fun _ => assertEqWire_cost _ _) rfl

theorem assertAllEqAux_elab {w : ℕ} (a : Word w) (b0 : Wire) :
    ∀ (i : ℕ) (hi : i ≤ w), ElabSpec (assertAllEqAux a b0 i hi) 0
  | 0, _ => ElabSpec.pure ()
  | i + 1, hi =>
    ElabSpec.eq (ElabSpec.bind (assertAllEqAux_elab a b0 i (by omega)) fun _ => assertEqWire_elab _ _) (by omega)

theorem assertAllEqAux_checked {aff : Prop} {w : ℕ} (a : Word w) (b0 : Wire)
    (ha : aff → GF2Core.AffineW a) (hb0 : aff → Affine b0) :
    ∀ (i : ℕ) (hi : i ≤ w), Checked aff (assertAllEqAux a b0 i hi) (fun _ => True)
  | 0, _ => Checked.pure () fun _ => trivial
  | i + 1, hi =>
    Checked.bind (assertAllEqAux_checked a b0 ha hb0 i (by omega)) fun _ _ =>
    assertEqWire_checked _ _ (fun h => ha h i (by omega)) hb0

theorem assertAllEqAux_safe {w n : ℕ} (a : Word w) (b0 : Wire) :
    ∀ (i : ℕ) (hi : i ≤ w), Safe n (assertAllEqAux a b0 i hi) (fun _ _ => True)
  | 0, _ => Safe.pure () fun _ _ => trivial
  | i + 1, hi =>
    Safe.bind (assertAllEqAux_safe a b0 i (by omega)) fun k _ _ _ =>
    assertEqWire_safe k a[i] b0

theorem assertAllEqAux_sound (env : Environment K) {w : ℕ} (a : Word w) (b0 : Wire) :
    ∀ (i : ℕ) (hi : i ≤ w),
      soundJudge env (assertAllEqAux a b0 i hi) (fun _ => ∀ j (hj : j < i), a[j].eval env = b0.eval env)
  | 0, _ => soundJudge.pure () fun _ hj => by omega
  | i + 1, hi =>
    soundJudge.bind (assertAllEqAux_sound env a b0 i (by omega)) fun _ hprev =>
    soundJudge.weaken (assertEqWire_sound env a[i] b0) fun _ hcur j hj => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact hprev j hlt
      · exact hcur

theorem assertAllEqAux_complete (env : ProverEnvironment K) {w : ℕ} (a : Word w) (b0 : Wire) :
    ∀ (i : ℕ) (hi : i ≤ w),
      (∀ j (hj : j < i), a[j].eval env.toEnvironment = b0.eval env.toEnvironment) →
      completeJudge env (assertAllEqAux a b0 i hi) (fun _ => True)
  | 0, _, _ => completeJudge.pure () trivial
  | i + 1, hi, hall =>
    completeJudge.bind (assertAllEqAux_complete env a b0 i (by omega) fun j hj => hall j (by omega)) fun _ _ =>
    assertEqWire_complete env a[i] b0 (hall i (by omega))

private theorem wordVal_allEq_iff (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    (∀ j (hj : j < w), a[j].eval env = a[0].eval env) ↔
      (wordVal env a = 0 ∨ wordVal env a = 2 ^ w - 1) := by
  constructor
  · intro hall
    rcases f2_cases (a[0].eval env) with h0 | h1
    · left
      rw [wordVal_eq_sum_fin]
      apply Finset.sum_eq_zero; intro j _
      rw [hall j.val j.isLt, h0]; simp
    · right
      rw [wordVal_eq_sum_fin]
      have hsum : ∑ j : Fin w, (a[j.val].eval env).val * 2 ^ j.val = ∑ j ∈ Finset.range w, 2 ^ j := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _
        rw [hall j.val j.isLt, h1]
        have h1v : (1 : K).val = 1 := rfl
        rw [h1v, one_mul]
      rw [hsum]
      have hgeom : ∀ n, ∑ j ∈ Finset.range n, 2 ^ j + 1 = 2 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have := hgeom w; omega
  · intro h
    rcases h with h0 | h1
    · intro j hj
      have hj0 : (a[j].eval env).val = 0 := by
        rw [wordVal_eq_sum_fin] at h0
        have := Finset.sum_eq_zero_iff.mp h0 ⟨j, hj⟩ (Finset.mem_univ _)
        have hpos : 2 ^ j ≠ 0 := by positivity
        exact (Nat.mul_eq_zero.mp this).resolve_right hpos
      have h00 : a[0].eval env = 0 := by
        rw [wordVal_eq_sum_fin] at h0
        have := Finset.sum_eq_zero_iff.mp h0 ⟨0, by omega⟩ (Finset.mem_univ _)
        simp at this; exact this
      rw [(ZMod.val_eq_zero _).mp hj0, h00]
    · intro j hj
      have hgeom : ∑ i : Fin w, 2 ^ i.val = 2 ^ w - 1 := by
        rw [Fin.sum_univ_eq_sum_range]
        have hg : ∀ n, ∑ i ∈ Finset.range n, 2 ^ i + 1 = 2 ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
        have := hg w; omega
      have hle : ∀ i : Fin w, (a[i.val].eval env).val * 2 ^ i.val ≤ 2 ^ i.val := by
        intro i; have : (a[i.val].eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
        simpa using Nat.mul_le_mul_right (2 ^ i.val) this
      have heq_all : ∀ i : Fin w, (a[i.val].eval env).val * 2 ^ i.val = 2 ^ i.val := by
        by_contra hne; push Not at hne
        obtain ⟨i0, hi0⟩ := hne
        have hlt : (a[i0.val].eval env).val * 2 ^ i0.val < 2 ^ i0.val := lt_of_le_of_ne (hle i0) hi0
        have hsum_lt : ∑ i : Fin w, (a[i.val].eval env).val * 2 ^ i.val < ∑ i : Fin w, 2 ^ i.val :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨i0, Finset.mem_univ _, hlt⟩
        rw [← wordVal_eq_sum_fin, h1, hgeom] at hsum_lt
        omega
      have h1of : ∀ i (hi : i < w), a[i].eval env = 1 := by
        intro i hi
        have h := heq_all ⟨i, hi⟩
        rcases f2_cases (a[i].eval env) with h0 | h1'
        · rw [h0] at h; simp at h
          have hpos : 0 < 2 ^ i := by positivity
          omega
        · exact h1'
      rw [h1of j hj, h1of 0 (by omega)]

/-- Add a single carry-in bit `cin` to `a` without computing the final carry-out.
    Costs `w - 1` gates (saves the discarded final AND gate). -/
def rippleIncNoCout : {w : ℕ} → Word w → Wire → Circuit K (Word w)
  | 0, _, _ => pure #v[]
  | 1, a, cin => pure #v[a[0] + cin]
  | n + 2, a, cin => do
    let (s, c) ← rippleAddCin a.pop (zeroWord (n + 1)) cin
    return s.push (a[n + 1] + c)

theorem rippleIncNoCout_cost {w : ℕ} (a : Word w) (cin : Wire) :
    CostIs (rippleIncNoCout a cin) ⟨w - 1, w - 1⟩ := by
  cases w with
  | zero => exact CostIs.pure _
  | succ w' =>
    cases w' with
    | zero => exact CostIs.pure _
    | succ n =>
      exact costIs_eq
        (CostIs.bind (rippleAddCin_cost a.pop (zeroWord (n + 1)) cin) fun _ => CostIs.pure _)
        (by change (⟨n + 1 + 0, n + 1 + 0⟩ : Count) = ⟨n + 1, n + 1⟩; simp)

theorem rippleIncNoCout_elab {w : ℕ} (a : Word w) (cin : Wire) :
    ElabSpec (rippleIncNoCout a cin) (w - 1) := by
  cases w with
  | zero => exact ElabSpec.pure _
  | succ w' =>
    cases w' with
    | zero => exact ElabSpec.pure _
    | succ n =>
      exact ElabSpec.eq
        (ElabSpec.bind (rippleAddCin_elab a.pop (zeroWord (n + 1)) cin) fun _ => ElabSpec.pure _)
        (by omega)

theorem rippleIncNoCout_checked {aff : Prop} {w : ℕ} (a : Word w) (cin : Wire)
    (ha : aff → GF2Core.AffineW a) (hcin : aff → Affine cin) :
    Checked aff (rippleIncNoCout a cin) GF2Core.AffineW := by
  cases w with
  | zero => exact Checked.pure _ fun _ i hi => by omega
  | succ w' =>
    cases w' with
    | zero =>
      exact Checked.pure _ fun h i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        exact affine_add (ha h 0 (by omega)) (hcin h)
    | succ n =>
      exact Checked.bind
        (rippleAddCin_checked a.pop (zeroWord (n + 1)) cin
          (fun h i hi => by simpa [Vector.getElem_pop] using ha h i (by omega))
          (fun _ => affine_zeroWord (n + 1)) hcin) fun _ hr =>
      Checked.pure _ fun h i hi => by
        rw [Vector.getElem_push]
        split_ifs with hlt
        · exact (hr h).1 i hlt
        · exact affine_add (ha h (n + 1) (by omega)) (hr h).2

theorem rippleIncNoCout_safe {w k : ℕ} (a : Word w) (cin : Wire)
    (ha : ReadsW k a) (hcin : Reads k cin) :
    Safe k (rippleIncNoCout a cin) (fun m r => ReadsW m r) := by
  cases w with
  | zero => exact Safe.pure _ fun _ _ i hi => by omega
  | succ w' =>
    cases w' with
    | zero =>
      exact Safe.pure _ fun _ hm i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        exact ((ha 0 (by omega)).add hcin).mono hm
    | succ n =>
      exact Safe.bind
        (rippleAddCin_safe a.pop (zeroWord (n + 1)) cin
          (fun i hi => by simpa [Vector.getElem_pop] using ha i (by omega))
          (reads_zeroWord k (n + 1)) hcin) fun _ hk1 _ hr =>
      Safe.pure _ fun _ hm i hi => by
        rw [Vector.getElem_push]
        split_ifs with hlt
        · exact (hr.1 i hlt).mono hm
        · exact (((ha (n + 1) (by omega)).mono hk1).add hr.2).mono hm

private theorem f2_add_val_of_lt_two {a b : K} (h : a.val + b.val < 2) :
    (a + b).val = a.val + b.val := by
  rw [ZMod.val_add, Nat.mod_eq_of_lt h]

private theorem rippleIncNoCout_arith_one (env : Environment K)
    (a : Word 1) (cin : Wire) (hno : wordVal env a + (cin.eval env).val < 2 ^ 1) :
    wordVal env #v[a[0] + cin] = wordVal env a + (cin.eval env).val := by
  rw [wordVal_eq_sum]
  simp only [Finset.sum_range_one, pow_zero, mul_one]
  have ha0 : wordVal env a = (a[0].eval env).val := by rw [wordVal_eq_sum]; simp
  rw [ha0] at hno
  rw [ha0]
  simpa [Expression.eval] using f2_add_val_of_lt_two (by omega : (a[0].eval env).val + (cin.eval env).val < 2)

theorem rippleIncNoCout_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) (cin : Wire)
    (hno : wordVal env a + (cin.eval env).val < 2 ^ w) :
    soundJudge env (rippleIncNoCout a cin) (fun r =>
      wordVal env r = wordVal env a + (cin.eval env).val) := by
  cases w with
  | zero => omega
  | succ w' =>
    cases w' with
    | zero =>
      exact soundJudge.pure _ (rippleIncNoCout_arith_one env a cin hno)
    | succ n =>
      exact soundJudge.bind (rippleAddCin_sound env a.pop (zeroWord (n + 1)) cin) fun res hres =>
      soundJudge.pure _ (by
        simp only [Nat.add_sub_cancel] at hres
        have hzw : wordVal env (zeroWord (n + 1)) = 0 := wordVal_zeroWord _ _
        rw [hzw, add_zero] at hres
        have hpop := wordVal_pop env a
        have hlt_top : (a[n + 1].eval env).val + (res.2.eval env).val < 2 := by
          have hmul : ((a[n + 1].eval env).val + (res.2.eval env).val) * 2 ^ (n + 1) < 2 * 2 ^ (n + 1) := by
            have hpow2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
            linarith
          exact Nat.lt_of_mul_lt_mul_right hmul
        have htop : ((a[n + 1] + res.2).eval env).val = (a[n + 1].eval env).val + (res.2.eval env).val := by
          simpa [Expression.eval] using f2_add_val_of_lt_two hlt_top
        rw [wordVal_push, htop, show 2 ^ (n + 2 - 1) = 2 ^ (n + 1) from rfl]
        linarith)

theorem rippleIncNoCout_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) (cin : Wire)
    (hno : wordVal env.toEnvironment a + (cin.eval env.toEnvironment).val < 2 ^ w) :
    completeJudge env (rippleIncNoCout a cin) (fun r =>
      wordVal env.toEnvironment r = wordVal env.toEnvironment a + (cin.eval env.toEnvironment).val) := by
  cases w with
  | zero => omega
  | succ w' =>
    cases w' with
    | zero =>
      exact completeJudge.pure _ (rippleIncNoCout_arith_one env.toEnvironment a cin hno)
    | succ n =>
      exact completeJudge.bind (rippleAddCin_complete env a.pop (zeroWord (n + 1)) cin) fun res hres =>
      completeJudge.pure _ (by
        simp only [Nat.add_sub_cancel] at hres
        have hzw : wordVal env.toEnvironment (zeroWord (n + 1)) = 0 := wordVal_zeroWord _ _
        rw [hzw, add_zero] at hres
        have hpop := wordVal_pop env.toEnvironment a
        have hlt_top : (a[n + 1].eval env.toEnvironment).val + (res.2.eval env.toEnvironment).val < 2 := by
          have hmul : ((a[n + 1].eval env.toEnvironment).val + (res.2.eval env.toEnvironment).val) * 2 ^ (n + 1) < 2 * 2 ^ (n + 1) := by
            have hpow2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
            linarith
          exact Nat.lt_of_mul_lt_mul_right hmul
        have htop : ((a[n + 1] + res.2).eval env.toEnvironment).val =
            (a[n + 1].eval env.toEnvironment).val + (res.2.eval env.toEnvironment).val := by
          simpa [Expression.eval] using f2_add_val_of_lt_two hlt_top
        rw [wordVal_push, htop, show 2 ^ (n + 2 - 1) = 2 ^ (n + 1) from rfl]
        linarith)

/-- End-around carry addition `addMersFinal s c` mod `2^w - 1`: returns `Word w` congruent to `s + c`. -/
def addMersFinal {w : ℕ} (s c : Word w) : Circuit K (Word w) := do
  let (s1, c1) ← rippleAddCin s c (0 : Wire)
  rippleIncNoCout s1 c1

theorem addMersFinal_cost {w : ℕ} (s c : Word w) : CostIs (addMersFinal s c) ⟨2 * w - 1, 2 * w - 1⟩ :=
  costIs_eq
    (CostIs.bind (rippleAddCin_cost s c 0) fun _ => rippleIncNoCout_cost _ _)
    (by change (⟨w + (w - 1), w + (w - 1)⟩ : Count) = ⟨2 * w - 1, 2 * w - 1⟩; congr 1 <;> omega)

theorem addMersFinal_elab {w : ℕ} (s c : Word w) : ElabSpec (addMersFinal s c) (2 * w - 1) :=
  ElabSpec.eq
    (ElabSpec.bind (rippleAddCin_elab s c 0) fun _ => rippleIncNoCout_elab _ _)
    (by omega)

theorem addMersFinal_checked {aff : Prop} {w : ℕ} (s c : Word w)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c) :
    Checked aff (addMersFinal s c) GF2Core.AffineW :=
  Checked.bind (rippleAddCin_checked s c 0 hs hc fun _ => affine_const 0) fun _ h1 =>
  rippleIncNoCout_checked _ _ (fun h => (h1 h).1) (fun h => (h1 h).2)

theorem addMersFinal_safe {w n : ℕ} (s c : Word w) (hs : ReadsW n s) (hc : ReadsW n c) :
    Safe n (addMersFinal s c) (fun m r => ReadsW m r) :=
  Safe.bind (rippleAddCin_safe s c 0 hs hc (Reads.const n 0)) fun _ _ r1 hr1 =>
  rippleIncNoCout_safe r1.1 r1.2 hr1.1 hr1.2

private theorem addMersFinal_no_overflow {w : ℕ} (_hw : 1 ≤ w) {vs vc vs1 vc1 : ℕ}
    (hvs : vs < 2 ^ w) (hvc : vc < 2 ^ w) (hvs1 : vs1 < 2 ^ w) (hvc1 : vc1 ≤ 1)
    (h1 : vs + vc = vs1 + 2 ^ w * vc1) :
    vs1 + vc1 < 2 ^ w := by
  by_cases hc1 : vc1 = 0
  · subst hc1; omega
  · have hc1' : vc1 = 1 := by omega
    subst hc1'; omega

theorem addMersFinal_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w) :
    soundJudge env (addMersFinal s c) (fun r =>
      (wordVal env r : ℤ) ≡ (wordVal env s : ℤ) + (wordVal env c : ℤ) [ZMOD (modVal .mers w : ℤ)]) :=
  soundJudge.bind (rippleAddCin_sound env s c 0) fun r1 hr1 =>
  let hno := by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr1
    exact addMersFinal_no_overflow hw (wordVal_lt env s) (wordVal_lt env c)
      (wordVal_lt env r1.1) (Nat.le_of_lt_succ (f2_val_lt _)) hr1
  soundJudge.weaken (rippleIncNoCout_sound env hw r1.1 r1.2 hno) fun r hr => by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr1
    have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    rw [show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow], Int.modEq_iff_dvd]
    exact ⟨((r1.2.eval env).val : ℤ), by zify [hpow] at hr1 hr ⊢; linarith⟩

theorem addMersFinal_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w) :
    completeJudge env (addMersFinal s c) (fun r =>
      (wordVal env.toEnvironment r : ℤ) ≡
        (wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) [ZMOD (modVal .mers w : ℤ)]) :=
  completeJudge.bind (rippleAddCin_complete env s c 0) fun r1 hr1 =>
  let hno := by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr1
    exact addMersFinal_no_overflow hw (wordVal_lt env.toEnvironment s) (wordVal_lt env.toEnvironment c)
      (wordVal_lt env.toEnvironment r1.1) (Nat.le_of_lt_succ (f2_val_lt _)) hr1
  completeJudge.weaken (rippleIncNoCout_complete env hw r1.1 r1.2 hno) fun r hr => by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr1
    have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    rw [show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow], Int.modEq_iff_dvd]
    exact ⟨((r1.2.eval env.toEnvironment).val : ℤ), by zify [hpow] at hr1 hr ⊢; linarith⟩

/-- Assert `s + c ≡ 0 (mod 2^w)` (`w` allocs, `2*w` constraints). -/
def assertZeroPow2Pair {w : ℕ} (s c : Word w) : Circuit K Unit := do
  let (sum, _) ← rippleAddCin s c (0 : Wire)
  assertEqWord sum (zeroWord w)

theorem assertZeroPow2Pair_cost {w : ℕ} (s c : Word w) :
    CostIs (assertZeroPow2Pair s c) ⟨w, 2 * w⟩ :=
  costIs_eq (CostIs.bind (rippleAddCin_cost s c 0) fun _ => assertEqWord_cost _ _)
    (by change (⟨w + 0, w + w⟩ : Count) = ⟨w, 2 * w⟩; congr 1; omega)

theorem assertZeroPow2Pair_elab {w : ℕ} (s c : Word w) :
    ElabSpec (assertZeroPow2Pair s c) w :=
  ElabSpec.eq (ElabSpec.bind (rippleAddCin_elab s c 0) fun _ => assertEqWord_elab _ _) (by omega)

theorem assertZeroPow2Pair_checked {aff : Prop} {w : ℕ} (s c : Word w)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c) :
    Checked aff (assertZeroPow2Pair s c) (fun _ => True) :=
  Checked.bind (rippleAddCin_checked s c 0 hs hc fun _ => affine_const 0) fun _ h1 =>
  assertEqWord_checked _ _ (fun h => (h1 h).1) fun _ => affine_zeroWord w

theorem assertZeroPow2Pair_safe {w n : ℕ} (s c : Word w) (hs : ReadsW n s) (hc : ReadsW n c) :
    Safe n (assertZeroPow2Pair s c) (fun _ _ => True) :=
  Safe.bind (rippleAddCin_safe s c 0 hs hc (Reads.const n 0)) fun k1 _ r1 _ =>
  assertEqWord_safe k1 r1.1 (zeroWord w)

theorem assertZeroPow2Pair_sound (env : Environment K) {w : ℕ} (s c : Word w) :
    soundJudge env (assertZeroPow2Pair s c) (fun _ =>
      (2 ^ w : ℤ) ∣ ((wordVal env s : ℤ) + (wordVal env c : ℤ))) :=
  soundJudge.bind (rippleAddCin_sound env s c 0) fun r1 hr1 =>
  soundJudge.weaken (assertEqWord_sound env r1.1 (zeroWord w)) fun _ heq => by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr1
    rw [heq, wordVal_zeroWord, zero_add] at hr1
    exact ⟨((r1.2.eval env).val : ℤ), by exact_mod_cast hr1⟩

theorem assertZeroPow2Pair_complete (env : ProverEnvironment K) {w : ℕ} (s c : Word w)
    (hdvd : (2 ^ w : ℤ) ∣ ((wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ))) :
    completeJudge env (assertZeroPow2Pair s c) (fun _ => True) :=
  completeJudge.bind (rippleAddCin_complete env s c 0) fun r1 hr1 =>
  assertEqWord_complete env r1.1 (zeroWord w) (by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr1
    rw [wordVal_zeroWord]
    have hlt := wordVal_lt env.toEnvironment r1.1
    have hdvd' : (2 ^ w : ℤ) ∣ (wordVal env.toEnvironment r1.1 : ℤ) := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t - ((r1.2.eval env.toEnvironment).val : ℤ), ?_⟩
      have hr1' : (wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) =
          (wordVal env.toEnvironment r1.1 : ℤ) + 2 ^ w * ((r1.2.eval env.toEnvironment).val : ℤ) := by
        exact_mod_cast hr1
      linarith
    obtain ⟨q, hq⟩ := hdvd'
    have hq0 : q = 0 := by nlinarith [Int.natCast_nonneg (wordVal env.toEnvironment r1.1)]
    rw [hq0, mul_zero] at hq
    exact_mod_cast hq)

/-- Assert `s + c ≡ 0 (mod 2^w - 1)` (`2*w` allocs, `3*w` constraints). -/
def assertZeroMersPair {w : ℕ} (hw : 1 ≤ w) (s c : Word w) : Circuit K Unit := do
  let r ← addMersFinal s c
  assertAllEqAux r (r[0]'(by omega)) w le_rfl

theorem assertZeroMersPair_cost {w : ℕ} (hw : 1 ≤ w) (s c : Word w) :
    CostIs (assertZeroMersPair hw s c) ⟨2 * w - 1, 3 * w - 1⟩ :=
  costIs_eq (CostIs.bind (addMersFinal_cost s c) fun r => assertAllEqAux_cost r _ w le_rfl)
    (by change (⟨(2 * w - 1) + 0, (2 * w - 1) + w⟩ : Count) = ⟨2 * w - 1, 3 * w - 1⟩; congr 1 <;> omega)

theorem assertZeroMersPair_elab {w : ℕ} (hw : 1 ≤ w) (s c : Word w) :
    ElabSpec (assertZeroMersPair hw s c) (2 * w - 1) :=
  ElabSpec.eq (ElabSpec.bind (addMersFinal_elab s c) fun r => assertAllEqAux_elab r _ w le_rfl) (by omega)

theorem assertZeroMersPair_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c) :
    Checked aff (assertZeroMersPair hw s c) (fun _ => True) :=
  Checked.bind (addMersFinal_checked s c hs hc) fun r hr =>
  assertAllEqAux_checked r _ hr (fun h => hr h 0 (by omega)) w le_rfl

theorem assertZeroMersPair_safe {w n : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (hs : ReadsW n s) (hc : ReadsW n c) :
    Safe n (assertZeroMersPair hw s c) (fun _ _ => True) :=
  Safe.bind (addMersFinal_safe s c hs hc) fun _ _ r _ =>
  assertAllEqAux_safe r _ w le_rfl

theorem assertZeroMersPair_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w) :
    soundJudge env (assertZeroMersPair hw s c) (fun _ =>
      (modVal .mers w : ℤ) ∣ ((wordVal env s : ℤ) + (wordVal env c : ℤ))) :=
  soundJudge.bind (addMersFinal_sound env hw s c) fun r hr =>
  soundJudge.weaken (assertAllEqAux_sound env r _ w le_rfl) fun _ hall => by
    have h01 := (wordVal_allEq_iff env hw r).mp hall
    have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hr0 : (wordVal env r : ℤ) ≡ 0 [ZMOD (modVal .mers w : ℤ)] := by
      rcases h01 with h0 | h1
      · rw [h0]; rfl
      · rw [h1, Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow]]
        exact ⟨-1, by zify [hpow]; ring⟩
    have hsc0 := hr.symm.trans hr0
    exact Int.modEq_zero_iff_dvd.mp hsc0

theorem assertZeroMersPair_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (hdvd : (modVal .mers w : ℤ) ∣ ((wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ))) :
    completeJudge env (assertZeroMersPair hw s c) (fun _ => True) :=
  completeJudge.bind (addMersFinal_complete env hw s c) fun r hr =>
  assertAllEqAux_complete env r _ w le_rfl (by
    rw [wordVal_allEq_iff env.toEnvironment hw r]
    have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hr0 : (modVal .mers w : ℤ) ∣ (wordVal env.toEnvironment r : ℤ) := by
      have hsc0 : (wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) ≡ 0
          [ZMOD (modVal .mers w : ℤ)] := Int.modEq_zero_iff_dvd.mpr hdvd
      exact Int.modEq_zero_iff_dvd.mp (hr.trans hsc0)
    have hlt := wordVal_lt env.toEnvironment r
    obtain ⟨t, ht⟩ := hr0
    rw [show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow]] at ht
    by_cases h2 : w = 1
    · subst h2; omega
    · have hgt : (1 : ℤ) < 2 ^ w - 1 := by
        have h4 : 4 ≤ 2 ^ w := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
        zify [hpow] at h4 ⊢; linarith
      have ht01 : t = 0 ∨ t = 1 := by
        have hlt' : (wordVal env.toEnvironment r : ℤ) < 2 ^ w := by exact_mod_cast hlt
        have hnn : 0 ≤ (wordVal env.toEnvironment r : ℤ) := Int.natCast_nonneg _
        by_contra hne; push Not at hne
        have : t ≤ -1 ∨ 2 ≤ t := by omega
        rcases this with hle | hge <;> nlinarith
      rcases ht01 with rfl | rfl
      · left; omega
      · right; zify [hpow] at ht ⊢; linarith)

/-- Assert `s + c + 1 ≡ 0 (mod 2^w + 1)` via `s + c = 2^w` (`w` allocs, `2*w + 1` constraints). -/
def assertZeroFermatPair {w : ℕ} (s c : Word w) : Circuit K Unit := do
  let (sum, cout) ← rippleAddCin s c (0 : Wire)
  assertEqWord sum (zeroWord w)
  assertEqWire cout (1 : Wire)

theorem assertZeroFermatPair_cost {w : ℕ} (s c : Word w) :
    CostIs (assertZeroFermatPair s c) ⟨w, 2 * w + 1⟩ :=
  costIs_eq
    (CostIs.bind (rippleAddCin_cost s c 0) fun _ =>
     CostIs.bind (assertEqWord_cost _ _) fun _ => assertEqWire_cost _ _)
    (by change (⟨w + (0 + 0), w + (w + 1)⟩ : Count) = ⟨w, 2 * w + 1⟩; congr 1; omega)

theorem assertZeroFermatPair_elab {w : ℕ} (s c : Word w) :
    ElabSpec (assertZeroFermatPair s c) w :=
  ElabSpec.eq
    (ElabSpec.bind (rippleAddCin_elab s c 0) fun _ =>
     ElabSpec.bind (assertEqWord_elab _ _) fun _ => assertEqWire_elab _ _)
    (by omega)

theorem assertZeroFermatPair_checked {aff : Prop} {w : ℕ} (s c : Word w)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c) :
    Checked aff (assertZeroFermatPair s c) (fun _ => True) :=
  Checked.bind (rippleAddCin_checked s c 0 hs hc fun _ => affine_const 0) fun _ h1 =>
  Checked.bind (assertEqWord_checked _ _ (fun h => (h1 h).1) fun _ => affine_zeroWord w) fun _ _ =>
  assertEqWire_checked _ _ (fun h => (h1 h).2) fun _ => affine_const 1

theorem assertZeroFermatPair_safe {w n : ℕ} (s c : Word w) (hs : ReadsW n s) (hc : ReadsW n c) :
    Safe n (assertZeroFermatPair s c) (fun _ _ => True) :=
  Safe.bind (rippleAddCin_safe s c 0 hs hc (Reads.const n 0)) fun k1 _ r1 _ =>
  Safe.bind (assertEqWord_safe k1 r1.1 (zeroWord w)) fun k2 _ _ _ =>
  assertEqWire_safe k2 r1.2 1

theorem assertZeroFermatPair_sound (env : Environment K) {w : ℕ} (s c : Word w) :
    soundJudge env (assertZeroFermatPair s c) (fun _ =>
      (modVal .ferm w : ℤ) ∣ ((wordVal env s : ℤ) + (wordVal env c : ℤ) + 1)) :=
  soundJudge.bind (rippleAddCin_sound env s c 0) fun r1 hr1 =>
  soundJudge.bind (assertEqWord_sound env r1.1 (zeroWord w)) fun _ hsum =>
  soundJudge.weaken (assertEqWire_sound env r1.2 1) fun _ hcout => by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr1 hcout
    have h1v : (1 : K).val = 1 := rfl
    rw [hsum, wordVal_zeroWord, hcout, h1v, zero_add, mul_one] at hr1
    rw [show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨1, by zify at hr1; linarith⟩

theorem assertZeroFermatPair_complete (env : ProverEnvironment K) {w : ℕ} (s c : Word w)
    (hdvd : (modVal .ferm w : ℤ) ∣ ((wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) + 1)) :
    completeJudge env (assertZeroFermatPair s c) (fun _ => True) :=
  completeJudge.bind (rippleAddCin_complete env s c 0) fun r1 hr1 => by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr1
    have hs_lt := wordVal_lt env.toEnvironment s
    have hc_lt := wordVal_lt env.toEnvironment c
    have hsum_eq : wordVal env.toEnvironment s + wordVal env.toEnvironment c = 2 ^ w := by
      obtain ⟨t, ht⟩ := hdvd
      rw [show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]] at ht
      have ht1 : t = 1 := by
        have h1 : (1 : ℤ) ≤ (wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) + 1 := by
          omega
        have h2 : (wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) + 1 < 2 * (2 ^ w + 1) := by
          have hs' : (wordVal env.toEnvironment s : ℤ) < (2 ^ w : ℤ) := by exact_mod_cast hs_lt
          have hc' : (wordVal env.toEnvironment c : ℤ) < (2 ^ w : ℤ) := by exact_mod_cast hc_lt
          linarith
        by_contra hne
        have : t ≤ 0 ∨ 2 ≤ t := by omega
        rcases this with hle | hge <;> nlinarith
      rw [ht1, mul_one] at ht
      have hzeq : ((wordVal env.toEnvironment s + wordVal env.toEnvironment c : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast hzeq
    have hsum0 : wordVal env.toEnvironment r1.1 = 0 := by
      have hlt := wordVal_lt env.toEnvironment r1.1
      have hc1 : (r1.2.eval env.toEnvironment).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h1
      · rw [h0] at hr1; nlinarith
      · rw [h1] at hr1; nlinarith
    have hcout1 : r1.2.eval env.toEnvironment = 1 := by
      rw [hsum0, hsum_eq, zero_add] at hr1
      have hpos : 0 < 2 ^ w := by positivity
      have hv1 : (r1.2.eval env.toEnvironment).val = 1 := by nlinarith
      rcases f2_cases (r1.2.eval env.toEnvironment) with h0 | h1
      · rw [h0] at hv1; simp at hv1
      · exact h1
    exact completeJudge.bind (assertEqWord_complete env r1.1 (zeroWord w) (by rw [hsum0, wordVal_zeroWord])) fun _ _ =>
      assertEqWire_complete env r1.2 1 (by simpa [Expression.eval] using hcout1)

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
