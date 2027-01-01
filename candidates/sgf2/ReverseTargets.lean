import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsMod
import Mathlib.Tactic.LinearCombination


section


/-! Reverse addition checks the two remaining words of a carry-save tree
    with no hidden carry or sum allocation. -/
namespace Solution.BabyJubJubScalarMulGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod

private theorem val_const {w t : ℕ} (E : Environment K) (ht : t < 2 ^ w) :
    wordVal E (constWord w t) = t := by rw [wordVal_constWord, Nat.mod_eq_of_lt ht]

private theorem mers_cast {w : ℕ} (hw : 1 ≤ w) : (↑(2 ^ w - 1 : ℕ) : K) = 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow w 2 (by decide)), Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat, show (2 : K) = 0 by decide, zero_pow (by omega : w ≠ 0), zero_sub, f2_neg_eq]

/-- For zero, use an alias of the target, selected by a low input bit.
    The target is all ones exactly when c is odd. This also admits the
    extreme input with two all-one words. -/
def mersDest {w : ℕ} (c : Word w) (t : ℕ) : Word w :=
  if t = 0 then Vector.replicate w (lowWire c) else constWord w t

private theorem affine_mersDest {w : ℕ} {c : Word w} (t : ℕ) (hc : GF2Core.AffineW c) :
    GF2Core.AffineW (mersDest c t) := by
  unfold mersDest
  split
  · intro i hi
    rw [Vector.getElem_replicate]
    exact affine_lowWire hc
  · exact affine_constWord _ _

def assertTargetMersPair {w : ℕ} (_hw : 1 ≤ w) (s c : Word w) (t : ℕ) : Circuit K Unit :=
  let d := mersDest c t
  reverseRows s c d (revCarry s c d 0)

def assertTargetMersPairCost (w _t : ℕ) : Count := ⟨0, w⟩
def assertTargetMersPairElab (_w _t : ℕ) : ℕ := 0

theorem assertTargetMersPair_cost {w : ℕ} (hw : 1 ≤ w) (s c : Word w) (t : ℕ) :
    CostIs (assertTargetMersPair hw s c t) (assertTargetMersPairCost w t) :=
  reverseRows_cost _ _ _ _

theorem assertTargetMersPair_elab {w : ℕ} (hw : 1 ≤ w) (s c : Word w) (t : ℕ) :
    ElabSpec (assertTargetMersPair hw s c t) (assertTargetMersPairElab w t) :=
  reverseRows_elab _ _ _ _

theorem assertTargetMersPair_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (s c : Word w) (t : ℕ)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c) :
    Checked aff (assertTargetMersPair hw s c t) (fun _ => True) :=
  reverseRows_checked s c (mersDest c t) (revCarry s c (mersDest c t) 0) hs hc
    (fun h => affine_mersDest t (hc h)) fun h =>
    revCarry_affine (hs h) (hc h) (affine_mersDest t (hc h)) (affine_const 0)

theorem assertTargetMersPair_safe {w n : ℕ} (hw : 1 ≤ w) (s c : Word w) (t : ℕ)
    (_hs : ReadsW n s) (_hc : ReadsW n c) :
    Safe n (assertTargetMersPair hw s c t) (fun _ _ => True) :=
  reverseRows_safe _ _ _ _ _

theorem assertTargetMersPair_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (t : ℕ) (ht : t < modVal .mers w) :
    soundJudge env (assertTargetMersPair hw s c t) (fun _ =>
      (modVal .mers w : ℤ) ∣ ((wordVal env s : ℤ) + (wordVal env c : ℤ) - (t : ℤ))) := by
  let d := mersDest c t
  let q := revCarry s c d 0
  refine soundJudge.weaken (reverseRows_sound env s c d q) fun _ hr => ?_
  have he : revCarry s c d q = q := (revCarry_pos hw s c d q).trans (revCarry_pos hw s c d 0).symm
  rw [he] at hr
  have hd : (modVal .mers w : ℤ) ∣ (wordVal env d : ℤ) - t := by
    unfold d mersDest
    split
    · rename_i h
      rw [h, wordVal_repeated, Nat.cast_zero, sub_zero, Nat.cast_mul]
      exact dvd_mul_right _ _
    · have ht' : t < 2 ^ w := by simp only [modVal] at ht; omega
      rw [val_const env ht', sub_self]
      exact dvd_zero _
  have hsum : (modVal .mers w : ℤ) ∣ (wordVal env s : ℤ) + wordVal env c - wordVal env d := by
    refine ⟨(q.eval env).val, ?_⟩
    rw [modVal, Nat.cast_sub (Nat.one_le_pow w 2 (by decide)), Nat.cast_one]
    zify at hr
    push_cast
    linarith only [hr]
  have hres := dvd_add hsum hd
  rw [show (wordVal env s : ℤ) + wordVal env c - wordVal env d + (wordVal env d - (t : ℤ)) =
      (wordVal env s : ℤ) + wordVal env c - t by ring] at hres
  exact hres

private theorem mers_cases {A C B t : ℕ} (hA : A < B) (hC : C < B)
    (ht : t < B - 1) (hB : (↑(B - 1 : ℕ) : K) = 1)
    (hdvd : (↑(B - 1 : ℕ) : ℤ) ∣ ((A : ℤ) + C - t)) :
    let d := if t = 0 then (B - 1) * (C : K).val else t
    A + C = d ∨ A + C = d + (B - 1) := by
  dsimp only
  by_cases he : A + C = 2 * (B - 1) ∧ t = 0
  · have hc : C = B - 1 := by omega
    rw [if_pos he.2, hc, hB, show (1 : K).val = 1 by decide, mul_one]
    omega
  have hb : A + C < t + 2 * (B - 1) := by omega
  have hh := bitQuotient ht hb (by rw [Nat.cast_add]; exact hdvd)
  split
  · rename_i h
    subst t
    rcases hh with h0 | h1
    · have hc : C = 0 := by omega
      rw [hc, Nat.cast_zero, ZMod.val_zero, mul_zero]
      omega
    · rcases f2_cases (C : K) with hc | hc <;>
        rw [hc] <;> simp only [ZMod.val_zero, show (1 : K).val = 1 by decide, mul_zero, mul_one] <;> omega
  · exact hh

theorem assertTargetMersPair_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (t : ℕ) (ht : t < modVal .mers w)
    (hdvd : (modVal .mers w : ℤ) ∣ ((wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) - (t : ℤ))) :
    completeJudge env (assertTargetMersPair hw s c t) (fun _ => True) := by
  let E := env.toEnvironment
  let d := mersDest c t
  let q := revCarry s c d 0
  have hd : wordVal E d = if t = 0 then (2 ^ w - 1) * (wordVal E c : K).val else t := by
    unfold d mersDest
    split
    · rw [wordVal_repeated, lowWire_eval]
    · exact val_const E (by simp only [modVal] at ht; omega)
  have hcases : wordVal E s + wordVal E c = wordVal E d ∨
      wordVal E s + wordVal E c = wordVal E d + (2 ^ w - 1) := by
    rw [hd]
    exact mers_cases (wordVal_lt E s) (wordVal_lt E c) ht (mers_cast hw) hdvd
  refine completeJudge.weaken (reverseRows_complete env s c d q q ?_) fun _ _ => trivial
  have he : q.eval E = (↑(wordVal E s + wordVal E c : ℕ) : K) + (wordVal E d : K) := by
    rw [Nat.cast_add]; exact revCarry_eval E hw s c d 0
  change wordVal E s + wordVal E c + (q.eval E).val = wordVal E d + 2 ^ w * (q.eval E).val
  rw [he]
  rcases hcases with h | h
  · rw [h, f2_add_self, ZMod.val_zero, mul_zero]
  · rw [h, Nat.cast_add, mers_cast hw, add_comm _ (1 : K), add_twice_cancel,
        show (1 : K).val = 1 by decide, mul_one]
    have := Nat.one_le_pow w 2 (by decide)
    omega

/-- For a power of two, the output carry can be discarded. The high
    column then fixes the outgoing carry needed by the lower word. -/
def assertTargetPow2Pair : {w : ℕ} → 1 ≤ w → Word w → Word w → ℕ → Circuit K Unit
  | m + 1, _, a, b, t =>
    let d := constWord (m + 1) t
    reverseAdd a.pop b.pop d.pop 0 (a[m] + b[m] + d[m])

theorem assertTargetPow2Pair_cost {w : ℕ} (hw : 1 ≤ w) (s c : Word w) (t : ℕ) :
    CostIs (assertTargetPow2Pair hw s c t) ⟨0, w⟩ := by
  cases w with
  | zero => omega
  | succ m => exact reverseAdd_cost _ _ _ _ _

theorem assertTargetPow2Pair_elab {w : ℕ} (hw : 1 ≤ w) (s c : Word w) (t : ℕ) :
    ElabSpec (assertTargetPow2Pair hw s c t) 0 := by
  cases w with
  | zero => omega
  | succ m => exact reverseAdd_elab _ _ _ _ _

theorem assertTargetPow2Pair_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (s c : Word w) (t : ℕ)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c) :
    Checked aff (assertTargetPow2Pair hw s c t) (fun _ => True) := by
  cases w with
  | zero => omega
  | succ m =>
    let d := constWord (m + 1) t
    have hd : GF2Core.AffineW d := affine_constWord _ _
    have hp : ∀ {a : Word (m + 1)}, GF2Core.AffineW a → GF2Core.AffineW a.pop :=
      fun {a} ha i hi => by rw [Vector.getElem_pop]; exact ha i (by omega)
    exact reverseAdd_checked s.pop c.pop d.pop 0 (s[m] + c[m] + d[m])
      (fun h => hp (hs h)) (fun h => hp (hc h)) (fun _ => hp hd)
      (fun _ => affine_const 0) fun h => affine_add
        (affine_add (hs h m (by omega)) (hc h m (by omega))) (hd m (by omega))

theorem assertTargetPow2Pair_safe {w n : ℕ} (hw : 1 ≤ w) (s c : Word w) (t : ℕ)
    (_hs : ReadsW n s) (_hc : ReadsW n c) :
    Safe n (assertTargetPow2Pair hw s c t) (fun _ _ => True) := by
  cases w with
  | zero => omega
  | succ m => exact reverseAdd_safe _ _ _ _ _ _

private theorem top_divisible (a b d : K) :
    ∃ q : ℕ, a.val + b.val + (a + b + d).val = d.val + 2 * q := by
  let u := a + b + d
  have h : a + b + u = d := by
    unfold u
    rw [← add_assoc, f2_add_self, zero_add]
  exact ⟨((a + u) * (b + u) + u).val, by
    have he := f2_fullAdder_val a b u
    rw [h] at he
    exact he⟩

theorem assertTargetPow2Pair_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (t : ℕ) (ht : t < 2 ^ w) :
    soundJudge env (assertTargetPow2Pair hw s c t) (fun _ =>
      (2 ^ w : ℤ) ∣ ((wordVal env s : ℤ) + (wordVal env c : ℤ) - (t : ℤ))) := by
  cases w with
  | zero => omega
  | succ m =>
    let d := constWord (m + 1) t
    refine soundJudge.weaken (reverseAdd_sound env s.pop c.pop d.pop 0
      (s[m] + c[m] + d[m])) fun _ h => ?_
    obtain ⟨q, hq⟩ := top_divisible (s[m].eval env) (c[m].eval env) (d[m].eval env)
    have he : wordVal env s + wordVal env c = wordVal env d + 2 ^ (m + 1) * q := by
      rw [wordVal_pop env s, wordVal_pop env c, wordVal_pop env d, pow_succ]
      simp only [Nat.add_sub_cancel, Expression.eval, ZMod.val_zero, add_zero] at h
      linarith only [h, congrArg (fun x : ℕ => 2 ^ m * x) hq]
    rw [show wordVal env d = t from val_const env ht] at he
    refine ⟨q, ?_⟩
    zify at he
    linarith

theorem assertTargetPow2Pair_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (t : ℕ) (ht : t < 2 ^ w)
    (hdvd : (2 ^ w : ℤ) ∣ ((wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) - (t : ℤ))) :
    completeJudge env (assertTargetPow2Pair hw s c t) (fun _ => True) := by
  cases w with
  | zero => omega
  | succ m =>
    let E := env.toEnvironment
    let d := constWord (m + 1) t
    have he : ∃ q : K, wordVal E s + wordVal E c = wordVal E d + 2 ^ (m + 1) * q.val := by
      have hh : wordVal E s + wordVal E c < t + 2 * 2 ^ (m + 1) := by
        have := wordVal_lt E s
        have := wordVal_lt E c
        omega
      rw [show wordVal E d = t from val_const E ht]
      rcases bitQuotient ht hh (by push_cast; exact hdvd) with h | h
      · exact ⟨0, by rw [ZMod.val_zero, mul_zero, add_zero, h]⟩
      · exact ⟨1, by rw [show (1 : K).val = 1 by decide, mul_one, h]⟩
    obtain ⟨q, hq⟩ := he
    rw [wordVal_pop E s, wordVal_pop E c, wordVal_pop E d, pow_succ] at hq
    refine reverseAdd_complete env s.pop c.pop d.pop 0 (s[m] + c[m] + d[m]) ?_
    have hs := reverse_split_column (a := s[m].eval E) (b := c[m].eval E) (d := d[m].eval E)
      (cin := 0) (out := q) (wordVal_lt E s.pop) (wordVal_lt E c.pop) (wordVal_lt E d.pop)
      (by rw [ZMod.val_zero, add_zero]; exact hq)
    exact hs.2

end Solution.BabyJubJubScalarMulGF2.GF2RnsOps

end

section


/-!
# GF(2) RNS Word Permutations, Paired Reductions, and Zero-Assertions

Provides:
- Zero-gate word shifts/rotations (`takeWord`, `shlTruncWord`, `rotlWord`, `negRotlWord`)
- Chunk splitting (`chunkWord`, `splitChunks`)
- Single-modulus & paired reductions (`reducePow2`, `reduceFerm`, `reducePair`)
- Biased zero-assertion (`assertZeroModRows`) for all three modulus families
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod

/-! ## 1. Zero-gate word extraction and modular shifts/rotations -/

/-- Extract bits `[off, off + w)` from `a : Word N`, zero-padding past `N`. -/
def sliceWord {N : ℕ} (off w : ℕ) (a : Word N) : Word w :=
  Vector.ofFn fun i : Fin w =>
    if h : off + i.val < N then a[off + i.val]'h else (0 : Wire)

theorem affine_sliceWord {N : ℕ} (off w : ℕ) {a : Word N} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (sliceWord off w a) := by
  intro i hi; simp only [sliceWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact ha (off + i) h
  · exact affine_const 0

theorem reads_sliceWord {m N : ℕ} (off w : ℕ) {a : Word N} (ha : ReadsW m a) :
    ReadsW m (sliceWord off w a) := by
  intro i hi; simp only [sliceWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact ha (off + i) h
  · exact Reads.const m 0

theorem wordVal_sliceWord_zero (env : Environment K) {N : ℕ} (w : ℕ) (a : Word N) (hw : w ≤ N) :
    (wordVal env (sliceWord 0 w a) : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (2 ^ w : ℤ)] := by
  have hsplit : wordVal env a = wordVal env (sliceWord 0 w a) +
      2 ^ w * ∑ j ∈ Finset.range (N - w), ((a[w + j]?.getD 0).eval env).val * 2 ^ j := by
    rw [wordVal_eq_sum, wordVal_eq_sum]
    have hN : N = w + (N - w) := by omega
    conv_lhs => arg 1; rw [hN]
    rw [Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl; intro i hi
      have hi' : i < w := Finset.mem_range.mp hi
      have hlt : i < N := by omega
      simp [sliceWord, hi', hlt]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [pow_add]; ring
  rw [Int.modEq_iff_dvd]
  refine ⟨((∑ j ∈ Finset.range (N - w), ((a[w + j]?.getD 0).eval env).val * 2 ^ j : ℕ) : ℤ), ?_⟩
  have hz : (wordVal env a : ℤ) = (wordVal env (sliceWord 0 w a) : ℤ) +
      (2 ^ w : ℤ) * ((∑ j ∈ Finset.range (N - w), ((a[w + j]?.getD 0).eval env).val * 2 ^ j : ℕ) : ℤ) := by
    exact_mod_cast hsplit
  linarith

/-- Split `a : Word N` into `numChunks` words of width `w` starting at offset `off`. -/
def splitChunksAux {N : ℕ} (w : ℕ) (a : Word N) : ℕ → ℕ → List (Word w)
  | 0, _ => []
  | k + 1, off => sliceWord off w a :: splitChunksAux w a k (off + w)

theorem splitChunksAux_length {N : ℕ} (w : ℕ) (a : Word N) (k off : ℕ) :
    (splitChunksAux w a k off).length = k := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih => simp [splitChunksAux, ih]

theorem affine_splitChunksAux {N : ℕ} (w : ℕ) {a : Word N} (ha : GF2Core.AffineW a) (k off : ℕ) :
    ∀ x ∈ splitChunksAux w a k off, GF2Core.AffineW x := by
  induction k generalizing off with
  | zero => intro x hx; cases hx
  | succ k ih =>
    intro x hx; simp only [splitChunksAux, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact affine_sliceWord off w ha
    · exact ih (off + w) x hx

theorem reads_splitChunksAux {m N : ℕ} (w : ℕ) {a : Word N} (ha : ReadsW m a) (k off : ℕ) :
    ∀ x ∈ splitChunksAux w a k off, ReadsW m x := by
  induction k generalizing off with
  | zero => intro x hx; cases hx
  | succ k ih =>
    intro x hx; simp only [splitChunksAux, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact reads_sliceWord off w ha
    · exact ih (off + w) x hx

/-- Weighted value of a chunk list: `∑_i 2^(i*w) * wordVal chunk_i`. -/
def weightedChunkSum (env : Environment K) {w : ℕ} : List (Word w) → ℕ
  | [] => 0
  | x :: xs => wordVal env x + 2 ^ w * weightedChunkSum env xs

private theorem wordVal_sliceWord_sum (env : Environment K) {N : ℕ} (off w : ℕ) (a : Word N) :
    wordVal env (sliceWord off w a) =
      ∑ i ∈ Finset.range w, (if h : off + i < N then ((a[off + i]'h).eval env).val else 0) * 2 ^ i := by
  rw [wordVal_eq_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi' : i < w := Finset.mem_range.mp hi
  simp only [sliceWord, hi', Vector.getElem?_eq_getElem, Option.getD_some, Vector.getElem_ofFn]
  split_ifs <;> simp [Expression.eval]

theorem weightedChunkSum_splitChunksAux (env : Environment K) {N : ℕ} (w : ℕ) (a : Word N) :
    ∀ (k off : ℕ),
      weightedChunkSum env (splitChunksAux w a k off) =
        ∑ i ∈ Finset.range (k * w),
          (if h : off + i < N then ((a[off + i]'h).eval env).val else 0) * 2 ^ i
  | 0, off => by simp [splitChunksAux, weightedChunkSum]
  | k + 1, off => by
    simp only [splitChunksAux, weightedChunkSum]
    rw [wordVal_sliceWord_sum, weightedChunkSum_splitChunksAux env w a k (off + w)]
    have hmul : (k + 1) * w = w + k * w := by ring
    rw [hmul, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    have hadd : off + (w + i) = off + w + i := by omega
    rw [hadd, pow_add]; ring

def numChunks (N w : ℕ) : ℕ := (N + w - 1) / w

def splitChunks {N : ℕ} (w : ℕ) (a : Word N) : List (Word w) :=
  splitChunksAux w a (numChunks N w) 0

theorem splitChunks_length {N : ℕ} (w : ℕ) (a : Word N) :
    (splitChunks w a).length = numChunks N w :=
  splitChunksAux_length w a (numChunks N w) 0

theorem affine_splitChunks {N : ℕ} (w : ℕ) {a : Word N} (ha : GF2Core.AffineW a) :
    ∀ x ∈ splitChunks w a, GF2Core.AffineW x :=
  affine_splitChunksAux w ha (numChunks N w) 0

theorem reads_splitChunks {m N : ℕ} (w : ℕ) {a : Word N} (ha : ReadsW m a) :
    ∀ x ∈ splitChunks w a, ReadsW m x :=
  reads_splitChunksAux w ha (numChunks N w) 0

theorem weightedChunkSum_splitChunks (env : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (a : Word N) :
    weightedChunkSum env (splitChunks w a) = wordVal env a := by
  unfold splitChunks
  rw [weightedChunkSum_splitChunksAux, wordVal_eq_sum]
  have hge : N ≤ numChunks N w * w := by
    unfold numChunks
    have h1 := Nat.div_add_mod (N + w - 1) w
    have h2 : (N + w - 1) % w < w := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at h1; omega
  have hsplit : numChunks N w * w = N + (numChunks N w * w - N) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ x ∈ Finset.range (numChunks N w * w - N),
      (if h : 0 + (N + x) < N then ((a[0 + (N + x)]'h).eval env).val else 0) * 2 ^ (N + x) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    simp
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro i hi
  have hi' : i < N := Finset.mem_range.mp hi
  simp [hi']

/-- Modulo `2^w - 1`, `weightedChunkSum` equals `listWordSum`. -/
theorem weightedChunkSum_mod_mers (env : Environment K) {w : ℕ} (hw : 1 ≤ w) :
    ∀ (xs : List (Word w)),
      (weightedChunkSum env xs : ℤ) ≡ listWordSum env xs [ZMOD (modVal .mers w : ℤ)]
  | [] => by simp [weightedChunkSum, listWordSum]
  | x :: xs => by
    simp only [weightedChunkSum, listWordSum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hih := weightedChunkSum_mod_mers env hw xs
    have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have h2w : (2 ^ w : ℤ) ≡ 1 [ZMOD (modVal .mers w : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow]]
      exact ⟨-1, by ring⟩
    have hmul : (2 ^ w : ℤ) * (weightedChunkSum env xs : ℤ) ≡ 1 * listWordSum env xs [ZMOD (modVal .mers w : ℤ)] :=
      h2w.mul hih
    rw [one_mul] at hmul
    exact hmul.add_left (wordVal env x : ℤ)

/-- Negate odd-indexed chunks via `notWord` for mod `2^w + 1` reduction. -/
def altNegChunks {w : ℕ} : Bool → List (Word w) → List (Word w)
  | _, [] => []
  | false, x :: xs => x :: altNegChunks true xs
  | true, x :: xs => notWord x :: altNegChunks false xs

theorem altNegChunks_length {w : ℕ} (neg : Bool) (xs : List (Word w)) :
    (altNegChunks neg xs).length = xs.length := by
  induction xs generalizing neg with
  | nil => cases neg <;> rfl
  | cons x xs ih => cases neg <;> simp [altNegChunks, ih]

theorem affine_altNegChunks {w : ℕ} (neg : Bool) {xs : List (Word w)}
    (hxs : ∀ x ∈ xs, GF2Core.AffineW x) :
    ∀ y ∈ altNegChunks neg xs, GF2Core.AffineW y := by
  induction xs generalizing neg with
  | nil => intro y hy; cases neg <;> cases hy
  | cons x xs ih =>
    cases neg <;> intro y hy <;> simp only [altNegChunks, List.mem_cons] at hy <;>
    rcases hy with rfl | hy
    · exact hxs _ (by simp)
    · exact ih true (fun z hz => hxs z (by simp [hz])) y hy
    · exact affine_notWord (hxs _ (by simp))
    · exact ih false (fun z hz => hxs z (by simp [hz])) y hy

theorem reads_altNegChunks {m w : ℕ} (neg : Bool) {xs : List (Word w)}
    (hxs : ∀ x ∈ xs, ReadsW m x) :
    ∀ y ∈ altNegChunks neg xs, ReadsW m y := by
  induction xs generalizing neg with
  | nil => intro y hy; cases neg <;> cases hy
  | cons x xs ih =>
    cases neg <;> intro y hy <;> simp only [altNegChunks, List.mem_cons] at hy <;>
    rcases hy with rfl | hy
    · exact hxs _ (by simp)
    · exact ih true (fun z hz => hxs z (by simp [hz])) y hy
    · exact reads_notWord (hxs _ (by simp))
    · exact ih false (fun z hz => hxs z (by simp [hz])) y hy

/-- Number of negated (odd-indexed) chunks in `altNegChunks neg xs`. -/
def altNegCount : Bool → ℕ → ℕ
  | _, 0 => 0
  | false, n + 1 => altNegCount true n
  | true, n + 1 => 1 + altNegCount false n

theorem listWordSum_altNegChunks_mod_ferm (env : Environment K) {w : ℕ} :
    ∀ (neg : Bool) (xs : List (Word w)),
      listWordSum env (altNegChunks neg xs) + 2 * (altNegCount neg xs.length : ℤ) ≡
        (if neg then -(weightedChunkSum env xs : ℤ) else (weightedChunkSum env xs : ℤ))
          [ZMOD (modVal .ferm w : ℤ)]
  | false, [] => by simp [altNegChunks, altNegCount, listWordSum, weightedChunkSum]
  | true, [] => by simp [altNegChunks, altNegCount, listWordSum, weightedChunkSum]
  | false, x :: xs => by
    simp only [altNegChunks, altNegCount, listWordSum, weightedChunkSum, List.length_cons,
      Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hih := listWordSum_altNegChunks_mod_ferm env true xs
    simp only [↓reduceIte] at hih
    have h2w : (2 ^ w : ℤ) ≡ -1 [ZMOD (modVal .ferm w : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
      exact ⟨-1, by ring⟩
    have hmul : (2 ^ w : ℤ) * (weightedChunkSum env xs : ℤ) ≡ -(weightedChunkSum env xs : ℤ)
        [ZMOD (modVal .ferm w : ℤ)] := by
      have := h2w.mul_right (weightedChunkSum env xs : ℤ)
      simpa using this
    have hcomb := (hih.trans hmul.symm).add_left (wordVal env x : ℤ)
    convert hcomb using 1; ring
  | true, x :: xs => by
    simp only [altNegChunks, altNegCount, listWordSum, weightedChunkSum, List.length_cons,
      ↓reduceIte, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hih := listWordSum_altNegChunks_mod_ferm env false xs
    simp only [Bool.false_eq_true, ↓reduceIte] at hih
    have hnot : (wordVal env (notWord x) : ℤ) + 2 ≡ -(wordVal env x : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      have hn := wordVal_notWord env x
      rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
      exact ⟨-1, by zify at hn; linarith⟩
    have h2w : -(2 ^ w : ℤ) ≡ 1 [ZMOD (modVal .ferm w : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
      exact ⟨1, by ring⟩
    have hmul : (weightedChunkSum env xs : ℤ) ≡ -(2 ^ w : ℤ) * (weightedChunkSum env xs : ℤ)
        [ZMOD (modVal .ferm w : ℤ)] := by
      have := h2w.symm.mul_right (weightedChunkSum env xs : ℤ)
      simpa using this
    have hcomb := hnot.add (hih.trans hmul)
    convert hcomb using 1 <;> ring

/-! ## 2. Zero-gate modular shifts: `shlTruncWord`, `rotlWord`, `negRotlWord` -/

/-- Shift left by `s` bits mod `2^w` (zeros shifted into low `s` bits). -/
def shlTruncWord {w : ℕ} (s : ℕ) (a : Word w) : Word w :=
  Vector.ofFn fun i : Fin w =>
    if h : i.val < s then (0 : Wire) else a[i.val - s]'(by omega)

theorem affine_shlTruncWord {w : ℕ} (s : ℕ) {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (shlTruncWord s a) := by
  intro i hi; simp only [shlTruncWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact affine_const 0
  · exact ha (i - s) (by omega)

theorem reads_shlTruncWord {m w : ℕ} (s : ℕ) {a : Word w} (ha : ReadsW m a) :
    ReadsW m (shlTruncWord s a) := by
  intro i hi; simp only [shlTruncWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact Reads.const m 0
  · exact ha (i - s) (by omega)

theorem wordVal_shlTruncWord_mod (env : Environment K) {w : ℕ} (s : ℕ) (hs : s ≤ w) (a : Word w) :
    (wordVal env (shlTruncWord s a) : ℤ) ≡ 2 ^ s * (wordVal env a : ℤ) [ZMOD (2 ^ w : ℤ)] := by
  have h1 : wordVal env (shlTruncWord s a) =
      2 ^ s * ∑ j ∈ Finset.range (w - s), ((a[j]?.getD 0).eval env).val * 2 ^ j := by
    rw [wordVal_eq_sum]
    have hw : w = s + (w - s) := by omega
    conv_lhs => arg 1; rw [hw]
    rw [Finset.sum_range_add]
    have hlo : ∑ x ∈ Finset.range s,
        (((shlTruncWord s a)[x]?.getD 0).eval env).val * 2 ^ x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hx' : x < s := Finset.mem_range.mp hx
      have hxw : x < w := by omega
      simp [shlTruncWord, hx', hxw, Expression.eval]
    rw [hlo, zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    have hj' : j < w - s := Finset.mem_range.mp hj
    have hns : ¬ (s + j < s) := by omega
    have hsjw : s + j < w := by omega
    have hjw : j < w := by omega
    simp only [shlTruncWord, Vector.getElem?_eq_getElem, hsjw, hjw, ↓reduceDIte, Option.getD_some,
      Vector.getElem_ofFn, hns, Nat.add_sub_cancel_left]
    rw [pow_add]; ring
  have h2 : wordVal env a =
      ∑ j ∈ Finset.range (w - s), ((a[j]?.getD 0).eval env).val * 2 ^ j +
      2 ^ (w - s) * ∑ j ∈ Finset.range s, ((a[(w - s) + j]?.getD 0).eval env).val * 2 ^ j := by
    rw [wordVal_eq_sum]
    have hw : w = (w - s) + s := by omega
    conv_lhs => arg 1; rw [hw]
    rw [Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
  have hpow : 2 ^ s * 2 ^ (w - s) = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le hs]
  rw [Int.modEq_iff_dvd]
  refine ⟨((∑ j ∈ Finset.range s, ((a[(w - s) + j]?.getD 0).eval env).val * 2 ^ j : ℕ) : ℤ), ?_⟩
  have hmul : 2 ^ s * wordVal env a = wordVal env (shlTruncWord s a) +
      2 ^ w * ∑ j ∈ Finset.range s, ((a[(w - s) + j]?.getD 0).eval env).val * 2 ^ j := by
    rw [h1, h2, mul_add, ← mul_assoc, hpow]
  have hz : (2 ^ s : ℤ) * (wordVal env a : ℤ) = (wordVal env (shlTruncWord s a) : ℤ) +
      (2 ^ w : ℤ) * ((∑ j ∈ Finset.range s, ((a[(w - s) + j]?.getD 0).eval env).val * 2 ^ j : ℕ) : ℤ) := by
    exact_mod_cast hmul
  linarith

/-- Rotate left by `s < w` bits mod `2^w - 1`. -/
def rotlWord {w : ℕ} (s : ℕ) (hs : s < w) (a : Word w) : Word w :=
  Vector.ofFn fun i : Fin w =>
    if h : i.val < s then a[w - s + i.val]'(by omega) else a[i.val - s]'(by omega)

theorem affine_rotlWord {w : ℕ} (s : ℕ) (hs : s < w) {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (rotlWord s hs a) := by
  intro i hi; simp only [rotlWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact ha (w - s + i) (by omega)
  · exact ha (i - s) (by omega)

theorem reads_rotlWord {m w : ℕ} (s : ℕ) (hs : s < w) {a : Word w} (ha : ReadsW m a) :
    ReadsW m (rotlWord s hs a) := by
  intro i hi; simp only [rotlWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact ha (w - s + i) (by omega)
  · exact ha (i - s) (by omega)

theorem wordVal_rotlWord_mod (env : Environment K) {w : ℕ} (s : ℕ) (hs : s < w) (a : Word w) :
    (wordVal env (rotlWord s hs a) : ℤ) ≡ 2 ^ s * (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  set S1 : ℕ := ∑ j ∈ Finset.range s, ((a[(w - s) + j]?.getD 0).eval env).val * 2 ^ j
  set S2 : ℕ := ∑ j ∈ Finset.range (w - s), ((a[j]?.getD 0).eval env).val * 2 ^ j
  have h1 : wordVal env (rotlWord s hs a) = S1 + 2 ^ s * S2 := by
    rw [wordVal_eq_sum]
    have hw : w = s + (w - s) := by omega
    conv_lhs => arg 1; rw [hw]
    rw [Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl; intro j hj
      have hj' : j < s := Finset.mem_range.mp hj
      have hjw : j < w := by omega
      have hwsj : w - s + j < w := by omega
      simp [rotlWord, hj', hjw, hwsj]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j < w - s := Finset.mem_range.mp hj
      have hns : ¬ (s + j < s) := by omega
      have hsjw : s + j < w := by omega
      have hjw : j < w := by omega
      simp only [rotlWord, Vector.getElem?_eq_getElem, hsjw, hjw, ↓reduceDIte, Option.getD_some,
        Vector.getElem_ofFn, hns, Nat.add_sub_cancel_left]
      rw [pow_add]; ring
  have h2 : wordVal env a = S2 + 2 ^ (w - s) * S1 := by
    rw [wordVal_eq_sum]
    have hw : w = (w - s) + s := by omega
    conv_lhs => arg 1; rw [hw]
    rw [Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
  have hpow : 2 ^ s * 2 ^ (w - s) = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have h1le : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  rw [Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, h1le]]
  refine ⟨(S1 : ℤ), ?_⟩
  have hz1 : (wordVal env (rotlWord s hs a) : ℤ) = (S1 : ℤ) + (2 ^ s : ℤ) * (S2 : ℤ) := by exact_mod_cast h1
  have hz2 : (wordVal env a : ℤ) = (S2 : ℤ) + (2 ^ (w - s) : ℤ) * (S1 : ℤ) := by exact_mod_cast h2
  have hzp : (2 ^ s : ℤ) * (2 ^ (w - s) : ℤ) = (2 ^ w : ℤ) := by exact_mod_cast hpow
  rw [hz1, hz2, mul_add, ← mul_assoc, hzp]; ring

/-- Negacyclic rotate left by `s < w` bits mod `2^w + 1`:
    `wordVal (negRotlWord s hs a) ≡ 2^s * wordVal a + (2^s - 1) [ZMOD (2^w + 1)]`. -/
def negRotlWord {w : ℕ} (s : ℕ) (hs : s < w) (a : Word w) : Word w :=
  Vector.ofFn fun i : Fin w =>
    if h : i.val < s then (1 : Wire) + a[w - s + i.val]'(by omega) else a[i.val - s]'(by omega)

theorem affine_negRotlWord {w : ℕ} (s : ℕ) (hs : s < w) {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (negRotlWord s hs a) := by
  intro i hi; simp only [negRotlWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact affine_add (affine_const 1) (ha (w - s + i) (by omega))
  · exact ha (i - s) (by omega)

theorem reads_negRotlWord {m w : ℕ} (s : ℕ) (hs : s < w) {a : Word w} (ha : ReadsW m a) :
    ReadsW m (negRotlWord s hs a) := by
  intro i hi; simp only [negRotlWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact Reads.add (Reads.const m 1) (ha (w - s + i) (by omega))
  · exact ha (i - s) (by omega)

theorem wordVal_negRotlWord_mod (env : Environment K) {w : ℕ} (s : ℕ) (hs : s < w) (a : Word w) :
    (wordVal env (negRotlWord s hs a) : ℤ) ≡
      2 ^ s * (wordVal env a : ℤ) + ((2 ^ s : ℤ) - 1) [ZMOD (modVal .ferm w : ℤ)] := by
  have hgeom : ∀ n, ∑ j ∈ Finset.range n, (2 ^ j : ℤ) = (2 ^ n : ℤ) - 1 := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  set S1 : ℤ := ∑ j ∈ Finset.range s, (((a[(w - s) + j]?.getD 0).eval env).val : ℤ) * 2 ^ j
  set S2 : ℤ := ∑ j ∈ Finset.range (w - s), (((a[j]?.getD 0).eval env).val : ℤ) * 2 ^ j
  have hlo_id : ∑ j ∈ Finset.range s, ((1 - ((a[(w - s) + j]?.getD 0).eval env).val : ℕ) : ℤ) * 2 ^ j =
      ((2 ^ s : ℤ) - 1) - S1 := by
    rw [← hgeom s, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hle : ((a[(w - s) + j]?.getD 0).eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
    rw [Nat.cast_sub hle, Nat.cast_one]; ring
  have h1 : (wordVal env (negRotlWord s hs a) : ℤ) = (((2 ^ s : ℤ) - 1) - S1) + 2 ^ s * S2 := by
    rw [← hlo_id, wordVal_eq_sum]
    have hw : w = s + (w - s) := by omega
    conv_lhs => arg 1; arg 1; rw [hw]
    rw [Finset.sum_range_add]
    push_cast
    congr 1
    · apply Finset.sum_congr rfl; intro j hj
      have hj' : j < s := Finset.mem_range.mp hj
      have hjw : j < w := by omega
      have hwsj : w - s + j < w := by omega
      simp [negRotlWord, hj', hjw, hwsj, Expression.eval, f2_not_val]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j < w - s := Finset.mem_range.mp hj
      have hns : ¬ (s + j < s) := by omega
      have hsjw : s + j < w := by omega
      have hjw : j < w := by omega
      simp only [negRotlWord, Vector.getElem?_eq_getElem, hsjw, hjw, ↓reduceDIte, Option.getD_some,
        Vector.getElem_ofFn, hns, Nat.add_sub_cancel_left]
      rw [pow_add]; ring
  have h2 : (wordVal env a : ℤ) = S2 + 2 ^ (w - s) * S1 := by
    rw [wordVal_eq_sum]
    have hw : w = (w - s) + s := by omega
    conv_lhs => arg 1; arg 1; rw [hw]
    rw [Finset.sum_range_add]
    push_cast; congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
  have hpow : (2 ^ s : ℤ) * (2 ^ (w - s) : ℤ) = (2 ^ w : ℤ) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
  refine ⟨S1, ?_⟩
  rw [h1, h2, mul_add, ← mul_assoc, hpow]; ring

/-! ## 3. Biased constant-row padding and `assertZeroModRows` -/

/-- Constant correction rows (length 1 or 2) so that adding them to a `wallaceMod k` input
    cancels an integer bias `bias` (and any CSA bias added by `wallaceMod`). -/
def biasPadRows (k : ModKind) (w : ℕ) (numRows : ℕ) (bias : ℤ) : List (Word w) :=
  let m : ℤ := modVal k w
  match k with
  | .pow2 =>
    let r := ((-bias) % m + m) % m
    if r = 0 then [] else [constWord w r.toNat]
  | .mers =>
    let r := ((-bias) % m + m) % m
    if r = 0 then [] else [constWord w r.toNat]
  | .ferm =>
    -- Adding 1 row to `numRows` gives `numRows + 1` total rows, whose Wallace CSA bias is
    -- `(numRows + 1 - 2) = numRows - 1`, PLUS `assertZeroFermatPair` adds `+1`!
    -- Total bias with 1 pad row = `bias + (numRows - 1) + 1` (assuming `numRows ≥ 1`).
    -- We compute `r1 = (-(bias + ((numRows + 1 - 2 : ℕ) : ℤ) + 1)) mod (2^w + 1)`.
    -- If `r1 < 2^w`, `[constWord w r1]` works; if `r1 = 2^w`, `[constWord w (2^(w-1)), constWord w (2^(w-1) - 1)]`
    -- adds 1 more CSA step (total `numRows` steps if `numRows ≥ 1`) so sum + 1 = `2^w`!
    let b1 : ℤ := bias + (((numRows + 1) - 2 : ℕ) : ℤ) + 1
    let r1 : ℤ := ((-b1) % m + m) % m
    if r1 < (2 ^ w : ℤ) then
      [constWord w r1.toNat]
    else
      -- `r1 = 2^w`, and `numRows ≥ 1` ensures `(numRows + 2) - 2 = ((numRows + 1) - 2) + 1`
      -- when `numRows ≥ 1`; if `numRows = 0`, we handle directly with `[constWord w (2^(w-1)), constWord w (2^(w-1))]`.
      if numRows = 0 then
        [constWord w (2 ^ (w - 1)), constWord w (2 ^ (w - 1))]
      else
        [constWord w (2 ^ (w - 1)), constWord w (2 ^ (w - 1) - 1)]

theorem affine_biasPadRows (k : ModKind) (w numRows : ℕ) (bias : ℤ) :
    ∀ x ∈ biasPadRows k w numRows bias, GF2Core.AffineW x := by
  unfold biasPadRows
  cases k <;> simp only [] <;> split_ifs <;> intro x hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> exact affine_constWord _ _

theorem reads_biasPadRows (k : ModKind) (m w numRows : ℕ) (bias : ℤ) :
    ∀ x ∈ biasPadRows k w numRows bias, ReadsW m x := by
  unfold biasPadRows
  cases k <;> simp only [] <;> split_ifs <;> intro x hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> exact ReadsW.constWord _ _ _

private theorem mod_pos_range {a m : ℤ} (hm : 0 < m) :
    0 ≤ (a % m + m) % m ∧ (a % m + m) % m < m ∧ (a % m + m) % m ≡ a [ZMOD m] := by
  have h1 : 0 ≤ (a % m + m) % m := Int.emod_nonneg _ (ne_of_gt hm)
  have h2 : (a % m + m) % m < m := Int.emod_lt_of_pos _ hm
  have h3 : (a % m + m) % m ≡ a [ZMOD m] := by
    rw [Int.ModEq, Int.emod_emod_of_dvd _ dvd_rfl]
    simp
  exact ⟨h1, h2, h3⟩

private theorem wordVal_constWord_lt (env : Environment K) {w v : ℕ} (hv : v < 2 ^ w) :
    wordVal env (constWord w v) = v := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt hv]

theorem biasPadRows_spec (k : ModKind) (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) :
    listWordSum env (biasPadRows k w rows.length bias) +
      ((((rows.length + (biasPadRows k w rows.length bias).length) - 2) * csaBias k : ℕ) : ℤ) +
      (if k = .ferm then 1 else 0) ≡ -bias [ZMOD (modVal k w : ℤ)] := by
  have hm : (0 : ℤ) < (modVal k w : ℤ) := by exact_mod_cast modVal_pos k hw
  cases k with
  | pow2 =>
    simp only [biasPadRows, csaBias, mul_zero, Nat.cast_zero, add_zero, reduceCtorEq, ↓reduceIte]
    have ⟨h0, hlt, hmod⟩ := mod_pos_range (a := -bias) hm
    split_ifs with hr0
    · simp only [listWordSum]
      rw [← hr0]; exact hmod
    · simp only [listWordSum, add_zero]
      have hlt' : (((-bias) % (modVal .pow2 w : ℤ) + (modVal .pow2 w : ℤ)) % (modVal .pow2 w : ℤ)).toNat < 2 ^ w := by
        simp only [modVal] at hlt ⊢; omega
      rw [wordVal_constWord_lt env hlt']
      have heq : (((((-bias) % (modVal .pow2 w : ℤ) + (modVal .pow2 w : ℤ)) % (modVal .pow2 w : ℤ)).toNat : ℤ)) =
          ((-bias) % (modVal .pow2 w : ℤ) + (modVal .pow2 w : ℤ)) % (modVal .pow2 w : ℤ) :=
        Int.toNat_of_nonneg h0
      rw [heq]; exact hmod
  | mers =>
    simp only [biasPadRows, csaBias, mul_zero, Nat.cast_zero, add_zero, reduceCtorEq, ↓reduceIte]
    have ⟨h0, hlt, hmod⟩ := mod_pos_range (a := -bias) hm
    split_ifs with hr0
    · simp only [listWordSum]
      rw [← hr0]; exact hmod
    · simp only [listWordSum, add_zero]
      have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      have hlt' : (((-bias) % (modVal .mers w : ℤ) + (modVal .mers w : ℤ)) % (modVal .mers w : ℤ)).toNat < 2 ^ w := by
        have hlt2 : ((-bias) % (modVal .mers w : ℤ) + (modVal .mers w : ℤ)) % (modVal .mers w : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
          have hmle : (modVal .mers w : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.sub_le (2 ^ w) 1
          omega
        omega
      rw [wordVal_constWord_lt env hlt']
      have heq : (((((-bias) % (modVal .mers w : ℤ) + (modVal .mers w : ℤ)) % (modVal .mers w : ℤ)).toNat : ℤ)) =
          ((-bias) % (modVal .mers w : ℤ) + (modVal .mers w : ℤ)) % (modVal .mers w : ℤ) :=
        Int.toNat_of_nonneg h0
      rw [heq]; exact hmod
  | ferm =>
    simp only [biasPadRows, csaBias, mul_one, ↓reduceIte]
    set m : ℤ := (modVal .ferm w : ℤ)
    set b1 : ℤ := bias + (((rows.length + 1) - 2 : ℕ) : ℤ) + 1
    set r1 : ℤ := ((-b1) % m + m) % m
    have ⟨h0, hlt, hmod⟩ := mod_pos_range (a := -b1) hm
    change 0 ≤ r1 at h0; change r1 < m at hlt; change r1 ≡ -b1 [ZMOD m] at hmod
    have hm_eq : m = (2 ^ w : ℤ) + 1 := by simp [m, modVal]
    have hpow2 : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
      have hp : 2 ^ w = 2 ^ (w - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hw]
      omega
    have hpow_half : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    split_ifs with hlt2 h0len
    · simp only [listWordSum, List.length_cons, List.length_nil, add_zero]
      have hlt' : r1.toNat < 2 ^ w := by
        have : r1 < ((2 ^ w : ℕ) : ℤ) := by push_cast; exact hlt2
        omega
      rw [wordVal_constWord_lt env hlt', Int.toNat_of_nonneg h0]
      have h1 := hmod.add_right ((((rows.length + 1) - 2 : ℕ) : ℤ) + 1)
      convert h1 using 1
      · simp only [zero_add]; ring
      · dsimp only [b1]; ring
    · have hr1_eq : r1 = (2 ^ w : ℤ) := by omega
      simp only [h0len, listWordSum, List.length_cons, List.length_nil, add_zero, zero_add]
      rw [wordVal_constWord_lt env hpow_half]
      have h1 := hmod.add_right ((((0 + 1) - 2 : ℕ) : ℤ) + 1)
      rw [hr1_eq] at h1
      have hpz : (2 ^ (w - 1) : ℤ) + (2 ^ (w - 1) : ℤ) = (2 ^ w : ℤ) := by exact_mod_cast hpow2
      convert h1 using 1
      · push_cast; linarith
      · dsimp only [b1]; rw [h0len]; ring
    · have hr1_eq : r1 = (2 ^ w : ℤ) := by omega
      simp only [listWordSum, List.length_cons, List.length_nil, add_zero]
      have hpow_half1 : 2 ^ (w - 1) - 1 < 2 ^ w := by omega
      have h1le : 1 ≤ 2 ^ (w - 1) := Nat.one_le_pow _ 2 (by decide)
      have hlen_step : (rows.length + 2) - 2 = ((rows.length + 1) - 2) + 1 := by omega
      rw [wordVal_constWord_lt env hpow_half, wordVal_constWord_lt env hpow_half1, hlen_step]
      have h1 := hmod.add_right ((((rows.length + 1) - 2 : ℕ) : ℤ) + 1)
      rw [hr1_eq] at h1
      have hpz : (2 ^ (w - 1) : ℤ) + (2 ^ (w - 1) : ℤ) = (2 ^ w : ℤ) := by exact_mod_cast hpow2
      convert h1 using 1
      · zify [h1le]; linarith
      · simp only [b1]; ring

/-- Index of the least-significant `0` bit of `t` within `[0, k)`. -/
def firstZeroBit : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, t => if t % 2 = 1 then 1 + firstZeroBit k (t / 2) else 0

theorem firstZeroBit_lt : ∀ {k t : ℕ}, t < 2 ^ k - 1 → firstZeroBit k t < k
  | 0, t, ht => by simp at ht
  | k + 1, t, ht => by
    unfold firstZeroBit
    split_ifs with hmod
    · have ht' : t / 2 < 2 ^ k - 1 := by
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      have hrec := firstZeroBit_lt ht'
      omega
    · omega

theorem firstZeroBit_spec : ∀ (k t : ℕ),
    (∀ i < firstZeroBit k t, t.testBit i = true) ∧
    (firstZeroBit k t < k → t.testBit (firstZeroBit k t) = false)
  | 0, _ => ⟨fun i hi => by simp [firstZeroBit] at hi, fun h => by simp [firstZeroBit] at h⟩
  | k + 1, t => by
    unfold firstZeroBit
    split_ifs with hmod
    · obtain ⟨ih1, ih2⟩ := firstZeroBit_spec k (t / 2)
      refine ⟨fun i hi => ?_, fun hlt => ?_⟩
      · cases i with
        | zero => simp [Nat.testBit, Nat.shiftRight_zero, hmod]
        | succ i' =>
          have hi' : i' < firstZeroBit k (t / 2) := by omega
          simpa [Nat.testBit_succ] using ih1 i' hi'
      · have hlt' : firstZeroBit k (t / 2) < k := by omega
        rw [Nat.add_comm, Nat.testBit_succ]
        exact ih2 hlt'
    · refine ⟨fun i hi => by omega, fun _ => ?_⟩
      simp [Nat.testBit, Nat.shiftRight_zero, show t % 2 = 0 by omega]

/-- `w`-bit word representing `t + cout` where `z = firstZeroBit w t < w`. -/
def targetPlusCarryWord (w t z : ℕ) (cout : Wire) : Word w :=
  Vector.ofFn fun i : Fin w =>
    if i.val < z then (1 : Wire) + cout
    else if i.val = z then cout
    else if t.testBit i.val then (1 : Wire) else (0 : Wire)

theorem affine_targetPlusCarryWord (w t z : ℕ) {cout : Wire} (hc : Affine cout) :
    GF2Core.AffineW (targetPlusCarryWord w t z cout) := by
  intro i hi; simp only [targetPlusCarryWord, Vector.getElem_ofFn]
  split_ifs
  · exact affine_add (affine_const 1) hc
  · exact hc
  · exact affine_const 1
  · exact affine_const 0

theorem reads_targetPlusCarryWord (m w t z : ℕ) {cout : Wire} (hc : Reads m cout) :
    ReadsW m (targetPlusCarryWord w t z cout) := by
  intro i hi; simp only [targetPlusCarryWord, Vector.getElem_ofFn]
  split_ifs
  · exact Reads.add (Reads.const m 1) hc
  · exact hc
  · exact Reads.const m 1
  · exact Reads.const m 0

private theorem nat_eq_sum_testBit (t w : ℕ) (ht : t < 2 ^ w) :
    t = ∑ i ∈ Finset.range w, (if t.testBit i then 1 else 0) * 2 ^ i := by
  induction w generalizing t with
  | zero => simp at ht; simp [ht]
  | succ k ih =>
    have hdiv : t / 2 < 2 ^ k := by rw [pow_succ, mul_comm] at ht; omega
    have hih := ih (t / 2) hdiv
    rw [Finset.sum_range_succ']
    have h0 : (if t.testBit 0 then 1 else 0) * 2 ^ 0 = t % 2 := by
      simp [Nat.testBit, Nat.shiftRight_zero]
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h]
    have hrest : ∑ x ∈ Finset.range k, (if t.testBit (x + 1) then 1 else 0) * 2 ^ (x + 1) =
        2 * ∑ x ∈ Finset.range k, (if (t / 2).testBit x then 1 else 0) * 2 ^ x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Nat.testBit_succ, pow_succ]; ring
    rw [h0, hrest, ← hih]; omega

theorem wordVal_targetPlusCarryWord (env : Environment K) {w t : ℕ}
    (ht : t < 2 ^ w - 1) (cout : Wire) :
    wordVal env (targetPlusCarryWord w t (firstZeroBit w t) cout) = t + (cout.eval env).val := by
  set z := firstZeroBit w t
  have hz_lt : z < w := firstZeroBit_lt ht
  have ⟨hz_lo, hz_eq⟩ := firstZeroBit_spec w t
  have hz_eq' : t.testBit z = false := hz_eq hz_lt
  have ht_lt : t < 2 ^ w := by omega
  have htsum := nat_eq_sum_testBit t w ht_lt
  have h1v : (1 : K).val = 1 := rfl
  have h0v : (0 : K).val = 0 := rfl
  rw [wordVal_eq_sum]
  rcases f2_cases (cout.eval env) with hc | hc
  · have hc0 : (cout.eval env).val = 0 := by rw [hc]; rfl
    rw [hc0, add_zero]
    conv_rhs => rw [htsum]
    apply Finset.sum_congr rfl; intro i hi
    have hiw : i < w := Finset.mem_range.mp hi
    simp only [targetPlusCarryWord, Vector.getElem?_eq_getElem, hiw, Option.getD_some,
      Vector.getElem_ofFn]
    by_cases hlt : i < z
    · rw [if_pos hlt, if_pos (hz_lo i hlt)]
      have he : ((1 : Wire) + cout).eval env = 1 := by simp [Expression.eval, hc]
      rw [he, h1v]
    · rw [if_neg hlt]
      by_cases heq : i = z
      · rw [if_pos heq, heq, hz_eq', hc, h0v]; simp
      · rw [if_neg heq]
        by_cases hbit : t.testBit i = true
        · simp [hbit, Expression.eval, h1v]
        · simp [hbit, Expression.eval, h0v]
  · have hc1 : (cout.eval env).val = 1 := by rw [hc]; rfl
    rw [hc1]
    have hsplit : ∀ f : ℕ → ℕ,
        ∑ i ∈ Finset.range w, f i =
          (∑ i ∈ Finset.range z, f i) + f z +
          ∑ i ∈ Finset.range (w - (z + 1)), f (z + 1 + i) := by
      intro f
      have hw : w = (z + 1) + (w - (z + 1)) := by omega
      conv_lhs => arg 1; rw [hw]
      rw [Finset.sum_range_add, Finset.sum_range_succ, add_assoc]
    have hL : ∑ i ∈ Finset.range w, (((targetPlusCarryWord w t z cout)[i]?.getD 0).eval env).val * 2 ^ i =
        2 ^ z + ∑ i ∈ Finset.range (w - (z + 1)), (if t.testBit (z + 1 + i) then 1 else 0) * 2 ^ (z + 1 + i) := by
      rw [hsplit]
      have h1 : ∑ i ∈ Finset.range z, (((targetPlusCarryWord w t z cout)[i]?.getD 0).eval env).val * 2 ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hiz : i < z := Finset.mem_range.mp hi
        have hiw : i < w := by omega
        have he : ((1 : Wire) + cout).eval env = 0 := by
          simp only [Expression.eval, hc]
          decide
        simp [targetPlusCarryWord, hiw, hiz, he]
      have h2 : (((targetPlusCarryWord w t z cout)[z]?.getD 0).eval env).val * 2 ^ z = 2 ^ z := by
        have hnz : ¬ (z < z) := Nat.lt_irrefl z
        simp only [targetPlusCarryWord, Vector.getElem?_eq_getElem, hz_lt, Option.getD_some,
          Vector.getElem_ofFn, hnz, ↓reduceIte, hc, h1v, one_mul]
      have h3 : ∑ i ∈ Finset.range (w - (z + 1)),
            (((targetPlusCarryWord w t z cout)[z + 1 + i]?.getD 0).eval env).val * 2 ^ (z + 1 + i) =
          ∑ i ∈ Finset.range (w - (z + 1)), (if t.testBit (z + 1 + i) then 1 else 0) * 2 ^ (z + 1 + i) := by
        apply Finset.sum_congr rfl; intro i hi
        have hiw : z + 1 + i < w := by have := Finset.mem_range.mp hi; omega
        have hn1 : ¬ (z + 1 + i < z) := by omega
        have hn2 : z + 1 + i ≠ z := by omega
        simp only [targetPlusCarryWord, Vector.getElem?_eq_getElem, hiw, Option.getD_some,
          Vector.getElem_ofFn, hn1, ↓reduceIte, hn2]
        by_cases hbit : t.testBit (z + 1 + i) = true
        · simp [hbit, Expression.eval, h1v]
        · simp [hbit, Expression.eval, h0v]
      rw [h1, h2, h3, zero_add]
    have hR : t = (2 ^ z - 1) +
        ∑ i ∈ Finset.range (w - (z + 1)), (if t.testBit (z + 1 + i) then 1 else 0) * 2 ^ (z + 1 + i) := by
      conv_lhs => rw [htsum, hsplit]
      have h1 : ∑ i ∈ Finset.range z, (if t.testBit i then 1 else 0) * 2 ^ i = 2 ^ z - 1 := by
        have hpow : ∀ n, ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
          intro n; induction n with
          | zero => simp
          | succ k ih =>
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            rw [Finset.sum_range_succ, ih, pow_succ]; omega
        calc ∑ i ∈ Finset.range z, (if t.testBit i then 1 else 0) * 2 ^ i
            = ∑ i ∈ Finset.range z, 2 ^ i := by
              apply Finset.sum_congr rfl; intro i hi
              simp [hz_lo i (Finset.mem_range.mp hi)]
          _ = 2 ^ z - 1 := hpow z
      have h2 : (if t.testBit z then 1 else 0) * 2 ^ z = 0 := by simp [hz_eq']
      rw [h1, h2, add_zero]
    have h1le : 1 ≤ 2 ^ z := Nat.one_le_pow z 2 (by decide)
    omega

/-- For s + c + z = t + (2^w + 1) q, the low bits determine q. -/
def fermQuot {w : ℕ} (s c : Word w) (z : Wire) (t : ℕ) : Wire :=
  lowWire s + lowWire c + z + (.const (t : K) : Wire)

private theorem affine_fermQuot {w : ℕ} {s c : Word w} {z : Wire} (t : ℕ)
    (hs : GF2Core.AffineW s) (hc : GF2Core.AffineW c) (hz : Affine z) :
    Affine (fermQuot s c z t) :=
  affine_add (affine_add (affine_add (affine_lowWire hs) (affine_lowWire hc)) hz) (affine_const _)

private theorem fermQuot_eval (E : Environment K) {w : ℕ} (s c : Word w) (z : Wire) (t : ℕ) :
    (fermQuot s c z t).eval E =
    (↑(wordVal E s + wordVal E c + (z.eval E).val : ℕ) : K) + t := by
  simp only [fermQuot, Expression.eval, lowWire_eval, Nat.cast_add, ZMod.natCast_zmod_val]

private theorem fermQuot_identity {A w t : ℕ} {q : K} (hw : 1 ≤ w) (ht : t ≤ 2 ^ w)
    (ha : A ≤ 2 * 2 ^ w) (hq : q = (A : K) + t)
    (hdvd : (modVal .ferm w : ℤ) ∣ ((A : ℤ) - t)) :
    A = t + (2 ^ w + 1) * q.val := by
  have h := bitQuotient (M := 2 ^ w + 1) (A := A) (t := t) (by omega) (by omega) hdvd
  rw [hq]
  rcases h with h | h
  · rw [h, f2_add_self, ZMod.val_zero, mul_zero, add_zero]
  · rw [h, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        show (2 : K) = 0 by decide, zero_pow (by omega : w ≠ 0), zero_add,
        add_comm _ (1 : K), add_twice_cancel, show (1 : K).val = 1 by decide, mul_one]

private theorem ferm_boundary (E : Environment K) {w t : ℕ}
    (ht : t ≤ 2 ^ w) :
    wordVal E (constWord w t) + 2 ^ w * ((if t = 2 ^ w then 1 else 0 : Wire).eval E).val = t := by
  rw [wordVal_constWord]
  split
  · rename_i h
    rw [h, Nat.mod_self, show ((1 : Wire).eval E).val = 1 by rfl, mul_one, zero_add]
  · rw [Nat.mod_eq_of_lt (by omega), show ((0 : Wire).eval E).val = 0 by rfl, mul_zero, add_zero]

def assertTargetFermPair1Bit {w : ℕ} (s c : Word w) (b0 : Wire) (t : ℕ) : Circuit K Unit :=
  if t < 2 ^ w - 1 then
    let q := fermQuot s c b0 t
    reverseRows s c (targetPlusCarryWord w t (firstZeroBit w t) q) q
  else reverseAdd s c (constWord w t) b0 (if t = 2 ^ w then 1 else 0)

def assertTargetFermPairCost (w t : ℕ) : Count :=
  if t < 2 ^ w - 1 then ⟨0, w⟩ else ⟨0, w + 1⟩

theorem assertTargetFermPair1Bit_cost {w : ℕ} (s c : Word w) (b0 : Wire)
    (t : ℕ) (_ht : t ≤ 2 ^ w) :
    CostIs (assertTargetFermPair1Bit s c b0 t) (assertTargetFermPairCost w t) := by
  unfold assertTargetFermPair1Bit assertTargetFermPairCost
  split
  · exact reverseRows_cost _ _ _ _
  · exact reverseAdd_cost _ _ _ _ _

theorem assertTargetFermPair1Bit_elab {w : ℕ} (s c : Word w) (b0 : Wire) (t : ℕ) :
    ElabSpec (assertTargetFermPair1Bit s c b0 t) 0 := by
  unfold assertTargetFermPair1Bit
  split
  · exact reverseRows_elab _ _ _ _
  · exact reverseAdd_elab _ _ _ _ _

theorem assertTargetFermPair1Bit_checked {aff : Prop} {w : ℕ} (s c : Word w) (b0 : Wire) (t : ℕ)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c) (hb0 : aff → Affine b0) :
    Checked aff (assertTargetFermPair1Bit s c b0 t) (fun _ => True) := by
  unfold assertTargetFermPair1Bit
  split
  · have hq := fun h => affine_fermQuot t (hs h) (hc h) (hb0 h)
    exact reverseRows_checked _ _ _ _ hs hc
      (fun h => affine_targetPlusCarryWord _ _ _ (hq h)) hq
  · exact reverseAdd_checked _ _ _ _ _ hs hc (fun _ => affine_constWord w t) hb0 fun _ => by
      split <;> exact affine_const _

theorem assertTargetFermPair1Bit_safe {w n : ℕ} (s c : Word w) (b0 : Wire) (t : ℕ)
    (_hs : ReadsW n s) (_hc : ReadsW n c) (_hb0 : Reads n b0) :
    Safe n (assertTargetFermPair1Bit s c b0 t) (fun _ _ => True) := by
  unfold assertTargetFermPair1Bit
  split
  · exact reverseRows_safe _ _ _ _ _
  · exact reverseAdd_safe _ _ _ _ _ _

theorem assertTargetFermPair1Bit_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (s c : Word w) (b0 : Wire) (t : ℕ) (ht : t ≤ 2 ^ w) :
    soundJudge env (assertTargetFermPair1Bit s c b0 t) (fun _ =>
      (modVal .ferm w : ℤ) ∣ ((wordVal env s : ℤ) + (wordVal env c : ℤ) +
        ((b0.eval env).val : ℤ) - (t : ℤ))) := by
  unfold assertTargetFermPair1Bit
  split
  · rename_i hlo
    let q := fermQuot s c b0 t
    let d := targetPlusCarryWord w t (firstZeroBit w t) q
    refine soundJudge.weaken (reverseRows_sound env s c d q) fun _ hr => ?_
    have hd : wordVal env d = t + (q.eval env).val := wordVal_targetPlusCarryWord env hlo q
    have hc : (revCarry s c d q).eval env = b0.eval env := by
      rw [revCarry_eval env hw, hd, Nat.cast_add, ZMod.natCast_zmod_val]
      unfold q
      rw [fermQuot_eval, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val]
      generalize (wordVal env s : K) + (wordVal env c : K) = x
      generalize b0.eval env = y
      generalize (t : K) = z
      calc
        _ = (x + x) + (z + z) + y := by ring
        _ = y := by rw [f2_add_self, f2_add_self, zero_add, zero_add]
    rw [hc, hd] at hr
    refine ⟨(q.eval env).val, ?_⟩
    simp only [modVal, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    zify at hr
    linarith only [hr]
  · refine soundJudge.weaken (reverseAdd_sound env s c (constWord w t) b0
      (if t = 2 ^ w then 1 else 0)) fun _ hr => ?_
    rw [ferm_boundary env ht] at hr
    zify at hr
    rw [hr, sub_self]
    exact dvd_zero _

theorem assertTargetFermPair1Bit_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (s c : Word w) (b0 : Wire) (t : ℕ) (ht : t ≤ 2 ^ w)
    (hdvd : (modVal .ferm w : ℤ) ∣ ((wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) +
      ((b0.eval env.toEnvironment).val : ℤ) - (t : ℤ))) :
    completeJudge env (assertTargetFermPair1Bit s c b0 t) (fun _ => True) := by
  let E := env.toEnvironment
  let A := wordVal E s + wordVal E c + (b0.eval E).val
  have ha : A < 2 * 2 ^ w := by
    unfold A
    have := wordVal_lt E s
    have := wordVal_lt E c
    have := f2_val_lt (b0.eval E)
    omega
  unfold assertTargetFermPair1Bit
  split
  · rename_i hlo
    let q := fermQuot s c b0 t
    let d := targetPlusCarryWord w t (firstZeroBit w t) q
    have he := fermQuot_identity hw ht ha.le (fermQuot_eval E s c b0 t)
      (by unfold A; rw [Nat.cast_add, Nat.cast_add]; exact hdvd)
    refine completeJudge.weaken (reverseRows_complete env s c d b0 q ?_) fun _ _ => trivial
    change A = wordVal E d + 2 ^ w * (q.eval E).val
    rw [show wordVal E d = t + (q.eval E).val from wordVal_targetPlusCarryWord E hlo q]
    change A = t + (2 ^ w + 1) * (q.eval E).val at he
    linarith only [he]
  · have hh := bitQuotient (M := 2 ^ w + 1) (A := A) (t := t) (by omega) (by omega)
      (by unfold A; rw [Nat.cast_add, Nat.cast_add]; exact hdvd)
    refine reverseAdd_complete env s c (constWord w t) b0 (if t = 2 ^ w then 1 else 0) ?_
    rw [ferm_boundary _ ht]
    change A = t
    omega

def assertTargetFermPair {w : ℕ} (s c : Word w) (t : ℕ) : Circuit K Unit :=
  assertTargetFermPair1Bit s c 0 t

theorem assertTargetFermPair_cost {w : ℕ} (_hw : 1 ≤ w) (s c : Word w) (t : ℕ) (ht : t ≤ 2 ^ w) :
    CostIs (assertTargetFermPair s c t) (assertTargetFermPairCost w t) :=
  assertTargetFermPair1Bit_cost s c 0 t ht

theorem assertTargetFermPair_elab {w : ℕ} (s c : Word w) (t : ℕ) :
    ElabSpec (assertTargetFermPair s c t) 0 :=
  assertTargetFermPair1Bit_elab s c 0 t

theorem assertTargetFermPair_checked {aff : Prop} {w : ℕ} (s c : Word w) (t : ℕ)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c) :
    Checked aff (assertTargetFermPair s c t) (fun _ => True) :=
  assertTargetFermPair1Bit_checked s c 0 t hs hc fun _ => affine_const 0

theorem assertTargetFermPair_safe {w n : ℕ} (s c : Word w) (t : ℕ)
    (hs : ReadsW n s) (hc : ReadsW n c) :
    Safe n (assertTargetFermPair s c t) (fun _ _ => True) :=
  assertTargetFermPair1Bit_safe s c 0 t hs hc (Reads.const _ 0)

theorem assertTargetFermPair_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (t : ℕ) (ht : t ≤ 2 ^ w) :
    soundJudge env (assertTargetFermPair s c t) (fun _ =>
      (modVal .ferm w : ℤ) ∣ ((wordVal env s : ℤ) + (wordVal env c : ℤ) - (t : ℤ))) := by
  refine soundJudge.weaken (assertTargetFermPair1Bit_sound env hw s c 0 t ht) fun _ h => ?_
  simpa only [Expression.eval, ZMod.val_zero, Nat.cast_zero, add_zero] using h

theorem assertTargetFermPair_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (t : ℕ) (ht : t ≤ 2 ^ w)
    (hdvd : (modVal .ferm w : ℤ) ∣ ((wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) - (t : ℤ))) :
    completeJudge env (assertTargetFermPair s c t) (fun _ => True) := by
  apply assertTargetFermPair1Bit_complete env hw s c 0 t ht
  simpa only [Expression.eval, ZMod.val_zero, Nat.cast_zero, add_zero] using hdvd

def assertModTarget (k : ModKind) (w numRows : ℕ) (bias : ℤ) : ℕ :=
  let m : ℤ := modVal k w
  let adjBias : ℤ := bias + (((numRows - 2) * csaBias k : ℕ) : ℤ)
  ((adjBias % m + m) % m).toNat

theorem assertModTarget_spec (k : ModKind) {w : ℕ} (hw : 1 ≤ w) (numRows : ℕ) (bias : ℤ) :
    assertModTarget k w numRows bias < modVal k w ∧
    ((assertModTarget k w numRows bias : ℤ) ≡
      bias + (((numRows - 2) * csaBias k : ℕ) : ℤ) [ZMOD (modVal k w : ℤ)]) := by
  unfold assertModTarget
  have hm : (0 : ℤ) < (modVal k w : ℤ) := by exact_mod_cast modVal_pos k hw
  have ⟨h0, hlt, hmod⟩ := mod_pos_range (a := bias + (((numRows - 2) * csaBias k : ℕ) : ℤ)) hm
  have hcast : (((((bias + (((numRows - 2) * csaBias k : ℕ) : ℤ)) % (modVal k w : ℤ) + (modVal k w : ℤ)) %
      (modVal k w : ℤ)).toNat : ℤ)) =
      ((bias + (((numRows - 2) * csaBias k : ℕ) : ℤ)) % (modVal k w : ℤ) + (modVal k w : ℤ)) % (modVal k w : ℤ) :=
    Int.toNat_of_nonneg h0
  refine ⟨by exact_mod_cast (by rw [hcast]; exact hlt : (((((bias + (((numRows - 2) * csaBias k : ℕ) : ℤ)) % (modVal k w : ℤ) + (modVal k w : ℤ)) % (modVal k w : ℤ)).toNat : ℤ)) < (modVal k w : ℤ)), ?_⟩
  rw [hcast]; exact hmod

/-- Assert `X ≡ 0 (mod modVal k w)` given `rows` with `listWordSum env rows ≡ X + bias`,
    without appending `biasPadRows` to `wallaceMod`. -/
def assertZeroModRows (k : ModKind) {w : ℕ} (hw : 1 ≤ w) (rows : List (Word w)) (bias : ℤ) :
    Circuit K Unit := do
  let (s, c) ← wallaceMod k rows
  let t := assertModTarget k w rows.length bias
  match k with
  | .pow2 => assertTargetPow2Pair hw s c t
  | .mers => assertTargetMersPair hw s c t
  | .ferm => assertTargetFermPair s c t

def assertZeroModFinalCost (k : ModKind) (w numRows : ℕ) (bias : ℤ) : Count :=
  match k with
  | .pow2 => ⟨0, w⟩
  | .mers => assertTargetMersPairCost w (assertModTarget .mers w numRows bias)
  | .ferm => assertTargetFermPairCost w (assertModTarget .ferm w numRows bias)

def assertZeroModFinalElab (k : ModKind) (w numRows : ℕ) (bias : ℤ) : ℕ :=
  match k with
  | .pow2 => 0
  | .mers => assertTargetMersPairElab w (assertModTarget .mers w numRows bias)
  | .ferm => 0

def assertZeroModRowsCost (k : ModKind) (w numRows : ℕ) (bias : ℤ) : Count :=
  ⟨(numRows - 2) * w, (numRows - 2) * w⟩ + assertZeroModFinalCost k w numRows bias

def assertZeroModRowsElab (k : ModKind) (w numRows : ℕ) (bias : ℤ) : ℕ :=
  (numRows - 2) * w + assertZeroModFinalElab k w numRows bias

theorem assertZeroModRows_cost (k : ModKind) {w : ℕ} (hw : 1 ≤ w) (rows : List (Word w)) (bias : ℤ) :
    CostIs (assertZeroModRows k hw rows bias) (assertZeroModRowsCost k w rows.length bias) := by
  unfold assertZeroModRows assertZeroModRowsCost assertZeroModFinalCost
  cases k with
  | pow2 =>
    exact costIs_eq (CostIs.bind (wallaceMod_cost .pow2 rows) fun r =>
      assertTargetPow2Pair_cost hw r.1 r.2 _) rfl
  | mers =>
    exact costIs_eq (CostIs.bind (wallaceMod_cost .mers rows) fun r =>
      assertTargetMersPair_cost hw r.1 r.2 _) rfl
  | ferm =>
    have ht : assertModTarget .ferm w rows.length bias ≤ 2 ^ w := by
      have hlt := (assertModTarget_spec .ferm hw rows.length bias).1
      simp only [modVal] at hlt; omega
    exact costIs_eq (CostIs.bind (wallaceMod_cost .ferm rows) fun r =>
      assertTargetFermPair_cost hw r.1 r.2 _ ht) rfl

theorem assertZeroModRows_elab (k : ModKind) {w : ℕ} (hw : 1 ≤ w) (rows : List (Word w)) (bias : ℤ) :
    ElabSpec (assertZeroModRows k hw rows bias) (assertZeroModRowsElab k w rows.length bias) := by
  unfold assertZeroModRows assertZeroModRowsElab assertZeroModFinalElab
  cases k with
  | pow2 =>
    exact ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .pow2 rows) fun r =>
      assertTargetPow2Pair_elab hw r.1 r.2 _) rfl
  | mers =>
    exact ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .mers rows) fun r =>
      assertTargetMersPair_elab hw r.1 r.2 _) rfl
  | ferm =>
    exact ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .ferm rows) fun r =>
      assertTargetFermPair_elab r.1 r.2 _) rfl

theorem assertZeroModRows_checked {aff : Prop} (k : ModKind) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) :
    Checked aff (assertZeroModRows k hw rows bias) (fun _ => True) := by
  unfold assertZeroModRows
  refine Checked.bind (wallaceMod_checked k rows hrows) fun r hr => ?_
  cases k with
  | pow2 => exact assertTargetPow2Pair_checked hw r.1 r.2 _ (fun h => (hr h).1) (fun h => (hr h).2)
  | mers => exact assertTargetMersPair_checked hw r.1 r.2 _ (fun h => (hr h).1) (fun h => (hr h).2)
  | ferm => exact assertTargetFermPair_checked r.1 r.2 _ (fun h => (hr h).1) (fun h => (hr h).2)

theorem assertZeroModRows_safe (k : ModKind) {w n : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) (hrows : ∀ x ∈ rows, ReadsW n x) :
    Safe n (assertZeroModRows k hw rows bias) (fun _ _ => True) := by
  unfold assertZeroModRows
  refine Safe.bind (wallaceMod_safe k rows hrows) fun _ _ r hr => ?_
  cases k with
  | pow2 => exact assertTargetPow2Pair_safe hw r.1 r.2 _ hr.1 hr.2
  | mers => exact assertTargetMersPair_safe hw r.1 r.2 _ hr.1 hr.2
  | ferm => exact assertTargetFermPair_safe r.1 r.2 _ hr.1 hr.2

theorem assertZeroModRows_sound (k : ModKind) (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) :
    soundJudge env (assertZeroModRows k hw rows bias) (fun _ =>
      (modVal k w : ℤ) ∣ (listWordSum env rows - bias)) := by
  unfold assertZeroModRows
  refine soundJudge.bind (wallaceMod_sound k env hw rows) fun r hr => ?_
  have ⟨ht_lt, ht_mod⟩ := assertModTarget_spec k hw rows.length bias
  cases k with
  | pow2 =>
    have ht_lt' : assertModTarget .pow2 w rows.length bias < 2 ^ w := by simpa [modVal] using ht_lt
    refine soundJudge.weaken (assertTargetPow2Pair_sound env hw r.1 r.2 _ ht_lt') fun _ hdvd => ?_
    have h0 : (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
        (assertModTarget .pow2 w rows.length bias : ℤ) [ZMOD (modVal .pow2 w : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by obtain ⟨q, hq⟩ := hdvd; exact ⟨-q, by simp [modVal]; linarith⟩)
    have h1 := (hr.symm.trans (h0.trans ht_mod))
    exact Int.modEq_zero_iff_dvd.mp (by
      have h2 := h1.sub_right (bias + (((rows.length - 2) * csaBias .pow2 : ℕ) : ℤ))
      convert h2 using 1 <;> ring)
  | mers =>
    refine soundJudge.weaken (assertTargetMersPair_sound env hw r.1 r.2 _ ht_lt) fun _ hdvd => ?_
    have h0 : (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
        (assertModTarget .mers w rows.length bias : ℤ) [ZMOD (modVal .mers w : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by obtain ⟨q, hq⟩ := hdvd; exact ⟨-q, by linarith⟩)
    have h1 := (hr.symm.trans (h0.trans ht_mod))
    exact Int.modEq_zero_iff_dvd.mp (by
      have h2 := h1.sub_right (bias + (((rows.length - 2) * csaBias .mers : ℕ) : ℤ))
      convert h2 using 1 <;> ring)
  | ferm =>
    have ht_le : assertModTarget .ferm w rows.length bias ≤ 2 ^ w := by
      simp only [modVal] at ht_lt; omega
    refine soundJudge.weaken (assertTargetFermPair_sound env hw r.1 r.2 _ ht_le) fun _ hdvd => ?_
    have h0 : (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
        (assertModTarget .ferm w rows.length bias : ℤ) [ZMOD (modVal .ferm w : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by obtain ⟨q, hq⟩ := hdvd; exact ⟨-q, by linarith⟩)
    have h1 := (hr.symm.trans (h0.trans ht_mod))
    exact Int.modEq_zero_iff_dvd.mp (by
      have h2 := h1.sub_right (bias + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ))
      convert h2 using 1 <;> ring)

theorem assertZeroModRows_complete (k : ModKind) (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ)
    (hdvd : (modVal k w : ℤ) ∣ (listWordSum env.toEnvironment rows - bias)) :
    completeJudge env (assertZeroModRows k hw rows bias) (fun _ => True) := by
  unfold assertZeroModRows
  refine completeJudge.bind (wallaceMod_complete k env hw rows) fun r hr => ?_
  have ⟨ht_lt, ht_mod⟩ := assertModTarget_spec k hw rows.length bias
  have hzero : listWordSum env.toEnvironment rows ≡ bias [ZMOD (modVal k w : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by obtain ⟨q, hq⟩ := hdvd; exact ⟨-q, by linarith⟩)
  have hsc_t : (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) ≡
      (assertModTarget k w rows.length bias : ℤ) [ZMOD (modVal k w : ℤ)] :=
    hr.trans ((hzero.add_right _).trans ht_mod.symm)
  have hdvd_t : (modVal k w : ℤ) ∣
      ((wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) -
        (assertModTarget k w rows.length bias : ℤ)) :=
    Int.modEq_zero_iff_dvd.mp (by simpa [sub_self] using hsc_t.sub_right (assertModTarget k w rows.length bias : ℤ))
  cases k with
  | pow2 =>
    have ht_lt' : assertModTarget .pow2 w rows.length bias < 2 ^ w := by simpa [modVal] using ht_lt
    exact assertTargetPow2Pair_complete env hw r.1 r.2 _ ht_lt' (by simpa [modVal] using hdvd_t)
  | mers =>
    exact assertTargetMersPair_complete env hw r.1 r.2 _ ht_lt hdvd_t
  | ferm =>
    have ht_le : assertModTarget .ferm w rows.length bias ≤ 2 ^ w := by
      simp only [modVal] at ht_lt; omega
    exact assertTargetFermPair_complete env hw r.1 r.2 _ ht_le hdvd_t
/-! ## 4. Reductions from `Word N`: `reducePow2`, `reduceFerm`, `reducePair` -/

/-- Zero-gate reduction of `Word N` mod `2^w` (`w ≤ N`). -/
def reducePow2 {N : ℕ} (w : ℕ) (a : Word N) : Word w :=
  sliceWord 0 w a

/-- Reduction of `Word N` mod `2^w + 1` returning `Word (w + 1)`. -/
def reduceFerm {N : ℕ} (w : ℕ) (a : Word N) : Circuit K (Word (w + 1)) := do
  let chunks := altNegChunks false (splitChunks w a)
  let bRaw : ℤ := -(2 * (altNegCount false (numChunks N w) : ℤ))
  -- Add pad row(s) so `wallaceMod .ferm` output has ZERO bias mod `2^w + 1`:
  -- We reuse `biasPadRows .ferm w chunks.length (bRaw - 1)` because `assertZeroFermatPair`
  -- adds `+1`, whereas `reduceFerm` does NOT add `+1`!
  let allRows := chunks ++ biasPadRows .ferm w chunks.length (bRaw - 1)
  let (s, c) ← wallaceMod .ferm allRows
  let (sum, cout) ← rippleAddCin s c (0 : Wire)
  return sum.push cout

def reduceFermCost (N w : ℕ) : Count :=
  let n0 := numChunks N w
  let bRaw : ℤ := -(2 * (altNegCount false n0 : ℤ))
  let n := n0 + (biasPadRows .ferm w n0 (bRaw - 1)).length
  ⟨(n - 2) * w + w, (n - 2) * w + w⟩

def reduceFermElab (N w : ℕ) : ℕ :=
  let n0 := numChunks N w
  let bRaw : ℤ := -(2 * (altNegCount false n0 : ℤ))
  let n := n0 + (biasPadRows .ferm w n0 (bRaw - 1)).length
  (n - 2) * w + w

theorem reduceFerm_cost {N : ℕ} (w : ℕ) (a : Word N) :
    CostIs (reduceFerm w a) (reduceFermCost N w) := by
  unfold reduceFerm reduceFermCost
  refine costIs_eq
    (CostIs.bind (wallaceMod_cost .ferm _) fun r =>
     CostIs.bind (rippleAddCin_cost r.1 r.2 0) fun _ => CostIs.pure _) ?_
  simp only [List.length_append, altNegChunks_length, splitChunks_length]
  change (⟨((numChunks N w + (biasPadRows .ferm w (numChunks N w) _).length - 2) * w) + (w + 0),
           ((numChunks N w + (biasPadRows .ferm w (numChunks N w) _).length - 2) * w) + (w + 0)⟩ : Count) = _
  simp

theorem reduceFerm_elab {N : ℕ} (w : ℕ) (a : Word N) :
    ElabSpec (reduceFerm w a) (reduceFermElab N w) := by
  unfold reduceFerm reduceFermElab
  refine ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .ferm _) fun r =>
     ElabSpec.bind (rippleAddCin_elab r.1 r.2 0) fun _ => ElabSpec.pure _) ?_
  simp only [List.length_append, altNegChunks_length, splitChunks_length]; omega

theorem reduceFerm_checked {aff : Prop} {N : ℕ} (w : ℕ) (a : Word N) (ha : aff → GF2Core.AffineW a) :
    Checked aff (reduceFerm w a) GF2Core.AffineW := by
  unfold reduceFerm
  refine Checked.bind (wallaceMod_checked .ferm _ fun h x hx => ?_) fun r hr =>
    Checked.bind (rippleAddCin_checked r.1 r.2 0 (fun h => (hr h).1) (fun h => (hr h).2)
      fun _ => affine_const 0) fun _ h2 =>
    Checked.pure _ fun h i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact (h2 h).1 i hlt
      · exact (h2 h).2
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact affine_altNegChunks false (affine_splitChunks w (ha h)) x hx
  · exact affine_biasPadRows .ferm w _ _ x hx

theorem reduceFerm_safe {N n : ℕ} (w : ℕ) (a : Word N) (ha : ReadsW n a) :
    Safe n (reduceFerm w a) (fun m r => ReadsW m r) := by
  unfold reduceFerm
  refine Safe.bind (wallaceMod_safe .ferm _ fun x hx => ?_) fun k1 _ r hr =>
    Safe.bind (rippleAddCin_safe r.1 r.2 0 hr.1 hr.2 (Reads.const k1 0)) fun _ _ _ h2 =>
    Safe.pure _ fun _ hm i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact (h2.1 i hlt).mono hm
      · exact h2.2.mono hm
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact reads_altNegChunks false (reads_splitChunks w ha) x hx
  · exact reads_biasPadRows .ferm n w _ _ x hx

theorem reduceFerm_sound (env : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (a : Word N) :
    soundJudge env (reduceFerm w a) (fun r =>
      (wordVal env r : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold reduceFerm
  set chunks := altNegChunks false (splitChunks w a)
  set bRaw : ℤ := -(2 * (altNegCount false (numChunks N w) : ℤ))
  refine soundJudge.bind (wallaceMod_sound .ferm env hw _) fun r hr =>
    soundJudge.bind (rippleAddCin_sound env r.1 r.2 0) fun r2 hr2 =>
    soundJudge.pure _ ?_
  rw [wordVal_push]
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hr2
  have hval : (wordVal env r2.1 : ℤ) + 2 ^ w * ((r2.2.eval env).val : ℤ) =
      (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) := by exact_mod_cast hr2.symm
  rw [show (wordVal env r2.1 + 2 ^ w * (r2.2.eval env).val : ℕ) = wordVal env r.1 + wordVal env r.2 from hr2.symm]
  rw [Nat.cast_add]
  rw [listWordSum_append, List.length_append] at hr
  have hpad := biasPadRows_spec .ferm env hw chunks (bRaw - 1)
  simp only [↓reduceIte] at hpad
  have halt := listWordSum_altNegChunks_mod_ferm env false (splitChunks w a)
  simp only [Bool.false_eq_true, ↓reduceIte, splitChunks_length, weightedChunkSum_splitChunks env w hw a] at halt
  have hpad' : listWordSum env (biasPadRows .ferm w chunks.length (bRaw - 1)) +
      (((chunks.length + (biasPadRows .ferm w chunks.length (bRaw - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ) ≡
      -bRaw [ZMOD (modVal .ferm w : ℤ)] := by
    have := hpad.add_right (-1)
    convert this using 1 <;> ring
  have hcomb := hr.trans (by
    have h1 := hpad'.add_left (listWordSum env chunks)
    convert h1 using 1; ring)
  exact hcomb.trans (by
    convert halt using 1; simp only [bRaw]; ring)

theorem reduceFerm_complete (env : ProverEnvironment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (a : Word N) :
    completeJudge env (reduceFerm w a) (fun r =>
      (wordVal env.toEnvironment r : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold reduceFerm
  set chunks := altNegChunks false (splitChunks w a)
  set bRaw : ℤ := -(2 * (altNegCount false (numChunks N w) : ℤ))
  refine completeJudge.bind (wallaceMod_complete .ferm env hw _) fun r hr =>
    completeJudge.bind (rippleAddCin_complete env r.1 r.2 0) fun r2 hr2 =>
    completeJudge.pure _ ?_
  rw [wordVal_push]
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hr2
  rw [show (wordVal env.toEnvironment r2.1 + 2 ^ w * (r2.2.eval env.toEnvironment).val : ℕ) =
      wordVal env.toEnvironment r.1 + wordVal env.toEnvironment r.2 from hr2.symm]
  rw [Nat.cast_add]
  rw [listWordSum_append, List.length_append] at hr
  have hpad := biasPadRows_spec .ferm env.toEnvironment hw chunks (bRaw - 1)
  simp only [↓reduceIte] at hpad
  have halt := listWordSum_altNegChunks_mod_ferm env.toEnvironment false (splitChunks w a)
  simp only [Bool.false_eq_true, ↓reduceIte, splitChunks_length,
    weightedChunkSum_splitChunks env.toEnvironment w hw a] at halt
  have hpad' : listWordSum env.toEnvironment (biasPadRows .ferm w chunks.length (bRaw - 1)) +
      (((chunks.length + (biasPadRows .ferm w chunks.length (bRaw - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ) ≡
      -bRaw [ZMOD (modVal .ferm w : ℤ)] := by
    have := hpad.add_right (-1)
    convert this using 1 <;> ring
  have hcomb := hr.trans (by
    have h1 := hpad'.add_left (listWordSum env.toEnvironment chunks)
    convert h1 using 1; ring)
  exact hcomb.trans (by
    convert halt using 1; simp only [bRaw]; ring)


/-! ### Ripple-Fold Fast Path for `reducePair` (`cHi = 0` when top chunk fits in `w` bits) -/

def setBit0 {m : ℕ} (w : Word m) (b : Wire) : Word m :=
  Vector.ofFn fun i : Fin m => if i.val = 0 then b else w[i.val]'i.isLt

theorem affine_setBit0 {m : ℕ} {w : Word m} {b : Wire}
    (hw : GF2Core.AffineW w) (hb : Affine b) : GF2Core.AffineW (setBit0 w b) := by
  intro i hi
  simp only [setBit0, Vector.getElem_ofFn]
  split_ifs
  · exact hb
  · exact hw i hi

theorem reads_setBit0 {n m : ℕ} {w : Word m} {b : Wire}
    (hw : ReadsW n w) (hb : Reads n b) : ReadsW n (setBit0 w b) := by
  intro i hi
  simp only [setBit0, Vector.getElem_ofFn]
  split_ifs
  · exact hb
  · exact hw i hi

theorem wordVal_setBit0 (env : Environment K) {m : ℕ} (hm : 1 ≤ m) (w : Word m) (b : Wire) :
    wordVal env (setBit0 w b) + ((w[0]'(by omega)).eval env).val =
    wordVal env w + (b.eval env).val := by
  have h1 : ∀ (u : Word m), wordVal env u =
      ((u[0]'(by omega)).eval env).val + ∑ i ∈ Finset.Ico 1 m, (if h : i < m then ((u[i]'h).eval env).val else 0) * 2 ^ i := by
    intro u
    unfold wordVal toNat wordAt
    simp only [Nat.mul_zero, Nat.zero_add]
    have hmem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    · simp only [Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem (by omega : 0 < m),
        Option.getD_some, Vector.getElem_map, pow_zero, mul_one]
    · apply Finset.sum_congr (by ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega)
      intro i hi
      have hlt : i < m := (Finset.mem_Ico.mp hi).2
      simp only [dif_pos hlt, Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem hlt,
        Option.getD_some, Vector.getElem_map]
  have hs := h1 (setBit0 w b)
  have hw := h1 w
  have heq : ∑ i ∈ Finset.Ico 1 m, (if h : i < m then (((setBit0 w b)[i]'h).eval env).val else 0) * 2 ^ i =
      ∑ i ∈ Finset.Ico 1 m, (if h : i < m then ((w[i]'h).eval env).val else 0) * 2 ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ 0 := by have := (Finset.mem_Ico.mp hi).1; omega
    have hlt : i < m := (Finset.mem_Ico.mp hi).2
    simp [dif_pos hlt, setBit0, Vector.getElem_ofFn, hne]
  have h0 : ((setBit0 w b)[0]'(by omega)).eval env = b.eval env := by
    simp [setBit0, Vector.getElem_ofFn]
  rw [hs, hw, heq, h0]
  omega

private def rippleFoldRowsMers {m : ℕ} (hm : 1 ≤ m) (top : Word m) :
    Word m → List (Word m) → Circuit K (Word m × Word m)
  | acc, [] => pure (acc, top)
  | acc, [r] => do
    let res ← rippleAddCin acc r (top[0]'(by omega))
    return (res.1, setBit0 top res.2)
  | acc, r :: rNext :: rest => do
    let res ← rippleAddCin acc r (rNext[0]'(by omega))
    rippleFoldRowsMers hm top res.1 (setBit0 rNext res.2 :: rest)
termination_by _ rows => rows.length

private theorem rippleFoldRowsMers_cost {m : ℕ} (hm : 1 ≤ m) (top : Word m) :
    ∀ (acc : Word m) (rows : List (Word m)),
      CostIs (rippleFoldRowsMers hm top acc rows) ⟨rows.length * m, rows.length * m⟩
  | acc, [] => by
    rw [rippleFoldRowsMers]
    exact costIs_eq (CostIs.pure _) (by simp [Count.zero])
  | acc, [r] => by
    rw [rippleFoldRowsMers]
    refine costIs_eq (CostIs.bind (rippleAddCin_cost acc r _) fun _ => CostIs.pure _) ?_
    change (⟨m + 0, m + 0⟩ : Count) = ⟨1 * m, 1 * m⟩
    congr 1 <;> omega
  | acc, r :: rNext :: rest => by
    rw [rippleFoldRowsMers]
    have ih : ∀ res : Word m × Wire,
        CostIs (rippleFoldRowsMers hm top res.1 (setBit0 rNext res.2 :: rest))
          ⟨(rest.length + 1) * m, (rest.length + 1) * m⟩ := fun res =>
      rippleFoldRowsMers_cost hm top res.1 (setBit0 rNext res.2 :: rest)
    refine costIs_eq (CostIs.bind (rippleAddCin_cost acc r _) ih) ?_
    change (⟨m + (rest.length + 1) * m, m + (rest.length + 1) * m⟩ : Count) =
      ⟨(rest.length + 2) * m, (rest.length + 2) * m⟩
    congr 1 <;> ring
termination_by _ rows => rows.length

private theorem rippleFoldRowsMers_elab {m : ℕ} (hm : 1 ≤ m) (top : Word m) :
    ∀ (acc : Word m) (rows : List (Word m)),
      ElabSpec (rippleFoldRowsMers hm top acc rows) (rows.length * m)
  | acc, [] => by
    rw [rippleFoldRowsMers]
    exact ElabSpec.eq (ElabSpec.pure _) (by simp)
  | acc, [r] => by
    rw [rippleFoldRowsMers]
    exact ElabSpec.eq (ElabSpec.bind (rippleAddCin_elab acc r _) fun _ => ElabSpec.pure _) (by simp)
  | acc, r :: rNext :: rest => by
    rw [rippleFoldRowsMers]
    have ih : ∀ res : Word m × Wire,
        ElabSpec (rippleFoldRowsMers hm top res.1 (setBit0 rNext res.2 :: rest)) ((rest.length + 1) * m) :=
      fun res => rippleFoldRowsMers_elab hm top res.1 (setBit0 rNext res.2 :: rest)
    refine ElabSpec.eq (ElabSpec.bind (rippleAddCin_elab acc r _) ih) ?_
    simp only [List.length_cons]
    ring
termination_by _ rows => rows.length

private theorem rippleFoldRowsMers_checked {aff : Prop} {m : ℕ} (hm : 1 ≤ m) {top : Word m}
    (htop : aff → GF2Core.AffineW top) :
    ∀ (acc : Word m) (rows : List (Word m)),
      (aff → GF2Core.AffineW acc) → (aff → ∀ r ∈ rows, GF2Core.AffineW r) →
      Checked aff (rippleFoldRowsMers hm top acc rows) (fun res => GF2Core.AffineW res.1 ∧ GF2Core.AffineW res.2)
  | acc, [], hacc, _ => by
    rw [rippleFoldRowsMers]
    exact Checked.pure _ fun h => ⟨hacc h, htop h⟩
  | acc, [r], hacc, hrows => by
    rw [rippleFoldRowsMers]
    exact Checked.bind (rippleAddCin_checked acc r _ hacc (fun h => hrows h r (List.mem_cons_self ..))
      (fun h => htop h 0 (by omega))) fun _ hs =>
      Checked.pure _ fun h => ⟨(hs h).1, affine_setBit0 (htop h) (hs h).2⟩
  | acc, r :: rNext :: rest, hacc, hrows => by
    rw [rippleFoldRowsMers]
    exact Checked.bind (rippleAddCin_checked acc r _ hacc (fun h => hrows h r (List.mem_cons_self ..))
      (fun h => hrows h rNext (by simp) 0 (by omega))) fun res hres =>
      rippleFoldRowsMers_checked hm htop res.1 (setBit0 rNext res.2 :: rest)
        (fun h => (hres h).1)
        (fun h x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact affine_setBit0 (hrows h rNext (by simp)) (hres h).2
          · exact hrows h x (by simp [hx']))
termination_by _ rows _ _ => rows.length

private theorem rippleFoldRowsMers_safe {n m : ℕ} (hm : 1 ≤ m) {top : Word m}
    (htop : ReadsW n top) :
    ∀ (acc : Word m) (rows : List (Word m)),
      ReadsW n acc → (∀ r ∈ rows, ReadsW n r) →
      Safe n (rippleFoldRowsMers hm top acc rows) (fun k res => ReadsW k res.1 ∧ ReadsW k res.2)
  | acc, [], hacc, _ => by
    rw [rippleFoldRowsMers]
    exact Safe.pure _ fun _ hm' => ⟨hacc.mono hm', htop.mono hm'⟩
  | acc, [r], hacc, hrows => by
    rw [rippleFoldRowsMers]
    exact Safe.bind (rippleAddCin_safe acc r _ hacc (hrows r (List.mem_cons_self ..)) (htop 0 (by omega))) fun _ hm1 res hs =>
      Safe.pure _ fun _ hm2 => ⟨hs.1.mono hm2, reads_setBit0 (htop.mono (hm1.trans hm2)) (hs.2.mono hm2)⟩
  | acc, r :: rNext :: rest, hacc, hrows => by
    rw [rippleFoldRowsMers]
    exact Safe.bind (rippleAddCin_safe acc r _ hacc (hrows r (List.mem_cons_self ..))
      (hrows rNext (by simp) 0 (by omega))) fun _ hm1 res hres =>
      (rippleFoldRowsMers_safe hm (htop.mono hm1) res.1 (setBit0 rNext res.2 :: rest)
        hres.1
        (fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact reads_setBit0 ((hrows rNext (by simp)).mono hm1) hres.2
          · exact (hrows x (by simp [hx'])).mono hm1))
termination_by _ rows _ _ => rows.length

private theorem mod_pow2_sub1_eq {m : ℕ} (y q x : ℤ) (h : y + q * ((2 ^ m : ℕ) : ℤ) = x) :
    y + q ≡ x [ZMOD (modVal .mers m : ℤ)] := by
  have hm : (2 ^ m : ℤ) ≡ 1 [ZMOD (modVal .mers m : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    simp only [modVal, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [← h]
  have := (Int.ModEq.refl y).add ((Int.ModEq.refl q).mul (by simpa using hm))
  simpa using this.symm

private theorem rippleFoldRowsMers_sound (env : Environment K) {m : ℕ} (hm : 1 ≤ m) (top : Word m) :
    ∀ (acc : Word m) (rows : List (Word m)),
      soundJudge env (rippleFoldRowsMers hm top acc rows) (fun res =>
        ((wordVal env res.1 : ℤ) + (wordVal env res.2 : ℤ)) ≡
          ((wordVal env acc : ℤ) + listWordSum env rows + (wordVal env top : ℤ)) [ZMOD (modVal .mers m : ℤ)])
  | acc, [] => by
    rw [rippleFoldRowsMers]
    exact soundJudge.pure _ (by simp [listWordSum])
  | acc, [r] => by
    rw [rippleFoldRowsMers]
    exact soundJudge.bind (rippleAddCin_sound env acc r (top[0]'(by omega))) fun res hrip =>
      soundJudge.pure _ (by
        have hsb := wordVal_setBit0 env hm top res.2
        have hstep : (wordVal env res.1 : ℤ) + (res.2.eval env).val ≡
            (wordVal env acc : ℤ) + (wordVal env r : ℤ) + ((top[0]'(by omega)).eval env).val [ZMOD (modVal .mers m : ℤ)] :=
          mod_pow2_sub1_eq _ _ _ (by have := hrip.symm; push_cast at this ⊢; linarith)
        have hsetZ : (wordVal env (setBit0 top res.2) : ℤ) =
            (wordVal env top : ℤ) + (res.2.eval env).val - ((top[0]'(by omega)).eval env).val := by
          omega
        change (wordVal env res.1 : ℤ) + (wordVal env (setBit0 top res.2) : ℤ) ≡
          (wordVal env acc : ℤ) + ((wordVal env r : ℤ) + 0) + (wordVal env top : ℤ) [ZMOD (modVal .mers m : ℤ)]
        rw [hsetZ]
        have hadd := hstep.add_right ((wordVal env top : ℤ) - ((top[0]'(by omega)).eval env).val)
        convert hadd using 1 <;> ring)
  | acc, r :: rNext :: rest => by
    rw [rippleFoldRowsMers]
    exact soundJudge.bind (rippleAddCin_sound env acc r (rNext[0]'(by omega))) fun res hrip =>
      soundJudge.weaken (rippleFoldRowsMers_sound env hm top res.1 (setBit0 rNext res.2 :: rest)) (fun out hout => by
        have hsb := wordVal_setBit0 env hm rNext res.2
        have hstep : (wordVal env res.1 : ℤ) + (res.2.eval env).val ≡
            (wordVal env acc : ℤ) + (wordVal env r : ℤ) + ((rNext[0]'(by omega)).eval env).val [ZMOD (modVal .mers m : ℤ)] :=
          mod_pow2_sub1_eq _ _ _ (by have := hrip.symm; push_cast at this ⊢; linarith)
        have hsetZ : (wordVal env (setBit0 rNext res.2) : ℤ) =
            (wordVal env rNext : ℤ) + (res.2.eval env).val - ((rNext[0]'(by omega)).eval env).val := by
          omega
        refine hout.trans ?_
        change (wordVal env res.1 : ℤ) + ((wordVal env (setBit0 rNext res.2) : ℤ) + listWordSum env rest) +
            (wordVal env top : ℤ) ≡
          (wordVal env acc : ℤ) + ((wordVal env r : ℤ) + ((wordVal env rNext : ℤ) + listWordSum env rest)) +
            (wordVal env top : ℤ) [ZMOD (modVal .mers m : ℤ)]
        rw [hsetZ]
        have hadd := hstep.add_right ((wordVal env rNext : ℤ) - ((rNext[0]'(by omega)).eval env).val +
            listWordSum env rest + (wordVal env top : ℤ))
        convert hadd using 1 <;> ring)
termination_by _ rows => rows.length

private theorem rippleFoldRowsMers_complete (env : ProverEnvironment K) {m : ℕ} (hm : 1 ≤ m) (top : Word m) :
    ∀ (acc : Word m) (rows : List (Word m)),
      completeJudge env (rippleFoldRowsMers hm top acc rows) (fun res =>
        ((wordVal env.toEnvironment res.1 : ℤ) + (wordVal env.toEnvironment res.2 : ℤ)) ≡
          ((wordVal env.toEnvironment acc : ℤ) + listWordSum env.toEnvironment rows + (wordVal env.toEnvironment top : ℤ))
          [ZMOD (modVal .mers m : ℤ)])
  | acc, [] => by
    rw [rippleFoldRowsMers]
    exact completeJudge.pure _ (by simp [listWordSum])
  | acc, [r] => by
    rw [rippleFoldRowsMers]
    exact completeJudge.bind (rippleAddCin_complete env acc r (top[0]'(by omega))) fun res hrip =>
      completeJudge.pure _ (by
        have hsb := wordVal_setBit0 env.toEnvironment hm top res.2
        have hstep : (wordVal env.toEnvironment res.1 : ℤ) + (res.2.eval env.toEnvironment).val ≡
            (wordVal env.toEnvironment acc : ℤ) + (wordVal env.toEnvironment r : ℤ) +
            ((top[0]'(by omega)).eval env.toEnvironment).val [ZMOD (modVal .mers m : ℤ)] :=
          mod_pow2_sub1_eq _ _ _ (by have := hrip.symm; push_cast at this ⊢; linarith)
        have hsetZ : (wordVal env.toEnvironment (setBit0 top res.2) : ℤ) =
            (wordVal env.toEnvironment top : ℤ) + (res.2.eval env.toEnvironment).val -
            ((top[0]'(by omega)).eval env.toEnvironment).val := by
          omega
        change (wordVal env.toEnvironment res.1 : ℤ) + (wordVal env.toEnvironment (setBit0 top res.2) : ℤ) ≡
          (wordVal env.toEnvironment acc : ℤ) + ((wordVal env.toEnvironment r : ℤ) + 0) +
          (wordVal env.toEnvironment top : ℤ) [ZMOD (modVal .mers m : ℤ)]
        rw [hsetZ]
        have hadd := hstep.add_right ((wordVal env.toEnvironment top : ℤ) -
            ((top[0]'(by omega)).eval env.toEnvironment).val)
        convert hadd using 1 <;> ring)
  | acc, r :: rNext :: rest => by
    rw [rippleFoldRowsMers]
    exact completeJudge.bind (rippleAddCin_complete env acc r (rNext[0]'(by omega))) fun res hrip =>
      completeJudge.weaken (rippleFoldRowsMers_complete env hm top res.1 (setBit0 rNext res.2 :: rest)) (fun out hout => by
        have hsb := wordVal_setBit0 env.toEnvironment hm rNext res.2
        have hstep : (wordVal env.toEnvironment res.1 : ℤ) + (res.2.eval env.toEnvironment).val ≡
            (wordVal env.toEnvironment acc : ℤ) + (wordVal env.toEnvironment r : ℤ) +
            ((rNext[0]'(by omega)).eval env.toEnvironment).val [ZMOD (modVal .mers m : ℤ)] :=
          mod_pow2_sub1_eq _ _ _ (by have := hrip.symm; push_cast at this ⊢; linarith)
        have hsetZ : (wordVal env.toEnvironment (setBit0 rNext res.2) : ℤ) =
            (wordVal env.toEnvironment rNext : ℤ) + (res.2.eval env.toEnvironment).val -
            ((rNext[0]'(by omega)).eval env.toEnvironment).val := by
          omega
        refine hout.trans ?_
        change (wordVal env.toEnvironment res.1 : ℤ) +
            ((wordVal env.toEnvironment (setBit0 rNext res.2) : ℤ) + listWordSum env.toEnvironment rest) +
            (wordVal env.toEnvironment top : ℤ) ≡
          (wordVal env.toEnvironment acc : ℤ) +
            ((wordVal env.toEnvironment r : ℤ) + ((wordVal env.toEnvironment rNext : ℤ) + listWordSum env.toEnvironment rest)) +
            (wordVal env.toEnvironment top : ℤ) [ZMOD (modVal .mers m : ℤ)]
        rw [hsetZ]
        have hadd := hstep.add_right ((wordVal env.toEnvironment rNext : ℤ) -
            ((rNext[0]'(by omega)).eval env.toEnvironment).val +
            listWordSum env.toEnvironment rest + (wordVal env.toEnvironment top : ℤ))
        convert hadd using 1 <;> ring)
termination_by _ rows => rows.length

def isFastPair (N w : ℕ) : Bool :=
  decide (2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w)

private def reducePairFast {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true) (a : Word N) :
    Circuit K (Word w × Word (w + 1)) := do
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  let chunks2 := splitChunks (2 * w) a
  have hlen : chunks2.length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  let acc : Word (2 * w) := chunks2.getD 0 (constWord (2 * w) 0)
  let top : Word (2 * w) := chunks2.getD (chunks2.length - 1) (constWord (2 * w) 0)
  let mid : List (Word (2 * w)) := (chunks2.drop 1).dropLast
  let (s2, c2) ← rippleFoldRowsMers (by omega : 1 ≤ 2 * w) top acc mid
  let sLo : Word w := sliceWord 0 w s2
  let sHi : Word w := sliceWord w w s2
  let cLo : Word w := sliceWord 0 w c2
  let (sumLo, coutLo) ← rippleAddCin sLo cLo (1 : Wire)
  let (sM, coutM) ← rippleAddCin sumLo sHi coutLo
  let rev ← rippleIncNoCout (notWord sM) ((1 : Wire) + coutM)
  let (sumF, coutF) ← rippleAddCin sumLo (notWord sHi) ((1 : Wire) + coutLo)
  return (notWord rev, sumF.push coutF)


private theorem splitChunksAux_getD_mem {N : ℕ} (m : ℕ) (a : Word N) (d : Word m) :
    ∀ (k off i : ℕ), i < k → (splitChunksAux m a k off).getD i d ∈ splitChunksAux m a k off
  | 0, _, _, hi => by omega
  | k + 1, off, 0, _ => by simp [splitChunksAux]
  | k + 1, off, i + 1, hi => by
    simp only [splitChunksAux, List.getD_cons_succ]
    exact List.mem_cons_of_mem _ (splitChunksAux_getD_mem m a d k (off + m) i (by omega))

private theorem listWordSum_split_ends {m : ℕ} (env : Environment K) (d : Word m) :
    ∀ (L : List (Word m)), 2 ≤ L.length →
      listWordSum env L =
        (wordVal env (L.getD 0 d) : ℤ) +
        listWordSum env ((L.drop 1).dropLast) +
        (wordVal env (L.getD (L.length - 1) d) : ℤ)
  | [], h => by simp at h
  | [_], h => by simp at h
  | a :: b :: rest, _ => by
    simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.length_cons]
    have hsplit : ∀ (ys : List (Word m)), ys ≠ [] →
        listWordSum env ys = listWordSum env ys.dropLast + (wordVal env (ys.getD (ys.length - 1) d) : ℤ) := by
      intro ys hne
      induction ys with
      | nil => exact absurd rfl hne
      | cons x xs ih =>
        cases xs with
        | nil => simp [listWordSum]
        | cons y ys' =>
          have h := ih (List.cons_ne_nil y ys')
          simp only [List.dropLast_cons_cons, listWordSum, List.foldr_cons, List.length_cons,
            Nat.add_sub_cancel, List.getD_cons_succ] at h ⊢
          linarith
    have h := hsplit (b :: rest) (List.cons_ne_nil b rest)
    simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ] at h ⊢
    change (wordVal env a : ℤ) + listWordSum env (b :: rest) = _
    linarith

private theorem splitChunksAux_getD_eq {N : ℕ} (m : ℕ) (a : Word N) (d : Word m) :
    ∀ (k off i : ℕ), i < k → (splitChunksAux m a k off).getD i d = sliceWord (off + i * m) m a
  | 0, _, _, hi => by omega
  | k + 1, off, 0, _ => by simp [splitChunksAux]
  | k + 1, off, i + 1, hi => by
    simp only [splitChunksAux, List.getD_cons_succ, splitChunksAux_getD_eq m a d k (off + m) i (by omega)]
    congr 1; ring

private theorem splitChunks_top_hi_zero {N w : ℕ} (a : Word N)
    (h1 : 1 ≤ numChunks N (2 * w)) (h2 : N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w)
    (env : Environment K) :
    let chunks2 := splitChunks (2 * w) a
    let top := chunks2.getD (chunks2.length - 1) (constWord (2 * w) 0)
    wordVal env (sliceWord w w top) = 0 := by
  intro chunks2 top
  have hlen : chunks2.length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have hidx : chunks2.length - 1 < numChunks N (2 * w) := by omega
  have htop : top = sliceWord ((numChunks N (2 * w) - 1) * (2 * w)) (2 * w) a := by
    have h := splitChunksAux_getD_eq (2 * w) a (constWord (2 * w) 0)
      (numChunks N (2 * w)) 0 (numChunks N (2 * w) - 1) (by omega)
    change chunks2.getD (chunks2.length - 1) (constWord (2 * w) 0) = _
    rw [hlen]
    simpa only [chunks2, splitChunks, zero_add] using h
  unfold wordVal toNat wordAt
  apply Finset.sum_eq_zero
  intro i hi
  have hiw : i < w := Finset.mem_range.mp hi
  have hge : N ≤ (numChunks N (2 * w) - 1) * (2 * w) + (w + i) := by omega
  simp only [Nat.mul_zero, Nat.zero_add, htop, Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem hiw,
    Option.getD_some, Vector.getElem_map, sliceWord, Vector.getElem_ofFn,
    show w + i < 2 * w by omega, show ¬((numChunks N (2 * w) - 1) * (2 * w) + (w + i) < N) by omega,
    ↓reduceDIte, Expression.eval, ZMod.val_zero, zero_mul]

private theorem reducePairFast_cost {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true) (a : Word N) :
    CostIs (reducePairFast w hfast a) ⟨(numChunks N (2 * w) - 2) * (2 * w) + (4 * w - 1),
      (numChunks N (2 * w) - 2) * (2 * w) + (4 * w - 1)⟩ := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  unfold reducePairFast
  refine costIs_eq
    (CostIs.bind (rippleFoldRowsMers_cost _ _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleIncNoCout_cost _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _) ?_
  have hmid : ((splitChunks (2 * w) a).drop 1).dropLast.length = numChunks N (2 * w) - 2 := by
    simp [splitChunks_length]; omega
  simp only [hmid]
  change (⟨(numChunks N (2 * w) - 2) * (2 * w) + (w + (w + (w - 1 + (w + 0)))),
           (numChunks N (2 * w) - 2) * (2 * w) + (w + (w + (w - 1 + (w + 0))))⟩ : Count) = _
  congr 1 <;> omega

private theorem reducePairFast_elab {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true) (a : Word N) :
    ElabSpec (reducePairFast w hfast a) ((numChunks N (2 * w) - 2) * (2 * w) + (4 * w - 1)) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  unfold reducePairFast
  refine ElabSpec.eq
    (ElabSpec.bind (rippleFoldRowsMers_elab _ _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleIncNoCout_elab _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _) ?_
  have hmid : ((splitChunks (2 * w) a).drop 1).dropLast.length = numChunks N (2 * w) - 2 := by
    simp [splitChunks_length]; omega
  simp only [hmid]
  omega

private theorem reducePairFast_checked {aff : Prop} {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) (ha : aff → GF2Core.AffineW a) :
    Checked aff (reducePairFast w hfast a) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have hall : aff → ∀ r ∈ splitChunks (2 * w) a, GF2Core.AffineW r := fun h => affine_splitChunks (2 * w) (ha h)
  have hacc : aff → GF2Core.AffineW ((splitChunks (2 * w) a).getD 0 (constWord (2 * w) 0)) := fun h =>
    hall h _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 0 (by omega))
  have htop : aff → GF2Core.AffineW ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)) := fun h =>
    hall h _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 _ (by omega))
  have hmid : aff → ∀ r ∈ ((splitChunks (2 * w) a).drop 1).dropLast, GF2Core.AffineW r := fun h r hr =>
    hall h r (List.mem_of_mem_drop (List.dropLast_subset _ hr))
  unfold reducePairFast
  refine Checked.bind (rippleFoldRowsMers_checked _ htop _ _ hacc hmid) fun r2 hr2 =>
    Checked.bind (rippleAddCin_checked _ _ 1 (fun h => affine_sliceWord 0 w (hr2 h).1)
      (fun h => affine_sliceWord 0 w (hr2 h).2) (fun _ => affine_const 1)) fun rlo hrlo =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hrlo h).1)
      (fun h => affine_sliceWord w w (hr2 h).1) (fun h => (hrlo h).2)) fun rm1 hrm1 =>
    Checked.bind (rippleIncNoCout_checked _ _ (fun h => affine_notWord (hrm1 h).1)
      (fun h => affine_add (affine_const 1) (hrm1 h).2)) fun rm2 hrm2 =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hrlo h).1)
      (fun h => affine_notWord (affine_sliceWord w w (hr2 h).1))
      (fun h => affine_add (affine_const 1) (hrlo h).2)) fun _ hresF =>
    Checked.pure _ fun h => ⟨affine_notWord (hrm2 h), fun i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact (hresF h).1 i hlt
      · exact (hresF h).2⟩

private theorem reducePairFast_safe {N n : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) (ha : ReadsW n a) :
    Safe n (reducePairFast w hfast a) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have hall : ∀ r ∈ splitChunks (2 * w) a, ReadsW n r := reads_splitChunks (2 * w) ha
  have hacc : ReadsW n ((splitChunks (2 * w) a).getD 0 (constWord (2 * w) 0)) :=
    hall _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 0 (by omega))
  have htop : ReadsW n ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)) :=
    hall _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 _ (by omega))
  have hmid : ∀ r ∈ ((splitChunks (2 * w) a).drop 1).dropLast, ReadsW n r := fun r hr =>
    hall r (List.mem_of_mem_drop (List.dropLast_subset _ hr))
  unfold reducePairFast
  refine Safe.bind (rippleFoldRowsMers_safe _ htop _ _ hacc hmid) fun _ hm1 r2 hr2 =>
    Safe.bind (rippleAddCin_safe _ _ 1 (reads_sliceWord 0 w hr2.1) (reads_sliceWord 0 w hr2.2) (Reads.const _ 1))
      fun _ hm2 rlo hrlo =>
    Safe.bind (rippleAddCin_safe _ _ _ hrlo.1 ((reads_sliceWord w w hr2.1).mono hm2) hrlo.2)
      fun _ hm3 rm1 hrm1 =>
    Safe.bind (rippleIncNoCout_safe _ _ (reads_notWord hrm1.1) (Reads.add (Reads.const _ 1) hrm1.2))
      fun _ hm4 rm2 hrm2 =>
    Safe.bind (rippleAddCin_safe _ _ _ ((hrlo.1.mono hm3).mono hm4)
      (reads_notWord (((reads_sliceWord w w hr2.1).mono hm2).mono (hm3.trans hm4)))
      (Reads.add (Reads.const _ 1) ((hrlo.2.mono hm3).mono hm4))) fun _ hm5 _ hresF =>
    Safe.pure _ fun _ hm7 => ⟨reads_notWord ((hrm2.mono hm5).mono hm7), fun i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact (hresF.1.mono hm7) i hlt
      · exact hresF.2.mono hm7⟩


private theorem sliceWord_hi_setBit0 {w : ℕ} (hw : 1 ≤ w) (u : Word (2 * w)) (b : Wire) :
    sliceWord w w (setBit0 u b) = sliceWord w w u := by
  ext i hi
  simp only [sliceWord, Vector.getElem_ofFn, setBit0, show w + i ≠ 0 by omega, ↓reduceIte]

private theorem rippleFoldRowsMers_sound_hi (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (top : Word (2 * w)) :
    ∀ (acc : Word (2 * w)) (rows : List (Word (2 * w))),
      soundJudge env (rippleFoldRowsMers (by omega : 1 ≤ 2 * w) top acc rows) (fun res =>
        ((wordVal env res.1 : ℤ) + (wordVal env res.2 : ℤ)) ≡
          ((wordVal env acc : ℤ) + listWordSum env rows + (wordVal env top : ℤ)) [ZMOD (modVal .mers (2 * w) : ℤ)] ∧
        sliceWord w w res.2 = sliceWord w w top)
  | acc, [] => by
    rw [rippleFoldRowsMers]
    exact soundJudge.pure _ ⟨by simp [listWordSum], rfl⟩
  | acc, [r] => by
    rw [rippleFoldRowsMers]
    exact soundJudge.bind (rippleAddCin_sound env acc r (top[0]'(by omega))) fun res hrip =>
      soundJudge.pure _ ⟨by
        have hsb := wordVal_setBit0 env (by omega : 1 ≤ 2 * w) top res.2
        have hstep : (wordVal env res.1 : ℤ) + (res.2.eval env).val ≡
            (wordVal env acc : ℤ) + (wordVal env r : ℤ) + ((top[0]'(by omega)).eval env).val [ZMOD (modVal .mers (2 * w) : ℤ)] :=
          mod_pow2_sub1_eq _ _ _ (by have := hrip.symm; push_cast at this ⊢; linarith)
        have hsetZ : (wordVal env (setBit0 top res.2) : ℤ) =
            (wordVal env top : ℤ) + (res.2.eval env).val - ((top[0]'(by omega)).eval env).val := by omega
        change (wordVal env res.1 : ℤ) + (wordVal env (setBit0 top res.2) : ℤ) ≡
          (wordVal env acc : ℤ) + ((wordVal env r : ℤ) + 0) + (wordVal env top : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)]
        rw [hsetZ]
        have hadd := hstep.add_right ((wordVal env top : ℤ) - ((top[0]'(by omega)).eval env).val)
        convert hadd using 1 <;> ring, sliceWord_hi_setBit0 hw top res.2⟩
  | acc, r :: rNext :: rest => by
    rw [rippleFoldRowsMers]
    exact soundJudge.bind (rippleAddCin_sound env acc r (rNext[0]'(by omega))) fun res hrip =>
      soundJudge.weaken (rippleFoldRowsMers_sound_hi env hw top res.1 (setBit0 rNext res.2 :: rest)) (fun out hout => ⟨by
        have hsb := wordVal_setBit0 env (by omega : 1 ≤ 2 * w) rNext res.2
        have hstep : (wordVal env res.1 : ℤ) + (res.2.eval env).val ≡
            (wordVal env acc : ℤ) + (wordVal env r : ℤ) + ((rNext[0]'(by omega)).eval env).val [ZMOD (modVal .mers (2 * w) : ℤ)] :=
          mod_pow2_sub1_eq _ _ _ (by have := hrip.symm; push_cast at this ⊢; linarith)
        have hsetZ : (wordVal env (setBit0 rNext res.2) : ℤ) =
            (wordVal env rNext : ℤ) + (res.2.eval env).val - ((rNext[0]'(by omega)).eval env).val := by omega
        refine hout.1.trans ?_
        change (wordVal env res.1 : ℤ) + ((wordVal env (setBit0 rNext res.2) : ℤ) + listWordSum env rest) +
            (wordVal env top : ℤ) ≡
          (wordVal env acc : ℤ) + ((wordVal env r : ℤ) + ((wordVal env rNext : ℤ) + listWordSum env rest)) +
            (wordVal env top : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)]
        rw [hsetZ]
        have hadd := hstep.add_right ((wordVal env rNext : ℤ) - ((rNext[0]'(by omega)).eval env).val +
            listWordSum env rest + (wordVal env top : ℤ))
        convert hadd using 1 <;> ring, hout.2⟩)
termination_by _ rows => rows.length

private theorem rippleFoldRowsMers_complete_hi (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (top : Word (2 * w)) :
    ∀ (acc : Word (2 * w)) (rows : List (Word (2 * w))),
      completeJudge env (rippleFoldRowsMers (by omega : 1 ≤ 2 * w) top acc rows) (fun res =>
        ((wordVal env.toEnvironment res.1 : ℤ) + (wordVal env.toEnvironment res.2 : ℤ)) ≡
          ((wordVal env.toEnvironment acc : ℤ) + listWordSum env.toEnvironment rows + (wordVal env.toEnvironment top : ℤ))
          [ZMOD (modVal .mers (2 * w) : ℤ)] ∧
        sliceWord w w res.2 = sliceWord w w top)
  | acc, [] => by
    rw [rippleFoldRowsMers]
    exact completeJudge.pure _ ⟨by simp [listWordSum], rfl⟩
  | acc, [r] => by
    rw [rippleFoldRowsMers]
    exact completeJudge.bind (rippleAddCin_complete env acc r (top[0]'(by omega))) fun res hrip =>
      completeJudge.pure _ ⟨by
        have hsb := wordVal_setBit0 env.toEnvironment (by omega : 1 ≤ 2 * w) top res.2
        have hstep : (wordVal env.toEnvironment res.1 : ℤ) + (res.2.eval env.toEnvironment).val ≡
            (wordVal env.toEnvironment acc : ℤ) + (wordVal env.toEnvironment r : ℤ) +
            ((top[0]'(by omega)).eval env.toEnvironment).val [ZMOD (modVal .mers (2 * w) : ℤ)] :=
          mod_pow2_sub1_eq _ _ _ (by have := hrip.symm; push_cast at this ⊢; linarith)
        have hsetZ : (wordVal env.toEnvironment (setBit0 top res.2) : ℤ) =
            (wordVal env.toEnvironment top : ℤ) + (res.2.eval env.toEnvironment).val -
            ((top[0]'(by omega)).eval env.toEnvironment).val := by omega
        change (wordVal env.toEnvironment res.1 : ℤ) + (wordVal env.toEnvironment (setBit0 top res.2) : ℤ) ≡
          (wordVal env.toEnvironment acc : ℤ) + ((wordVal env.toEnvironment r : ℤ) + 0) +
          (wordVal env.toEnvironment top : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)]
        rw [hsetZ]
        have hadd := hstep.add_right ((wordVal env.toEnvironment top : ℤ) -
            ((top[0]'(by omega)).eval env.toEnvironment).val)
        convert hadd using 1 <;> ring, sliceWord_hi_setBit0 hw top res.2⟩
  | acc, r :: rNext :: rest => by
    rw [rippleFoldRowsMers]
    exact completeJudge.bind (rippleAddCin_complete env acc r (rNext[0]'(by omega))) fun res hrip =>
      completeJudge.weaken (rippleFoldRowsMers_complete_hi env hw top res.1 (setBit0 rNext res.2 :: rest)) (fun out hout => ⟨by
        have hsb := wordVal_setBit0 env.toEnvironment (by omega : 1 ≤ 2 * w) rNext res.2
        have hstep : (wordVal env.toEnvironment res.1 : ℤ) + (res.2.eval env.toEnvironment).val ≡
            (wordVal env.toEnvironment acc : ℤ) + (wordVal env.toEnvironment r : ℤ) +
            ((rNext[0]'(by omega)).eval env.toEnvironment).val [ZMOD (modVal .mers (2 * w) : ℤ)] :=
          mod_pow2_sub1_eq _ _ _ (by have := hrip.symm; push_cast at this ⊢; linarith)
        have hsetZ : (wordVal env.toEnvironment (setBit0 rNext res.2) : ℤ) =
            (wordVal env.toEnvironment rNext : ℤ) + (res.2.eval env.toEnvironment).val -
            ((rNext[0]'(by omega)).eval env.toEnvironment).val := by omega
        refine hout.1.trans ?_
        change (wordVal env.toEnvironment res.1 : ℤ) +
            ((wordVal env.toEnvironment (setBit0 rNext res.2) : ℤ) + listWordSum env.toEnvironment rest) +
            (wordVal env.toEnvironment top : ℤ) ≡
          (wordVal env.toEnvironment acc : ℤ) +
            ((wordVal env.toEnvironment r : ℤ) + ((wordVal env.toEnvironment rNext : ℤ) + listWordSum env.toEnvironment rest)) +
            (wordVal env.toEnvironment top : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)]
        rw [hsetZ]
        have hadd := hstep.add_right ((wordVal env.toEnvironment rNext : ℤ) -
            ((rNext[0]'(by omega)).eval env.toEnvironment).val +
            listWordSum env.toEnvironment rest + (wordVal env.toEnvironment top : ℤ))
        convert hadd using 1 <;> ring, hout.2⟩)
termination_by _ rows => rows.length

/-- The low fold was biased by one. Hence the second fold is nonzero
    including its carry. Decrementing its low word if no carry occurred is safe. -/
private theorem fastPair_room (env : Environment K) {w : ℕ} (rlo rm1 : Word w × Wire)
    {x y z : ℕ}
    (hl : x + y + (Expression.eval env (1 : Wire)).val =
        wordVal env rlo.1 + 2 ^ w * (rlo.2.eval env).val)
    (hm : wordVal env rlo.1 + z + (rlo.2.eval env).val =
        wordVal env rm1.1 + 2 ^ w * (rm1.2.eval env).val) :
    wordVal env (notWord rm1.1) + (Expression.eval env ((1 : Wire) + rm1.2)).val < 2 ^ w := by
  have hp := wordVal_notWord env rm1.1
  simp [Expression.eval, f2_not_val, show (1 : K).val = 1 by decide] at hl ⊢
  by_cases h : (rm1.2.eval env).val = 0
  · rw [h, mul_zero] at hm
    by_cases h0 : (rlo.2.eval env).val = 0
    · rw [h0, mul_zero] at hl
      omega
    · omega
  · omega

private theorem reducePairFast_arith {w : ℕ} (env : Environment K)
    {va vs2 vc2 vslo vshi vclo : ℕ}
    (hsum2 : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)])
    (hsp_s : vs2 = vslo + 2 ^ w * vshi) (hsp_c : vc2 = vclo)
    (rlo : Word w × Wire)
    (hrlo : vslo + vclo + (Expression.eval env (1 : Wire)).val =
      wordVal env rlo.1 + 2 ^ w * (rlo.2.eval env).val)
    (rm1 : Word w × Wire)
    (hrm1 : wordVal env rlo.1 + vshi + (rlo.2.eval env).val =
      wordVal env rm1.1 + 2 ^ w * (rm1.2.eval env).val)
    (rm2 : Word w)
    (hrm2 : wordVal env rm2 = wordVal env (notWord rm1.1) +
      (Expression.eval env ((1 : Wire) + rm1.2)).val)
    (resF : Word w × Wire)
    (hresF : wordVal env resF.1 + 2 ^ w * (resF.2.eval env).val + vshi + (rlo.2.eval env).val =
      wordVal env rlo.1 + 2 ^ w) :
    (wordVal env (notWord rm2) : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
    (wordVal env (resF.1.push resF.2) : ℤ) ≡ (va : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hm1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hnm := wordVal_notWord env rm1.1
  have hn := wordVal_notWord env rm2
  have hc := f2_val_lt (rm1.2.eval env)
  simp [Expression.eval, f2_not_val, show (1 : K).val = 1 by decide] at hrlo hrm2
  have hval : wordVal env (notWord rm2) + 1 = wordVal env rm1.1 + (rm1.2.eval env).val := by omega
  rw [hsp_s, hsp_c] at hsum2
  zify at hrlo hrm1 hval hresF
  constructor
  · have hm_dvd : (modVal .mers w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
      refine ⟨(2 ^ w + 1 : ℕ), ?_⟩
      simp only [modVal, Nat.cast_sub hm1, Nat.cast_sub (Nat.one_le_pow (2 * w) 2 (by decide))]
      push_cast; rw [show 2 * w = w + w by omega, pow_add]; ring
    refine Int.ModEq.trans ?_ (hsum2.of_dvd hm_dvd)
    rw [Int.modEq_iff_dvd]
    refine ⟨(vshi : ℤ) + (rlo.2.eval env).val + (rm1.2.eval env).val, ?_⟩
    simp only [modVal, Nat.cast_sub hm1]
    push_cast
    linear_combination hrlo + hrm1 - hval
  · have hf_dvd : (modVal .ferm w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
      refine ⟨(2 ^ w - 1 : ℕ), ?_⟩
      simp only [modVal, Nat.cast_sub hm1, Nat.cast_sub (Nat.one_le_pow (2 * w) 2 (by decide))]
      push_cast; rw [show 2 * w = w + w by omega, pow_add]; ring
    refine Int.ModEq.trans ?_ (hsum2.of_dvd hf_dvd)
    rw [Int.modEq_iff_dvd, wordVal_push]
    refine ⟨(vshi : ℤ) + (rlo.2.eval env).val - 1, ?_⟩
    simp only [modVal]
    push_cast
    linear_combination hrlo - hresF

theorem wordVal_split2w (env : Environment K) {w : ℕ} (u : Word (2 * w)) :
    wordVal env u = wordVal env (sliceWord 0 w u) + 2 ^ w * wordVal env (sliceWord w w u) := by
  rw [wordVal_eq_sum, wordVal_sliceWord_sum, wordVal_sliceWord_sum]
  have h2w : 2 * w = w + w := by omega
  conv_lhs => arg 1; rw [h2w]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i hi
    have hi' : i < w := Finset.mem_range.mp hi
    have hlt : i < 2 * w := by omega
    simp [hlt]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    have hi' : i < w := Finset.mem_range.mp hi
    have hlt : w + i < 2 * w := by omega
    simp [hlt, pow_add]; ring

private theorem reducePairFast_sound (env : Environment K) {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) :
    soundJudge env (reducePairFast w hfast a) (fun r =>
      (wordVal env r.1 : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal env r.2 : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have htop_hi := splitChunks_top_hi_zero a (by omega) hf.2.2 env
  unfold reducePairFast
  refine soundJudge.bind (rippleFoldRowsMers_sound_hi env (by omega : 1 ≤ w) _ _ _) fun r2 hr2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 1) fun rlo hrlo =>
    soundJudge.bind (rippleAddCin_sound env _ _ _) fun rm1 hrm1 =>
    soundJudge.bind (rippleIncNoCout_sound env (by omega) _ _
      (fastPair_room env rlo rm1 hrlo hrm1)) fun rm2 hrm2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ _) fun resF hresF =>
    soundJudge.pure _ ?_
  have hsum2 : (wordVal env r2.1 : ℤ) + (wordVal env r2.2 : ℤ) ≡
      (wordVal env a : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)] := by
    have hsplit_l := listWordSum_split_ends env (constWord (2 * w) 0) (splitChunks (2 * w) a) (by omega)
    have hc := weightedChunkSum_mod_mers env (w := 2 * w) (by omega) (splitChunks (2 * w) a)
    rw [weightedChunkSum_splitChunks env (2 * w) (by omega) a] at hc
    rw [hsplit_l] at hc
    exact hr2.1.trans hc.symm
  have hc2_hi : wordVal env (sliceWord w w r2.2) = 0 := by
    rw [hr2.2]; exact htop_hi
  have hsp_s : wordVal env r2.1 = wordVal env (sliceWord 0 w r2.1) + 2 ^ w * wordVal env (sliceWord w w r2.1) := by
    have := wordVal_split2w env (w := w) r2.1; exact this
  have hsp_c : wordVal env r2.2 = wordVal env (sliceWord 0 w r2.2) := by
    have := wordVal_split2w env (w := w) r2.2; rw [hc2_hi, mul_zero, add_zero] at this; exact this
  refine reducePairFast_arith env hsum2 hsp_s hsp_c rlo hrlo rm1 hrm1 rm2 hrm2 resF ?_
  have hn := wordVal_notWord env (sliceWord w w r2.1)
  have hc := f2_val_lt (rlo.2.eval env)
  simp only [Expression.eval, f2_not_val] at hresF
  omega

private theorem reducePairFast_complete (env : ProverEnvironment K) {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) :
    completeJudge env (reducePairFast w hfast a) (fun r =>
      (wordVal env.toEnvironment r.1 : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal env.toEnvironment r.2 : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have htop_hi := splitChunks_top_hi_zero a (by omega) hf.2.2 env.toEnvironment
  unfold reducePairFast
  refine completeJudge.bind (rippleFoldRowsMers_complete_hi env (by omega : 1 ≤ w) _ _ _) fun r2 hr2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 1) fun rlo hrlo =>
    completeJudge.bind (rippleAddCin_complete env _ _ _) fun rm1 hrm1 =>
    completeJudge.bind (rippleIncNoCout_complete env (by omega) _ _
      (fastPair_room env.toEnvironment rlo rm1 hrlo hrm1)) fun rm2 hrm2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ _) fun resF hresF =>
    completeJudge.pure _ ?_
  have hsum2 : (wordVal env.toEnvironment r2.1 : ℤ) + (wordVal env.toEnvironment r2.2 : ℤ) ≡
      (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)] := by
    have hsplit_l := listWordSum_split_ends env.toEnvironment (constWord (2 * w) 0) (splitChunks (2 * w) a) (by omega)
    have hc := weightedChunkSum_mod_mers env.toEnvironment (w := 2 * w) (by omega) (splitChunks (2 * w) a)
    rw [weightedChunkSum_splitChunks env.toEnvironment (2 * w) (by omega) a] at hc
    rw [hsplit_l] at hc
    exact hr2.1.trans hc.symm
  have hc2_hi : wordVal env.toEnvironment (sliceWord w w r2.2) = 0 := by
    rw [hr2.2]; exact htop_hi
  have hsp_s : wordVal env.toEnvironment r2.1 =
      wordVal env.toEnvironment (sliceWord 0 w r2.1) + 2 ^ w * wordVal env.toEnvironment (sliceWord w w r2.1) := by
    have := wordVal_split2w env.toEnvironment (w := w) r2.1; exact this
  have hsp_c : wordVal env.toEnvironment r2.2 = wordVal env.toEnvironment (sliceWord 0 w r2.2) := by
    have := wordVal_split2w env.toEnvironment (w := w) r2.2; rw [hc2_hi, mul_zero, add_zero] at this; exact this
  refine reducePairFast_arith env.toEnvironment hsum2 hsp_s hsp_c rlo hrlo rm1 hrm1 rm2 hrm2 resF ?_
  have hn := wordVal_notWord env.toEnvironment (sliceWord w w r2.1)
  have hc := f2_val_lt (rlo.2.eval env.toEnvironment)
  simp only [Expression.eval, f2_not_val] at hresF
  omega

/-! ### Mersenne-only fast pair reduction (omitting the Fermat output) -/

private def reducePairFastMers {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true) (a : Word N) :
    Circuit K (Word w) := do
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  let chunks2 := splitChunks (2 * w) a
  have hlen : chunks2.length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  let acc : Word (2 * w) := chunks2.getD 0 (constWord (2 * w) 0)
  let top : Word (2 * w) := chunks2.getD (chunks2.length - 1) (constWord (2 * w) 0)
  let mid : List (Word (2 * w)) := (chunks2.drop 1).dropLast
  let (s2, c2) ← rippleFoldRowsMers (by omega : 1 ≤ 2 * w) top acc mid
  let sLo : Word w := sliceWord 0 w s2
  let sHi : Word w := sliceWord w w s2
  let cLo : Word w := sliceWord 0 w c2
  let (sumLo, coutLo) ← rippleAddCin sLo cLo (1 : Wire)
  let (sM, coutM) ← rippleAddCin sumLo sHi coutLo
  let rev ← rippleIncNoCout (notWord sM) ((1 : Wire) + coutM)
  return notWord rev

private theorem reducePairFastMers_cost {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true) (a : Word N) :
    CostIs (reducePairFastMers w hfast a) ⟨(numChunks N (2 * w) - 2) * (2 * w) + (3 * w - 1),
      (numChunks N (2 * w) - 2) * (2 * w) + (3 * w - 1)⟩ := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  unfold reducePairFastMers
  refine costIs_eq
    (CostIs.bind (rippleFoldRowsMers_cost _ _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleIncNoCout_cost _ _) fun _ => CostIs.pure _) ?_
  have hmid : ((splitChunks (2 * w) a).drop 1).dropLast.length = numChunks N (2 * w) - 2 := by
    simp [splitChunks_length]; omega
  simp only [hmid]
  change (⟨(numChunks N (2 * w) - 2) * (2 * w) + (w + (w + (w - 1))),
           (numChunks N (2 * w) - 2) * (2 * w) + (w + (w + (w - 1)))⟩ : Count) = _
  congr 1 <;> omega

private theorem reducePairFastMers_elab {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true) (a : Word N) :
    ElabSpec (reducePairFastMers w hfast a) ((numChunks N (2 * w) - 2) * (2 * w) + (3 * w - 1)) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  unfold reducePairFastMers
  refine ElabSpec.eq
    (ElabSpec.bind (rippleFoldRowsMers_elab _ _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleIncNoCout_elab _ _) fun _ => ElabSpec.pure _) ?_
  have hmid : ((splitChunks (2 * w) a).drop 1).dropLast.length = numChunks N (2 * w) - 2 := by
    simp [splitChunks_length]; omega
  simp only [hmid]
  omega

private theorem reducePairFastMers_checked {aff : Prop} {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) (ha : aff → GF2Core.AffineW a) :
    Checked aff (reducePairFastMers w hfast a) (fun r => GF2Core.AffineW r) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have hall : aff → ∀ r ∈ splitChunks (2 * w) a, GF2Core.AffineW r := fun h => affine_splitChunks (2 * w) (ha h)
  have hacc : aff → GF2Core.AffineW ((splitChunks (2 * w) a).getD 0 (constWord (2 * w) 0)) := fun h =>
    hall h _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 0 (by omega))
  have htop : aff → GF2Core.AffineW ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)) := fun h =>
    hall h _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 _ (by omega))
  have hmid : aff → ∀ r ∈ ((splitChunks (2 * w) a).drop 1).dropLast, GF2Core.AffineW r := fun h r hr =>
    hall h r (List.mem_of_mem_drop (List.dropLast_subset _ hr))
  unfold reducePairFastMers
  refine Checked.bind (rippleFoldRowsMers_checked _ htop _ _ hacc hmid) fun r2 hr2 =>
    Checked.bind (rippleAddCin_checked _ _ 1 (fun h => affine_sliceWord 0 w (hr2 h).1)
      (fun h => affine_sliceWord 0 w (hr2 h).2) (fun _ => affine_const 1)) fun rlo hrlo =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hrlo h).1)
      (fun h => affine_sliceWord w w (hr2 h).1) (fun h => (hrlo h).2)) fun rm1 hrm1 =>
    Checked.bind (rippleIncNoCout_checked _ _ (fun h => affine_notWord (hrm1 h).1)
      (fun h => affine_add (affine_const 1) (hrm1 h).2)) fun rm2 hrm2 =>
    Checked.pure _ (fun h => affine_notWord (hrm2 h))

private theorem reducePairFastMers_safe {N n : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) (ha : ReadsW n a) :
    Safe n (reducePairFastMers w hfast a) (fun m r => ReadsW m r) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have hall : ∀ r ∈ splitChunks (2 * w) a, ReadsW n r := reads_splitChunks (2 * w) ha
  have hacc : ReadsW n ((splitChunks (2 * w) a).getD 0 (constWord (2 * w) 0)) :=
    hall _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 0 (by omega))
  have htop : ReadsW n ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)) :=
    hall _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 _ (by omega))
  have hmid : ∀ r ∈ ((splitChunks (2 * w) a).drop 1).dropLast, ReadsW n r := fun r hr =>
    hall r (List.mem_of_mem_drop (List.dropLast_subset _ hr))
  unfold reducePairFastMers
  refine Safe.bind (rippleFoldRowsMers_safe _ htop _ _ hacc hmid) fun _ hm1 r2 hr2 =>
    Safe.bind (rippleAddCin_safe _ _ 1 (reads_sliceWord 0 w hr2.1) (reads_sliceWord 0 w hr2.2) (Reads.const _ 1))
      fun _ hm2 rlo hrlo =>
    Safe.bind (rippleAddCin_safe _ _ _ hrlo.1 ((reads_sliceWord w w hr2.1).mono hm2) hrlo.2)
      fun _ hm3 rm1 hrm1 =>
    Safe.bind (rippleIncNoCout_safe _ _ (reads_notWord hrm1.1) (Reads.add (Reads.const _ 1) hrm1.2))
      fun _ hm4 rm2 hrm2 =>
    Safe.pure _ fun _ hm7 => reads_notWord (hrm2.mono hm7)

private theorem reducePairFastMers_arith {w : ℕ} (env : Environment K)
    {va vs2 vc2 vslo vshi vclo : ℕ}
    (hsum2 : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)])
    (hsp_s : vs2 = vslo + 2 ^ w * vshi) (hsp_c : vc2 = vclo)
    (rlo : Word w × Wire)
    (hrlo : vslo + vclo + (Expression.eval env (1 : Wire)).val =
      wordVal env rlo.1 + 2 ^ w * (rlo.2.eval env).val)
    (rm1 : Word w × Wire)
    (hrm1 : wordVal env rlo.1 + vshi + (rlo.2.eval env).val =
      wordVal env rm1.1 + 2 ^ w * (rm1.2.eval env).val)
    (rm2 : Word w)
    (hrm2 : wordVal env rm2 = wordVal env (notWord rm1.1) +
      (Expression.eval env ((1 : Wire) + rm1.2)).val) :
    (wordVal env (notWord rm2) : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hm1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hnm := wordVal_notWord env rm1.1
  have hn := wordVal_notWord env rm2
  have hc := f2_val_lt (rm1.2.eval env)
  simp [Expression.eval, f2_not_val, show (1 : K).val = 1 by decide] at hrlo hrm2
  have hval : wordVal env (notWord rm2) + 1 = wordVal env rm1.1 + (rm1.2.eval env).val := by omega
  rw [hsp_s, hsp_c] at hsum2
  zify at hrlo hrm1 hval
  have hm_dvd : (modVal .mers w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
    refine ⟨(2 ^ w + 1 : ℕ), ?_⟩
    simp only [modVal, Nat.cast_sub hm1, Nat.cast_sub (Nat.one_le_pow (2 * w) 2 (by decide))]
    push_cast; rw [show 2 * w = w + w by omega, pow_add]; ring
  refine Int.ModEq.trans ?_ (hsum2.of_dvd hm_dvd)
  rw [Int.modEq_iff_dvd]
  refine ⟨(vshi : ℤ) + (rlo.2.eval env).val + (rm1.2.eval env).val, ?_⟩
  simp only [modVal, Nat.cast_sub hm1]
  push_cast
  linear_combination hrlo + hrm1 - hval

private theorem reducePairFastMers_sound (env : Environment K) {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) :
    soundJudge env (reducePairFastMers w hfast a) (fun r =>
      (wordVal env r : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)]) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have htop_hi := splitChunks_top_hi_zero a (by omega) hf.2.2 env
  unfold reducePairFastMers
  refine soundJudge.bind (rippleFoldRowsMers_sound_hi env (by omega : 1 ≤ w) _ _ _) fun r2 hr2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 1) fun rlo hrlo =>
    soundJudge.bind (rippleAddCin_sound env _ _ _) fun rm1 hrm1 =>
    soundJudge.bind (rippleIncNoCout_sound env (by omega) _ _
      (fastPair_room env rlo rm1 hrlo hrm1)) fun rm2 hrm2 =>
    soundJudge.pure _ ?_
  have hsum2 : (wordVal env r2.1 : ℤ) + (wordVal env r2.2 : ℤ) ≡
      (wordVal env a : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)] := by
    have hsplit_l := listWordSum_split_ends env (constWord (2 * w) 0) (splitChunks (2 * w) a) (by omega)
    have hc := weightedChunkSum_mod_mers env (w := 2 * w) (by omega) (splitChunks (2 * w) a)
    rw [weightedChunkSum_splitChunks env (2 * w) (by omega) a] at hc
    rw [hsplit_l] at hc
    exact hr2.1.trans hc.symm
  have hc2_hi : wordVal env (sliceWord w w r2.2) = 0 := by
    rw [hr2.2]; exact htop_hi
  have hsp_s : wordVal env r2.1 = wordVal env (sliceWord 0 w r2.1) + 2 ^ w * wordVal env (sliceWord w w r2.1) := by
    have := wordVal_split2w env (w := w) r2.1; exact this
  have hsp_c : wordVal env r2.2 = wordVal env (sliceWord 0 w r2.2) := by
    have := wordVal_split2w env (w := w) r2.2; rw [hc2_hi, mul_zero, add_zero] at this; exact this
  exact reducePairFastMers_arith env hsum2 hsp_s hsp_c rlo hrlo rm1 hrm1 rm2 hrm2

private theorem reducePairFastMers_complete (env : ProverEnvironment K) {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) :
    completeJudge env (reducePairFastMers w hfast a) (fun r =>
      (wordVal env.toEnvironment r : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers w : ℤ)]) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w :=
    of_decide_eq_true hfast
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have htop_hi := splitChunks_top_hi_zero a (by omega) hf.2.2 env.toEnvironment
  unfold reducePairFastMers
  refine completeJudge.bind (rippleFoldRowsMers_complete_hi env (by omega : 1 ≤ w) _ _ _) fun r2 hr2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 1) fun rlo hrlo =>
    completeJudge.bind (rippleAddCin_complete env _ _ _) fun rm1 hrm1 =>
    completeJudge.bind (rippleIncNoCout_complete env (by omega) _ _
      (fastPair_room env.toEnvironment rlo rm1 hrlo hrm1)) fun rm2 hrm2 =>
    completeJudge.pure _ ?_
  have hsum2 : (wordVal env.toEnvironment r2.1 : ℤ) + (wordVal env.toEnvironment r2.2 : ℤ) ≡
      (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)] := by
    have hsplit_l := listWordSum_split_ends env.toEnvironment (constWord (2 * w) 0) (splitChunks (2 * w) a) (by omega)
    have hc := weightedChunkSum_mod_mers env.toEnvironment (w := 2 * w) (by omega) (splitChunks (2 * w) a)
    rw [weightedChunkSum_splitChunks env.toEnvironment (2 * w) (by omega) a] at hc
    rw [hsplit_l] at hc
    exact hr2.1.trans hc.symm
  have hc2_hi : wordVal env.toEnvironment (sliceWord w w r2.2) = 0 := by
    rw [hr2.2]; exact htop_hi
  have hsp_s : wordVal env.toEnvironment r2.1 =
      wordVal env.toEnvironment (sliceWord 0 w r2.1) + 2 ^ w * wordVal env.toEnvironment (sliceWord w w r2.1) := by
    have := wordVal_split2w env.toEnvironment (w := w) r2.1; exact this
  have hsp_c : wordVal env.toEnvironment r2.2 = wordVal env.toEnvironment (sliceWord 0 w r2.2) := by
    have := wordVal_split2w env.toEnvironment (w := w) r2.2; rw [hc2_hi, mul_zero, add_zero] at this; exact this
  exact reducePairFastMers_arith env.toEnvironment hsum2 hsp_s hsp_c rlo hrlo rm1 hrm1 rm2 hrm2

def reducePairMers {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true) (a : Word N) : Circuit K (Word w) :=
  reducePairFastMers w hfast a

def reducePairMersCost (N w : ℕ) : Count :=
  ⟨(numChunks N (2 * w) - 2) * (2 * w) + (3 * w - 1),
   (numChunks N (2 * w) - 2) * (2 * w) + (3 * w - 1)⟩

def reducePairMersElab (N w : ℕ) : ℕ :=
  (numChunks N (2 * w) - 2) * (2 * w) + (3 * w - 1)

theorem reducePairMers_cost {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true) (a : Word N) :
    CostIs (reducePairMers w hfast a) (reducePairMersCost N w) :=
  reducePairFastMers_cost w hfast a

theorem reducePairMers_elab {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true) (a : Word N) :
    ElabSpec (reducePairMers w hfast a) (reducePairMersElab N w) :=
  reducePairFastMers_elab w hfast a

theorem reducePairMers_checked {aff : Prop} {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) (ha : aff → GF2Core.AffineW a) :
    Checked aff (reducePairMers w hfast a) (fun r => GF2Core.AffineW r) :=
  reducePairFastMers_checked w hfast a ha

theorem reducePairMers_safe {N n : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) (ha : ReadsW n a) :
    Safe n (reducePairMers w hfast a) (fun m r => ReadsW m r) :=
  reducePairFastMers_safe w hfast a ha

theorem reducePairMers_sound (env : Environment K) {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) :
    soundJudge env (reducePairMers w hfast a) (fun r =>
      (wordVal env r : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)]) :=
  reducePairFastMers_sound env w hfast a

theorem reducePairMers_complete (env : ProverEnvironment K) {N : ℕ} (w : ℕ) (hfast : isFastPair N w = true)
    (a : Word N) :
    completeJudge env (reducePairMers w hfast a) (fun r =>
      (wordVal env.toEnvironment r : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers w : ℤ)]) :=
  reducePairFastMers_complete env w hfast a

/-! ### Ripple-Fold `r = 1` Fast Path for `reducePair` (`cHi` has at most 1 bit: `b = top[w]`) -/

private def majGate (a b d : Wire) : Circuit K Wire := do
  let t ← andGate (a + d) (b + d)
  return t + d

private theorem majGate_cost (a b d : Wire) : CostIs (majGate a b d) ⟨1, 1⟩ := by
  unfold majGate
  exact costIs_eq (CostIs.bind (andGate_cost _ _) fun _ => CostIs.pure _) (by rfl)

private theorem majGate_elab (a b d : Wire) : ElabSpec (majGate a b d) 1 := by
  unfold majGate
  exact ElabSpec.eq (ElabSpec.bind (ElabSpec.eq (l₂ := 1) (andGate_elab _ _) rfl) fun _ => ElabSpec.pure _) (by omega)

private theorem majGate_checked {aff : Prop} (a b d : Wire)
    (ha : aff → Affine a) (hb : aff → Affine b) (hd : aff → Affine d) :
    Checked aff (majGate a b d) (fun r => Affine r) := by
  unfold majGate
  exact Checked.bind (andGate_checked _ _ (fun h => affine_add (ha h) (hd h)) (fun h => affine_add (hb h) (hd h)))
    fun _ ht => Checked.pure _ fun h => affine_add (ht h) (hd h)

private theorem majGate_safe {n : ℕ} (a b d : Wire)
    (ha : Reads n a) (hb : Reads n b) (hd : Reads n d) :
    Safe n (majGate a b d) (fun m r => Reads m r) := by
  unfold majGate
  exact Safe.bind (andGate_safe _ _ (Reads.add ha hd) (Reads.add hb hd))
    fun _ hm _ ht => Safe.pure _ fun _ hm2 => Reads.add (ht.mono hm2) (hd.mono (hm.trans hm2))

private theorem f2_maj_val (a b d : F p2) :
    ((a + b + d).val : ℕ) + 2 * (((a + d) * (b + d) + d).val : ℕ) = a.val + b.val + d.val := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;> rcases f2_cases d with rfl | rfl <;> decide

private theorem majGate_sound (env : Environment K) (a b d : Wire) :
    soundJudge env (majGate a b d) (fun r =>
      ((a + b + d).eval env).val + 2 * (r.eval env).val =
        (a.eval env).val + (b.eval env).val + (d.eval env).val) := by
  unfold majGate
  exact soundJudge.bind (andGate_sound env _ _) fun t ht =>
    soundJudge.pure _ (by
      have h := f2_maj_val (a.eval env) (b.eval env) (d.eval env)
      have hev : (t + d).eval env = (a.eval env + d.eval env) * (b.eval env + d.eval env) + d.eval env := by
        simpa [Expression.eval] using congrArg (· + d.eval env) ht
      rw [hev]; simpa [Expression.eval] using h)

private theorem majGate_complete (env : ProverEnvironment K) (a b d : Wire) :
    completeJudge env (majGate a b d) (fun r =>
      ((a + b + d).eval env.toEnvironment).val + 2 * (r.eval env.toEnvironment).val =
        (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val + (d.eval env.toEnvironment).val) := by
  unfold majGate
  exact completeJudge.bind (andGate_complete env _ _) fun t ht =>
    completeJudge.pure _ (by
      have h := f2_maj_val (a.eval env.toEnvironment) (b.eval env.toEnvironment) (d.eval env.toEnvironment)
      have hev : (t + d).eval env.toEnvironment =
          (a.eval env.toEnvironment + d.eval env.toEnvironment) *
          (b.eval env.toEnvironment + d.eval env.toEnvironment) + d.eval env.toEnvironment := by
        simpa [Expression.eval] using congrArg (· + d.eval env.toEnvironment) ht
      rw [hev]; simpa [Expression.eval] using h)

private def csaRawCarries {w : ℕ} (a b d : Word w) : (k : ℕ) → k ≤ w → Circuit K (Vector Wire k)
  | 0, _ => return #v[]
  | k + 1, hk => do
    let rest ← csaRawCarries a b d k (by omega)
    let ck ← majGate (a[k]'(by omega)) (b[k]'(by omega)) (d[k]'(by omega))
    return rest.push ck

private theorem csaRawCarries_cost {w : ℕ} (a b d : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), CostIs (csaRawCarries a b d k hk) ⟨k, k⟩
  | 0, _ => CostIs.pure _
  | k + 1, hk => by
    unfold csaRawCarries
    exact costIs_eq (CostIs.bind (csaRawCarries_cost a b d k (by omega)) fun _ =>
      CostIs.bind (majGate_cost _ _ _) fun _ => CostIs.pure _) (by change Count.mk (k + (1 + 0)) (k + (1 + 0)) = _; congr 1 <;> omega)

private theorem csaRawCarries_elab {w : ℕ} (a b d : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), ElabSpec (csaRawCarries a b d k hk) k
  | 0, _ => ElabSpec.pure _
  | k + 1, hk => by
    unfold csaRawCarries
    exact ElabSpec.eq (ElabSpec.bind (csaRawCarries_elab a b d k (by omega)) fun _ =>
      ElabSpec.bind (majGate_elab _ _ _) fun _ => ElabSpec.pure _) (by omega)

private theorem csaRawCarries_checked {aff : Prop} {w : ℕ} (a b d : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hd : aff → GF2Core.AffineW d) :
    ∀ (k : ℕ) (hk : k ≤ w), Checked aff (csaRawCarries a b d k hk) (fun r => GF2Core.AffineW r)
  | 0, _ => Checked.pure _ fun _ i hi => by omega
  | k + 1, hk => by
    unfold csaRawCarries
    exact Checked.bind (csaRawCarries_checked a b d ha hb hd k (by omega)) fun rest hrest =>
      Checked.bind (majGate_checked _ _ _ (fun h => ha h k (by omega)) (fun h => hb h k (by omega))
        (fun h => hd h k (by omega))) fun ck hck =>
      Checked.pure _ fun h i hi => by
        rw [Vector.getElem_push]; split_ifs with hlt
        · exact hrest h i hlt
        · exact hck h

private theorem csaRawCarries_safe {n w : ℕ} (a b d : Word w)
    (ha : ReadsW n a) (hb : ReadsW n b) (hd : ReadsW n d) :
    ∀ (k : ℕ) (hk : k ≤ w), Safe n (csaRawCarries a b d k hk) (fun m r => ReadsW m r)
  | 0, _ => Safe.pure _ fun _ _ i hi => by omega
  | k + 1, hk => by
    unfold csaRawCarries
    exact Safe.bind (csaRawCarries_safe a b d ha hb hd k (by omega)) fun _ hm1 rest hrest =>
      Safe.bind (majGate_safe _ _ _ ((ha k (by omega)).mono hm1) ((hb k (by omega)).mono hm1)
        ((hd k (by omega)).mono hm1)) fun _ hm2 ck hck =>
      Safe.pure _ fun _ hm3 i hi => by
        rw [Vector.getElem_push]; split_ifs with hlt
        · exact (hrest i hlt).mono (hm2.trans hm3)
        · exact hck.mono hm3

private theorem csaRawCarries_sound (env : Environment K) {w : ℕ} (a b d : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), soundJudge env (csaRawCarries a b d k hk) (fun cs =>
      ∀ i (hi : i < k),
        ((a[i]'(by omega) + b[i]'(by omega) + d[i]'(by omega)).eval env).val + 2 * ((cs[i]'hi).eval env).val =
          ((a[i]'(by omega)).eval env).val + ((b[i]'(by omega)).eval env).val + ((d[i]'(by omega)).eval env).val)
  | 0, _ => soundJudge.pure _ fun _ hi => by omega
  | k + 1, hk => by
    unfold csaRawCarries
    exact soundJudge.bind (csaRawCarries_sound env a b d k (by omega)) fun rest hrest =>
      soundJudge.bind (majGate_sound env _ _ _) fun ck hck =>
      soundJudge.pure _ fun i hi => by
        rw [Vector.getElem_push]; split_ifs with hlt
        · exact hrest i hlt
        · have : i = k := by omega
          subst this; exact hck

private theorem csaRawCarries_complete (env : ProverEnvironment K) {w : ℕ} (a b d : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), completeJudge env (csaRawCarries a b d k hk) (fun cs =>
      ∀ i (hi : i < k),
        ((a[i]'(by omega) + b[i]'(by omega) + d[i]'(by omega)).eval env.toEnvironment).val +
          2 * ((cs[i]'hi).eval env.toEnvironment).val =
        ((a[i]'(by omega)).eval env.toEnvironment).val +
          ((b[i]'(by omega)).eval env.toEnvironment).val +
          ((d[i]'(by omega)).eval env.toEnvironment).val)
  | 0, _ => completeJudge.pure _ fun _ hi => by omega
  | k + 1, hk => by
    unfold csaRawCarries
    exact completeJudge.bind (csaRawCarries_complete env a b d k (by omega)) fun rest hrest =>
      completeJudge.bind (majGate_complete env _ _ _) fun ck hck =>
      completeJudge.pure _ fun i hi => by
        rw [Vector.getElem_push]; split_ifs with hlt
        · exact hrest i hlt
        · have : i = k := by omega
          subst this; exact hck

private theorem csaRaw_val (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b d : Word w) (cs : Vector Wire w)
    (hcs : ∀ i (hi : i < w),
      ((a[i]'hi + b[i]'hi + d[i]'hi).eval env).val + 2 * ((cs[i]'hi).eval env).val =
        ((a[i]'hi).eval env).val + ((b[i]'hi).eval env).val + ((d[i]'hi).eval env).val) :
    wordVal env (Vector.ofFn fun i : Fin w => a[i] + b[i] + d[i]) +
    wordVal env (Vector.ofFn fun i : Fin w => if i.val = 0 then (0 : Wire) else cs[i.val - 1]'(by omega)) +
    2 ^ w * ((cs[w - 1]'(by omega)).eval env).val =
      wordVal env a + wordVal env b + wordVal env d := by
  have hw_eq : ∀ (u : Word w), wordVal env u = ∑ i ∈ Finset.range w, (if h : i < w then ((u[i]'h).eval env).val else 0) * 2 ^ i := by
    intro u; unfold wordVal toNat wordAt
    apply Finset.sum_congr rfl; intro i hi
    have hlt : i < w := Finset.mem_range.mp hi
    simp only [Nat.mul_zero, Nat.zero_add, dif_pos hlt, Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem hlt,
      Option.getD_some, Vector.getElem_map]
  have hshift : wordVal env (Vector.ofFn fun i : Fin w => if i.val = 0 then (0 : Wire) else cs[i.val - 1]'(by omega)) +
      2 ^ w * ((cs[w - 1]'(by omega)).eval env).val =
      ∑ i ∈ Finset.range w, 2 * (if h : i < w then ((cs[i]'h).eval env).val else 0) * 2 ^ i := by
    cases w with
    | zero => omega
    | succ m =>
      rw [hw_eq]
      have hL : ∑ i ∈ Finset.range (m + 1),
          (if h : i < m + 1 then (((Vector.ofFn fun j : Fin (m + 1) => if j.val = 0 then (0 : Wire) else cs[j.val - 1]'(by omega))[i]'h).eval env).val else 0) * 2 ^ i =
          ∑ i ∈ Finset.range m, ((if h : i < m then ((cs[i]'(Nat.lt_succ_of_lt h)).eval env).val * 2 ^ (i + 1) else 0)) := by
        rw [Finset.sum_range_succ']
        simp only [dif_pos (by omega : 0 < m + 1), Vector.getElem_ofFn, ↓reduceIte, Expression.eval,
          ZMod.val_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl; intro i hi
        have hi' : i < m := Finset.mem_range.mp hi
        have hlt : i + 1 < m + 1 := Nat.succ_lt_succ hi'
        simp only [dif_pos hlt, dif_pos hi', Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel]
      have hR : ∑ i ∈ Finset.range (m + 1), 2 * (if h : i < m + 1 then ((cs[i]'h).eval env).val else 0) * 2 ^ i =
          ∑ i ∈ Finset.range m, ((if h : i < m then ((cs[i]'(Nat.lt_succ_of_lt h)).eval env).val * 2 ^ (i + 1) else 0)) +
          2 ^ (m + 1) * ((cs[m]'(by omega)).eval env).val := by
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl; intro i hi
          have hi' : i < m := Finset.mem_range.mp hi
          simp only [dif_pos (by omega : i < m + 1), dif_pos hi', pow_succ]; ring
        · simp only [dif_pos (by omega : m < m + 1), pow_succ]; ring
      rw [hL, hR]; simp only [Nat.add_sub_cancel]
  rw [add_assoc, hshift, hw_eq, hw_eq a, hw_eq b, hw_eq d]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i hi
  have hlt : i < w := Finset.mem_range.mp hi
  simp only [dif_pos hlt, Vector.getElem_ofFn]
  have := hcs i hlt
  calc ((a[i] + b[i] + d[i]).eval env).val * 2 ^ i + 2 * ((cs[i]'hlt).eval env).val * 2 ^ i
      = (((a[i] + b[i] + d[i]).eval env).val + 2 * ((cs[i]'hlt).eval env).val) * 2 ^ i := by ring
    _ = ((a[i].eval env).val + (b[i].eval env).val + (d[i].eval env).val) * 2 ^ i := by rw [this]
    _ = (a[i].eval env).val * 2 ^ i + (b[i].eval env).val * 2 ^ i + (d[i].eval env).val * 2 ^ i := by ring

private def isR1Pair (N w : ℕ) : Bool :=
  decide (2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧
    N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w + 1)

private def reducePairR1 {N : ℕ} (w : ℕ) (hr1 : isR1Pair N w = true) (a : Word N) :
    Circuit K (Word w × Word (w + 1)) := do
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧
      N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w + 1 := of_decide_eq_true hr1
  let chunks2 := splitChunks (2 * w) a
  have hlen : chunks2.length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  let acc : Word (2 * w) := chunks2.getD 0 (constWord (2 * w) 0)
  let top : Word (2 * w) := chunks2.getD (chunks2.length - 1) (constWord (2 * w) 0)
  let mid : List (Word (2 * w)) := (chunks2.drop 1).dropLast
  let (s2, c2) ← rippleFoldRowsMers (by omega : 1 ≤ 2 * w) top acc mid
  let sLo : Word w := sliceWord 0 w s2
  let sHi : Word w := sliceWord w w s2
  let cLo : Word w := sliceWord 0 w c2
  let bBit : Wire := c2[w]'(by omega)
  let (sumLo, coutLo) ← rippleAddCin sLo cLo (0 : Wire)
  let (sM, coutM) ← rippleAddCin sumLo sHi coutLo
  let bWord : Word w := Vector.ofFn fun i : Fin w => if i.val = 0 then bBit else 0
  let (sM2, coutM2) ← rippleAddCin sM bWord coutM
  let bit1Carry ← andGate (sM2[0]'(by omega)) coutM2
  let resM : Word w := Vector.ofFn fun i : Fin w =>
    if i.val = 0 then sM2[0]'(by omega) + coutM2
    else if i.val = 1 then sM2[1]'(by omega) + bit1Carry
    else sM2[i]
  let d1 ← andGate ((1 : Wire) + coutLo) ((1 : Wire) + bBit)
  let dWord : Word w := Vector.ofFn fun i : Fin w =>
    if i.val = 0 then coutLo + bBit else if i.val = 1 then d1 else 0
  let notSHi : Word w := notWord sHi
  let cs ← csaRawCarries sumLo notSHi dWord w le_rfl
  let sf : Word w := Vector.ofFn fun i : Fin w => sumLo[i] + notSHi[i] + dWord[i]
  let cf : Word w := Vector.ofFn fun i : Fin w => if i.val = 0 then (0 : Wire) else cs[i.val - 1]'(by omega)
  let cw : Wire := cs[w - 1]'(by omega)
  let (sumF, coutF) ← rippleAddCin sf cf (0 : Wire)
  let both ← andGate coutF cw
  let resFLo : Word w := Vector.ofFn fun i : Fin w => sumF[i] + both
  return (resM, resFLo.push (coutF + cw))

private theorem splitChunks_top_hi_r1 {N w : ℕ} (a : Word N)
    (h1 : 1 ≤ numChunks N (2 * w)) (hw : 2 ≤ w)
    (h2 : N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w + 1) (env : Environment K) :
    let chunks2 := splitChunks (2 * w) a
    let top := chunks2.getD (chunks2.length - 1) (constWord (2 * w) 0)
    wordVal env (sliceWord w w top) = ((top[w]'(by omega)).eval env).val := by
  intro chunks2 top
  have hlen : chunks2.length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have htop : top = sliceWord ((numChunks N (2 * w) - 1) * (2 * w)) (2 * w) a := by
    have h := splitChunksAux_getD_eq (2 * w) a (constWord (2 * w) 0)
      (numChunks N (2 * w)) 0 (numChunks N (2 * w) - 1) (by omega)
    change chunks2.getD (chunks2.length - 1) (constWord (2 * w) 0) = _
    rw [hlen]
    simpa only [chunks2, splitChunks, zero_add] using h
  unfold wordVal toNat wordAt
  simp only [Nat.mul_zero, Nat.zero_add]
  have hmem : 0 ∈ Finset.range w := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem]
  have htail : ∑ i ∈ (Finset.range w).erase 0,
      Challenge.F2Bits.bitAt ((sliceWord w w top).map (Expression.eval env)) i * 2 ^ i = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hiw : i < w := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    have hge : N ≤ (numChunks N (2 * w) - 1) * (2 * w) + (w + i) := by omega
    simp only [htop, Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem hiw,
      Option.getD_some, Vector.getElem_map, sliceWord, Vector.getElem_ofFn,
      show w + i < 2 * w by omega, show ¬((numChunks N (2 * w) - 1) * (2 * w) + (w + i) < N) by omega,
      ↓reduceDIte, Expression.eval, ZMod.val_zero, zero_mul]
  rw [htail, add_zero]
  simp only [Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem (by omega : 0 < w),
    Option.getD_some, Vector.getElem_map, sliceWord, Vector.getElem_ofFn,
    Nat.add_zero, show w < 2 * w by omega, ↓reduceDIte, pow_zero, mul_one]

private theorem reducePairR1_cost {N : ℕ} (w : ℕ) (hr1 : isR1Pair N w = true) (a : Word N) :
    CostIs (reducePairR1 w hr1 a) ⟨(numChunks N (2 * w) - 2) * (2 * w) + 5 * w + 3,
      (numChunks N (2 * w) - 2) * (2 * w) + 5 * w + 3⟩ := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧
      N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w + 1 := of_decide_eq_true hr1
  unfold reducePairR1
  refine costIs_eq
    (CostIs.bind (rippleFoldRowsMers_cost _ _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (andGate_cost _ _) fun _ =>
     CostIs.bind (andGate_cost _ _) fun _ =>
     CostIs.bind (csaRawCarries_cost _ _ _ w le_rfl) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (andGate_cost _ _) fun _ => CostIs.pure _) ?_
  have hmid : ((splitChunks (2 * w) a).drop 1).dropLast.length = numChunks N (2 * w) - 2 := by
    simp [splitChunks_length]; omega
  simp only [hmid]
  change (⟨(numChunks N (2 * w) - 2) * (2 * w) + (w + (w + (w + (1 + (1 + (w + (w + (1 + 0)))))))),
           (numChunks N (2 * w) - 2) * (2 * w) + (w + (w + (w + (1 + (1 + (w + (w + (1 + 0))))))))⟩ : Count) = _
  congr 1 <;> omega

private theorem reducePairR1_elab {N : ℕ} (w : ℕ) (hr1 : isR1Pair N w = true) (a : Word N) :
    ElabSpec (reducePairR1 w hr1 a) ((numChunks N (2 * w) - 2) * (2 * w) + 5 * w + 3) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧
      N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w + 1 := of_decide_eq_true hr1
  unfold reducePairR1
  refine ElabSpec.eq
    (ElabSpec.bind (rippleFoldRowsMers_elab _ _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (andGate_elab _ _) fun _ =>
     ElabSpec.bind (andGate_elab _ _) fun _ =>
     ElabSpec.bind (csaRawCarries_elab _ _ _ w le_rfl) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (andGate_elab _ _) fun _ => ElabSpec.pure _) ?_
  have hmid : ((splitChunks (2 * w) a).drop 1).dropLast.length = numChunks N (2 * w) - 2 := by
    simp [splitChunks_length]; omega
  simp only [hmid]; omega

private theorem reducePairR1_checked {aff : Prop} {N : ℕ} (w : ℕ) (hr1 : isR1Pair N w = true)
    (a : Word N) (ha : aff → GF2Core.AffineW a) :
    Checked aff (reducePairR1 w hr1 a) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧
      N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w + 1 := of_decide_eq_true hr1
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have hall : aff → ∀ r ∈ splitChunks (2 * w) a, GF2Core.AffineW r := fun h => affine_splitChunks (2 * w) (ha h)
  have hacc : aff → GF2Core.AffineW ((splitChunks (2 * w) a).getD 0 (constWord (2 * w) 0)) := fun h =>
    hall h _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 0 (by omega))
  have htop : aff → GF2Core.AffineW ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)) := fun h =>
    hall h _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 _ (by omega))
  have hmid : aff → ∀ r ∈ ((splitChunks (2 * w) a).drop 1).dropLast, GF2Core.AffineW r := fun h r hr =>
    hall h r (List.mem_of_mem_drop (List.dropLast_subset _ hr))
  unfold reducePairR1
  refine Checked.bind (rippleFoldRowsMers_checked _ htop _ _ hacc hmid) fun r2 hr2 =>
    Checked.bind (rippleAddCin_checked _ _ 0 (fun h => affine_sliceWord 0 w (hr2 h).1)
      (fun h => affine_sliceWord 0 w (hr2 h).2) (fun _ => affine_const 0)) fun rlo hrlo =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hrlo h).1)
      (fun h => affine_sliceWord w w (hr2 h).1) (fun h => (hrlo h).2)) fun rm1 hrm1 =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hrm1 h).1)
      (fun h i _ => by simp only [Vector.getElem_ofFn]; split_ifs; exact (hr2 h).2 w (by omega); exact affine_const 0)
      (fun h => (hrm1 h).2)) fun rm2 hrm2 =>
    Checked.bind (andGate_checked _ _ (fun h => (hrm2 h).1 0 (by omega)) (fun h => (hrm2 h).2)) fun _ hbit1 =>
    Checked.bind (andGate_checked _ _ (fun h => affine_add (affine_const 1) (hrlo h).2)
      (fun h => affine_add (affine_const 1) ((hr2 h).2 w (by omega)))) fun _ hd1 =>
    Checked.bind (csaRawCarries_checked _ _ _ (fun h => (hrlo h).1)
      (fun h => affine_notWord (affine_sliceWord w w (hr2 h).1))
      (fun h i hi => by
        change Affine ((Vector.ofFn fun j : Fin w => if j.val = 0 then rlo.2 + r2.2[w]'(by omega) else if j.val = 1 then _ else 0)[i]'hi)
        change Affine ((Vector.ofFn fun j : Fin w => if j.val = 0 then rlo.2 + r2.2[w]'(by omega) else if j.val = 1 then _ else 0)[i]'hi)
        rw [Vector.getElem_ofFn]; split_ifs
        · exact affine_add (hrlo h).2 ((hr2 h).2 w (by omega))
        · exact hd1 h
        · exact affine_const 0) w le_rfl) fun cs hcs =>
    Checked.bind (rippleAddCin_checked _ _ 0
      (fun h i hi => by
        simp only [Vector.getElem_ofFn]
        refine affine_add (affine_add ((hrlo h).1 i hi) (affine_notWord (affine_sliceWord w w (hr2 h).1) i hi)) ?_
        change Affine ((Vector.ofFn fun j : Fin w => if j.val = 0 then rlo.2 + r2.2[w]'(by omega) else if j.val = 1 then _ else 0)[i]'hi)
        rw [Vector.getElem_ofFn]; split_ifs
        · exact affine_add (hrlo h).2 ((hr2 h).2 w (by omega))
        · exact hd1 h
        · exact affine_const 0)
      (fun h i _ => by simp only [Vector.getElem_ofFn]; split_ifs; exact affine_const 0; exact hcs h (i - 1) (by omega))
      (fun _ => affine_const 0)) fun _ hresF =>
    Checked.bind (andGate_checked _ _ (fun h => (hresF h).2) (fun h => hcs h (w - 1) (by omega))) fun _ hboth =>
    Checked.pure _ fun h => ⟨fun i hi => by
      simp only [Vector.getElem_ofFn]; split_ifs
      · exact affine_add ((hrm2 h).1 0 (by omega)) (hrm2 h).2
      · exact affine_add ((hrm2 h).1 1 (by omega)) (hbit1 h)
      · exact (hrm2 h).1 i hi, fun i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · simp only [Vector.getElem_ofFn]; exact affine_add ((hresF h).1 i hlt) (hboth h)
      · exact affine_add (hresF h).2 (hcs h (w - 1) (by omega))⟩

private theorem reducePairR1_safe {N n : ℕ} (w : ℕ) (hr1 : isR1Pair N w = true)
    (a : Word N) (ha : ReadsW n a) :
    Safe n (reducePairR1 w hr1 a) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧
      N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w + 1 := of_decide_eq_true hr1
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have hall : ∀ r ∈ splitChunks (2 * w) a, ReadsW n r := reads_splitChunks (2 * w) ha
  have hacc : ReadsW n ((splitChunks (2 * w) a).getD 0 (constWord (2 * w) 0)) :=
    hall _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 0 (by omega))
  have htop : ReadsW n ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)) :=
    hall _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 _ (by omega))
  have hmid : ∀ r ∈ ((splitChunks (2 * w) a).drop 1).dropLast, ReadsW n r := fun r hr =>
    hall r (List.mem_of_mem_drop (List.dropLast_subset _ hr))
  unfold reducePairR1
  refine Safe.bind (rippleFoldRowsMers_safe _ htop _ _ hacc hmid) fun k1 _ r2 hr2 =>
    Safe.bind (rippleAddCin_safe _ _ 0 (reads_sliceWord 0 w hr2.1) (reads_sliceWord 0 w hr2.2) (Reads.const k1 0))
      fun k2 hk2 rlo hrlo =>
    Safe.bind (rippleAddCin_safe _ _ _ hrlo.1 ((reads_sliceWord w w hr2.1).mono hk2) hrlo.2)
      fun k3 hk3 rm1 hrm1 =>
    Safe.bind (rippleAddCin_safe _ _ _ hrm1.1
      (fun i _ => by simp only [Vector.getElem_ofFn]; split_ifs; exact (hr2.2 w (by omega)).mono (hk2.trans hk3); exact Reads.const k3 0)
      hrm1.2)
      fun k4 hk4 rm2 hrm2 =>
    Safe.bind (andGate_safe _ _ (hrm2.1 0 (by omega)) hrm2.2)
      fun k5 hk5 _ hbit1 =>
    Safe.bind (andGate_safe _ _ (Reads.add (Reads.const k5 1) (hrlo.2.mono (hk3.trans (hk4.trans hk5))))
      (Reads.add (Reads.const k5 1) ((hr2.2 w (by omega)).mono (hk2.trans (hk3.trans (hk4.trans hk5))))))
      fun k6 hk6 _ hd1 =>
    Safe.bind (csaRawCarries_safe _ _ _
      (hrlo.1.mono (hk3.trans (hk4.trans (hk5.trans hk6))))
      ((reads_notWord (reads_sliceWord w w hr2.1)).mono (hk2.trans (hk3.trans (hk4.trans (hk5.trans hk6)))))
      (fun i hi => by
        change Reads _ ((Vector.ofFn fun j : Fin w => if j.val = 0 then rlo.2 + r2.2[w]'(by omega) else if j.val = 1 then _ else 0)[i]'hi)
        change Reads _ ((Vector.ofFn fun j : Fin w => if j.val = 0 then rlo.2 + r2.2[w]'(by omega) else if j.val = 1 then _ else 0)[i]'hi)
        rw [Vector.getElem_ofFn]; split_ifs
        · exact Reads.add (hrlo.2.mono (hk3.trans (hk4.trans (hk5.trans hk6))))
            ((hr2.2 w (by omega)).mono (hk2.trans (hk3.trans (hk4.trans (hk5.trans hk6)))))
        · exact hd1
        · exact Reads.const k6 0) w le_rfl)
      fun k7 hk7 cs hcs =>
    Safe.bind (rippleAddCin_safe _ _ 0
      (fun i hi => by
        simp only [Vector.getElem_ofFn]
        refine Reads.add (Reads.add ((hrlo.1.mono (hk3.trans (hk4.trans (hk5.trans (hk6.trans hk7))))) i hi)
          ((reads_notWord (reads_sliceWord w w hr2.1)).mono (hk2.trans (hk3.trans (hk4.trans (hk5.trans (hk6.trans hk7))))) i hi)) ?_
        change Reads _ ((Vector.ofFn fun j : Fin w => if j.val = 0 then rlo.2 + r2.2[w]'(by omega) else if j.val = 1 then _ else 0)[i]'hi)
        rw [Vector.getElem_ofFn]; split_ifs
        · exact Reads.add (hrlo.2.mono (hk3.trans (hk4.trans (hk5.trans (hk6.trans hk7)))))
            ((hr2.2 w (by omega)).mono (hk2.trans (hk3.trans (hk4.trans (hk5.trans (hk6.trans hk7))))))
        · exact hd1.mono hk7
        · exact Reads.const k7 0)
      (fun i _ => by simp only [Vector.getElem_ofFn]; split_ifs; exact Reads.const k7 0; exact hcs (i - 1) (by omega))
      (Reads.const k7 0))
      fun k8 hk8 _ hresF =>
    Safe.bind (andGate_safe _ _ hresF.2 ((hcs (w - 1) (by omega)).mono hk8))
      fun k9 hk9 _ hboth =>
    Safe.pure _ fun _ hm => ⟨fun i hi => by
      simp only [Vector.getElem_ofFn]; split_ifs
      · exact (Reads.add (hrm2.1 0 (by omega)) hrm2.2).mono ((hk5.trans (hk6.trans (hk7.trans (hk8.trans hk9)))).trans hm)
      · exact (Reads.add ((hrm2.1 1 (by omega)).mono hk5) hbit1).mono ((hk6.trans (hk7.trans (hk8.trans hk9))).trans hm)
      · exact (hrm2.1 i hi).mono ((hk5.trans (hk6.trans (hk7.trans (hk8.trans hk9)))).trans hm), fun i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · simp only [Vector.getElem_ofFn]
        exact (Reads.add ((hresF.1 i hlt).mono hk9) hboth).mono hm
      · exact (Reads.add (hresF.2.mono hk9) ((hcs (w - 1) (by omega)).mono (hk8.trans hk9))).mono hm⟩

private theorem reducePairR1_arith_ferm {w : ℕ} (hw : 2 ≤ w) (env : Environment K)
    {va vs2 vc2 vslo vshi vclo vb : ℕ} (hshi_lt : vshi < 2 ^ w) (hvb : vb ≤ 1)
    (hsum2 : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)])
    (hsp_s : vs2 = vslo + 2 ^ w * vshi) (hsp_c : vc2 = vclo + 2 ^ w * vb)
    (rlo : Word w × Wire) (hrlo : wordVal env rlo.1 + 2 ^ w * (rlo.2.eval env).val = vslo + vclo)
    (sumF : Word w) (coutF cw both : Wire)
    (hboth : both.eval env = coutF.eval env * cw.eval env)
    (htot : wordVal env sumF + 2 ^ w * (coutF.eval env).val + 2 ^ w * (cw.eval env).val =
      wordVal env rlo.1 + (2 ^ w - 1 - vshi) + (2 - (rlo.2.eval env).val - vb)) :
    (wordVal env ((Vector.ofFn fun i : Fin w => sumF[i] + both).push (coutF + cw)) : ℤ) ≡
      (va : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hm1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hrlo_lt : wordVal env rlo.1 < 2 ^ w := wordVal_lt env rlo.1
  have hrlo_c : (rlo.2.eval env).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
  have hcf_le : (coutF.eval env).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
  have hcw_le : (cw.eval env).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
  have hsum_le : wordVal env rlo.1 + (2 ^ w - 1 - vshi) + (2 - (rlo.2.eval env).val - vb) ≤ 2 * 2 ^ w := by omega
  have hpush : wordVal env ((Vector.ofFn fun i : Fin w => sumF[i] + both).push (coutF + cw)) =
      wordVal env (Vector.ofFn fun i : Fin w => sumF[i] + both) + 2 ^ w * ((coutF + cw).eval env).val :=
    wordVal_push _ _ _
  have hres_mod : (wordVal env ((Vector.ofFn fun i : Fin w => sumF[i] + both).push (coutF + cw)) : ℤ) ≡
      (wordVal env sumF : ℤ) + 2 ^ w * (coutF.eval env).val + 2 ^ w * (cw.eval env).val [ZMOD (modVal .ferm w : ℤ)] := by
    rw [hpush]
    rcases f2_cases (coutF.eval env) with hcf0 | hcf1 <;> rcases f2_cases (cw.eval env) with hcw0 | hcw1
    · have hb0 : both.eval env = 0 := by rw [hboth, hcf0, zero_mul]
      have hlo : wordVal env (Vector.ofFn fun i : Fin w => sumF[i] + both) = wordVal env sumF := by
        unfold wordVal toNat wordAt; apply Finset.sum_congr rfl; intro i hi
        have hlt : i < w := Finset.mem_range.mp hi
        simp [Challenge.F2Bits.bitAt, hlt, Expression.eval, hb0]
      rw [hlo]; simp [Expression.eval, hcf0, hcw0]
    · have hb0 : both.eval env = 0 := by rw [hboth, hcf0, zero_mul]
      have hlo : wordVal env (Vector.ofFn fun i : Fin w => sumF[i] + both) = wordVal env sumF := by
        unfold wordVal toNat wordAt; apply Finset.sum_congr rfl; intro i hi
        have hlt : i < w := Finset.mem_range.mp hi
        simp [Challenge.F2Bits.bitAt, hlt, Expression.eval, hb0]
      rw [hlo]; simp [Expression.eval, hcf0, hcw1]
    · have hb0 : both.eval env = 0 := by rw [hboth, hcw0, mul_zero]
      have hlo : wordVal env (Vector.ofFn fun i : Fin w => sumF[i] + both) = wordVal env sumF := by
        unfold wordVal toNat wordAt; apply Finset.sum_congr rfl; intro i hi
        have hlt : i < w := Finset.mem_range.mp hi
        simp [Challenge.F2Bits.bitAt, hlt, Expression.eval, hb0]
      rw [hlo]; simp [Expression.eval, hcf1, hcw0]
    · have hb1 : both.eval env = 1 := by rw [hboth, hcf1, hcw1, mul_one]
      have hsf_zero : wordVal env sumF = 0 := by
        have h1 : (coutF.eval env).val = 1 := by rw [hcf1]; rfl
        have h2 : (cw.eval env).val = 1 := by rw [hcw1]; rfl
        rw [h1, h2] at htot; omega
      have hbit0 : ∀ i (hi : i < w), (sumF[i]'hi).eval env = 0 := by
        intro i hi; by_contra hne
        have hv : ((sumF[i]'hi).eval env).val = 1 := by
          rcases f2_cases ((sumF[i]'hi).eval env) with h0 | h1'; exact absurd h0 hne; rw [h1']; rfl
        have hge : 2 ^ i ≤ wordVal env sumF := by
          unfold wordVal toNat wordAt; simp only [Nat.mul_zero, Nat.zero_add]
          have hle := Finset.single_le_sum
            (f := fun j => Challenge.F2Bits.bitAt (sumF.map (Expression.eval env)) j * 2 ^ j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
          simp only [Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem hi, Option.getD_some,
            Vector.getElem_map, hv, one_mul] at hle
          exact hle
        have := Nat.one_le_pow i 2 (by decide); omega
      have hlo : wordVal env (Vector.ofFn fun i : Fin w => sumF[i] + both) = 2 ^ w - 1 := by
        have hones : ∀ i (hi : i < w), ((Vector.ofFn fun j : Fin w => sumF[j] + both)[i]'hi).eval env = 1 := by
          intro i hi; simp [Vector.getElem_ofFn, Expression.eval, hbit0 i hi, hb1]
        have hsum : wordVal env (Vector.ofFn fun i : Fin w => sumF[i] + both) = ∑ i ∈ Finset.range w, 2 ^ i := by
          unfold wordVal toNat wordAt; simp only [Nat.mul_zero, Nat.zero_add]
          apply Finset.sum_congr rfl; intro i hi
          have hlt : i < w := Finset.mem_range.mp hi
          simp only [Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem hlt, Option.getD_some,
            Vector.getElem_map, hones i hlt]
          have : (1 : F p2).val = 1 := rfl
          rw [this, one_mul]
        rw [hsum]
        have hg : ∀ k, ∑ i ∈ Finset.range k, 2 ^ i = 2 ^ k - 1 := by
          intro k; induction k with
          | zero => rfl
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            have := Nat.one_le_pow k 2 (by decide); rw [pow_succ]; omega
        exact hg w
      rw [hlo, hsf_zero]
      have h1 : (coutF.eval env).val = 1 := by rw [hcf1]; rfl
      have h2 : (cw.eval env).val = 1 := by rw [hcw1]; rfl
      have hadd0 : ((coutF + cw).eval env).val = 0 := by simp [Expression.eval, hcf1, hcw1]; decide
      rw [h1, h2, hadd0, Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
      have hcast : ((2 ^ w - 1 : ℕ) : ℤ) = (2 ^ w : ℤ) - 1 := by zify [hm1]
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, mul_one, zero_add, hcast]; exact ⟨1, by ring⟩
  have hf_dvd : (modVal .ferm w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
    refine ⟨(2 ^ w - 1 : ℕ), ?_⟩
    simp only [modVal, Nat.cast_sub hm1, Nat.cast_sub (Nat.one_le_pow (2 * w) 2 (by decide))]
    push_cast; rw [show 2 * w = w + w by omega, pow_add]; ring
  have hsum_f : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .ferm w : ℤ)] := hsum2.of_dvd hf_dvd
  have hp : (2 ^ w : ℤ) ≡ -1 [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩
    simp only [modVal, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
  have hmid_f : (wordVal env sumF : ℤ) + 2 ^ w * (coutF.eval env).val + 2 ^ w * (cw.eval env).val ≡
      (vs2 : ℤ) + (vc2 : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    have htotZ : (wordVal env sumF : ℤ) + 2 ^ w * (coutF.eval env).val + 2 ^ w * (cw.eval env).val =
        (wordVal env rlo.1 : ℤ) + ((2 ^ w - 1 - vshi : ℕ) : ℤ) + ((2 - (rlo.2.eval env).val - vb : ℕ) : ℤ) := by
      exact_mod_cast htot
    rw [htotZ]
    have hsub1 : ((2 ^ w - 1 - vshi : ℕ) : ℤ) = (2 ^ w : ℤ) - 1 - (vshi : ℤ) := by
      have : vshi ≤ 2 ^ w - 1 := by omega
      zify [hm1, this]
    have hsub2 : ((2 - (rlo.2.eval env).val - vb : ℕ) : ℤ) = 2 - ((rlo.2.eval env).val : ℤ) - (vb : ℤ) := by omega
    rw [hsub1, hsub2]
    have hstep1 : (wordVal env rlo.1 : ℤ) + ((2 ^ w : ℤ) - 1 - (vshi : ℤ)) + (2 - ((rlo.2.eval env).val : ℤ) - (vb : ℤ)) ≡
        (wordVal env rlo.1 : ℤ) - ((rlo.2.eval env).val : ℤ) - (vshi : ℤ) - (vb : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
      exact ⟨-1, by ring⟩
    have hrlo_f : (wordVal env rlo.1 : ℤ) - ((rlo.2.eval env).val : ℤ) ≡ (vslo : ℤ) + (vclo : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      have heq : (wordVal env rlo.1 : ℤ) + ((rlo.2.eval env).val : ℤ) * (2 ^ w : ℤ) = (vslo : ℤ) + (vclo : ℤ) := by
        have := hrlo; push_cast at this ⊢; linarith
      rw [← heq]
      have := (Int.ModEq.refl (wordVal env rlo.1 : ℤ)).add ((Int.ModEq.refl ((rlo.2.eval env).val : ℤ)).mul hp)
      simpa [sub_eq_add_neg, mul_comm, add_comm] using this.symm
    have h4 : (vslo : ℤ) + (vclo : ℤ) - (vshi : ℤ) - (vb : ℤ) ≡ (vs2 : ℤ) + (vc2 : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      rw [hsp_s, hsp_c]; push_cast
      have h1 := ((Int.ModEq.refl (vslo : ℤ)).add ((Int.ModEq.refl (vshi : ℤ)).mul hp))
      have h2 := ((Int.ModEq.refl (vclo : ℤ)).add ((Int.ModEq.refl (vb : ℤ)).mul hp))
      simpa [sub_eq_add_neg, mul_comm, add_assoc, add_left_comm, add_comm] using (h1.add h2).symm
    exact (hstep1.trans ((hrlo_f.sub_right (vshi : ℤ)).sub_right (vb : ℤ))).trans h4
  exact (hres_mod.trans hmid_f).trans hsum_f

private theorem reducePairR1_dword_val (env : Environment K) {w : ℕ} (hw : 2 ≤ w)
    (coutLo bBit d1 : Wire) (hd1 : d1.eval env = ((1 : Wire) + coutLo).eval env * ((1 : Wire) + bBit).eval env) :
    wordVal env (Vector.ofFn fun i : Fin w => if i.val = 0 then coutLo + bBit else if i.val = 1 then d1 else 0) =
      2 - (coutLo.eval env).val - (bBit.eval env).val := by
  have h1 : ∀ k ∈ (Finset.range w).erase 0 |>.erase 1,
      Challenge.F2Bits.bitAt ((Vector.ofFn fun i : Fin w => if i.val = 0 then coutLo + bBit else if i.val = 1 then d1 else 0).map (Expression.eval env)) k * 2 ^ k = 0 := by
    intro k hk
    have hne1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
    have hne0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hlt : k < w := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).2
    simp only [Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem hlt, Option.getD_some,
      Vector.getElem_map, Vector.getElem_ofFn, hne0, hne1, ↓reduceIte, Expression.eval, ZMod.val_zero, zero_mul]
  unfold wordVal toNat wordAt; simp only [Nat.mul_zero, Nat.zero_add]
  have hm0 : 0 ∈ Finset.range w := Finset.mem_range.mpr (by omega)
  have hm1 : 1 ∈ (Finset.range w).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1, Finset.sum_eq_zero h1, add_zero]
  simp only [Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem (by omega : 0 < w),
    Vector.getElem?_eq_getElem (by omega : 1 < w), Option.getD_some, Vector.getElem_map,
    Vector.getElem_ofFn, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, pow_zero, mul_one, pow_one, Expression.eval]
  have hd1' : d1.eval env = (1 + coutLo.eval env) * (1 + bBit.eval env) := by
    simpa [Expression.eval] using hd1
  rw [hd1']
  rcases f2_cases (coutLo.eval env) with hc | hc <;> rcases f2_cases (bBit.eval env) with hb | hb <;>
    rw [hc, hb] <;> decide

private theorem wordVal_twoBit {w : ℕ} (hw : 2 ≤ w) (env : Environment K) (b0 b1 : Wire) :
    wordVal env (Vector.ofFn fun i : Fin w => if i.val = 0 then b0 else if i.val = 1 then b1 else 0) =
      (b0.eval env).val + 2 * (b1.eval env).val := by
  rw [wordVal_eq_sum]
  have hw0 : 0 < w := by omega
  have hw1 : 1 < w := by omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hw0)]
  have h1mem : 1 ∈ (Finset.range w).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hw1⟩
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hrest : ∑ x ∈ ((Finset.range w).erase 0).erase 1,
      (((Vector.ofFn fun i : Fin w => if i.val = 0 then b0 else if i.val = 1 then b1 else (0 : Wire))[x]?).getD 0 |>.eval env).val * 2 ^ x = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
    have hxlt : x < w := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    simp [hxlt, hx0, hx1, Expression.eval]
  rw [hrest, add_zero]
  simp [hw0, hw1, pow_zero, pow_one]
  ring


private theorem reducePair_mers_fold_val {w : ℕ} (hw : 2 ≤ w) (env : Environment K)
    (sM2 : Word w) (coutM2 bit1Carry : Wire)
    (hbit1 : bit1Carry.eval env = sM2[0].eval env * coutM2.eval env)
    (hle : wordVal env sM2 + 2 ^ w * (coutM2.eval env).val ≤ 2 ^ w + 1) :
    wordVal env (Vector.ofFn fun i : Fin w =>
      if i.val = 0 then sM2[0]'(by omega) + coutM2
      else if i.val = 1 then sM2[1]'(by omega) + bit1Carry
      else sM2[i]) = wordVal env sM2 + (coutM2.eval env).val := by
  have hbit0 := f2_cases (sM2[0].eval env)
  have hc2 := f2_cases (coutM2.eval env)
  rcases hc2 with hc0 | hc1
  · have hcv : (coutM2.eval env).val = 0 := by rw [hc0]; decide
    have hb0 : bit1Carry.eval env = 0 := by rw [hbit1, hc0, mul_zero]
    rw [hcv, add_zero, wordVal_eq_sum, wordVal_eq_sum]
    apply Finset.sum_congr rfl; intro i hi
    have hiw : i < w := Finset.mem_range.mp hi
    by_cases h0 : i = 0
    · subst h0; simp [hiw, Expression.eval, hc0]
    · by_cases h1 : i = 1
      · subst h1; simp [hiw, Expression.eval, hb0]
      · simp [hiw, h0, h1]
  · have hcv : (coutM2.eval env).val = 1 := by rw [hc1]; decide
    have hsle : wordVal env sM2 ≤ 1 := by rw [hcv, mul_one] at hle; omega
    have h1z : (sM2[1].eval env).val = 0 := by
      have hterm : (sM2[1].eval env).val * 2 ^ 1 ≤ wordVal env sM2 := by
        rw [wordVal_eq_sum]
        have hmem : 1 ∈ Finset.range w := Finset.mem_range.mpr (by omega)
        have hle' := Finset.single_le_sum (f := fun i => (((sM2[i]?).getD 0).eval env).val * 2 ^ i) (fun _ _ => Nat.zero_le _) hmem
        simpa [show 1 < w by omega] using hle'
      rcases f2_cases (sM2[1].eval env) with h | h
      · rw [h]; decide
      · rw [h, show (1 : F p2).val = 1 by decide] at hterm; norm_num at hterm; omega
    have h1e : sM2[1].eval env = 0 := ZMod.val_injective 2 (by rw [h1z]; decide)
    have hbe : bit1Carry.eval env = sM2[0].eval env := by rw [hbit1, hc1, mul_one]
    rw [wordVal_eq_sum, wordVal_eq_sum]
    have hw0 : 0 < w := by omega
    have hw1 : 1 < w := by omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hw0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hw1⟩)]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hw0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hw1⟩)]
    have htail_eq : ∑ x ∈ ((Finset.range w).erase 0).erase 1,
        (((Vector.ofFn fun i : Fin w =>
          if i.val = 0 then sM2[0]'(by omega) + coutM2
          else if i.val = 1 then sM2[1]'(by omega) + bit1Carry
          else sM2[i])[x]?).getD 0 |>.eval env).val * 2 ^ x =
        ∑ x ∈ ((Finset.range w).erase 0).erase 1, (((sM2[x]?).getD 0).eval env).val * 2 ^ x := by
      apply Finset.sum_congr rfl; intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      have hxw : x < w := Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      simp [hxw, hx0, hx1]
    rw [htail_eq]
    have h0lhs : (((Vector.ofFn fun i : Fin w =>
          if i.val = 0 then sM2[0]'(by omega) + coutM2
          else if i.val = 1 then sM2[1]'(by omega) + bit1Carry
          else sM2[i])[0]?).getD 0 |>.eval env).val * 2 ^ 0 =
        (sM2[0].eval env + 1).val := by simp [hw0, Expression.eval, hc1]
    have h1lhs : (((Vector.ofFn fun i : Fin w =>
          if i.val = 0 then sM2[0]'(by omega) + coutM2
          else if i.val = 1 then sM2[1]'(by omega) + bit1Carry
          else sM2[i])[1]?).getD 0 |>.eval env).val * 2 ^ 1 =
        (sM2[0].eval env).val * 2 := by simp [hw1, Expression.eval, h1e, hbe]
    have h0rhs : (((sM2[0]?).getD 0).eval env).val * 2 ^ 0 = (sM2[0].eval env).val := by simp [hw0]
    have h1rhs : (((sM2[1]?).getD 0).eval env).val * 2 ^ 1 = 0 := by simp [hw1, h1z]
    rw [h0lhs, h1lhs, h0rhs, h1rhs, hcv]
    rcases hbit0 with h0 | h0 <;> simp [h0]
    · rw [show (1 : F p2).val = 1 by decide]; ring
    · rw [show (1 + 1 : F p2).val = 0 by decide, show (1 : F p2).val = 1 by decide]; ring


private theorem reducePairR1_sound (env : Environment K) {N : ℕ} (w : ℕ) (hr1 : isR1Pair N w = true)
    (a : Word N) :
    soundJudge env (reducePairR1 w hr1 a) (fun r =>
      (wordVal env r.1 : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal env r.2 : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧
      N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w + 1 := of_decide_eq_true hr1
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have htop_hi := splitChunks_top_hi_r1 a (by omega) hf.1 hf.2.2.2 env
  unfold reducePairR1
  refine soundJudge.bind (rippleFoldRowsMers_sound_hi env (by omega : 1 ≤ w) _ _ _) fun r2 hr2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rlo hrlo =>
    soundJudge.bind (rippleAddCin_sound env _ _ _) fun rm1 hrm1 =>
    soundJudge.bind (rippleAddCin_sound env _ _ _) fun rm2 hrm2 =>
    soundJudge.bind (andGate_sound env _ _) fun bit1C hbit1C =>
    soundJudge.bind (andGate_sound env _ _) fun d1 hd1 =>
    soundJudge.bind (csaRawCarries_sound env _ _ _ w le_rfl) fun cs hcs =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun resF hresF =>
    soundJudge.bind (andGate_sound env _ _) fun both hboth =>
    soundJudge.pure _ ?_
  have hsum2 : (wordVal env r2.1 : ℤ) + (wordVal env r2.2 : ℤ) ≡
      (wordVal env a : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)] := by
    have hsplit_l := listWordSum_split_ends env (constWord (2 * w) 0) (splitChunks (2 * w) a) (by omega)
    have hc := weightedChunkSum_mod_mers env (w := 2 * w) (by omega) (splitChunks (2 * w) a)
    rw [weightedChunkSum_splitChunks env (2 * w) (by omega) a] at hc
    rw [hsplit_l] at hc
    exact hr2.1.trans hc.symm
  have hb_eq : (r2.2[w]'(by omega)).eval env = (((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0))[w]'(by omega)).eval env := by
    have hslice := congrArg (fun u : Word w => (u[0]'(by omega)).eval env) hr2.2
    simpa [sliceWord, Vector.getElem_ofFn, show w < 2 * w by omega] using hslice
  have hc2_hi : wordVal env (sliceWord w w r2.2) = ((r2.2[w]'(by omega)).eval env).val := by
    rw [hr2.2, htop_hi, ← hb_eq]
  have hsp_s := wordVal_split2w env (w := w) r2.1
  have hsp_c : wordVal env r2.2 = wordVal env (sliceWord 0 w r2.2) + 2 ^ w * ((r2.2[w]'(by omega)).eval env).val := by
    have := wordVal_split2w env (w := w) r2.2; rw [hc2_hi] at this; exact this
  have hvb : ((r2.2[w]'(by omega)).eval env).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
  have hrlo' : wordVal env rlo.1 + 2 ^ w * (rlo.2.eval env).val =
      wordVal env (sliceWord 0 w r2.1) + wordVal env (sliceWord 0 w r2.2) := by
    simpa [Expression.eval] using hrlo.symm
  have hbword : wordVal env (Vector.ofFn fun i : Fin w => if i.val = 0 then r2.2[w]'(by omega) else 0) =
      ((r2.2[w]'(by omega)).eval env).val := by
    have h2b := wordVal_twoBit hf.1 env (r2.2[w]'(by omega)) 0
    have heq : (Vector.ofFn fun i : Fin w => if i.val = 0 then r2.2[w]'(by omega) else (0 : Wire)) =
        Vector.ofFn (fun i : Fin w => if i.val = 0 then r2.2[w]'(by omega) else if i.val = 1 then 0 else 0) := by
      ext i; simp only [Vector.getElem_ofFn]; split_ifs <;> rfl
    rw [heq, h2b]; simp [Expression.eval]
  constructor
  · have hm1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hrm1_lt := wordVal_lt env rm1.1
    have hrm1_c : (rm1.2.eval env).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
    have hrm2_le : wordVal env rm2.1 + 2 ^ w * (rm2.2.eval env).val ≤ 2 ^ w + 1 := by
      rw [← hrm2, hbword]; omega
    have hresM := reducePair_mers_fold_val hf.1 env rm2.1 rm2.2 bit1C hbit1C hrm2_le
    have hm_dvd : (modVal .mers w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
      refine ⟨(2 ^ w + 1 : ℕ), ?_⟩
      simp only [modVal, Nat.cast_sub hm1, Nat.cast_sub (Nat.one_le_pow (2 * w) 2 (by decide))]
      push_cast; rw [show 2 * w = w + w by omega, pow_add]; ring
    have hp : (2 ^ w : ℤ) ≡ 1 [ZMOD (modVal .mers w : ℤ)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩
      simp only [modVal, Nat.cast_sub hm1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
    have h1 : (wordVal env rm2.1 : ℤ) + (rm2.2.eval env).val ≡
        (wordVal env rm1.1 : ℤ) + ((r2.2[w]'(by omega)).eval env).val + (rm1.2.eval env).val [ZMOD (modVal .mers w : ℤ)] :=
      mod_pow2_sub1_eq _ _ _ (by have := hrm2.symm; rw [hbword] at this; push_cast at this ⊢; linarith)
    have h2 : (wordVal env rm1.1 : ℤ) + (rm1.2.eval env).val ≡
        (wordVal env rlo.1 : ℤ) + wordVal env (sliceWord w w r2.1) + (rlo.2.eval env).val [ZMOD (modVal .mers w : ℤ)] :=
      mod_pow2_sub1_eq _ _ _ (by have := hrm1.symm; push_cast at this ⊢; linarith)
    have h3 : (wordVal env rlo.1 : ℤ) + (rlo.2.eval env).val ≡
        (wordVal env (sliceWord 0 w r2.1) : ℤ) + wordVal env (sliceWord 0 w r2.2) [ZMOD (modVal .mers w : ℤ)] :=
      mod_pow2_sub1_eq _ _ _ (by have := hrlo'; push_cast at this ⊢; linarith)
    have h4 : (wordVal env r2.1 : ℤ) + (wordVal env r2.2 : ℤ) ≡
        (wordVal env (sliceWord 0 w r2.1) : ℤ) + wordVal env (sliceWord w w r2.1) +
        wordVal env (sliceWord 0 w r2.2) + ((r2.2[w]'(by omega)).eval env).val [ZMOD (modVal .mers w : ℤ)] := by
      rw [hsp_s, hsp_c]; push_cast
      have ha' := (Int.ModEq.refl (wordVal env (sliceWord 0 w r2.1) : ℤ)).add
        ((Int.ModEq.refl (wordVal env (sliceWord w w r2.1) : ℤ)).mul hp)
      have hb' := (Int.ModEq.refl (wordVal env (sliceWord 0 w r2.2) : ℤ)).add
        ((Int.ModEq.refl (((r2.2[w]'(by omega)).eval env).val : ℤ)).mul hp)
      simpa [mul_comm, add_assoc, add_left_comm, add_comm] using ha'.add hb'
    rw [hresM]; push_cast; exact (h1.trans (by
      have := h2.add_right (((r2.2[w]'(by omega)).eval env).val : ℤ)
      simpa [add_assoc, add_left_comm, add_comm] using this)).trans
      (let h3' := h3.add_right ((wordVal env (sliceWord w w r2.1) : ℤ) + ((r2.2[w]'(by omega)).eval env).val)
       (show _ ≡ _ [ZMOD _] by simpa [add_assoc, add_left_comm, add_comm] using h3').trans (h4.symm.trans (hsum2.of_dvd hm_dvd)))
  · have hcsa := csaRaw_val env (by omega : 1 ≤ w) rlo.1 (notWord (sliceWord w w r2.1))
      (Vector.ofFn fun i : Fin w => if i.val = 0 then rlo.2 + r2.2[w]'(by omega) else if i.val = 1 then d1 else 0)
      cs hcs
    have hdw := reducePairR1_dword_val env hf.1 rlo.2 (r2.2[w]'(by omega)) d1 hd1
    have hn := wordVal_notWord env (sliceWord w w r2.1)
    have hnw : wordVal env (notWord (sliceWord w w r2.1)) = 2 ^ w - 1 - wordVal env (sliceWord w w r2.1) := by omega
    have htot : wordVal env resF.1 + 2 ^ w * (resF.2.eval env).val + 2 ^ w * ((cs[w - 1]'(by omega)).eval env).val =
        wordVal env rlo.1 + (2 ^ w - 1 - wordVal env (sliceWord w w r2.1)) +
        (2 - (rlo.2.eval env).val - ((r2.2[w]'(by omega)).eval env).val) := by
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hresF
      rw [← hresF, hcsa, hnw, hdw]
    exact reducePairR1_arith_ferm hf.1 env (wordVal_lt env _) hvb hsum2 hsp_s hsp_c rlo hrlo'
      resF.1 resF.2 (cs[w - 1]'(by omega)) both hboth htot

private theorem reducePairR1_complete (env : ProverEnvironment K) {N : ℕ} (w : ℕ) (hr1 : isR1Pair N w = true)
    (a : Word N) :
    completeJudge env (reducePairR1 w hr1 a) (fun r =>
      (wordVal env.toEnvironment r.1 : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal env.toEnvironment r.2 : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hf : 2 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧
      N ≤ (numChunks N (2 * w) - 1) * (2 * w) + w + 1 := of_decide_eq_true hr1
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have htop_hi := splitChunks_top_hi_r1 a (by omega) hf.1 hf.2.2.2 env.toEnvironment
  unfold reducePairR1
  refine completeJudge.bind (rippleFoldRowsMers_complete_hi env (by omega : 1 ≤ w) _ _ _) fun r2 hr2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rlo hrlo =>
    completeJudge.bind (rippleAddCin_complete env _ _ _) fun rm1 hrm1 =>
    completeJudge.bind (rippleAddCin_complete env _ _ _) fun rm2 hrm2 =>
    completeJudge.bind (andGate_complete env _ _) fun bit1C hbit1C =>
    completeJudge.bind (andGate_complete env _ _) fun d1 hd1 =>
    completeJudge.bind (csaRawCarries_complete env _ _ _ w le_rfl) fun cs hcs =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun resF hresF =>
    completeJudge.bind (andGate_complete env _ _) fun both hboth =>
    completeJudge.pure _ ?_
  have hsum2 : (wordVal env.toEnvironment r2.1 : ℤ) + (wordVal env.toEnvironment r2.2 : ℤ) ≡
      (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)] := by
    have hsplit_l := listWordSum_split_ends env.toEnvironment (constWord (2 * w) 0) (splitChunks (2 * w) a) (by omega)
    have hc := weightedChunkSum_mod_mers env.toEnvironment (w := 2 * w) (by omega) (splitChunks (2 * w) a)
    rw [weightedChunkSum_splitChunks env.toEnvironment (2 * w) (by omega) a] at hc
    rw [hsplit_l] at hc
    exact hr2.1.trans hc.symm
  have hb_eq : (r2.2[w]'(by omega)).eval env.toEnvironment =
      (((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0))[w]'(by omega)).eval env.toEnvironment := by
    have hslice := congrArg (fun u : Word w => (u[0]'(by omega)).eval env.toEnvironment) hr2.2
    simpa [sliceWord, Vector.getElem_ofFn, show w < 2 * w by omega] using hslice
  have hc2_hi : wordVal env.toEnvironment (sliceWord w w r2.2) = ((r2.2[w]'(by omega)).eval env.toEnvironment).val := by
    rw [hr2.2, htop_hi, ← hb_eq]
  have hsp_s := wordVal_split2w env.toEnvironment (w := w) r2.1
  have hsp_c : wordVal env.toEnvironment r2.2 =
      wordVal env.toEnvironment (sliceWord 0 w r2.2) + 2 ^ w * ((r2.2[w]'(by omega)).eval env.toEnvironment).val := by
    have := wordVal_split2w env.toEnvironment (w := w) r2.2; rw [hc2_hi] at this; exact this
  have hvb : ((r2.2[w]'(by omega)).eval env.toEnvironment).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
  have hrlo' : wordVal env.toEnvironment rlo.1 + 2 ^ w * (rlo.2.eval env.toEnvironment).val =
      wordVal env.toEnvironment (sliceWord 0 w r2.1) + wordVal env.toEnvironment (sliceWord 0 w r2.2) := by
    simpa [Expression.eval] using hrlo.symm
  have hbword : wordVal env.toEnvironment (Vector.ofFn fun i : Fin w => if i.val = 0 then r2.2[w]'(by omega) else 0) =
      ((r2.2[w]'(by omega)).eval env.toEnvironment).val := by
    have h2b := wordVal_twoBit hf.1 env.toEnvironment (r2.2[w]'(by omega)) 0
    have heq : (Vector.ofFn fun i : Fin w => if i.val = 0 then r2.2[w]'(by omega) else (0 : Wire)) =
        Vector.ofFn (fun i : Fin w => if i.val = 0 then r2.2[w]'(by omega) else if i.val = 1 then 0 else 0) := by
      ext i; simp only [Vector.getElem_ofFn]; split_ifs <;> rfl
    rw [heq, h2b]; simp [Expression.eval]
  constructor
  · have hm1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hrm1_lt := wordVal_lt env.toEnvironment rm1.1
    have hrm1_c : (rm1.2.eval env.toEnvironment).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
    have hrm2_le : wordVal env.toEnvironment rm2.1 + 2 ^ w * (rm2.2.eval env.toEnvironment).val ≤ 2 ^ w + 1 := by
      rw [← hrm2, hbword]; omega
    have hresM := reducePair_mers_fold_val hf.1 env.toEnvironment rm2.1 rm2.2 bit1C hbit1C hrm2_le
    have hm_dvd : (modVal .mers w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
      refine ⟨(2 ^ w + 1 : ℕ), ?_⟩
      simp only [modVal, Nat.cast_sub hm1, Nat.cast_sub (Nat.one_le_pow (2 * w) 2 (by decide))]
      push_cast; rw [show 2 * w = w + w by omega, pow_add]; ring
    have hp : (2 ^ w : ℤ) ≡ 1 [ZMOD (modVal .mers w : ℤ)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩
      simp only [modVal, Nat.cast_sub hm1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
    have h1 : (wordVal env.toEnvironment rm2.1 : ℤ) + (rm2.2.eval env.toEnvironment).val ≡
        (wordVal env.toEnvironment rm1.1 : ℤ) + ((r2.2[w]'(by omega)).eval env.toEnvironment).val +
        (rm1.2.eval env.toEnvironment).val [ZMOD (modVal .mers w : ℤ)] :=
      mod_pow2_sub1_eq _ _ _ (by have := hrm2.symm; rw [hbword] at this; push_cast at this ⊢; linarith)
    have h2 : (wordVal env.toEnvironment rm1.1 : ℤ) + (rm1.2.eval env.toEnvironment).val ≡
        (wordVal env.toEnvironment rlo.1 : ℤ) + wordVal env.toEnvironment (sliceWord w w r2.1) +
        (rlo.2.eval env.toEnvironment).val [ZMOD (modVal .mers w : ℤ)] :=
      mod_pow2_sub1_eq _ _ _ (by have := hrm1.symm; push_cast at this ⊢; linarith)
    have h3 : (wordVal env.toEnvironment rlo.1 : ℤ) + (rlo.2.eval env.toEnvironment).val ≡
        (wordVal env.toEnvironment (sliceWord 0 w r2.1) : ℤ) +
        wordVal env.toEnvironment (sliceWord 0 w r2.2) [ZMOD (modVal .mers w : ℤ)] :=
      mod_pow2_sub1_eq _ _ _ (by have := hrlo'; push_cast at this ⊢; linarith)
    have h4 : (wordVal env.toEnvironment r2.1 : ℤ) + (wordVal env.toEnvironment r2.2 : ℤ) ≡
        (wordVal env.toEnvironment (sliceWord 0 w r2.1) : ℤ) + wordVal env.toEnvironment (sliceWord w w r2.1) +
        wordVal env.toEnvironment (sliceWord 0 w r2.2) + ((r2.2[w]'(by omega)).eval env.toEnvironment).val [ZMOD (modVal .mers w : ℤ)] := by
      rw [hsp_s, hsp_c]; push_cast
      have ha' := (Int.ModEq.refl (wordVal env.toEnvironment (sliceWord 0 w r2.1) : ℤ)).add
        ((Int.ModEq.refl (wordVal env.toEnvironment (sliceWord w w r2.1) : ℤ)).mul hp)
      have hb' := (Int.ModEq.refl (wordVal env.toEnvironment (sliceWord 0 w r2.2) : ℤ)).add
        ((Int.ModEq.refl (((r2.2[w]'(by omega)).eval env.toEnvironment).val : ℤ)).mul hp)
      simpa [mul_comm, add_assoc, add_left_comm, add_comm] using ha'.add hb'
    rw [hresM]; push_cast; exact (h1.trans (by
      have := h2.add_right (((r2.2[w]'(by omega)).eval env.toEnvironment).val : ℤ)
      simpa [add_assoc, add_left_comm, add_comm] using this)).trans
      (let h3' := h3.add_right ((wordVal env.toEnvironment (sliceWord w w r2.1) : ℤ) +
          ((r2.2[w]'(by omega)).eval env.toEnvironment).val)
       (show _ ≡ _ [ZMOD _] by simpa [add_assoc, add_left_comm, add_comm] using h3').trans (h4.symm.trans (hsum2.of_dvd hm_dvd)))
  · have hcsa := csaRaw_val env.toEnvironment (by omega : 1 ≤ w) rlo.1 (notWord (sliceWord w w r2.1))
      (Vector.ofFn fun i : Fin w => if i.val = 0 then rlo.2 + r2.2[w]'(by omega) else if i.val = 1 then d1 else 0)
      cs hcs
    have hdw := reducePairR1_dword_val env.toEnvironment hf.1 rlo.2 (r2.2[w]'(by omega)) d1 hd1
    have hn := wordVal_notWord env.toEnvironment (sliceWord w w r2.1)
    have hnw : wordVal env.toEnvironment (notWord (sliceWord w w r2.1)) =
        2 ^ w - 1 - wordVal env.toEnvironment (sliceWord w w r2.1) := by omega
    have htot : wordVal env.toEnvironment resF.1 + 2 ^ w * (resF.2.eval env.toEnvironment).val +
        2 ^ w * ((cs[w - 1]'(by omega)).eval env.toEnvironment).val =
        wordVal env.toEnvironment rlo.1 + (2 ^ w - 1 - wordVal env.toEnvironment (sliceWord w w r2.1)) +
        (2 - (rlo.2.eval env.toEnvironment).val - ((r2.2[w]'(by omega)).eval env.toEnvironment).val) := by
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hresF
      rw [← hresF, hcsa, hnw, hdw]
    exact reducePairR1_arith_ferm hf.1 env.toEnvironment (wordVal_lt env.toEnvironment _) hvb hsum2 hsp_s hsp_c rlo hrlo'
      resF.1 resF.2 (cs[w - 1]'(by omega)) both hboth htot


/-! ## Paired reduction fast path for `2 ≤ m = N - (n2-1)*2w - w < w` (hits `w ∈ {13, 19, 27}` at `N=254,255`)
    Purely affine `dWord` (ZERO extra `andGate`s, ZERO `csaRawCarries`):
    cost = `(n2 - 2) * (2 * w) + 5 * w + 2 * m` (saves `w + 2 - 2 * m` allocs/constraints vs generic `6*w + 2`). -/

private def pairRmM (N w : ℕ) : ℕ :=
  N - (numChunks N (2 * w) - 1) * (2 * w) - w

private def isRmPair (N w : ℕ) : Bool :=
  let m := pairRmM N w
  decide (4 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧ isR1Pair N w = false ∧
    2 ≤ m ∧ m < w ∧ 2 * m < w + 2 ∧ N = (numChunks N (2 * w) - 1) * (2 * w) + w + m)

private def reducePairRm {N : ℕ} (w : ℕ) (hrm : isRmPair N w = true) (a : Word N) :
    Circuit K (Word w × Word (w + 1)) := do
  let m := pairRmM N w
  have hf : 4 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧ isR1Pair N w = false ∧
      2 ≤ m ∧ m < w ∧ 2 * m < w + 2 ∧ N = (numChunks N (2 * w) - 1) * (2 * w) + w + m := of_decide_eq_true hrm
  let chunks2 := splitChunks (2 * w) a
  have hlen : chunks2.length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  let acc : Word (2 * w) := chunks2.getD 0 (constWord (2 * w) 0)
  let top : Word (2 * w) := chunks2.getD (chunks2.length - 1) (constWord (2 * w) 0)
  let mid : List (Word (2 * w)) := (chunks2.drop 1).dropLast
  let (s2, c2) ← rippleFoldRowsMers (by omega : 1 ≤ 2 * w) top acc mid
  let sLo : Word w := sliceWord 0 w s2
  let sHi : Word w := sliceWord w w s2
  let cLo : Word w := sliceWord 0 w c2
  let cHi : Word w := sliceWord w w c2
  let (sumLo, coutLo) ← rippleAddCin sLo cLo (0 : Wire)
  -- Mersenne: when coutM2 = 1, sM2 ≤ cHi < 2^m, so an m-bit ripple increment folds coutM2 completely
  let (sM, coutM) ← rippleAddCin sumLo sHi coutLo
  let (sM2, coutM2) ← rippleAddCin sM cHi coutM
  let (sM2Lo, coutM2Lo) ← rippleAddCin (sliceWord 0 m sM2) (constWord m 0) coutM2
  let resM : Word w := Vector.ofFn fun i : Fin w =>
    if h : i.val < m then sM2Lo[i.val]'h
    else if i.val = m then sM2[i] + coutM2Lo
    else sM2[i]
  -- Fermat: partial m-bit ripple add of (slice 0 m sumLo) + not (slice 0 m cHi) + (1 + coutLo)
  let sumLoM : Word m := sliceWord 0 m sumLo
  let cHiM : Word m := sliceWord 0 m cHi
  let (sLoM, coutM_f) ← rippleAddCin sumLoM (notWord cHiM) ((1 : Wire) + coutLo)
  let sumLoP : Word w := Vector.ofFn fun i : Fin w =>
    if h : i.val < m then sLoM[i.val]'h else sumLo[i]
  -- Pure affine dWord (accounts for csaBias .ferm = 1):
  -- coutM_f = 0 -> 2^w + 2 - 2^m (bits 1, m..w-1); coutM_f = 1 -> 1 (bit 0)
  let dWord : Word w := Vector.ofFn fun i : Fin w =>
    if i.val = 0 then coutM_f
    else if i.val = 1 then (1 : Wire) + coutM_f
    else if m ≤ i.val then (1 : Wire) + coutM_f
    else 0
  let (sf, cf) ← wallaceMod .ferm [sumLoP, notWord sHi, dWord]
  let (sumF, coutF) ← rippleAddCin sf cf (0 : Wire)
  return (resM, sumF.push coutF)

private theorem reducePairRm_cost {N : ℕ} (w : ℕ) (hrm : isRmPair N w = true) (a : Word N) :
    CostIs (reducePairRm w hrm a) ⟨(numChunks N (2 * w) - 2) * (2 * w) + 5 * w + 2 * pairRmM N w,
                                    (numChunks N (2 * w) - 2) * (2 * w) + 5 * w + 2 * pairRmM N w⟩ := by
  have hf := of_decide_eq_true hrm
  unfold reducePairRm
  refine costIs_eq
    (CostIs.bind (rippleFoldRowsMers_cost _ _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (costIs_eq (c₂ := ⟨w, w⟩) (wallaceMod_cost .ferm _) (by simp)) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _) ?_
  have hmid : ((splitChunks (2 * w) a).drop 1).dropLast.length = numChunks N (2 * w) - 2 := by
    simp [splitChunks_length]; omega
  simp only [hmid, List.length_cons, List.length_nil]
  change (⟨(numChunks N (2 * w) - 2) * (2 * w) + (w + (w + (w + (pairRmM N w + (pairRmM N w + (w + (w + 0))))))),
           (numChunks N (2 * w) - 2) * (2 * w) + (w + (w + (w + (pairRmM N w + (pairRmM N w + (w + (w + 0)))))))⟩ : Count) = _
  congr 1 <;> omega

private theorem reducePairRm_elab {N : ℕ} (w : ℕ) (hrm : isRmPair N w = true) (a : Word N) :
    ElabSpec (reducePairRm w hrm a) ((numChunks N (2 * w) - 2) * (2 * w) + 5 * w + 2 * pairRmM N w) := by
  have hf := of_decide_eq_true hrm
  unfold reducePairRm
  refine ElabSpec.eq
    (ElabSpec.bind (rippleFoldRowsMers_elab _ _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (ElabSpec.eq (l₂ := w) (wallaceMod_elab .ferm _) (by simp)) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _) ?_
  have hmid : ((splitChunks (2 * w) a).drop 1).dropLast.length = numChunks N (2 * w) - 2 := by
    simp [splitChunks_length]; omega
  simp only [hmid, List.length_cons, List.length_nil]; omega

private theorem reducePairRm_checked {aff : Prop} {N : ℕ} (w : ℕ) (hrm : isRmPair N w = true)
    (a : Word N) (ha : aff → GF2Core.AffineW a) :
    Checked aff (reducePairRm w hrm a) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  have hf := of_decide_eq_true hrm
  unfold reducePairRm
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have hall : aff → ∀ r ∈ splitChunks (2 * w) a, GF2Core.AffineW r := fun h => affine_splitChunks (2 * w) (ha h)
  have hacc : aff → GF2Core.AffineW ((splitChunks (2 * w) a).getD 0 (constWord (2 * w) 0)) := fun h =>
    hall h _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 0 (by omega))
  have htop : aff → GF2Core.AffineW ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)) := fun h =>
    hall h _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 _ (by omega))
  have hmid : aff → ∀ r ∈ ((splitChunks (2 * w) a).drop 1).dropLast, GF2Core.AffineW r := fun h r hr =>
    hall h r (List.mem_of_mem_drop (List.dropLast_subset _ hr))
  refine Checked.bind (rippleFoldRowsMers_checked _ htop _ _ hacc hmid) fun r2 hr2 =>
    Checked.bind (rippleAddCin_checked _ _ 0 (fun h => affine_sliceWord 0 w (hr2 h).1)
      (fun h => affine_sliceWord 0 w (hr2 h).2) (fun _ => affine_const 0)) fun rlo hrlo =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hrlo h).1)
      (fun h => affine_sliceWord w w (hr2 h).1) (fun h => (hrlo h).2)) fun rm1 hrm1 =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hrm1 h).1)
      (fun h => affine_sliceWord w w (hr2 h).2) (fun h => (hrm1 h).2)) fun rm2 hrm2 =>
    Checked.bind (rippleAddCin_checked _ _ _
      (fun h => affine_sliceWord 0 (pairRmM N w) (hrm2 h).1)
      (fun _ => affine_constWord (pairRmM N w) 0)
      (fun h => (hrm2 h).2)) fun rm2lo hrm2lo =>
    Checked.bind (rippleAddCin_checked _ _ _
      (fun h => affine_sliceWord 0 (pairRmM N w) (hrlo h).1)
      (fun h => affine_notWord (affine_sliceWord 0 (pairRmM N w) (affine_sliceWord w w (hr2 h).2)))
      (fun h => affine_add (affine_const 1) (hrlo h).2)) fun rlom hrlom =>
    Checked.bind (wallaceMod_checked .ferm _ fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · intro i hi; simp only [Vector.getElem_ofFn]; split_ifs with hlt
        · exact (hrlom h).1 i hlt
        · exact (hrlo h).1 i hi
      · exact affine_notWord (affine_sliceWord w w (hr2 h).1)
      · intro i _; simp only [Vector.getElem_ofFn]; split_ifs
        · exact (hrlom h).2
        · exact affine_add (affine_const 1) (hrlom h).2
        · exact affine_add (affine_const 1) (hrlom h).2
        · exact affine_const 0) fun rf hrf =>
    Checked.bind (rippleAddCin_checked rf.1 rf.2 0 (fun h => (hrf h).1) (fun h => (hrf h).2)
      (fun _ => affine_const 0)) fun _ hresF =>
    Checked.pure _ fun h => ⟨fun i hi => by
      simp only [Vector.getElem_ofFn]; split_ifs with hlt heq
      · exact (hrm2lo h).1 i hlt
      · exact affine_add ((hrm2 h).1 i hi) (hrm2lo h).2
      · exact (hrm2 h).1 i hi, fun i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact (hresF h).1 i hlt
      · exact (hresF h).2⟩

private theorem reducePairRm_safe {N n : ℕ} (w : ℕ) (hrm : isRmPair N w = true)
    (a : Word N) (ha : ReadsW n a) :
    Safe n (reducePairRm w hrm a) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  have hf := of_decide_eq_true hrm
  unfold reducePairRm
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have hall : ∀ r ∈ splitChunks (2 * w) a, ReadsW n r := reads_splitChunks (2 * w) ha
  have hacc : ReadsW n ((splitChunks (2 * w) a).getD 0 (constWord (2 * w) 0)) :=
    hall _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 0 (by omega))
  have htop : ReadsW n ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)) :=
    hall _ (splitChunksAux_getD_mem (2 * w) a _ _ 0 _ (by omega))
  have hmid : ∀ r ∈ ((splitChunks (2 * w) a).drop 1).dropLast, ReadsW n r := fun r hr =>
    hall r (List.mem_of_mem_drop (List.dropLast_subset _ hr))
  refine Safe.bind (rippleFoldRowsMers_safe _ htop _ _ hacc hmid) fun k1 _ r2 hr2 =>
    Safe.bind (rippleAddCin_safe _ _ 0 (reads_sliceWord 0 w hr2.1) (reads_sliceWord 0 w hr2.2) (Reads.const k1 0))
      fun k2 hk2 rlo hrlo =>
    Safe.bind (rippleAddCin_safe _ _ _ hrlo.1 ((reads_sliceWord w w hr2.1).mono hk2) hrlo.2)
      fun k3 hk3 rm1 hrm1 =>
    Safe.bind (rippleAddCin_safe _ _ _ hrm1.1 ((reads_sliceWord w w hr2.2).mono (hk2.trans hk3)) hrm1.2)
      fun k4 hk4 rm2 hrm2 =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord 0 (pairRmM N w) hrm2.1)
      (ReadsW.constWord k4 (pairRmM N w) 0) hrm2.2)
      fun k5 hk5 rm2lo hrm2lo =>
    Safe.bind (rippleAddCin_safe _ _ _
      ((reads_sliceWord 0 (pairRmM N w) hrlo.1).mono ((hk3.trans hk4).trans hk5))
      ((reads_notWord (reads_sliceWord 0 (pairRmM N w) (reads_sliceWord w w hr2.2))).mono (((hk2.trans hk3).trans hk4).trans hk5))
      (Reads.add (Reads.const k5 1) (hrlo.2.mono ((hk3.trans hk4).trans hk5))))
      fun k6 hk6 rlom hrlom =>
    Safe.bind (wallaceMod_safe .ferm _ fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · intro i hi; simp only [Vector.getElem_ofFn]; split_ifs with hlt
        · exact hrlom.1 i hlt
        · exact (hrlo.1 i hi).mono (((hk3.trans hk4).trans hk5).trans hk6)
      · exact (reads_notWord (reads_sliceWord w w hr2.1)).mono ((((hk2.trans hk3).trans hk4).trans hk5).trans hk6)
      · intro i _; simp only [Vector.getElem_ofFn]; split_ifs
        · exact hrlom.2
        · exact Reads.add (Reads.const k6 1) hrlom.2
        · exact Reads.add (Reads.const k6 1) hrlom.2
        · exact Reads.const k6 0) fun k7 hk7 rf hrf =>
    Safe.bind (rippleAddCin_safe rf.1 rf.2 0 hrf.1 hrf.2 (Reads.const k7 0))
      fun k8 hk8 _ hresF =>
    Safe.pure _ fun _ hm => ⟨fun i hi => by
      simp only [Vector.getElem_ofFn]; split_ifs with hlt heq
      · exact (hrm2lo.1 i hlt).mono (((hk6.trans hk7).trans hk8).trans hm)
      · exact (Reads.add ((hrm2.1 i hi).mono hk5) hrm2lo.2).mono (((hk6.trans hk7).trans hk8).trans hm)
      · exact (hrm2.1 i hi).mono ((((hk5.trans hk6).trans hk7).trans hk8).trans hm), fun i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact (hresF.1 i hlt).mono hm
      · exact hresF.2.mono hm⟩

private theorem wordVal_dWord_rm (env : Environment K) {w m : ℕ} (hm2 : 2 ≤ m) (hmw : m < w) (cout : Wire) :
    wordVal env (Vector.ofFn fun i : Fin w =>
      if i.val = 0 then cout
      else if i.val = 1 then (1 : Wire) + cout
      else if m ≤ i.val then (1 : Wire) + cout
      else 0) =
    if (cout.eval env).val = 0 then 2 ^ w + 2 - 2 ^ m else 1 := by
  have hsum_range : ∀ a b : ℕ, a ≤ b → ∑ i ∈ Finset.Ico a b, 2 ^ i = 2 ^ b - 2 ^ a := by
    intro a b hab; induction b with
    | zero => simp [Nat.eq_zero_of_le_zero hab]
    | succ b ih =>
      by_cases h : a ≤ b
      · rw [Finset.sum_Ico_succ_top h, ih h, pow_succ]
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
      · have ha : a = b + 1 := by omega
        rw [ha]; simp
  rw [wordVal_eq_sum]
  rcases f2_cases (cout.eval env) with hc0 | hc1
  · have hv0 : (cout.eval env).val = 0 := by rw [hc0]; decide
    simp only [hv0, ↓reduceIte]
    have hterm' : ∀ i ∈ Finset.range w,
        (((Vector.ofFn fun j : Fin w =>
          if j.val = 0 then cout else if j.val = 1 then (1 : Wire) + cout
          else if m ≤ j.val then (1 : Wire) + cout else 0)[i]?).getD 0 |>.eval env).val * 2 ^ i =
        (if i = 1 ∨ m ≤ i then 2 ^ i else 0) := by
      intro i hi
      have hiw : i < w := Finset.mem_range.mp hi
      simp only [Vector.getElem?_eq_getElem hiw, Option.getD_some, Vector.getElem_ofFn]
      by_cases h_0 : i = 0
      · subst h_0; simp [hc0, show ¬(m ≤ 0) by omega]
      · by_cases h_1 : i = 1
        · subst h_1; simp [Expression.eval, hc0, show (1 : F p2).val = 1 by decide]
        · by_cases h_m : m ≤ i
          · simp [h_0, h_1, h_m, Expression.eval, hc0, show (1 : F p2).val = 1 by decide]
          · simp [h_0, h_1, h_m, Expression.eval]
    rw [Finset.sum_congr rfl hterm']
    rw [show Finset.range w = Finset.range m ∪ Finset.Ico m w by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
        Finset.sum_union (by simp [Finset.disjoint_left]; intro i h1 h2; omega)]
    have hlo : ∑ i ∈ Finset.range m, (if i = 1 ∨ m ≤ i then 2 ^ i else 0) = 2 := by
      have : ∑ i ∈ Finset.range m, (if i = 1 ∨ m ≤ i then 2 ^ i else 0) =
          ∑ i ∈ Finset.range m, (if i = 1 then 2 ^ i else 0) :=
        Finset.sum_congr rfl fun i hi => by
          have : ¬ m ≤ i := by have := Finset.mem_range.mp hi; omega
          simp [this]
      rw [this, Finset.sum_ite_eq']
      simp [show 1 < m by omega]
    have hhi : ∑ i ∈ Finset.Ico m w, (if i = 1 ∨ m ≤ i then 2 ^ i else 0) = 2 ^ w - 2 ^ m := by
      have : ∑ i ∈ Finset.Ico m w, (if i = 1 ∨ m ≤ i then 2 ^ i else 0) =
          ∑ i ∈ Finset.Ico m w, 2 ^ i :=
        Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_Ico.mp hi).1]
      rw [this]
      exact hsum_range m w (le_of_lt hmw)
    rw [hlo, hhi]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_lt hmw)
    omega
  · have hv1 : (cout.eval env).val = 1 := by rw [hc1]; decide
    simp only [hv1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    have hterm' : ∀ i ∈ Finset.range w,
        (((Vector.ofFn fun j : Fin w =>
          if j.val = 0 then cout else if j.val = 1 then (1 : Wire) + cout
          else if m ≤ j.val then (1 : Wire) + cout else 0)[i]?).getD 0 |>.eval env).val * 2 ^ i =
        (if i = 0 then 1 else 0) := by
      intro i hi
      have hiw : i < w := Finset.mem_range.mp hi
      simp only [Vector.getElem?_eq_getElem hiw, Option.getD_some, Vector.getElem_ofFn]
      by_cases h_0 : i = 0
      · subst h_0; simp [hc1, show (1 : F p2).val = 1 by decide]
      · by_cases h_1 : i = 1
        · subst h_1; simp [Expression.eval, hc1, show (1 + 1 : F p2) = 0 by decide]
        · by_cases h_m : m ≤ i
          · simp [h_0, h_1, h_m, Expression.eval, hc1, show (1 + 1 : F p2) = 0 by decide]
          · simp [h_0, h_1, h_m, Expression.eval]
    rw [Finset.sum_congr rfl hterm', Finset.sum_ite_eq']
    simp [show 0 < w by omega]

private theorem wordVal_splice_low (env : Environment K) {w m : ℕ} (hmw : m < w)
    (lo : Word m) (full : Word w) :
    wordVal env (Vector.ofFn fun i : Fin w => if h : i.val < m then lo[i.val]'h else full[i]) +
      wordVal env (sliceWord 0 m full) =
    wordVal env lo + wordVal env full := by
  have hsplit : Finset.range w = Finset.range m ∪ Finset.Ico m w := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m w) := by
    simp [Finset.disjoint_left]; intro i h1 h2; omega
  rw [wordVal_eq_sum, wordVal_eq_sum, wordVal_eq_sum, wordVal_eq_sum]
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
  have hA : ∑ i ∈ Finset.range m,
      (((Vector.ofFn fun j : Fin w => if h : j.val < m then lo[j.val]'h else full[j])[i]?).getD 0 |>.eval env).val * 2 ^ i =
      ∑ i ∈ Finset.range m, (((lo[i]?).getD 0).eval env).val * 2 ^ i := by
    apply Finset.sum_congr rfl; intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hiw : i < w := lt_trans him hmw
    simp [him, hiw]
  have hB : ∑ i ∈ Finset.Ico m w,
      (((Vector.ofFn fun j : Fin w => if h : j.val < m then lo[j.val]'h else full[j])[i]?).getD 0 |>.eval env).val * 2 ^ i =
      ∑ i ∈ Finset.Ico m w, (((full[i]?).getD 0).eval env).val * 2 ^ i := by
    apply Finset.sum_congr rfl; intro i hi
    have hge : m ≤ i := (Finset.mem_Ico.mp hi).1
    have hiw : i < w := (Finset.mem_Ico.mp hi).2
    simp [hiw, show ¬ i < m by omega]
  have hC : ∑ i ∈ Finset.range m, (((sliceWord 0 m full)[i]?).getD 0 |>.eval env).val * 2 ^ i =
      ∑ i ∈ Finset.range m, (((full[i]?).getD 0).eval env).val * 2 ^ i := by
    apply Finset.sum_congr rfl; intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have hiw : i < w := lt_trans him hmw
    simp [sliceWord, him, hiw]
  rw [hA, hB, hC]; ring

private theorem splitChunks_top_hi_rm {N w m : ℕ} (a : Word N) (hw : 1 ≤ w) (hm : m < w)
    (h1 : 1 ≤ numChunks N (2 * w))
    (hN : N = (numChunks N (2 * w) - 1) * (2 * w) + w + m) (env : Environment K) :
    wordVal env (sliceWord w w ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0))) =
    wordVal env (sliceWord 0 m (sliceWord w w ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)))) := by
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have htop : (splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0) =
      sliceWord ((numChunks N (2 * w) - 1) * (2 * w)) (2 * w) a := by
    have h := splitChunksAux_getD_eq (2 * w) a (constWord (2 * w) 0)
      (numChunks N (2 * w)) 0 (numChunks N (2 * w) - 1) (by omega)
    rw [hlen]; simpa only [splitChunks, zero_add] using h
  rw [wordVal_eq_sum, wordVal_eq_sum]
  rw [show Finset.range w = Finset.range m ∪ Finset.Ico m w by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.sum_union (by simp [Finset.disjoint_left]; intro i h1' h2'; omega)]
  have hzero : ∑ i ∈ Finset.Ico m w,
      ((((sliceWord w w ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)))[i]?).getD 0).eval env).val * 2 ^ i = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hge : m ≤ i := (Finset.mem_Ico.mp hi).1
    have hlt : i < w := (Finset.mem_Ico.mp hi).2
    simp only [htop, Vector.getElem?_eq_getElem hlt, Option.getD_some, sliceWord, Vector.getElem_ofFn,
      show w + i < 2 * w by omega, show ¬((numChunks N (2 * w) - 1) * (2 * w) + (w + i) < N) by omega,
      ↓reduceDIte, Expression.eval, ZMod.val_zero, zero_mul]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro i hi
  have him : i < m := Finset.mem_range.mp hi
  have hiw : i < w := lt_trans him hm
  simp [sliceWord, him, hiw]

private theorem reducePairRm_mers_fold_val {w m : ℕ} (hmw : m < w) (env : Environment K)
    (sM2 : Word w) (coutM2 : Wire) (sM2Lo : Word m) (coutM2Lo : Wire)
    (hsM2 : wordVal env sM2 < 2 ^ w)
    (hsM2_ov : (coutM2.eval env).val = 1 → wordVal env sM2 < 2 ^ m)
    (hlo : wordVal env (sliceWord 0 m sM2) + (coutM2.eval env).val =
      wordVal env sM2Lo + 2 ^ m * (coutM2Lo.eval env).val) :
    wordVal env (Vector.ofFn fun i : Fin w =>
      if h : i.val < m then sM2Lo[i.val]'h
      else if i.val = m then sM2[i] + coutM2Lo
      else sM2[i]) = wordVal env sM2 + (coutM2.eval env).val := by
  have hsplit : Finset.range w = Finset.range m ∪ Finset.Ico m w := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m w) := by
    simp [Finset.disjoint_left]; intro i h1 h2; omega
  have hbit_hi_zero : ∀ u : Word w, wordVal env u < 2 ^ m → ∀ i (hi : i < w), m ≤ i → (u[i]'hi).eval env = 0 := by
    intro u hult i hi hge
    by_contra hne
    have hv : ((u[i]'hi).eval env).val = 1 := by
      rcases f2_cases ((u[i]'hi).eval env) with h0 | h1
      · exact absurd h0 hne
      · rw [h1]; decide
    have hpow : 2 ^ i ≤ wordVal env u := by
      rw [wordVal_eq_sum]
      have := Finset.single_le_sum (f := fun j => (((u[j]?).getD 0).eval env).val * 2 ^ j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
      simpa [hi, hv] using this
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    omega
  have hsM2_hi_eq : ∀ u : Word w, wordVal env u < 2 ^ m → wordVal env (sliceWord 0 m u) = wordVal env u := by
    intro u hult
    rw [wordVal_eq_sum, wordVal_eq_sum, hsplit, Finset.sum_union hdisj]
    have h0 : ∑ i ∈ Finset.Ico m w, (((u[i]?).getD 0).eval env).val * 2 ^ i = 0 := by
      apply Finset.sum_eq_zero; intro i hi
      have hge := (Finset.mem_Ico.mp hi).1
      have hlt := (Finset.mem_Ico.mp hi).2
      simp [hlt, hbit_hi_zero u hult i hlt hge]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl; intro i hi
    have him := Finset.mem_range.mp hi
    simp [sliceWord, him, lt_trans him hmw]
  by_cases hc0 : (coutM2.eval env).val = 0
  · have hsl_lt : wordVal env (sliceWord 0 m sM2) < 2 ^ m := wordVal_lt env _
    have hcl0 : (coutM2Lo.eval env).val = 0 := by
      rw [hc0, add_zero] at hlo
      by_contra hnz
      have hge1 : 1 ≤ (coutM2Lo.eval env).val := Nat.pos_of_ne_zero hnz
      have : 2 ^ m ≤ 2 ^ m * (coutM2Lo.eval env).val := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hcl_e : coutM2Lo.eval env = 0 := by
      rcases f2_cases (coutM2Lo.eval env) with h0 | h1
      · exact h0
      · rw [h1, show (1 : F p2).val = 1 by decide] at hcl0; omega
    have hlo_eq : wordVal env sM2Lo = wordVal env (sliceWord 0 m sM2) := by
      rw [hc0, add_zero, hcl0, mul_zero, add_zero] at hlo; exact hlo.symm
    rw [hc0, add_zero, wordVal_eq_sum, wordVal_eq_sum, hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
    have hA : ∑ i ∈ Finset.range m,
        (((Vector.ofFn fun j : Fin w => if h : j.val < m then sM2Lo[j.val]'h else if j.val = m then sM2[j] + coutM2Lo else sM2[j])[i]?).getD 0 |>.eval env).val * 2 ^ i =
        ∑ i ∈ Finset.range m, (((sM2[i]?).getD 0).eval env).val * 2 ^ i := by
      have h1 : ∑ i ∈ Finset.range m,
          (((Vector.ofFn fun j : Fin w => if h : j.val < m then sM2Lo[j.val]'h else if j.val = m then sM2[j] + coutM2Lo else sM2[j])[i]?).getD 0 |>.eval env).val * 2 ^ i =
          wordVal env sM2Lo := by
        rw [wordVal_eq_sum]; apply Finset.sum_congr rfl; intro i hi
        have him := Finset.mem_range.mp hi; simp [him, lt_trans him hmw]
      rw [h1, hlo_eq, wordVal_eq_sum]; apply Finset.sum_congr rfl; intro i hi
      have him := Finset.mem_range.mp hi; simp [sliceWord, him, lt_trans him hmw]
    have hB : ∑ i ∈ Finset.Ico m w,
        (((Vector.ofFn fun j : Fin w => if h : j.val < m then sM2Lo[j.val]'h else if j.val = m then sM2[j] + coutM2Lo else sM2[j])[i]?).getD 0 |>.eval env).val * 2 ^ i =
        ∑ i ∈ Finset.Ico m w, (((sM2[i]?).getD 0).eval env).val * 2 ^ i := by
      apply Finset.sum_congr rfl; intro i hi
      have hge := (Finset.mem_Ico.mp hi).1; have hlt := (Finset.mem_Ico.mp hi).2
      simp only [Vector.getElem?_eq_getElem hlt, Option.getD_some, Vector.getElem_ofFn,
        show ¬ i < m by omega, ↓reduceDIte]
      split_ifs <;> simp [Expression.eval, hcl_e]
    rw [hA, hB]
  · have hc1 : (coutM2.eval env).val = 1 := by
      rcases f2_cases (coutM2.eval env) with h0 | h1
      · rw [h0, show (0 : F p2).val = 0 by decide] at hc0; exact absurd rfl hc0
      · rw [h1]; decide
    have hlt_m : wordVal env sM2 < 2 ^ m := hsM2_ov hc1
    have hsm_eq : wordVal env (sliceWord 0 m sM2) = wordVal env sM2 := hsM2_hi_eq sM2 hlt_m
    rw [wordVal_eq_sum, hsplit, Finset.sum_union hdisj]
    have hA : ∑ i ∈ Finset.range m,
        (((Vector.ofFn fun j : Fin w => if h : j.val < m then sM2Lo[j.val]'h else if j.val = m then sM2[j] + coutM2Lo else sM2[j])[i]?).getD 0 |>.eval env).val * 2 ^ i =
        wordVal env sM2Lo := by
      rw [wordVal_eq_sum]; apply Finset.sum_congr rfl; intro i hi
      have him := Finset.mem_range.mp hi; simp [him, lt_trans him hmw]
    have hB : ∑ i ∈ Finset.Ico m w,
        (((Vector.ofFn fun j : Fin w => if h : j.val < m then sM2Lo[j.val]'h else if j.val = m then sM2[j] + coutM2Lo else sM2[j])[i]?).getD 0 |>.eval env).val * 2 ^ i =
        2 ^ m * (coutM2Lo.eval env).val := by
      have hm_mem : m ∈ Finset.Ico m w := Finset.mem_Ico.mpr ⟨le_rfl, hmw⟩
      rw [← Finset.add_sum_erase _ _ hm_mem]
      have hrest : ∑ i ∈ (Finset.Ico m w).erase m,
          (((Vector.ofFn fun j : Fin w => if h : j.val < m then sM2Lo[j.val]'h else if j.val = m then sM2[j] + coutM2Lo else sM2[j])[i]?).getD 0 |>.eval env).val * 2 ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hne := (Finset.mem_erase.mp hi).1
        have hge := (Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2).1
        have hlt := (Finset.mem_Ico.mp (Finset.mem_erase.mp hi).2).2
        simp [hlt, show ¬ i < m by omega, hne, hbit_hi_zero sM2 hlt_m i hlt hge]
      rw [hrest, add_zero]
      simp [hmw, Expression.eval, hbit_hi_zero sM2 hlt_m m hmw le_rfl, mul_comm]
    rw [hA, hB, ← hlo, hsm_eq, hc1]

private theorem reducePairRm_arith (env : Environment K) {N w : ℕ} (hrm : isRmPair N w = true)
    (a : Word N)
    (r2 : Word (2 * w) × Word (2 * w))
    (hr2 : (wordVal env r2.1 : ℤ) + wordVal env r2.2 ≡
        (wordVal env ((splitChunks (2 * w) a).getD 0 (constWord (2 * w) 0)) : ℤ) +
          listWordSum env ((splitChunks (2 * w) a).drop 1).dropLast +
        wordVal env ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0))
        [ZMOD (modVal .mers (2 * w) : ℤ)] ∧
      sliceWord w w r2.2 = sliceWord w w ((splitChunks (2 * w) a).getD ((splitChunks (2 * w) a).length - 1) (constWord (2 * w) 0)))
    (rlo : Word w × Wire)
    (hrlo : wordVal env (sliceWord 0 w r2.1) + wordVal env (sliceWord 0 w r2.2) + ((0 : Wire).eval env).val =
      wordVal env rlo.1 + 2 ^ w * (rlo.2.eval env).val)
    (rm1 : Word w × Wire)
    (hrm1 : wordVal env rlo.1 + wordVal env (sliceWord w w r2.1) + (rlo.2.eval env).val =
      wordVal env rm1.1 + 2 ^ w * (rm1.2.eval env).val)
    (rm2 : Word w × Wire)
    (hrm2 : wordVal env rm1.1 + wordVal env (sliceWord w w r2.2) + (rm1.2.eval env).val =
      wordVal env rm2.1 + 2 ^ w * (rm2.2.eval env).val)
    (rm2lo : Word (pairRmM N w) × Wire)
    (hrm2lo : wordVal env (sliceWord 0 (pairRmM N w) rm2.1) + wordVal env (constWord (pairRmM N w) 0) + (rm2.2.eval env).val =
      wordVal env rm2lo.1 + 2 ^ pairRmM N w * (rm2lo.2.eval env).val)
    (rlom : Word (pairRmM N w) × Wire)
    (hrlom : wordVal env (sliceWord 0 (pairRmM N w) rlo.1) +
        wordVal env (notWord (sliceWord 0 (pairRmM N w) (sliceWord w w r2.2))) + (((1 : Wire) + rlo.2).eval env).val =
      wordVal env rlom.1 + 2 ^ pairRmM N w * (rlom.2.eval env).val)
    (rf : Word w × Word w)
    (hrf : (wordVal env rf.1 : ℤ) + wordVal env rf.2 ≡
      listWordSum env
        [Vector.ofFn fun i : Fin w => if h : i.val < pairRmM N w then rlom.1[i.val]'h else rlo.1[i],
         notWord (sliceWord w w r2.1),
         Vector.ofFn fun i : Fin w =>
           if i.val = 0 then rlom.2 else if i.val = 1 then (1 : Wire) + rlom.2
           else if pairRmM N w ≤ i.val then (1 : Wire) + rlom.2 else 0] +
        (([Vector.ofFn fun i : Fin w => if h : i.val < pairRmM N w then rlom.1[i.val]'h else rlo.1[i],
           notWord (sliceWord w w r2.1),
           Vector.ofFn fun i : Fin w =>
             if i.val = 0 then rlom.2 else if i.val = 1 then (1 : Wire) + rlom.2
             else if pairRmM N w ≤ i.val then (1 : Wire) + rlom.2 else 0].length - 2) * csaBias .ferm : ℕ)
      [ZMOD (modVal .ferm w : ℤ)])
    (resF : Word w × Wire)
    (hresF : wordVal env rf.1 + wordVal env rf.2 + ((0 : Wire).eval env).val =
      wordVal env resF.1 + 2 ^ w * (resF.2.eval env).val) :
    (wordVal env (Vector.ofFn fun i : Fin w =>
      if h : i.val < pairRmM N w then rm2lo.1[i.val]'h
      else if i.val = pairRmM N w then rm2.1[i] + rm2lo.2
      else rm2.1[i]) : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
    (wordVal env (resF.1.push resF.2) : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  let m := pairRmM N w
  have hf : 4 ≤ w ∧ 3 ≤ numChunks N (2 * w) ∧ isFastPair N w = false ∧ isR1Pair N w = false ∧
      2 ≤ m ∧ m < w ∧ 2 * m < w + 2 ∧ N = (numChunks N (2 * w) - 1) * (2 * w) + w + m := of_decide_eq_true hrm
  have hlen : (splitChunks (2 * w) a).length = numChunks N (2 * w) := splitChunks_length (2 * w) a
  have htop_hi := splitChunks_top_hi_rm a (by omega) hf.2.2.2.2.2.1 (by omega) hf.2.2.2.2.2.2.2 env
  have hsum2 : (wordVal env r2.1 : ℤ) + (wordVal env r2.2 : ℤ) ≡
      (wordVal env a : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)] := by
    have hsplit_l := listWordSum_split_ends env (constWord (2 * w) 0) (splitChunks (2 * w) a) (by omega)
    have hc := weightedChunkSum_mod_mers env (w := 2 * w) (by omega) (splitChunks (2 * w) a)
    rw [weightedChunkSum_splitChunks env (2 * w) (by omega) a] at hc
    rw [hsplit_l] at hc
    exact hr2.1.trans hc.symm
  have hsp_s := wordVal_split2w env (w := w) r2.1
  have hsp_c := wordVal_split2w env (w := w) r2.2
  have hcHi_eq_m : wordVal env (sliceWord w w r2.2) = wordVal env (sliceWord 0 m (sliceWord w w r2.2)) := by
    rw [hr2.2, htop_hi]
  have hcHi_lt_m : wordVal env (sliceWord w w r2.2) < 2 ^ m := by
    rw [hcHi_eq_m]; exact wordVal_lt env _
  have hrlo' : wordVal env rlo.1 + 2 ^ w * (rlo.2.eval env).val =
      wordVal env (sliceWord 0 w r2.1) + wordVal env (sliceWord 0 w r2.2) := by
    simpa [Expression.eval] using hrlo.symm
  constructor
  · have hm1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    have hrm1_lt := wordVal_lt env rm1.1
    have hrm1_c : (rm1.2.eval env).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
    have hrm2_ov : (rm2.2.eval env).val = 1 → wordVal env rm2.1 < 2 ^ m := fun h1 => by
      rw [h1, mul_one] at hrm2; omega
    have hconst0 : wordVal env (constWord m 0) = 0 :=
      wordVal_constWord_lt env (Nat.two_pow_pos m)
    have hlo_rm2 : wordVal env (sliceWord 0 m rm2.1) + (rm2.2.eval env).val =
        wordVal env rm2lo.1 + 2 ^ m * (rm2lo.2.eval env).val := by
      dsimp only [m] at hconst0 ⊢; rw [hconst0, add_zero] at hrm2lo; exact hrm2lo
    have hresM := reducePairRm_mers_fold_val hf.2.2.2.2.2.1 env rm2.1 rm2.2 rm2lo.1 rm2lo.2
      (wordVal_lt env rm2.1) hrm2_ov hlo_rm2
    have hm_dvd : (modVal .mers w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
      refine ⟨(2 ^ w + 1 : ℕ), ?_⟩
      simp only [modVal, Nat.cast_sub hm1, Nat.cast_sub (Nat.one_le_pow (2 * w) 2 (by decide))]
      push_cast; rw [show 2 * w = w + w by omega, pow_add]; ring
    have hp : (2 ^ w : ℤ) ≡ 1 [ZMOD (modVal .mers w : ℤ)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩
      simp only [modVal, Nat.cast_sub hm1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
    have h1 : (wordVal env rm2.1 : ℤ) + (rm2.2.eval env).val ≡
        (wordVal env rm1.1 : ℤ) + wordVal env (sliceWord w w r2.2) + (rm1.2.eval env).val [ZMOD (modVal .mers w : ℤ)] :=
      mod_pow2_sub1_eq _ _ _ (by have := hrm2.symm; push_cast at this ⊢; linarith)
    have h2 : (wordVal env rm1.1 : ℤ) + (rm1.2.eval env).val ≡
        (wordVal env rlo.1 : ℤ) + wordVal env (sliceWord w w r2.1) + (rlo.2.eval env).val [ZMOD (modVal .mers w : ℤ)] :=
      mod_pow2_sub1_eq _ _ _ (by have := hrm1.symm; push_cast at this ⊢; linarith)
    have h3 : (wordVal env rlo.1 : ℤ) + (rlo.2.eval env).val ≡
        (wordVal env (sliceWord 0 w r2.1) : ℤ) + wordVal env (sliceWord 0 w r2.2) [ZMOD (modVal .mers w : ℤ)] :=
      mod_pow2_sub1_eq _ _ _ (by have := hrlo'; push_cast at this ⊢; linarith)
    have h4 : (wordVal env r2.1 : ℤ) + (wordVal env r2.2 : ℤ) ≡
        (wordVal env (sliceWord 0 w r2.1) : ℤ) + wordVal env (sliceWord 0 w r2.2) +
        ((wordVal env (sliceWord w w r2.1) : ℤ) + wordVal env (sliceWord w w r2.2)) [ZMOD (modVal .mers w : ℤ)] := by
      rw [hsp_s, hsp_c]; push_cast
      have ha' := (Int.ModEq.refl (wordVal env (sliceWord 0 w r2.1) : ℤ)).add
        ((Int.ModEq.refl (wordVal env (sliceWord w w r2.1) : ℤ)).mul hp)
      have hb' := (Int.ModEq.refl (wordVal env (sliceWord 0 w r2.2) : ℤ)).add
        ((Int.ModEq.refl (wordVal env (sliceWord w w r2.2) : ℤ)).mul hp)
      simpa [mul_comm, add_assoc, add_left_comm, add_comm] using ha'.add hb'
    rw [hresM]; push_cast
    exact (h1.trans (by
      have := h2.add_right (wordVal env (sliceWord w w r2.2) : ℤ)
      simpa [add_assoc, add_left_comm, add_comm] using this)).trans
      ((h3.add_right ((wordVal env (sliceWord w w r2.1) : ℤ) + wordVal env (sliceWord w w r2.2))).trans
        (h4.symm.trans (hsum2.of_dvd hm_dvd)))
  · have hf_dvd : (modVal .ferm w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
      refine ⟨(2 ^ w - 1 : ℕ), ?_⟩
      simp only [modVal, Nat.cast_sub (Nat.one_le_pow w 2 (by decide)), Nat.cast_sub (Nat.one_le_pow (2 * w) 2 (by decide))]
      push_cast; rw [show 2 * w = w + w by omega, pow_add]; ring
    have h2w : (2 ^ w : ℤ) ≡ -1 [ZMOD (modVal .ferm w : ℤ)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩; simp only [modVal]; push_cast; ring
    have hresF' : (wordVal env resF.1 : ℤ) + 2 ^ w * (resF.2.eval env).val =
        (wordVal env rf.1 : ℤ) + wordVal env rf.2 := by
      have := hresF.symm; simp only [Expression.eval, ZMod.val_zero, add_zero] at this
      exact_mod_cast this
    have hpush : (wordVal env (resF.1.push resF.2) : ℤ) =
        (wordVal env resF.1 : ℤ) + 2 ^ w * (resF.2.eval env).val := by
      rw [wordVal_push]; push_cast; rfl
    have hdw := wordVal_dWord_rm env hf.2.2.2.2.1 hf.2.2.2.2.2.1 rlom.2
    have hnw_s := wordVal_notWord env (sliceWord w w r2.1)
    have hnw_c := wordVal_notWord env (sliceWord 0 m (sliceWord w w r2.2))
    have hsp_lo := wordVal_splice_low env hf.2.2.2.2.2.1 rlom.1 rlo.1
    have hcin_val : (((1 : Wire) + rlo.2).eval env).val = 1 - (rlo.2.eval env).val := by
      rcases f2_cases (rlo.2.eval env) with hc0 | hc1
      · simp [Expression.eval, hc0]; decide
      · simp [Expression.eval, hc1]; decide
    have hcm_eq : (wordVal env rlom.1 : ℤ) + 2 ^ m * (rlom.2.eval env).val =
        (wordVal env (sliceWord 0 m rlo.1) : ℤ) + (2 ^ m - 1 - wordVal env (sliceWord w w r2.2)) + (1 - (rlo.2.eval env).val) := by
      have h1 := hrlom.symm
      rw [hcin_val] at h1
      have h2 : wordVal env (notWord (sliceWord 0 m (sliceWord w w r2.2))) =
          2 ^ m - 1 - wordVal env (sliceWord w w r2.2) := by rw [← hcHi_eq_m] at hnw_c; omega
      rw [h2] at h1
      have h3 : (wordVal env rlom.1 : ℤ) + 2 ^ m * (rlom.2.eval env).val =
          (wordVal env (sliceWord 0 m rlo.1) : ℤ) + ((2 ^ m - 1 - wordVal env (sliceWord w w r2.2) : ℕ) : ℤ) +
          ((1 - (rlo.2.eval env).val : ℕ) : ℤ) := by dsimp only [m]; exact_mod_cast h1
      have hle_c : wordVal env (sliceWord w w r2.2) ≤ 2 ^ m - 1 := by omega
      have hle_l : (rlo.2.eval env).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
      have hcast_c : ((2 ^ m - 1 - wordVal env (sliceWord w w r2.2) : ℕ) : ℤ) = (2 ^ m : ℤ) - 1 - wordVal env (sliceWord w w r2.2) := by
        rw [Nat.cast_sub hle_c, Nat.cast_sub (Nat.one_le_pow m 2 (by decide))]; push_cast; rfl
      have hcast_l : ((1 - (rlo.2.eval env).val : ℕ) : ℤ) = 1 - (rlo.2.eval env).val := by
        rw [Nat.cast_sub hle_l]; push_cast; rfl
      linarith
    have hsum_rows : (wordVal env (Vector.ofFn fun i : Fin w => if h : i.val < m then rlom.1[i.val]'h else rlo.1[i]) : ℤ) +
        (wordVal env (notWord (sliceWord w w r2.1)) : ℤ) +
        (wordVal env (Vector.ofFn fun i : Fin w =>
          if i.val = 0 then rlom.2 else if i.val = 1 then (1 : Wire) + rlom.2
          else if m ≤ i.val then (1 : Wire) + rlom.2 else 0) : ℤ) + 1 ≡
        (wordVal env rlo.1 : ℤ) - (rlo.2.eval env).val - wordVal env (sliceWord w w r2.1) - wordVal env (sliceWord w w r2.2)
        [ZMOD (modVal .ferm w : ℤ)] := by
      have hdwZ : (wordVal env (Vector.ofFn fun i : Fin w =>
          if i.val = 0 then rlom.2 else if i.val = 1 then (1 : Wire) + rlom.2
          else if m ≤ i.val then (1 : Wire) + rlom.2 else 0) : ℤ) =
          (2 ^ w + 2 - 2 ^ m : ℤ) - (rlom.2.eval env).val * (2 ^ w + 1 - 2 ^ m : ℤ) := by
        rw [hdw]
        rcases f2_cases (rlom.2.eval env) with h0 | h1
        · have hv0 : (rlom.2.eval env).val = 0 := by rw [h0]; decide
          simp [hv0]; have := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_lt hf.2.2.2.2.2.1); rw [Nat.cast_sub (by omega)]; push_cast; rfl
        · have hv1 : (rlom.2.eval env).val = 1 := by rw [h1]; decide
          simp [hv1]
      have hnsZ : (wordVal env (notWord (sliceWord w w r2.1)) : ℤ) =
          (2 ^ w : ℤ) - 1 - wordVal env (sliceWord w w r2.1) := by
        have hlt := wordVal_lt env (sliceWord w w r2.1)
        have : wordVal env (notWord (sliceWord w w r2.1)) = 2 ^ w - 1 - wordVal env (sliceWord w w r2.1) := by omega
        rw [this, Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow w 2 (by decide))]; push_cast; rfl
      have hspZ : (wordVal env (Vector.ofFn fun i : Fin w => if h : i.val < m then rlom.1[i.val]'h else rlo.1[i]) : ℤ) =
          (wordVal env rlo.1 : ℤ) + (wordVal env rlom.1 : ℤ) - (wordVal env (sliceWord 0 m rlo.1) : ℤ) := by
        have : (wordVal env (Vector.ofFn fun i : Fin w => if h : i.val < m then rlom.1[i.val]'h else rlo.1[i]) : ℤ) +
            wordVal env (sliceWord 0 m rlo.1) = wordVal env rlom.1 + wordVal env rlo.1 := by exact_mod_cast hsp_lo
        linarith
      rw [hspZ, hnsZ, hdwZ, Int.modEq_iff_dvd]
      refine ⟨(rlom.2.eval env).val - 2, ?_⟩
      simp only [modVal]; push_cast; linarith
    have hlo_mod : (wordVal env rlo.1 : ℤ) - (rlo.2.eval env).val ≡
        (wordVal env (sliceWord 0 w r2.1) : ℤ) + wordVal env (sliceWord 0 w r2.2) [ZMOD (modVal .ferm w : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨(rlo.2.eval env).val, ?_⟩
      have : (wordVal env rlo.1 : ℤ) + 2 ^ w * (rlo.2.eval env).val =
          (wordVal env (sliceWord 0 w r2.1) : ℤ) + wordVal env (sliceWord 0 w r2.2) := by exact_mod_cast hrlo'
      simp only [modVal]; push_cast; linarith
    have h4 : (wordVal env r2.1 : ℤ) + (wordVal env r2.2 : ℤ) ≡
        (wordVal env (sliceWord 0 w r2.1) : ℤ) - wordVal env (sliceWord w w r2.1) +
        wordVal env (sliceWord 0 w r2.2) - wordVal env (sliceWord w w r2.2) [ZMOD (modVal .ferm w : ℤ)] := by
      rw [hsp_s, hsp_c]; push_cast
      rw [Int.modEq_iff_dvd]
      refine ⟨-(wordVal env (sliceWord w w r2.1) : ℤ) - wordVal env (sliceWord w w r2.2), ?_⟩
      simp only [modVal]; push_cast; ring
    have hrf' : (wordVal env rf.1 : ℤ) + wordVal env rf.2 ≡
        (wordVal env (Vector.ofFn fun i : Fin w => if h : i.val < m then rlom.1[i.val]'h else rlo.1[i]) : ℤ) +
        (wordVal env (notWord (sliceWord w w r2.1)) : ℤ) +
        (wordVal env (Vector.ofFn fun i : Fin w =>
          if i.val = 0 then rlom.2 else if i.val = 1 then (1 : Wire) + rlom.2
          else if m ≤ i.val then (1 : Wire) + rlom.2 else 0) : ℤ) + 1 [ZMOD (modVal .ferm w : ℤ)] := by
      simp only [listWordSum, csaBias, List.length_cons, List.length_nil,
        Nat.add_sub_cancel, one_mul, Nat.cast_one] at hrf
      convert hrf using 1
      ring
    rw [hpush, hresF']
    have hstep : (wordVal env rlo.1 : ℤ) - (rlo.2.eval env).val - wordVal env (sliceWord w w r2.1) - wordVal env (sliceWord w w r2.2) ≡
        (wordVal env (sliceWord 0 w r2.1) : ℤ) - wordVal env (sliceWord w w r2.1) +
        wordVal env (sliceWord 0 w r2.2) - wordVal env (sliceWord w w r2.2) [ZMOD (modVal .ferm w : ℤ)] := by
      have := (hlo_mod.sub_right (wordVal env (sliceWord w w r2.1) : ℤ)).sub_right (wordVal env (sliceWord w w r2.2) : ℤ)
      convert this using 1 <;> ring
    exact hrf'.trans (hsum_rows.trans (hstep.trans (h4.symm.trans (hsum2.of_dvd hf_dvd))))

private theorem reducePairRm_sound (env : Environment K) {N : ℕ} (w : ℕ) (hrm : isRmPair N w = true)
    (a : Word N) :
    soundJudge env (reducePairRm w hrm a) (fun r =>
      (wordVal env r.1 : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal env r.2 : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hf := of_decide_eq_true hrm
  unfold reducePairRm
  refine soundJudge.bind (rippleFoldRowsMers_sound_hi env (by omega : 1 ≤ w) _ _ _) fun r2 hr2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rlo hrlo =>
    soundJudge.bind (rippleAddCin_sound env _ _ _) fun rm1 hrm1 =>
    soundJudge.bind (rippleAddCin_sound env _ _ _) fun rm2 hrm2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ _) fun rm2lo hrm2lo =>
    soundJudge.bind (rippleAddCin_sound env _ _ _) fun rlom hrlom =>
    soundJudge.bind (wallaceMod_sound .ferm env (by omega) _) fun rf hrf =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun resF hresF =>
    soundJudge.pure _ ?_
  exact reducePairRm_arith env hrm a r2 hr2 rlo hrlo rm1 hrm1 rm2 hrm2 rm2lo hrm2lo rlom hrlom rf hrf resF hresF

private theorem reducePairRm_complete (env : ProverEnvironment K) {N : ℕ} (w : ℕ) (hrm : isRmPair N w = true)
    (a : Word N) :
    completeJudge env (reducePairRm w hrm a) (fun r =>
      (wordVal env.toEnvironment r.1 : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal env.toEnvironment r.2 : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hf := of_decide_eq_true hrm
  unfold reducePairRm
  refine completeJudge.bind (rippleFoldRowsMers_complete_hi env (by omega : 1 ≤ w) _ _ _) fun r2 hr2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rlo hrlo =>
    completeJudge.bind (rippleAddCin_complete env _ _ _) fun rm1 hrm1 =>
    completeJudge.bind (rippleAddCin_complete env _ _ _) fun rm2 hrm2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ _) fun rm2lo hrm2lo =>
    completeJudge.bind (rippleAddCin_complete env _ _ _) fun rlom hrlom =>
    completeJudge.bind (wallaceMod_complete .ferm env (by omega) _) fun rf hrf =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun resF hresF =>
    completeJudge.pure _ ?_
  exact reducePairRm_arith env.toEnvironment hrm a r2 hr2 rlo hrlo rm1 hrm1 rm2 hrm2 rm2lo hrm2lo rlom hrlom rf hrf resF hresF


def reducePair {N : ℕ} (w : ℕ) (a : Word N) : Circuit K (Word w × Word (w + 1)) :=
  if hfast : isFastPair N w = true then
    reducePairFast w hfast a
  else if hr1 : isR1Pair N w = true then
    reducePairR1 w hr1 a
  else if hrm : isRmPair N w = true then
    reducePairRm w hrm a
  else do
  let chunks2 := splitChunks (2 * w) a
  let (s2, c2) ← wallaceMod .mers chunks2
  let sLo : Word w := sliceWord 0 w s2
  let sHi : Word w := sliceWord w w s2
  let cLo : Word w := sliceWord 0 w c2
  let cHi : Word w := sliceWord w w c2
  if hw : 2 ≤ w then
    let (sumLo, coutLo) ← rippleAddCin sLo cLo (0 : Wire)
    let (sumHi, coutHi) ← rippleAddCin sHi cHi (0 : Wire)
    let (sM, coutM) ← rippleAddCin sumLo sumHi coutLo
    let coutMWord : Word w := Vector.ofFn fun i : Fin w => if i.val = 0 then coutM else 0
    let (sM2, coutM2) ← rippleAddCin sM coutMWord coutHi
    let bit1Carry ← andGate (sM2[0]'(by omega)) coutM2
    let resM : Word w := Vector.ofFn fun i : Fin w =>
      if i.val = 0 then sM2[0]'(by omega) + coutM2
      else if i.val = 1 then sM2[1]'(by omega) + bit1Carry
      else sM2[i]
    let d1 ← andGate coutHi ((1 : Wire) + coutLo)
    let d0 : Wire := (1 : Wire) + coutHi + coutLo
    let dWord : Word w := Vector.ofFn fun i : Fin w =>
      if i.val = 0 then d0 else if i.val = 1 then d1 else 0
    let (sf, cf) ← wallaceMod .ferm [sumLo, notWord sumHi, dWord]
    let (sumF, coutF) ← rippleAddCin sf cf (0 : Wire)
    return (resM, sumF.push coutF)
  else
    let (sm, cm) ← wallaceMod .mers [sLo, sHi, cLo, cHi]
    let resM ← addMersFinal sm cm
    let (sf, cf) ← wallaceMod .ferm [sLo, cLo, notWord sHi, notWord cHi, constWord w 1]
    let (sumF, coutF) ← rippleAddCin sf cf (0 : Wire)
    return (resM, sumF.push coutF)

def reducePairCost (N w : ℕ) : Count :=
  let n2 := numChunks N (2 * w)
  let c := if isFastPair N w = true then (n2 - 2) * (2 * w) + (4 * w - 1)
    else if isR1Pair N w = true then (n2 - 2) * (2 * w) + 5 * w + 3
    else if isRmPair N w = true then (n2 - 2) * (2 * w) + 5 * w + 2 * pairRmM N w
    else if 2 ≤ w then (n2 - 2) * (2 * w) + 6 * w + 2 else (n2 - 2) * (2 * w) + (8 * w - 1)
  ⟨c, c⟩

def reducePairElab (N w : ℕ) : ℕ :=
  let n2 := numChunks N (2 * w)
  if isFastPair N w = true then (n2 - 2) * (2 * w) + (4 * w - 1)
  else if isR1Pair N w = true then (n2 - 2) * (2 * w) + 5 * w + 3
  else if isRmPair N w = true then (n2 - 2) * (2 * w) + 5 * w + 2 * pairRmM N w
  else if 2 ≤ w then (n2 - 2) * (2 * w) + 6 * w + 2 else (n2 - 2) * (2 * w) + (8 * w - 1)

theorem reducePair_cost {N : ℕ} (w : ℕ) (a : Word N) :
    CostIs (reducePair w a) (reducePairCost N w) := by
  unfold reducePair reducePairCost
  by_cases hfast : isFastPair N w = true
  · simp only [hfast, ↓reduceDIte, ↓reduceIte]
    exact reducePairFast_cost w hfast a
  simp only [dif_neg hfast, if_neg hfast]
  by_cases hr1 : isR1Pair N w = true
  · simp only [hr1, ↓reduceDIte, ↓reduceIte]
    exact reducePairR1_cost w hr1 a
  simp only [dif_neg hr1, if_neg hr1]
  by_cases hrm : isRmPair N w = true
  · simp only [hrm, ↓reduceDIte, ↓reduceIte]
    exact reducePairRm_cost w hrm a
  simp only [dif_neg hrm, if_neg hrm]
  by_cases hw : 2 ≤ w
  · simp only [hw, ↓reduceDIte, ↓reduceIte]
    refine costIs_eq
      (CostIs.bind (wallaceMod_cost .mers _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
       CostIs.bind (andGate_cost _ _) fun _ =>
       CostIs.bind (andGate_cost _ _) fun _ =>
       CostIs.bind (costIs_eq (c₂ := ⟨w, w⟩) (wallaceMod_cost .ferm _) (by simp)) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ => CostIs.pure _) ?_
    simp only [splitChunks_length]
    change (⟨(numChunks N (2 * w) - 2) * (2 * w) +
              (w + (w + (w + (w + (1 + (1 + (w + (w + 0)))))))),
             (numChunks N (2 * w) - 2) * (2 * w) +
              (w + (w + (w + (w + (1 + (1 + (w + (w + 0))))))))⟩ : Count) = _
    congr 1 <;> omega
  · simp only [hw, ↓reduceDIte, ↓reduceIte]
    refine costIs_eq
      (CostIs.bind (wallaceMod_cost .mers _) fun _ =>
       CostIs.bind (costIs_eq (c₂ := ⟨2 * w, 2 * w⟩) (wallaceMod_cost .mers _) (by simp)) fun _ =>
       CostIs.bind (addMersFinal_cost _ _) fun _ =>
       CostIs.bind (costIs_eq (c₂ := ⟨3 * w, 3 * w⟩) (wallaceMod_cost .ferm _) (by simp)) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ => CostIs.pure _) ?_
    simp only [splitChunks_length]
    change (⟨(numChunks N (2 * w) - 2) * (2 * w) + (2 * w + ((2 * w - 1) + (3 * w + (w + 0)))),
             (numChunks N (2 * w) - 2) * (2 * w) + (2 * w + ((2 * w - 1) + (3 * w + (w + 0))))⟩ : Count) = _
    congr 1 <;> omega

theorem reducePair_elab {N : ℕ} (w : ℕ) (a : Word N) :
    ElabSpec (reducePair w a) (reducePairElab N w) := by
  unfold reducePair reducePairElab
  by_cases hfast : isFastPair N w = true
  · simp only [hfast, ↓reduceDIte, ↓reduceIte]
    exact reducePairFast_elab w hfast a
  simp only [dif_neg hfast, if_neg hfast]
  by_cases hr1 : isR1Pair N w = true
  · simp only [hr1, ↓reduceDIte, ↓reduceIte]
    exact reducePairR1_elab w hr1 a
  simp only [dif_neg hr1, if_neg hr1]
  by_cases hrm : isRmPair N w = true
  · simp only [hrm, ↓reduceDIte, ↓reduceIte]
    exact reducePairRm_elab w hrm a
  simp only [dif_neg hrm, if_neg hrm]
  by_cases hw : 2 ≤ w
  · simp only [hw, ↓reduceDIte, ↓reduceIte]
    refine ElabSpec.eq
      (ElabSpec.bind (wallaceMod_elab .mers _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
       ElabSpec.bind (andGate_elab _ _) fun _ =>
       ElabSpec.bind (andGate_elab _ _) fun _ =>
       ElabSpec.bind (ElabSpec.eq (l₂ := w) (wallaceMod_elab .ferm _) (by simp)) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ => ElabSpec.pure _) ?_
    simp only [splitChunks_length]; omega
  · simp only [hw, ↓reduceDIte, ↓reduceIte]
    refine ElabSpec.eq
      (ElabSpec.bind (wallaceMod_elab .mers _) fun _ =>
       ElabSpec.bind (ElabSpec.eq (l₂ := 2 * w) (wallaceMod_elab .mers _) (by simp)) fun _ =>
       ElabSpec.bind (addMersFinal_elab _ _) fun _ =>
       ElabSpec.bind (ElabSpec.eq (l₂ := 3 * w) (wallaceMod_elab .ferm _) (by simp)) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ => ElabSpec.pure _) ?_
    simp only [splitChunks_length]; omega

theorem reducePair_checked {aff : Prop} {N : ℕ} (w : ℕ) (a : Word N) (ha : aff → GF2Core.AffineW a) :
    Checked aff (reducePair w a) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  unfold reducePair
  by_cases hfast : isFastPair N w = true
  · simp only [hfast, ↓reduceDIte]
    exact reducePairFast_checked w hfast a ha
  rw [dif_neg hfast]
  by_cases hr1 : isR1Pair N w = true
  · simp only [hr1, ↓reduceDIte]
    exact reducePairR1_checked w hr1 a ha
  rw [dif_neg hr1]
  by_cases hrm : isRmPair N w = true
  · simp only [hrm, ↓reduceDIte]
    exact reducePairRm_checked w hrm a ha
  rw [dif_neg hrm]
  by_cases hw : 2 ≤ w
  · simp only [hw, ↓reduceDIte]
    refine Checked.bind (wallaceMod_checked .mers _ fun h => affine_splitChunks (2 * w) (ha h)) fun r2 hr2 =>
      Checked.bind (rippleAddCin_checked _ _ 0 (fun h => affine_sliceWord 0 w (hr2 h).1)
        (fun h => affine_sliceWord 0 w (hr2 h).2) (fun _ => affine_const 0)) fun rlo hrlo =>
      Checked.bind (rippleAddCin_checked _ _ 0 (fun h => affine_sliceWord w w (hr2 h).1)
        (fun h => affine_sliceWord w w (hr2 h).2) (fun _ => affine_const 0)) fun rhi hrhi =>
      Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hrlo h).1) (fun h => (hrhi h).1) (fun h => (hrlo h).2)) fun rm1 hrm1 =>
      Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hrm1 h).1)
        (fun h i _ => by simp only [Vector.getElem_ofFn]; split_ifs; exact (hrm1 h).2; exact affine_const 0)
        (fun h => (hrhi h).2)) fun rm2 hrm2 =>
      Checked.bind (andGate_checked _ _ (fun h => (hrm2 h).1 0 (by omega)) (fun h => (hrm2 h).2)) fun bit1C hbit1C =>
      Checked.bind (andGate_checked _ _ (fun h => (hrhi h).2)
        (fun h => affine_add (affine_const 1) (hrlo h).2)) fun d1 hd1 =>
      Checked.bind (wallaceMod_checked .ferm _ fun h x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact (hrlo h).1
        · exact affine_notWord (hrhi h).1
        · intro i _; simp only [Vector.getElem_ofFn]
          split_ifs
          · exact affine_add (affine_add (affine_const 1) (hrhi h).2) (hrlo h).2
          · exact hd1 h
          · exact affine_const 0) fun rf hrf =>
      Checked.bind (rippleAddCin_checked rf.1 rf.2 0 (fun h => (hrf h).1) (fun h => (hrf h).2)
        fun _ => affine_const 0) fun _ hresF =>
      Checked.pure _ fun h => ⟨fun i hi => by
        simp only [Vector.getElem_ofFn]
        split_ifs
        · exact affine_add ((hrm2 h).1 0 (by omega)) ((hrm2 h).2)
        · exact affine_add ((hrm2 h).1 1 (by omega)) (hbit1C h)
        · exact (hrm2 h).1 i hi, fun i hi => by
        rw [Vector.getElem_push]; split_ifs with hlt
        · exact (hresF h).1 i hlt
        · exact (hresF h).2⟩
  · simp only [hw, ↓reduceDIte]
    refine Checked.bind (wallaceMod_checked .mers _ fun h => affine_splitChunks (2 * w) (ha h)) fun r2 hr2 =>
      Checked.bind (wallaceMod_checked .mers _ fun h x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          exact affine_sliceWord _ w (by first | exact (hr2 h).1 | exact (hr2 h).2)) fun rm hrm =>
      Checked.bind (addMersFinal_checked rm.1 rm.2 (fun h => (hrm h).1) (fun h => (hrm h).2)) fun _ hresM =>
      Checked.bind (wallaceMod_checked .ferm _ fun h x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact affine_sliceWord 0 w (hr2 h).1
        · exact affine_sliceWord 0 w (hr2 h).2
        · exact affine_notWord (affine_sliceWord w w (hr2 h).1)
        · exact affine_notWord (affine_sliceWord w w (hr2 h).2)
        · exact affine_constWord w 1) fun rf hrf =>
      Checked.bind (rippleAddCin_checked rf.1 rf.2 0 (fun h => (hrf h).1) (fun h => (hrf h).2)
        fun _ => affine_const 0) fun _ hresF =>
      Checked.pure _ fun h => ⟨hresM h, fun i hi => by
        rw [Vector.getElem_push]; split_ifs with hlt
        · exact (hresF h).1 i hlt
        · exact (hresF h).2⟩

theorem reducePair_safe {N n : ℕ} (w : ℕ) (a : Word N) (ha : ReadsW n a) :
    Safe n (reducePair w a) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  unfold reducePair
  by_cases hfast : isFastPair N w = true
  · simp only [hfast, ↓reduceDIte]
    exact reducePairFast_safe w hfast a ha
  rw [dif_neg hfast]
  by_cases hr1 : isR1Pair N w = true
  · simp only [hr1, ↓reduceDIte]
    exact reducePairR1_safe w hr1 a ha
  rw [dif_neg hr1]
  by_cases hrm : isRmPair N w = true
  · simp only [hrm, ↓reduceDIte]
    exact reducePairRm_safe w hrm a ha
  rw [dif_neg hrm]
  by_cases hw : 2 ≤ w
  · simp only [hw, ↓reduceDIte]
    refine Safe.bind (wallaceMod_safe .mers _ (reads_splitChunks (2 * w) ha)) fun k1 _ r2 hr2 =>
      Safe.bind (rippleAddCin_safe _ _ 0 (reads_sliceWord 0 w hr2.1) (reads_sliceWord 0 w hr2.2) (Reads.const k1 0)) fun k2 hk2 rlo hrlo =>
      Safe.bind (rippleAddCin_safe _ _ 0 ((reads_sliceWord w w hr2.1).mono hk2) ((reads_sliceWord w w hr2.2).mono hk2) (Reads.const k2 0)) fun k3 hk3 rhi hrhi =>
      Safe.bind (rippleAddCin_safe _ _ _ (hrlo.1.mono hk3) hrhi.1 (hrlo.2.mono hk3)) fun k4 hk4 rm1 hrm1 =>
      Safe.bind (rippleAddCin_safe _ _ _ hrm1.1
        (fun i _ => by simp only [Vector.getElem_ofFn]; split_ifs; exact hrm1.2; exact Reads.const k4 0)
        (hrhi.2.mono hk4)) fun k5 hk5 rm2 hrm2 =>
      Safe.bind (andGate_safe _ _ (hrm2.1 0 (by omega)) hrm2.2) fun k6 hk6 bit1C hbit1C =>
      Safe.bind (andGate_safe _ _ (hrhi.2.mono (hk4.trans (hk5.trans hk6)))
        (Reads.add (Reads.const k6 1) (hrlo.2.mono (hk3.trans (hk4.trans (hk5.trans hk6)))))) fun k7 hk7 d1 hd1 =>
      Safe.bind (wallaceMod_safe .ferm _ fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact hrlo.1.mono (hk3.trans (hk4.trans (hk5.trans (hk6.trans hk7))))
        · exact (reads_notWord hrhi.1).mono (hk4.trans (hk5.trans (hk6.trans hk7)))
        · intro i _; simp only [Vector.getElem_ofFn]
          split_ifs
          · exact Reads.add (Reads.add (Reads.const k7 1) (hrhi.2.mono (hk4.trans (hk5.trans (hk6.trans hk7)))))
              (hrlo.2.mono (hk3.trans (hk4.trans (hk5.trans (hk6.trans hk7)))))
          · exact hd1
          · exact Reads.const k7 0) fun k8 hk8 rf hrf =>
      Safe.bind (rippleAddCin_safe rf.1 rf.2 0 hrf.1 hrf.2 (Reads.const k8 0)) fun k9 hk9 resF hresF =>
      Safe.pure _ fun _ hm =>
        ⟨fun i hi => by
          simp only [Vector.getElem_ofFn]
          split_ifs
          · exact (Reads.add (hrm2.1 0 (by omega)) hrm2.2).mono ((hk6.trans (hk7.trans (hk8.trans hk9))).trans hm)
          · exact (Reads.add ((hrm2.1 1 (by omega)).mono hk6) hbit1C).mono ((hk7.trans (hk8.trans hk9)).trans hm)
          · exact (hrm2.1 i hi).mono ((hk6.trans (hk7.trans (hk8.trans hk9))).trans hm), fun i hi => by
          rw [Vector.getElem_push]; split_ifs with hlt
          · exact (hresF.1 i hlt).mono hm
          · exact hresF.2.mono hm⟩
  · simp only [hw, ↓reduceDIte]
    refine Safe.bind (wallaceMod_safe .mers _ (reads_splitChunks (2 * w) ha)) fun k1 _ r2 hr2 =>
      Safe.bind (wallaceMod_safe .mers _ fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          exact reads_sliceWord _ w (by first | exact hr2.1 | exact hr2.2)) fun _ hk2 rm hrm =>
      Safe.bind (addMersFinal_safe rm.1 rm.2 hrm.1 hrm.2) fun k3 hk3 _ hresM =>
      Safe.bind (wallaceMod_safe .ferm _ fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact (reads_sliceWord 0 w hr2.1).mono (hk2.trans hk3)
        · exact (reads_sliceWord 0 w hr2.2).mono (hk2.trans hk3)
        · exact (reads_notWord (reads_sliceWord w w hr2.1)).mono (hk2.trans hk3)
        · exact (reads_notWord (reads_sliceWord w w hr2.2)).mono (hk2.trans hk3)
        · exact ReadsW.constWord k3 w 1) fun k4 hk4 rf hrf =>
      Safe.bind (rippleAddCin_safe rf.1 rf.2 0 hrf.1 hrf.2 (Reads.const k4 0)) fun _ hk5 _ hresF =>
      Safe.pure _ fun _ hm =>
        ⟨hresM.mono ((hk4.trans hk5).trans hm), fun i hi => by
          rw [Vector.getElem_push]; split_ifs with hlt
          · exact (hresF.1 i hlt).mono hm
          · exact hresF.2.mono hm⟩

private theorem reducePair_arith_mers {w : ℕ} (_hw : 1 ≤ w) {va vs2 vc2 vslo vshi vclo vchi vres : ℕ}
    (hs2 : vs2 = vslo + 2 ^ w * vshi) (hc2 : vc2 = vclo + 2 ^ w * vchi)
    (h2w : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)])
    (hres : (vres : ℤ) ≡ (vslo : ℤ) + (vshi : ℤ) + (vclo : ℤ) + (vchi : ℤ) [ZMOD (modVal .mers w : ℤ)]) :
    (vres : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hpow2 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow (2 * w) 2 (by decide)
  have hdvd : (modVal .mers w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
    rw [show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow],
        show (modVal .mers (2 * w) : ℤ) = (2 ^ (2 * w) - 1 : ℤ) by simp [modVal, hpow2]]
    refine ⟨2 ^ w + 1, ?_⟩
    rw [show (2 : ℤ) ^ (2 * w) = (2 ^ w) * (2 ^ w) by rw [← pow_add]; congr 1; omega]
    ring
  have h2w' : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers w : ℤ)] :=
    Int.ModEq.of_dvd hdvd h2w
  have hred : (vslo : ℤ) + (vshi : ℤ) + (vclo : ℤ) + (vchi : ℤ) ≡ (vs2 : ℤ) + (vc2 : ℤ)
      [ZMOD (modVal .mers w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow]]
    exact ⟨(vshi : ℤ) + (vchi : ℤ), by zify at hs2 hc2; linarith⟩
  exact (hres.trans hred).trans h2w'

private theorem reducePair_arith_ferm {w : ℕ} (_hw : 1 ≤ w) {va vs2 vc2 vslo vshi vclo vchi vns vnc vres : ℕ}
    (hs2 : vs2 = vslo + 2 ^ w * vshi) (hc2 : vc2 = vclo + 2 ^ w * vchi)
    (hns : vns + vshi + 1 = 2 ^ w) (hnc : vnc + vchi + 1 = 2 ^ w)
    (h2w : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)])
    (hres : (vres : ℤ) ≡ (vslo : ℤ) + (vclo : ℤ) + (vns : ℤ) + (vnc : ℤ) + 1 + 3
      [ZMOD (modVal .ferm w : ℤ)]) :
    (vres : ℤ) ≡ (va : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hpow2 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow (2 * w) 2 (by decide)
  have hdvd : (modVal .ferm w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
    rw [show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal],
        show (modVal .mers (2 * w) : ℤ) = (2 ^ (2 * w) - 1 : ℤ) by simp [modVal, hpow2]]
    refine ⟨2 ^ w - 1, ?_⟩
    rw [show (2 : ℤ) ^ (2 * w) = (2 ^ w) * (2 ^ w) by rw [← pow_add]; congr 1; omega]
    ring
  have h2w' : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .ferm w : ℤ)] :=
    Int.ModEq.of_dvd hdvd h2w
  have hred : (vslo : ℤ) + (vclo : ℤ) + (vns : ℤ) + (vnc : ℤ) + 1 + 3 ≡ (vs2 : ℤ) + (vc2 : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨(vshi : ℤ) + (vchi : ℤ) - 2, by zify at hs2 hc2 hns hnc; linarith⟩
  exact (hres.trans hred).trans h2w'


private theorem reducePair_arith_mers_opt {w : ℕ} (_hw : 2 ≤ w)
    {va vs2 vc2 vslo vshi vclo vchi vsumlo vcoutlo vsumhi vcouthi vres : ℕ}
    (hs2 : vs2 = vslo + 2 ^ w * vshi) (hc2 : vc2 = vclo + 2 ^ w * vchi)
    (hlo : vsumlo + 2 ^ w * vcoutlo = vslo + vclo)
    (hhi : vsumhi + 2 ^ w * vcouthi = vshi + vchi)
    (h2w : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)])
    (hres : (vres : ℤ) ≡ (vsumlo : ℤ) + (vsumhi : ℤ) + ((vcoutlo : ℤ) + (vcouthi : ℤ))
      [ZMOD (modVal .mers w : ℤ)]) :
    (vres : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hpow2 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow (2 * w) 2 (by decide)
  have hdvd : (modVal .mers w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
    rw [show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow],
        show (modVal .mers (2 * w) : ℤ) = (2 ^ (2 * w) - 1 : ℤ) by simp [modVal, hpow2]]
    refine ⟨2 ^ w + 1, ?_⟩
    rw [show (2 : ℤ) ^ (2 * w) = (2 ^ w) * (2 ^ w) by rw [← pow_add]; congr 1; omega]
    ring
  have h2w' : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers w : ℤ)] :=
    Int.ModEq.of_dvd hdvd h2w
  have hred : (vsumlo : ℤ) + (vsumhi : ℤ) + ((vcoutlo : ℤ) + (vcouthi : ℤ)) ≡ (vs2 : ℤ) + (vc2 : ℤ)
      [ZMOD (modVal .mers w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, hpow]]
    exact ⟨(vshi : ℤ) + (vchi : ℤ) + (vcoutlo : ℤ) + (vcouthi : ℤ), by zify at hs2 hc2 hlo hhi; linarith⟩
  exact (hres.trans hred).trans h2w'

private theorem reducePair_arith_ferm_opt {w : ℕ} (_hw : 2 ≤ w)
    {va vs2 vc2 vslo vshi vclo vchi vsumlo vcoutlo vsumhi vcouthi vnsumhi vres : ℕ}
    (hs2 : vs2 = vslo + 2 ^ w * vshi) (hc2 : vc2 = vclo + 2 ^ w * vchi)
    (hlo : vsumlo + 2 ^ w * vcoutlo = vslo + vclo)
    (hhi : vsumhi + 2 ^ w * vcouthi = vshi + vchi)
    (hns : vnsumhi + vsumhi + 1 = 2 ^ w)
    (h2w : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)])
    (hres : (vres : ℤ) ≡ (vsumlo : ℤ) + (vnsumhi : ℤ) + (1 + (vcouthi : ℤ) - (vcoutlo : ℤ)) + 1
      [ZMOD (modVal .ferm w : ℤ)]) :
    (vres : ℤ) ≡ (va : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hpow2 : 1 ≤ 2 ^ (2 * w) := Nat.one_le_pow (2 * w) 2 (by decide)
  have hdvd : (modVal .ferm w : ℤ) ∣ (modVal .mers (2 * w) : ℤ) := by
    rw [show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal],
        show (modVal .mers (2 * w) : ℤ) = (2 ^ (2 * w) - 1 : ℤ) by simp [modVal, hpow2]]
    refine ⟨2 ^ w - 1, ?_⟩
    rw [show (2 : ℤ) ^ (2 * w) = (2 ^ w) * (2 ^ w) by rw [← pow_add]; congr 1; omega]
    ring
  have h2w' : (vs2 : ℤ) + (vc2 : ℤ) ≡ (va : ℤ) [ZMOD (modVal .ferm w : ℤ)] :=
    Int.ModEq.of_dvd hdvd h2w
  have hred : (vsumlo : ℤ) + (vnsumhi : ℤ) + (1 + (vcouthi : ℤ) - (vcoutlo : ℤ)) + 1 ≡ (vs2 : ℤ) + (vc2 : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨(vshi : ℤ) + (vchi : ℤ) - 1 + (vcoutlo : ℤ) - (vcouthi : ℤ), by zify at hs2 hc2 hlo hhi hns; linarith⟩
  exact (hres.trans hred).trans h2w'

private theorem f2_c_val (a b : F p2) :
    ((a + b).val : ℤ) + 2 * ((a * b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;> decide

private theorem f2_d_val (a b : F p2) :
    (((1 : F p2) + a + b).val : ℤ) + 2 * ((a * ((1 : F p2) + b)).val : ℤ) = 1 + (a.val : ℤ) - (b.val : ℤ) := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;> decide


theorem reducePair_sound (env : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (a : Word N) :
    soundJudge env (reducePair w a) (fun r =>
      (wordVal env r.1 : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal env r.2 : ℤ) ≡ (wordVal env a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold reducePair
  by_cases hfast : isFastPair N w = true
  · simp only [hfast, ↓reduceDIte]
    exact reducePairFast_sound env w hfast a
  rw [dif_neg hfast]
  by_cases hr1 : isR1Pair N w = true
  · simp only [hr1, ↓reduceDIte]
    exact reducePairR1_sound env w hr1 a
  rw [dif_neg hr1]
  by_cases hrm : isRmPair N w = true
  · simp only [hrm, ↓reduceDIte]
    exact reducePairRm_sound env w hrm a
  rw [dif_neg hrm]
  by_cases hw2 : 2 ≤ w
  · simp only [hw2, ↓reduceDIte]
    refine soundJudge.bind (wallaceMod_sound .mers env (by omega) _) fun r2 hr2 =>
      soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rlo hrlo =>
      soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rhi hrhi =>
      soundJudge.bind (rippleAddCin_sound env _ _ _) fun rm1 hrm1 =>
      soundJudge.bind (rippleAddCin_sound env _ _ _) fun rm2 hrm2 =>
      soundJudge.bind (andGate_sound env _ _) fun bit1C hbit1C =>
      soundJudge.bind (andGate_sound env _ _) fun d1 hd1 =>
      soundJudge.bind (wallaceMod_sound .ferm env hw _) fun rf hrf =>
      soundJudge.bind (rippleAddCin_sound env rf.1 rf.2 0) fun resF hresF =>
      soundJudge.pure _ ?_
    simp only [csaBias, mul_zero, Nat.cast_zero, add_zero, listWordSum, mul_one,
      List.length_cons, List.length_nil] at hr2 hrf
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hrlo hrhi hresF
    have h2w : (wordVal env r2.1 : ℤ) + (wordVal env r2.2 : ℤ) ≡ (wordVal env a : ℤ)
        [ZMOD (modVal .mers (2 * w) : ℤ)] := by
      have hc := weightedChunkSum_mod_mers env (w := 2 * w) (by omega) (splitChunks (2 * w) a)
      rw [weightedChunkSum_splitChunks env (2 * w) (by omega) a] at hc
      exact hr2.trans hc.symm
    have hcoutMW : wordVal env (Vector.ofFn fun i : Fin w => if i.val = 0 then rm1.2 else 0) = (rm1.2.eval env).val := by
      have h2b := wordVal_twoBit hw2 env rm1.2 0
      have heq : (Vector.ofFn fun i : Fin w => if i.val = 0 then rm1.2 else (0 : Wire)) = Vector.ofFn (fun i : Fin w => if i.val = 0 then rm1.2 else if i.val = 1 then 0 else 0) := by ext i; simp only [Vector.getElem_ofFn]; split_ifs <;> rfl
      rw [heq, h2b]; simp [Expression.eval]
    have hrm1_lt := wordVal_lt env rm1.1
    have hrm1_c : (rm1.2.eval env).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
    have hrhi_c : (rhi.2.eval env).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
    have hrm2_le : wordVal env rm2.1 + 2 ^ w * (rm2.2.eval env).val ≤ 2 ^ w + 1 := by
      rw [← hrm2, hcoutMW]; omega
    have hfold := reducePair_mers_fold_val hw2 env rm2.1 rm2.2 bit1C hbit1C hrm2_le
    have hdW : (wordVal env (Vector.ofFn fun i : Fin w =>
        if i.val = 0 then 1 + rhi.2 + rlo.2 else if i.val = 1 then d1 else 0) : ℤ) =
        1 + ((rhi.2.eval env).val : ℤ) - ((rlo.2.eval env).val : ℤ) := by
      rw [wordVal_twoBit hw2 env (1 + rhi.2 + rlo.2) d1, Nat.cast_add, Nat.cast_mul, hd1]
      exact f2_d_val (rhi.2.eval env) (rlo.2.eval env)
    constructor
    · refine reducePair_arith_mers_opt hw2 (wordVal_split2w env r2.1) (wordVal_split2w env r2.2)
        hrlo.symm hrhi.symm h2w ?_
      rw [hfold, Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by
        have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide); simp [modVal, hpow]]
      exact ⟨((rm1.2.eval env).val : ℤ) + ((rm2.2.eval env).val : ℤ), by
        zify at hrm1 hrm2 hcoutMW; push_cast; linear_combination hrm1 + hrm2 - hcoutMW⟩
    · rw [wordVal_push]
      rw [show wordVal env resF.1 + 2 ^ w * (resF.2.eval env).val = wordVal env rf.1 + wordVal env rf.2 from hresF.symm]
      refine reducePair_arith_ferm_opt hw2 (wordVal_split2w env r2.1) (wordVal_split2w env r2.2)
        hrlo.symm hrhi.symm (wordVal_notWord env rhi.1) h2w ?_
      rw [Nat.cast_add]
      convert hrf using 1
      rw [← hdW]; norm_num; ring
  · simp only [hw2, ↓reduceDIte]
    refine soundJudge.bind (wallaceMod_sound .mers env (by omega) _) fun r2 hr2 =>
      soundJudge.bind (wallaceMod_sound .mers env hw _) fun rm hrm =>
      soundJudge.bind (addMersFinal_sound env hw rm.1 rm.2) fun resM hresM =>
      soundJudge.bind (wallaceMod_sound .ferm env hw _) fun rf hrf =>
      soundJudge.bind (rippleAddCin_sound env rf.1 rf.2 0) fun resF hresF =>
      soundJudge.pure _ ?_
    simp only [csaBias, mul_zero, Nat.cast_zero, add_zero, listWordSum, mul_one,
      List.length_cons, List.length_nil] at hr2 hrm hrf
    have h2w : (wordVal env r2.1 : ℤ) + (wordVal env r2.2 : ℤ) ≡ (wordVal env a : ℤ)
        [ZMOD (modVal .mers (2 * w) : ℤ)] := by
      have hc := weightedChunkSum_mod_mers env (w := 2 * w) (by omega) (splitChunks (2 * w) a)
      rw [weightedChunkSum_splitChunks env (2 * w) (by omega) a] at hc
      exact hr2.trans hc.symm
    have h1lt : 1 < 2 ^ w := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    have h1v : wordVal env (constWord w 1) = 1 := wordVal_constWord_lt env h1lt
    constructor
    · refine reducePair_arith_mers hw (wordVal_split2w env r2.1) (wordVal_split2w env r2.2) h2w ?_
      exact hresM.trans (by convert hrm using 1; ring)
    · rw [wordVal_push]
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hresF
      rw [show wordVal env resF.1 + 2 ^ w * (resF.2.eval env).val = wordVal env rf.1 + wordVal env rf.2 from hresF.symm]
      refine reducePair_arith_ferm hw (wordVal_split2w env r2.1) (wordVal_split2w env r2.2)
        (wordVal_notWord env (sliceWord w w r2.1)) (wordVal_notWord env (sliceWord w w r2.2)) h2w ?_
      rw [Nat.cast_add]
      convert hrf using 1
      rw [h1v]; norm_num; ring

theorem reducePair_complete (env : ProverEnvironment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (a : Word N) :
    completeJudge env (reducePair w a) (fun r =>
      (wordVal env.toEnvironment r.1 : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal env.toEnvironment r.2 : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold reducePair
  by_cases hfast : isFastPair N w = true
  · simp only [hfast, ↓reduceDIte]
    exact reducePairFast_complete env w hfast a
  rw [dif_neg hfast]
  by_cases hr1 : isR1Pair N w = true
  · simp only [hr1, ↓reduceDIte]
    exact reducePairR1_complete env w hr1 a
  rw [dif_neg hr1]
  by_cases hrm : isRmPair N w = true
  · simp only [hrm, ↓reduceDIte]
    exact reducePairRm_complete env w hrm a
  rw [dif_neg hrm]
  by_cases hw2 : 2 ≤ w
  · simp only [hw2, ↓reduceDIte]
    refine completeJudge.bind (wallaceMod_complete .mers env (by omega) _) fun r2 hr2 =>
      completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rlo hrlo =>
      completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rhi hrhi =>
      completeJudge.bind (rippleAddCin_complete env _ _ _) fun rm1 hrm1 =>
      completeJudge.bind (rippleAddCin_complete env _ _ _) fun rm2 hrm2 =>
      completeJudge.bind (andGate_complete env _ _) fun bit1C hbit1C =>
      completeJudge.bind (andGate_complete env _ _) fun d1 hd1 =>
      completeJudge.bind (wallaceMod_complete .ferm env hw _) fun rf hrf =>
      completeJudge.bind (rippleAddCin_complete env rf.1 rf.2 0) fun resF hresF =>
      completeJudge.pure _ ?_
    simp only [csaBias, mul_zero, Nat.cast_zero, add_zero, listWordSum, mul_one,
      List.length_cons, List.length_nil] at hr2 hrf
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hrlo hrhi hresF
    have h2w : (wordVal env.toEnvironment r2.1 : ℤ) + (wordVal env.toEnvironment r2.2 : ℤ) ≡
        (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)] := by
      have hc := weightedChunkSum_mod_mers env.toEnvironment (w := 2 * w) (by omega) (splitChunks (2 * w) a)
      rw [weightedChunkSum_splitChunks env.toEnvironment (2 * w) (by omega) a] at hc
      exact hr2.trans hc.symm
    have hcoutMW : wordVal env.toEnvironment (Vector.ofFn fun i : Fin w => if i.val = 0 then rm1.2 else 0) = (rm1.2.eval env.toEnvironment).val := by
      have h2b := wordVal_twoBit hw2 env.toEnvironment rm1.2 0
      have heq : (Vector.ofFn fun i : Fin w => if i.val = 0 then rm1.2 else (0 : Wire)) = Vector.ofFn (fun i : Fin w => if i.val = 0 then rm1.2 else if i.val = 1 then 0 else 0) := by ext i; simp only [Vector.getElem_ofFn]; split_ifs <;> rfl
      rw [heq, h2b]; simp [Expression.eval]
    have hrm1_lt := wordVal_lt env.toEnvironment rm1.1
    have hrm1_c : (rm1.2.eval env.toEnvironment).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
    have hrhi_c : (rhi.2.eval env.toEnvironment).val ≤ 1 := Nat.lt_succ_iff.mp (ZMod.val_lt _)
    have hrm2_le : wordVal env.toEnvironment rm2.1 + 2 ^ w * (rm2.2.eval env.toEnvironment).val ≤ 2 ^ w + 1 := by
      rw [← hrm2, hcoutMW]; omega
    have hfold := reducePair_mers_fold_val hw2 env.toEnvironment rm2.1 rm2.2 bit1C hbit1C hrm2_le
    have hdW : (wordVal env.toEnvironment (Vector.ofFn fun i : Fin w =>
        if i.val = 0 then 1 + rhi.2 + rlo.2 else if i.val = 1 then d1 else 0) : ℤ) =
        1 + ((rhi.2.eval env.toEnvironment).val : ℤ) - ((rlo.2.eval env.toEnvironment).val : ℤ) := by
      rw [wordVal_twoBit hw2 env.toEnvironment (1 + rhi.2 + rlo.2) d1, Nat.cast_add, Nat.cast_mul, hd1]
      exact f2_d_val (rhi.2.eval env.toEnvironment) (rlo.2.eval env.toEnvironment)
    constructor
    · refine reducePair_arith_mers_opt hw2 (wordVal_split2w env.toEnvironment r2.1)
        (wordVal_split2w env.toEnvironment r2.2) hrlo.symm hrhi.symm h2w ?_
      rw [hfold, Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by
        have hpow : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide); simp [modVal, hpow]]
      exact ⟨((rm1.2.eval env.toEnvironment).val : ℤ) + ((rm2.2.eval env.toEnvironment).val : ℤ), by
        zify at hrm1 hrm2 hcoutMW; push_cast; linear_combination hrm1 + hrm2 - hcoutMW⟩
    · rw [wordVal_push]
      rw [show wordVal env.toEnvironment resF.1 + 2 ^ w * (resF.2.eval env.toEnvironment).val =
          wordVal env.toEnvironment rf.1 + wordVal env.toEnvironment rf.2 from hresF.symm]
      refine reducePair_arith_ferm_opt hw2 (wordVal_split2w env.toEnvironment r2.1)
        (wordVal_split2w env.toEnvironment r2.2) hrlo.symm hrhi.symm
        (wordVal_notWord env.toEnvironment rhi.1) h2w ?_
      rw [Nat.cast_add]
      convert hrf using 1
      rw [← hdW]; norm_num; ring
  · simp only [hw2, ↓reduceDIte]
    refine completeJudge.bind (wallaceMod_complete .mers env (by omega) _) fun r2 hr2 =>
      completeJudge.bind (wallaceMod_complete .mers env hw _) fun rm hrm =>
      completeJudge.bind (addMersFinal_complete env hw rm.1 rm.2) fun resM hresM =>
      completeJudge.bind (wallaceMod_complete .ferm env hw _) fun rf hrf =>
      completeJudge.bind (rippleAddCin_complete env rf.1 rf.2 0) fun resF hresF =>
      completeJudge.pure _ ?_
    simp only [csaBias, mul_zero, Nat.cast_zero, add_zero, listWordSum, mul_one,
      List.length_cons, List.length_nil] at hr2 hrm hrf
    have h2w : (wordVal env.toEnvironment r2.1 : ℤ) + (wordVal env.toEnvironment r2.2 : ℤ) ≡
        (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers (2 * w) : ℤ)] := by
      have hc := weightedChunkSum_mod_mers env.toEnvironment (w := 2 * w) (by omega) (splitChunks (2 * w) a)
      rw [weightedChunkSum_splitChunks env.toEnvironment (2 * w) (by omega) a] at hc
      exact hr2.trans hc.symm
    have h1lt : 1 < 2 ^ w := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    have h1v : wordVal env.toEnvironment (constWord w 1) = 1 := wordVal_constWord_lt env.toEnvironment h1lt
    constructor
    · refine reducePair_arith_mers hw (wordVal_split2w env.toEnvironment r2.1)
        (wordVal_split2w env.toEnvironment r2.2) h2w ?_
      exact hresM.trans (by convert hrm using 1; ring)
    · rw [wordVal_push]
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hresF
      rw [show wordVal env.toEnvironment resF.1 + 2 ^ w * (resF.2.eval env.toEnvironment).val =
          wordVal env.toEnvironment rf.1 + wordVal env.toEnvironment rf.2 from hresF.symm]
      refine reducePair_arith_ferm hw (wordVal_split2w env.toEnvironment r2.1)
        (wordVal_split2w env.toEnvironment r2.2)
        (wordVal_notWord env.toEnvironment (sliceWord w w r2.1))
        (wordVal_notWord env.toEnvironment (sliceWord w w r2.2)) h2w ?_
      rw [Nat.cast_add]
      convert hrf using 1
      rw [h1v]; norm_num; ring

/-! ## Fused 2-bit Fermat Target Check (`assertTargetFermPair2Bits`) -/

/-- GF(2) affine formula for a 2-variable Boolean function given `x, y` and `d = x * y`. -/
def bool2Wire (c00 c10 c01 c11 : Bool) (x y d : Wire) : Wire :=
  (if c00 then (1 : Wire) else 0) +
  (if xor c00 c10 then x else 0) +
  (if xor c00 c01 then y else 0) +
  (if xor (xor c00 c10) (xor c01 c11) then d else 0)

private theorem bool2Wire_eval (env : Environment K) (c00 c10 c01 c11 : Bool)
    (x y d : Wire) (hx : x.eval env = 0 ∨ x.eval env = 1)
    (hy : y.eval env = 0 ∨ y.eval env = 1)
    (hd : d.eval env = x.eval env * y.eval env) :
    (bool2Wire c00 c10 c01 c11 x y d).eval env =
      if (if x.eval env = 1 then
            if y.eval env = 1 then c11 else c10
          else
            if y.eval env = 1 then c01 else c00) then 1 else 0 := by
  unfold bool2Wire
  rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1 <;>
    cases c00 <;> cases c10 <;> cases c01 <;> cases c11 <;>
    simp [Expression.eval, *] <;> decide

private theorem affine_bool2Wire {c00 c10 c01 c11 : Bool} {x y d : Wire}
    (hx : Affine x) (hy : Affine y) (hd : Affine d) :
    Affine (bool2Wire c00 c10 c01 c11 x y d) := by
  unfold bool2Wire
  refine Affine.add (Affine.add (Affine.add ?_ ?_) ?_) ?_
  · split_ifs <;> [exact affine_const 1; exact affine_const 0]
  · split_ifs <;> [exact hx; exact affine_const 0]
  · split_ifs <;> [exact hy; exact affine_const 0]
  · split_ifs <;> [exact hd; exact affine_const 0]

/-- Saturation can only affect the parity at an impossible boundary. This lets the
    same low carry equation reject both overflows without extra guard wires. -/
def clipped (w t : ℕ) (q z : K) : ℕ :=
  min (t + q.val - z.val) (2 ^ w - 1)

def clippedWord (w t : ℕ) (q z d : Wire) : Word w :=
  Vector.ofFn fun i : Fin w =>
    bool2Wire ((clipped w t 0 0).testBit i.val) ((clipped w t 1 0).testBit i.val)
      ((clipped w t 0 1).testBit i.val) ((clipped w t 1 1).testBit i.val) q z d

theorem wordVal_clipped (E : Environment K) (w t : ℕ) (q z d : Wire)
    (hd : d.eval E = q.eval E * z.eval E) :
    wordVal E (clippedWord w t q z d) = clipped w t (q.eval E) (z.eval E) := by
  let r := clipped w t (q.eval E) (z.eval E)
  have hlt : r < 2 ^ w := by
    have hpos : 0 < (2:ℕ) ^ w := by positivity
    unfold r clipped
    omega
  have he : ∀ i (hi : i < w),
      (clippedWord w t q z d)[i].eval E = (constWord w r)[i].eval E := by
    intro i hi
    simp only [clippedWord, Vector.getElem_ofFn, constWord, constBit]
    rw [bool2Wire_eval E _ _ _ _ q z d (f2_cases _) (f2_cases _) hd]
    unfold r
    rcases f2_cases (q.eval E) with hq | hq <;>
      rcases f2_cases (z.eval E) with hz | hz <;>
        simp only [hq, hz, zero_ne_one, ↓reduceIte] <;> split <;> rfl
  rw [wordVal_ext E he, wordVal_constWord, Nat.mod_eq_of_lt hlt]

private theorem affine_clipped (w t : ℕ) {q z d : Wire}
    (hq : Affine q) (hz : Affine z) (hd : Affine d) :
    GF2Core.AffineW (clippedWord w t q z d) := by
  intro i hi
  simp only [clippedWord, Vector.getElem_ofFn]
  exact affine_bool2Wire hq hz hd

private theorem reads_lowWire {n w : ℕ} {s : Word w} (hs : ReadsW n s) :
    Reads n (lowWire s) := by
  cases w with
  | zero => exact Reads.const _ 0
  | succ m => exact hs 0 (by omega)

def assertTargetFermPair2Bits {w : ℕ} (s c : Word w) (b0 b1 : Wire) (t : ℕ) : Circuit K Unit := do
  let q := fermQuot s c (b0 + b1) t
  let d ← andGate q b1
  if t = 2 ^ w then reverseAdd s c (Vector.replicate w b1) b0 (1 + b1)
  else reverseAdd s c (clippedWord w t q b1 d) b0 q

def assertTargetFermPair2BitsCost (w _t : ℕ) : Count := ⟨1, w + 2⟩
def assertTargetFermPair2BitsElab (_w : ℕ) : ℕ := 1

theorem assertTargetFermPair2Bits_cost {w : ℕ} (s c : Word w) (b0 b1 : Wire) (t : ℕ) :
    CostIs (assertTargetFermPair2Bits s c b0 b1 t) (assertTargetFermPair2BitsCost w t) := by
  unfold assertTargetFermPair2Bits assertTargetFermPair2BitsCost
  refine costIs_eq (CostIs.bind (andGate_cost _ b1) fun d =>
    show CostIs _ ⟨0, w + 1⟩ from ?_) ?_
  · split <;> exact reverseAdd_cost _ _ _ _ _
  · show Count.add ⟨1, 1⟩ ⟨0, w + 1⟩ = _
    simp only [Count.add]
    congr 1 <;> omega

theorem assertTargetFermPair2Bits_elab {w : ℕ} (s c : Word w) (b0 b1 : Wire) (t : ℕ) :
    ElabSpec (assertTargetFermPair2Bits s c b0 b1 t) (assertTargetFermPair2BitsElab w) := by
  unfold assertTargetFermPair2Bits
  refine ElabSpec.bind (andGate_elab _ b1) fun d => show ElabSpec _ 0 from ?_
  split <;> exact reverseAdd_elab _ _ _ _ _

theorem assertTargetFermPair2Bits_checked {aff : Prop} {w : ℕ} (s c : Word w) (b0 b1 : Wire) (t : ℕ)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c)
    (hb0 : aff → Affine b0) (hb1 : aff → Affine b1) :
    Checked aff (assertTargetFermPair2Bits s c b0 b1 t) (fun _ => True) := by
  have hq := fun h => affine_fermQuot t (hs h) (hc h) ((hb0 h).add (hb1 h))
  unfold assertTargetFermPair2Bits
  refine Checked.bind (andGate_checked _ b1 hq hb1) fun d hd => ?_
  split
  · refine reverseAdd_checked _ _ _ _ _ hs hc ?_ hb0 fun h => (affine_const 1).add (hb1 h)
    intro h i hi
    simpa only [Vector.getElem_replicate] using hb1 h
  · exact reverseAdd_checked _ _ _ _ _ hs hc
      (fun h => affine_clipped w t (hq h) (hb1 h) (hd h)) hb0 hq

theorem assertTargetFermPair2Bits_safe {w n : ℕ} (s c : Word w) (b0 b1 : Wire) (t : ℕ)
    (hs : ReadsW n s) (hc : ReadsW n c) (hb0 : Reads n b0) (hb1 : Reads n b1) :
    Safe n (assertTargetFermPair2Bits s c b0 b1 t) (fun _ _ => True) := by
  unfold assertTargetFermPair2Bits
  have hq : Reads n (fermQuot s c (b0 + b1) t) :=
    (((reads_lowWire hs).add (reads_lowWire hc)).add (hb0.add hb1)).add (Reads.const _ _)
  refine Safe.bind (andGate_safe _ b1 hq hb1) fun k _ d _ => ?_
  split <;> exact reverseAdd_safe _ _ _ _ _ _

private theorem fermQuot2_eval (E : Environment K) {w : ℕ} (s c : Word w) (b0 b1 : Wire) (t : ℕ) :
    (fermQuot s c (b0 + b1) t).eval E =
    (↑(wordVal E s + wordVal E c + (b0.eval E).val + (b1.eval E).val : ℕ) : K) + t := by
  simp only [fermQuot, Expression.eval, lowWire_eval, Nat.cast_add, ZMod.natCast_zmod_val, add_assoc]

private theorem clipped_sound {w R t : ℕ} {q z : K} (hw : 1 ≤ w) (ht : t < 2 ^ w)
    (hq : q = ((R + z.val : ℕ) : K) + t)
    (hr : R = clipped w t q z + 2 ^ w * q.val) :
    R + z.val = t + (2 ^ w + 1) * q.val := by
  let D := clipped w t q z
  have hp : ((D + z.val : ℕ) : K) = ((t + q.val : ℕ) : K) := by
    rw [hr, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : K) = 0 by decide, zero_pow (by omega : w ≠ 0), zero_mul, add_zero] at hq
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val q, hq, add_comm (t : K),
        add_assoc, f2_add_self, add_zero]
  have hx : D + z.val = t + q.val ∨ D + z.val = t + q.val + 1 ∨ t + q.val = D + z.val + 1 := by
    have := f2_val_lt q
    have := f2_val_lt z
    unfold D clipped
    omega
  have ne : ∀ k : ℕ, ((k + 1 : ℕ) : K) ≠ (k : K) := by
    intro k
    rw [Nat.cast_add, Nat.cast_one]
    simp
  rcases hx with h | h | h
  · change R = D + 2 ^ w * q.val at hr
    linarith only [h, hr]
  · rw [h] at hp
    exact (ne _ hp).elim
  · rw [h] at hp
    exact (ne _ hp.symm).elim

private theorem clipped_complete {w R t : ℕ} {q z : K} (ht : t < 2 ^ w)
    (hR : R < 2 * 2 ^ w) (he : R + z.val = t + (2 ^ w + 1) * q.val) :
    R = clipped w t q z + 2 ^ w * q.val := by
  have hz := f2_val_lt z
  have hq := f2_val_lt q
  unfold clipped
  rcases (show q.val = 0 ∨ q.val = 1 by omega) with h | h <;>
    rw [h] at he ⊢ <;> simp only [mul_zero, mul_one] at he ⊢ <;> omega

private theorem fermTop (E : Environment K) (w : ℕ) (b1 : Wire) :
    wordVal E (Vector.replicate w b1) + 2 ^ w * ((1 + b1 : Wire).eval E).val +
      (b1.eval E).val = 2 ^ w := by
  rw [wordVal_repeated]
  change (2 ^ w - 1) * (b1.eval E).val + 2 ^ w * (1 + b1.eval E).val + (b1.eval E).val = _
  rw [f2_not_val]
  have := f2_val_lt (b1.eval E)
  have hp : 0 < (2:ℕ) ^ w := by positivity
  rcases (show (b1.eval E).val = 0 ∨ (b1.eval E).val = 1 by omega) with h | h <;>
    rw [h] <;> simp <;> omega

theorem assertTargetFermPair2Bits_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (b0 b1 : Wire) (t : ℕ) (ht : t ≤ 2 ^ w) :
    soundJudge env (assertTargetFermPair2Bits s c b0 b1 t) (fun _ =>
      (modVal .ferm w : ℤ) ∣ ((wordVal env s : ℤ) + (wordVal env c : ℤ) +
        ((b0.eval env).val : ℤ) + ((b1.eval env).val : ℤ) - (t : ℤ))) := by
  let q := fermQuot s c (b0 + b1) t
  unfold assertTargetFermPair2Bits
  refine soundJudge.bind (andGate_sound env q b1) fun d hd => ?_
  split
  · rename_i he
    refine soundJudge.weaken (reverseAdd_sound env s c (Vector.replicate w b1) b0
      (1 + b1)) fun _ hr => ?_
    have h := congrArg (· + (b1.eval env).val) hr
    rw [fermTop env w b1, ← he] at h
    zify at h
    rw [h, sub_self]
    exact dvd_zero _
  · rename_i hne
    refine soundJudge.weaken (reverseAdd_sound env s c (clippedWord w t q b1 d) b0 q)
      fun _ hr => ?_
    rw [wordVal_clipped env _ _ _ _ _ hd] at hr
    have h := clipped_sound hw (lt_of_le_of_ne ht hne) (fermQuot2_eval env s c b0 b1 t) hr
    refine ⟨(q.eval env).val, ?_⟩
    simp only [modVal, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    zify at h
    change wordVal env s + (wordVal env c : ℤ) + ((b0.eval env).val : ℤ) +
      ((b1.eval env).val : ℤ) = (t : ℤ) + (2 ^ w + 1) * ((q.eval env).val : ℤ) at h
    linarith only [h]

theorem assertTargetFermPair2Bits_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (s c : Word w)
    (b0 b1 : Wire) (t : ℕ) (ht : t ≤ 2 ^ w)
    (hdvd : (modVal .ferm w : ℤ) ∣ ((wordVal env.toEnvironment s : ℤ) + (wordVal env.toEnvironment c : ℤ) +
      ((b0.eval env.toEnvironment).val : ℤ) + ((b1.eval env.toEnvironment).val : ℤ) - (t : ℤ))) :
    completeJudge env (assertTargetFermPair2Bits s c b0 b1 t) (fun _ => True) := by
  let E := env.toEnvironment
  let q := fermQuot s c (b0 + b1) t
  let R := wordVal E s + wordVal E c + (b0.eval E).val
  have hR : R < 2 * 2 ^ w := by
    unfold R
    have := wordVal_lt E s
    have := wordVal_lt E c
    have := f2_val_lt (b0.eval E)
    omega
  have ha : R + (b1.eval E).val ≤ 2 * 2 ^ w := by
    have := f2_val_lt (b1.eval E)
    omega
  have hdiv : (modVal .ferm w : ℤ) ∣ (((R + (b1.eval E).val : ℕ) : ℤ) - t) := by
    unfold R
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
    exact hdvd
  unfold assertTargetFermPair2Bits
  refine completeJudge.bind (andGate_complete env q b1) fun d hd => ?_
  split
  · rename_i he
    refine reverseAdd_complete env s c (Vector.replicate w b1) b0 (1 + b1) ?_
    have hh := bitQuotient (M := 2 ^ w + 1) (A := R + (b1.eval E).val) (t := t)
      (by omega) (by omega) hdiv
    have h := fermTop E w b1
    change R = wordVal E (Vector.replicate w b1) + 2 ^ w * ((1 + b1 : Wire).eval E).val
    omega
  · rename_i hne
    refine reverseAdd_complete env s c (clippedWord w t q b1 d) b0 q ?_
    have hh := fermQuot_identity hw ht ha (fermQuot2_eval E s c b0 b1 t) hdiv
    change R = wordVal E (clippedWord w t q b1 d) + 2 ^ w * (q.eval E).val
    rw [wordVal_clipped E _ _ _ _ _ hd]
    exact clipped_complete (lt_of_le_of_ne ht hne) hR hh

/-- Assert `listWordSum rows + b0 + b1 ≡ bias (mod 2^w + 1)` by folding `b0, b1` directly
    into `assertTargetFermPair2Bits` instead of adding a `wallaceMod .ferm` row. -/
def assertZeroModRowsFerm2Bits {w : ℕ} (_hw : 1 ≤ w)
    (rows : List (Word w)) (b0 b1 : Wire) (bias : ℤ) : Circuit K Unit := do
  let (s, c) ← wallaceMod .ferm rows
  let t := assertModTarget .ferm w rows.length bias
  assertTargetFermPair2Bits s c b0 b1 t

def assertZeroModRowsFerm2BitsCost (w numRows : ℕ) (bias : ℤ) : Count :=
  ⟨(numRows - 2) * w, (numRows - 2) * w⟩ +
    assertTargetFermPair2BitsCost w (assertModTarget .ferm w numRows bias)

def assertZeroModRowsFerm2BitsElab (w numRows : ℕ) : ℕ :=
  (numRows - 2) * w + assertTargetFermPair2BitsElab w

theorem assertZeroModRowsFerm2Bits_cost {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (b0 b1 : Wire) (bias : ℤ) :
    CostIs (assertZeroModRowsFerm2Bits hw rows b0 b1 bias)
      (assertZeroModRowsFerm2BitsCost w rows.length bias) := by
  unfold assertZeroModRowsFerm2Bits assertZeroModRowsFerm2BitsCost
  exact costIs_eq (CostIs.bind (wallaceMod_cost .ferm rows) fun r =>
    assertTargetFermPair2Bits_cost r.1 r.2 b0 b1 _) rfl

theorem assertZeroModRowsFerm2Bits_elab {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (b0 b1 : Wire) (bias : ℤ) :
    ElabSpec (assertZeroModRowsFerm2Bits hw rows b0 b1 bias)
      (assertZeroModRowsFerm2BitsElab w rows.length) := by
  unfold assertZeroModRowsFerm2Bits assertZeroModRowsFerm2BitsElab
  exact ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .ferm rows) fun r =>
    assertTargetFermPair2Bits_elab r.1 r.2 b0 b1 _) rfl

theorem assertZeroModRowsFerm2Bits_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (b0 b1 : Wire) (bias : ℤ)
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x)
    (hb0 : aff → Affine b0) (hb1 : aff → Affine b1) :
    Checked aff (assertZeroModRowsFerm2Bits hw rows b0 b1 bias) (fun _ => True) := by
  unfold assertZeroModRowsFerm2Bits
  refine Checked.bind (wallaceMod_checked .ferm rows hrows) fun r hr =>
    assertTargetFermPair2Bits_checked r.1 r.2 b0 b1 _ (fun h => (hr h).1) (fun h => (hr h).2) hb0 hb1

theorem assertZeroModRowsFerm2Bits_safe {w n : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (b0 b1 : Wire) (bias : ℤ)
    (hrows : ∀ x ∈ rows, ReadsW n x) (hb0 : Reads n b0) (hb1 : Reads n b1) :
    Safe n (assertZeroModRowsFerm2Bits hw rows b0 b1 bias) (fun _ _ => True) := by
  unfold assertZeroModRowsFerm2Bits
  refine Safe.bind (wallaceMod_safe .ferm rows hrows) fun _ h0 r hr =>
    assertTargetFermPair2Bits_safe r.1 r.2 b0 b1 _ hr.1 hr.2 (hb0.mono h0) (hb1.mono h0)

theorem assertZeroModRowsFerm2Bits_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (b0 b1 : Wire) (bias : ℤ) :
    soundJudge env (assertZeroModRowsFerm2Bits hw rows b0 b1 bias) (fun _ =>
      (modVal .ferm w : ℤ) ∣ (listWordSum env rows + ((b0.eval env).val : ℤ) + ((b1.eval env).val : ℤ) - bias)) := by
  unfold assertZeroModRowsFerm2Bits
  refine soundJudge.bind (wallaceMod_sound .ferm env hw rows) fun r hr => ?_
  have ⟨ht_lt, ht_mod⟩ := assertModTarget_spec .ferm hw rows.length bias
  have ht_le : assertModTarget .ferm w rows.length bias ≤ 2 ^ w := by
    simp only [modVal] at ht_lt; omega
  refine soundJudge.weaken (assertTargetFermPair2Bits_sound env hw r.1 r.2 b0 b1 _ ht_le) fun _ hdvd => ?_
  have h0 : (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) + ((b0.eval env).val : ℤ) + ((b1.eval env).val : ℤ) ≡
      (assertModTarget .ferm w rows.length bias : ℤ) [ZMOD (modVal .ferm w : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by obtain ⟨q, hq⟩ := hdvd; exact ⟨-q, by linarith⟩)
  have hsum := hr.symm.add_right (((b0.eval env).val : ℤ) + ((b1.eval env).val : ℤ))
  have h1 : listWordSum env rows + ((rows.length - 2) * csaBias .ferm : ℕ) +
      ((b0.eval env).val : ℤ) + ((b1.eval env).val : ℤ) ≡
      bias + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    have h0' : (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) +
        (((b0.eval env).val : ℤ) + ((b1.eval env).val : ℤ)) ≡
        bias + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      have ht := h0.trans ht_mod
      convert ht using 1 <;> ring
    have := hsum.trans h0'
    convert this using 1 <;> ring
  exact Int.modEq_zero_iff_dvd.mp (by
    have h2 := h1.sub_right (bias + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ))
    convert h2 using 1 <;> ring)

theorem assertZeroModRowsFerm2Bits_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (b0 b1 : Wire) (bias : ℤ)
    (hdvd : (modVal .ferm w : ℤ) ∣
      (listWordSum env.toEnvironment rows + ((b0.eval env.toEnvironment).val : ℤ) +
        ((b1.eval env.toEnvironment).val : ℤ) - bias)) :
    completeJudge env (assertZeroModRowsFerm2Bits hw rows b0 b1 bias) (fun _ => True) := by
  unfold assertZeroModRowsFerm2Bits
  refine completeJudge.bind (wallaceMod_complete .ferm env hw rows) fun r hr => ?_
  have ⟨ht_lt, ht_mod⟩ := assertModTarget_spec .ferm hw rows.length bias
  have ht_le : assertModTarget .ferm w rows.length bias ≤ 2 ^ w := by
    simp only [modVal] at ht_lt; omega
  have hzero : listWordSum env.toEnvironment rows + ((b0.eval env.toEnvironment).val : ℤ) +
      ((b1.eval env.toEnvironment).val : ℤ) ≡ bias [ZMOD (modVal .ferm w : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by obtain ⟨q, hq⟩ := hdvd; exact ⟨-q, by linarith⟩)
  have hsc_t : (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) +
      ((b0.eval env.toEnvironment).val : ℤ) + ((b1.eval env.toEnvironment).val : ℤ) ≡
      (assertModTarget .ferm w rows.length bias : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    have hsum := hr.add_right (((b0.eval env.toEnvironment).val : ℤ) + ((b1.eval env.toEnvironment).val : ℤ))
    have h1 : (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) +
        ((b0.eval env.toEnvironment).val : ℤ) + ((b1.eval env.toEnvironment).val : ℤ) ≡
        listWordSum env.toEnvironment rows + ((b0.eval env.toEnvironment).val : ℤ) +
        ((b1.eval env.toEnvironment).val : ℤ) + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      convert hsum using 1 <;> ring
    exact h1.trans ((hzero.add_right _).trans ht_mod.symm)
  have hdvd_t : (modVal .ferm w : ℤ) ∣
      ((wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) +
        ((b0.eval env.toEnvironment).val : ℤ) + ((b1.eval env.toEnvironment).val : ℤ) -
        (assertModTarget .ferm w rows.length bias : ℤ)) :=
    Int.modEq_zero_iff_dvd.mp (by simpa [sub_self] using hsc_t.sub_right (assertModTarget .ferm w rows.length bias : ℤ))
  exact assertTargetFermPair2Bits_complete env hw r.1 r.2 b0 b1 _ ht_le hdvd_t



/-! ## Fused 1-bit Fermat Target Check (`assertTargetFermPair1Bit`) -/



/-- Assert `listWordSum rows + b0 ≡ bias (mod 2^w + 1)` using `assertTargetFermPair1Bit`. -/
def assertZeroModRowsFerm1Bit {w : ℕ} (rows : List (Word w)) (b0 : Wire) (bias : ℤ) : Circuit K Unit := do
  let (s, c) ← wallaceMod .ferm rows
  let t := assertModTarget .ferm w rows.length bias
  assertTargetFermPair1Bit s c b0 t

theorem assertZeroModRowsFerm1Bit_cost {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (b0 : Wire) (bias : ℤ) :
    CostIs (assertZeroModRowsFerm1Bit rows b0 bias)
      (assertZeroModRowsCost .ferm w rows.length bias) := by
  unfold assertZeroModRowsFerm1Bit assertZeroModRowsCost assertZeroModFinalCost
  have ht : assertModTarget .ferm w rows.length bias ≤ 2 ^ w := by
    have hlt := (assertModTarget_spec .ferm hw rows.length bias).1
    simp only [modVal] at hlt; omega
  exact costIs_eq (CostIs.bind (wallaceMod_cost .ferm rows) fun r =>
    assertTargetFermPair1Bit_cost r.1 r.2 b0 _ ht) rfl

theorem assertZeroModRowsFerm1Bit_elab {w : ℕ}
    (rows : List (Word w)) (b0 : Wire) (bias : ℤ) :
    ElabSpec (assertZeroModRowsFerm1Bit rows b0 bias)
      (assertZeroModRowsElab .ferm w rows.length bias) := by
  unfold assertZeroModRowsFerm1Bit assertZeroModRowsElab assertZeroModFinalElab
  exact ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .ferm rows) fun r =>
    assertTargetFermPair1Bit_elab r.1 r.2 b0 _) rfl

theorem assertZeroModRowsFerm1Bit_checked {aff : Prop} {w : ℕ}
    (rows : List (Word w)) (b0 : Wire) (bias : ℤ)
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) (hb0 : aff → Affine b0) :
    Checked aff (assertZeroModRowsFerm1Bit rows b0 bias) (fun _ => True) := by
  unfold assertZeroModRowsFerm1Bit
  refine Checked.bind (wallaceMod_checked .ferm rows hrows) fun r hr =>
    assertTargetFermPair1Bit_checked r.1 r.2 b0 _ (fun h => (hr h).1) (fun h => (hr h).2) hb0

theorem assertZeroModRowsFerm1Bit_safe {w n : ℕ}
    (rows : List (Word w)) (b0 : Wire) (bias : ℤ)
    (hrows : ∀ x ∈ rows, ReadsW n x) (hb0 : Reads n b0) :
    Safe n (assertZeroModRowsFerm1Bit rows b0 bias) (fun _ _ => True) := by
  unfold assertZeroModRowsFerm1Bit
  refine Safe.bind (wallaceMod_safe .ferm rows hrows) fun _ h0 r hr =>
    assertTargetFermPair1Bit_safe r.1 r.2 b0 _ hr.1 hr.2 (hb0.mono h0)

theorem assertZeroModRowsFerm1Bit_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (b0 : Wire) (bias : ℤ) :
    soundJudge env (assertZeroModRowsFerm1Bit rows b0 bias) (fun _ =>
      (modVal .ferm w : ℤ) ∣ (listWordSum env rows + ((b0.eval env).val : ℤ) - bias)) := by
  unfold assertZeroModRowsFerm1Bit
  refine soundJudge.bind (wallaceMod_sound .ferm env hw rows) fun r hr => ?_
  have ⟨ht_lt, ht_mod⟩ := assertModTarget_spec .ferm hw rows.length bias
  have ht_le : assertModTarget .ferm w rows.length bias ≤ 2 ^ w := by
    simp only [modVal] at ht_lt; omega
  refine soundJudge.weaken (assertTargetFermPair1Bit_sound env hw r.1 r.2 b0 _ ht_le) fun _ hdvd => ?_
  have h0 : (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) + ((b0.eval env).val : ℤ) ≡
      (assertModTarget .ferm w rows.length bias : ℤ) [ZMOD (modVal .ferm w : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by obtain ⟨q, hq⟩ := hdvd; exact ⟨-q, by linarith⟩)
  have h1 := ((hr.symm.add_right ((b0.eval env).val : ℤ)).trans (h0.trans ht_mod))
  exact Int.modEq_zero_iff_dvd.mp (by
    have h2 := h1.sub_right (bias + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ))
    convert h2 using 1 <;> ring)

theorem assertZeroModRowsFerm1Bit_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (b0 : Wire) (bias : ℤ)
    (hdvd : (modVal .ferm w : ℤ) ∣
      (listWordSum env.toEnvironment rows + ((b0.eval env.toEnvironment).val : ℤ) - bias)) :
    completeJudge env (assertZeroModRowsFerm1Bit rows b0 bias) (fun _ => True) := by
  unfold assertZeroModRowsFerm1Bit
  refine completeJudge.bind (wallaceMod_complete .ferm env hw rows) fun r hr => ?_
  have ⟨ht_lt, ht_mod⟩ := assertModTarget_spec .ferm hw rows.length bias
  have ht_le : assertModTarget .ferm w rows.length bias ≤ 2 ^ w := by
    simp only [modVal] at ht_lt; omega
  have hzero : listWordSum env.toEnvironment rows + ((b0.eval env.toEnvironment).val : ℤ) ≡
      bias [ZMOD (modVal .ferm w : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by obtain ⟨q, hq⟩ := hdvd; exact ⟨-q, by linarith⟩)
  have hsc_t : (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) +
      ((b0.eval env.toEnvironment).val : ℤ) ≡
      (assertModTarget .ferm w rows.length bias : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    have hsum := hr.add_right ((b0.eval env.toEnvironment).val : ℤ)
    have h1 : (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) +
        ((b0.eval env.toEnvironment).val : ℤ) ≡
        listWordSum env.toEnvironment rows + ((b0.eval env.toEnvironment).val : ℤ) +
        (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      convert hsum using 1 <;> ring
    exact h1.trans ((hzero.add_right _).trans ht_mod.symm)
  have hdvd_t : (modVal .ferm w : ℤ) ∣
      ((wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) +
        ((b0.eval env.toEnvironment).val : ℤ) -
        (assertModTarget .ferm w rows.length bias : ℤ)) :=
    Int.modEq_zero_iff_dvd.mp (by simpa [sub_self] using hsc_t.sub_right (assertModTarget .ferm w rows.length bias : ℤ))
  exact assertTargetFermPair1Bit_complete env hw r.1 r.2 b0 _ ht_le hdvd_t

end Solution.BabyJubJubScalarMulGF2.GF2RnsOps

end
