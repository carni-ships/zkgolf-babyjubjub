import Solution.BabyJubJubScalarMulFixedBaseGF2.ReverseAdd

/-! Reverse addition checks the two remaining words of a carry-save tree
    with no hidden carry or sum allocation. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod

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

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
