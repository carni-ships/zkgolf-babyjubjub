import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section


namespace Solution.BabyJubJubScalarMulGF2.LowWordTarget
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps

def assertWord : {w : ℕ} → 1 ≤ w → Word w → Word w → Word w → Circuit K Unit
  | m + 1, _, a, b, d => reverseAdd a.pop b.pop d.pop 0 (a[m] + b[m] + d[m])

theorem assertWord_cost {w : ℕ} (h : 1 ≤ w) (a b d : Word w) :
    CostIs (assertWord h a b d) ⟨0, w⟩ := by
  cases w with
  | zero => omega
  | succ m => exact reverseAdd_cost _ _ _ _ _

private theorem topDiv (a b d : K) :
    ∃ q : ℕ, a.val + b.val + (a + b + d).val = d.val + 2 * q := by
  let u := a + b + d
  have h : a + b + u = d := by
    unfold u
    rw [← add_assoc, f2_add_self, zero_add]
  exact ⟨((a + u) * (b + u) + u).val, by
    have he := f2_fullAdder_val a b u
    rw [h] at he
    exact he⟩

theorem assertWord_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (s c d : Word w) :
    soundJudge env (assertWord hw s c d) (fun _ =>
      (2 ^ w : ℤ) ∣ ((wordVal env s : ℤ) + (wordVal env c : ℤ) - wordVal env d)) := by
  cases w with
  | zero => omega
  | succ m =>
    refine soundJudge.weaken (reverseAdd_sound env s.pop c.pop d.pop 0
      (s[m] + c[m] + d[m])) fun _ h => ?_
    obtain ⟨q, hq⟩ := topDiv (s[m].eval env) (c[m].eval env) (d[m].eval env)
    have he : wordVal env s + wordVal env c = wordVal env d + 2 ^ (m + 1) * q := by
      rw [wordVal_pop env s, wordVal_pop env c, wordVal_pop env d, pow_succ]
      simp only [Nat.add_sub_cancel, Expression.eval, ZMod.val_zero, add_zero] at h
      linarith only [h, congrArg (fun x : ℕ => 2 ^ m * x) hq]
    refine ⟨q, ?_⟩
    zify at he
    linarith

theorem assertWord_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (s c d : Word w)
    (hdvd : (2 ^ w : ℤ) ∣ ((wordVal env.toEnvironment s : ℤ) +
      (wordVal env.toEnvironment c : ℤ) - wordVal env.toEnvironment d)) :
    completeJudge env (assertWord hw s c d) (fun _ => True) := by
  cases w with
  | zero => omega
  | succ m =>
    let E := env.toEnvironment
    have he : ∃ q : K, wordVal E s + wordVal E c = wordVal E d + 2 ^ (m + 1) * q.val := by
      have ht := wordVal_lt E d
      have hh : wordVal E s + wordVal E c < wordVal E d + 2 * 2 ^ (m + 1) := by
        have := wordVal_lt E s
        have := wordVal_lt E c
        omega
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

def setBit {w : ℕ} (a : Word w) (j : ℕ) (b : Wire) : Word w :=
  Vector.ofFn fun i : Fin w => if i.val = j then b else a[i]

theorem wordVal_setBit (env : Environment K) {w j : ℕ} (hj : j < w) (a : Word w) (b : Wire) :
    wordVal env (setBit a j b) + ((a[j]'hj).eval env).val * 2^j =
      wordVal env a + (b.eval env).val * 2^j := by
  have hval : ∀ (u : Word w), wordVal env u = ∑ i ∈ Finset.range w,
      (if h : i < w then ((u[i]'h).eval env).val else 0) * 2^i := by
    intro u
    unfold wordVal toNat wordAt
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : i < w := Finset.mem_range.mp hi
    simp only [Nat.mul_zero, Nat.zero_add, dif_pos hlt, Challenge.F2Bits.bitAt,
      Vector.getElem?_eq_getElem hlt, Option.getD_some, Vector.getElem_map]
  rw [hval (setBit a j b), hval a]
  have hmem : j ∈ Finset.range w := Finset.mem_range.mpr hj
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ i ∈ (Finset.range w).erase j,
      (if h : i < w then (((setBit a j b)[i]'h).eval env).val else 0) * 2^i =
    ∑ i ∈ (Finset.range w).erase j,
      (if h : i < w then ((a[i]'h).eval env).val else 0) * 2^i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    have hlt : i < w := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    simp [dif_pos hlt, setBit, Vector.getElem_ofFn, hne]
  rw [hrest]
  simp only [dif_pos hj, setBit, Vector.getElem_ofFn, ↓reduceIte]
  omega

def negRow (k : Word 32) : Word 32 := setBit (notWord k) 0 k[0]
def highRow (k : Word 32) : Word 32 := setBit (shlTruncWord 28 k) 1 ((1 : Wire) + k[0])

theorem relocated_value (env : Environment K) (k : Word 32) :
    wordVal env (negRow k) + wordVal env (highRow k) =
      wordVal env (notWord k) + wordVal env (shlTruncWord 28 k) + 1 := by
  have h0 := wordVal_setBit env (w := 32) (j := 0) (by decide) (notWord k) k[0]
  have h1 := wordVal_setBit env (w := 32) (j := 1) (by decide) (shlTruncWord 28 k) ((1 : Wire) + k[0])
  have hb : (((1 : Wire) + k[0]).eval env).val + (k[0].eval env).val = 1 := by
    rcases f2_cases (k[0].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide,
        show (1 : K) + 1 = 0 by decide]
  have hn : ((notWord k)[0].eval env).val = (((1 : Wire) + k[0]).eval env).val := by
    simp [notWord, Vector.getElem_map]
  have hs : ((shlTruncWord 28 k)[1].eval env).val = 0 := by
    simp [shlTruncWord, Vector.getElem_ofFn, Expression.eval]
  rw [hn] at h0
  rw [hs] at h1
  dsimp only [negRow, highRow]
  norm_num at h0 h1
  omega

def assertLow (rows : List (Word 32)) (d k : Word 32) : Circuit K Unit := do
  let (s,c) ← wallaceMod .pow2 (rows ++ [negRow k, highRow k])
  assertWord (by decide) s c d

theorem assertLow_cost (rows : List (Word 32)) (d k : Word 32) :
    CostIs (assertLow rows d k) ⟨rows.length * 32, rows.length * 32 + 32⟩ := by
  unfold assertLow
  refine costIs_eq (CostIs.bind (wallaceMod_cost .pow2 _) fun r => assertWord_cost (by decide) r.1 r.2 d) ?_
  simp only [List.length_append, List.length_cons, List.length_nil]
  simp only [Nat.add_sub_cancel]
  rfl

theorem assertLow_elab (rows : List (Word 32)) (d k : Word 32) :
    ElabSpec (assertLow rows d k) (rows.length * 32) := by
  unfold assertLow
  refine ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .pow2 _) fun r => (show ElabSpec (assertWord (by decide) r.1 r.2 d) 0 from reverseAdd_elab _ _ _ _ _)) ?_
  · simp [List.length_append]

private theorem old_new_sum (env : Environment K) (rows : List (Word 32)) (d k : Word 32) :
    listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 2 =
      listWordSum env (rows ++ [negRow k, highRow k]) - wordVal env d + (2^32 : ℤ) := by
  have hn := wordVal_notWord env d
  have hr := relocated_value env k
  simp only [listWordSum_append, listWordSum, add_zero]
  exact_mod_cast (by omega : _)

theorem assertLow_sound (env : Environment K) (rows : List (Word 32)) (d k : Word 32) :
    soundJudge env (assertLow rows d k) (fun _ =>
      (2^32 : ℤ) ∣ (listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 2)) := by
  unfold assertLow
  refine soundJudge.bind (wallaceMod_sound .pow2 env (by decide) _) fun r hr => ?_
  refine soundJudge.weaken (assertWord_sound env (by decide) r.1 r.2 d) fun _ hd => ?_
  have hr' := Int.modEq_iff_dvd.mp hr
  simp only [csaBias, Nat.mul_zero, Nat.cast_zero, add_zero, modVal] at hr'
  rw [old_new_sum]
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hr'
  refine ⟨a + b + 1, ?_⟩
  push_cast at hb
  linarith

theorem assertLow_complete (env : ProverEnvironment K) (rows : List (Word 32)) (d k : Word 32)
    (h : (2^32 : ℤ) ∣ (listWordSum env.toEnvironment (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 2)) :
    completeJudge env (assertLow rows d k) (fun _ => True) := by
  unfold assertLow
  refine completeJudge.bind (wallaceMod_complete .pow2 env (by decide) _) fun r hr => ?_
  apply assertWord_complete env (by decide) r.1 r.2 d
  have hr' := Int.modEq_iff_dvd.mp hr
  simp only [csaBias, Nat.mul_zero, Nat.cast_zero, add_zero, modVal] at hr'
  rw [old_new_sum] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hr'
  refine ⟨a - b - 1, ?_⟩
  push_cast at hb
  linarith

theorem affine_setBit {w : ℕ} {a : Word w} {j : ℕ} {b : Wire}
    (ha : GF2Core.AffineW a) (hb : Affine b) : GF2Core.AffineW (setBit a j b) := by
  intro i hi
  simp only [setBit, Vector.getElem_ofFn]
  split_ifs
  · exact hb
  · exact ha i hi

theorem reads_setBit {n w : ℕ} {a : Word w} {j : ℕ} {b : Wire}
    (ha : ReadsW n a) (hb : Reads n b) : ReadsW n (setBit a j b) := by
  intro i hi
  simp only [setBit, Vector.getElem_ofFn]
  split_ifs
  · exact hb
  · exact ha i hi

theorem assertWord_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (s c d : Word w)
    (hs : aff → GF2Core.AffineW s) (hc : aff → GF2Core.AffineW c) (hd : aff → GF2Core.AffineW d) :
    Checked aff (assertWord hw s c d) (fun _ => True) := by
  cases w with
  | zero => omega
  | succ m =>
    have hp : ∀ {a : Word (m + 1)}, GF2Core.AffineW a → GF2Core.AffineW a.pop :=
      fun {a} ha i hi => by rw [Vector.getElem_pop]; exact ha i (by omega)
    exact reverseAdd_checked s.pop c.pop d.pop 0 (s[m] + c[m] + d[m])
      (fun h => hp (hs h)) (fun h => hp (hc h)) (fun h => hp (hd h))
      (fun _ => affine_const 0) fun h => affine_add
        (affine_add (hs h m (by omega)) (hc h m (by omega))) (hd h m (by omega))

theorem assertLow_checked {aff : Prop} (rows : List (Word 32)) (d k : Word 32)
    (hr : aff → ∀ x ∈ rows, GF2Core.AffineW x) (hd : aff → GF2Core.AffineW d) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertLow rows d k) (fun _ => True) := by
  unfold assertLow
  refine Checked.bind (wallaceMod_checked .pow2 _ fun h x hx => ?_) fun r hh => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hr h x hx
    · exact affine_setBit (affine_notWord (hk h)) (hk h 0 (by decide))
    · exact affine_setBit (affine_shlTruncWord 28 (hk h)) (affine_add (affine_const 1) (hk h 0 (by decide)))
  · exact assertWord_checked (by decide) r.1 r.2 d (fun h => (hh h).1) (fun h => (hh h).2) hd

theorem assertLow_safe {n : ℕ} (rows : List (Word 32)) (d k : Word 32)
    (hr : ∀ x ∈ rows, ReadsW n x) (hd : ReadsW n d) (hk : ReadsW n k) :
    Safe n (assertLow rows d k) (fun _ _ => True) := by
  unfold assertLow
  refine Safe.bind (wallaceMod_safe .pow2 _ fun x hx => ?_) fun m hm r hh => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hr x hx
    · exact reads_setBit (reads_notWord hk) (hk 0 (by decide))
    · exact reads_setBit (reads_shlTruncWord 28 hk) (Reads.add (Reads.const n 1) (hk 0 (by decide)))
  · exact reverseAdd_safe _ _ _ _ _ _

end Solution.BabyJubJubScalarMulGF2.LowWordTarget

end

section


namespace Solution.BabyJubJubScalarMulGF2.LowWordTwentyNine
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps LowWordTarget

def negRow (k : Word 29) : Word 29 :=
  setBit (setBit (setBit (notWord k) 0 k[0]) 1 k[1]) 2 k[2]
def highRow (k : Word 29) : Word 29 :=
  setBit (setBit (setBit (shlTruncWord 28 k) 1 ((1 : Wire) + k[0])) 2 ((1 : Wire) + k[1])) 3 ((1 : Wire) + k[2])

theorem relocated_value (env : Environment K) (k : Word 29) :
    wordVal env (negRow k) + wordVal env (highRow k) =
      wordVal env (notWord k) + wordVal env (shlTruncWord 28 k) + 7 := by
  have hn0 := wordVal_setBit env (w := 29) (j := 0) (by decide) (notWord k) k[0]
  have hh0 := wordVal_setBit env (w := 29) (j := 1) (by decide) (shlTruncWord 28 k) ((1 : Wire) + k[0])
  have hb0 : (((1 : Wire) + k[0]).eval env).val + (k[0].eval env).val = 1 := by
    rcases f2_cases (k[0].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide, show (1 : K) + 1 = 0 by decide]
  have hn1 := wordVal_setBit env (w := 29) (j := 1) (by decide) (setBit (notWord k) 0 k[0]) k[1]
  have hh1 := wordVal_setBit env (w := 29) (j := 2) (by decide) (setBit (shlTruncWord 28 k) 1 ((1 : Wire) + k[0])) ((1 : Wire) + k[1])
  have hb1 : (((1 : Wire) + k[1]).eval env).val + (k[1].eval env).val = 1 := by
    rcases f2_cases (k[1].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide, show (1 : K) + 1 = 0 by decide]
  have hn2 := wordVal_setBit env (w := 29) (j := 2) (by decide) (setBit (setBit (notWord k) 0 k[0]) 1 k[1]) k[2]
  have hh2 := wordVal_setBit env (w := 29) (j := 3) (by decide) (setBit (setBit (shlTruncWord 28 k) 1 ((1 : Wire) + k[0])) 2 ((1 : Wire) + k[1])) ((1 : Wire) + k[2])
  have hb2 : (((1 : Wire) + k[2]).eval env).val + (k[2].eval env).val = 1 := by
    rcases f2_cases (k[2].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide, show (1 : K) + 1 = 0 by decide]
  simp only [setBit, notWord, shlTruncWord, Vector.getElem_ofFn, Vector.getElem_map,
    Expression.eval, ZMod.val_zero] at hn0 hn1 hn2 hh0 hh1 hh2
  simp only [negRow, highRow, setBit, notWord, shlTruncWord, Vector.getElem_ofFn, Vector.getElem_map, Expression.eval]
  have hz : ((0 : Wire).eval env).val = 0 := by simp [Expression.eval]
  norm_num at hn0 hn1 hn2 hh0 hh1 hh2 ⊢
  simp only [Expression.eval, ZMod.val_zero] at hb0 hb1 hb2 hn0 hn1 hn2 hh0 hh1 hh2
  omega

def assertLow (rows : List (Word 29)) (d k : Word 29) : Circuit K Unit := do
  let (s,c) ← wallaceMod .pow2 (rows ++ [negRow k, highRow k])
  assertWord (by decide) s c d

theorem assertLow_cost (rows : List (Word 29)) (d k : Word 29) :
    CostIs (assertLow rows d k) ⟨rows.length * 29, rows.length * 29 + 29⟩ := by
  unfold assertLow
  refine costIs_eq (CostIs.bind (wallaceMod_cost .pow2 _) fun r => assertWord_cost (by decide) r.1 r.2 _) ?_
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
  rfl

theorem assertLow_elab (rows : List (Word 29)) (d k : Word 29) :
    ElabSpec (assertLow rows d k) (rows.length * 29) := by
  unfold assertLow
  refine ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .pow2 _) fun r => (show ElabSpec (assertWord (by decide) r.1 r.2 _) 0 from reverseAdd_elab _ _ _ _ _)) ?_
  simp [List.length_append]

private theorem old_new_sum (env : Environment K) (rows : List (Word 29)) (d k : Word 29) :
    listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 8 =
      listWordSum env (rows ++ [negRow k, highRow k]) - wordVal env d + (2^29 : ℤ) := by
  have hn := wordVal_notWord env d
  have hr := relocated_value env k
  simp only [listWordSum_append, listWordSum, add_zero]
  exact_mod_cast (by omega : _)

theorem assertLow_sound (env : Environment K) (rows : List (Word 29)) (d k : Word 29) :
    soundJudge env (assertLow rows d k) (fun _ =>
      (2^29 : ℤ) ∣ (listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 8)) := by
  unfold assertLow
  refine soundJudge.bind (wallaceMod_sound .pow2 env (by decide) _) fun r hr => ?_
  refine soundJudge.weaken (assertWord_sound env (by decide) r.1 r.2 d) fun _ hd => ?_
  have hr' := Int.modEq_iff_dvd.mp hr
  simp only [csaBias, Nat.mul_zero, Nat.cast_zero, add_zero, modVal] at hr'
  rw [old_new_sum]
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hr'
  refine ⟨a + b + 1, ?_⟩
  push_cast at hb
  linarith

theorem assertLow_complete (env : ProverEnvironment K) (rows : List (Word 29)) (d k : Word 29)
    (h : (2^29 : ℤ) ∣ (listWordSum env.toEnvironment (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 8)) :
    completeJudge env (assertLow rows d k) (fun _ => True) := by
  unfold assertLow
  refine completeJudge.bind (wallaceMod_complete .pow2 env (by decide) _) fun r hr => ?_
  apply assertWord_complete env (by decide) r.1 r.2 d
  have hr' := Int.modEq_iff_dvd.mp hr
  simp only [csaBias, Nat.mul_zero, Nat.cast_zero, add_zero, modVal] at hr'
  rw [old_new_sum] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hr'
  refine ⟨a - b - 1, ?_⟩
  push_cast at hb
  linarith

theorem assertLow_checked {aff : Prop} (rows : List (Word 29)) (d k : Word 29)
    (hr : aff → ∀ x ∈ rows, GF2Core.AffineW x) (hd : aff → GF2Core.AffineW d) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertLow rows d k) (fun _ => True) := by
  unfold assertLow
  refine Checked.bind (wallaceMod_checked .pow2 _ fun h x hx => ?_) fun r hh => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hr h x hx
    · exact affine_setBit (affine_setBit (affine_setBit (affine_notWord (hk h)) (hk h 0 (by decide))) (hk h 1 (by decide))) (hk h 2 (by decide))
    · exact affine_setBit (affine_setBit (affine_setBit (affine_shlTruncWord 28 (hk h)) (affine_add (affine_const 1) (hk h 0 (by decide)))) (affine_add (affine_const 1) (hk h 1 (by decide)))) (affine_add (affine_const 1) (hk h 2 (by decide)))
  · exact assertWord_checked (by decide) r.1 r.2 d (fun h => (hh h).1) (fun h => (hh h).2) hd

theorem assertLow_safe {n : ℕ} (rows : List (Word 29)) (d k : Word 29)
    (hr : ∀ x ∈ rows, ReadsW n x) (hd : ReadsW n d) (hk : ReadsW n k) :
    Safe n (assertLow rows d k) (fun _ _ => True) := by
  unfold assertLow
  refine Safe.bind (wallaceMod_safe .pow2 _ fun x hx => ?_) fun m hm r hh => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hr x hx
    · exact reads_setBit (reads_setBit (reads_setBit (reads_notWord hk) (hk 0 (by decide))) (hk 1 (by decide))) (hk 2 (by decide))
    · exact reads_setBit (reads_setBit (reads_setBit (reads_shlTruncWord 28 hk) (Reads.add (Reads.const n 1) (hk 0 (by decide)))) (Reads.add (Reads.const n 1) (hk 1 (by decide)))) (Reads.add (Reads.const n 1) (hk 2 (by decide)))
  · exact reverseAdd_safe _ _ _ _ _ _

end Solution.BabyJubJubScalarMulGF2.LowWordTwentyNine

end
