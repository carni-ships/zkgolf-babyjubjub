import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.LowWordTarget
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps LowWordTarget

def negRow (k : Word 31) : Word 31 :=
  setBit (setBit (setBit (notWord k) 0 k[0]) 1 k[1]) 2 k[2]
def highRow (k : Word 31) : Word 31 :=
  setBit (setBit (setBit (shlTruncWord 28 k) 1 ((1 : Wire) + k[0])) 2 ((1 : Wire) + k[1])) 3 ((1 : Wire) + k[2])
def target (d : Word 31) : Word 31 := setBit d 30 ((1 : Wire) + d[30])

theorem relocated_value (env : Environment K) (k : Word 31) :
    wordVal env (negRow k) + wordVal env (highRow k) =
      wordVal env (notWord k) + wordVal env (shlTruncWord 28 k) + 7 := by
  have hn0 := wordVal_setBit env (w := 31) (j := 0) (by decide) (notWord k) k[0]
  have hh0 := wordVal_setBit env (w := 31) (j := 1) (by decide) (shlTruncWord 28 k) ((1 : Wire) + k[0])
  have hb0 : (((1 : Wire) + k[0]).eval env).val + (k[0].eval env).val = 1 := by
    rcases f2_cases (k[0].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide, show (1 : K) + 1 = 0 by decide]
  have hn1 := wordVal_setBit env (w := 31) (j := 1) (by decide) (setBit (notWord k) 0 k[0]) k[1]
  have hh1 := wordVal_setBit env (w := 31) (j := 2) (by decide) (setBit (shlTruncWord 28 k) 1 ((1 : Wire) + k[0])) ((1 : Wire) + k[1])
  have hb1 : (((1 : Wire) + k[1]).eval env).val + (k[1].eval env).val = 1 := by
    rcases f2_cases (k[1].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide, show (1 : K) + 1 = 0 by decide]
  have hn2 := wordVal_setBit env (w := 31) (j := 2) (by decide) (setBit (setBit (notWord k) 0 k[0]) 1 k[1]) k[2]
  have hh2 := wordVal_setBit env (w := 31) (j := 3) (by decide) (setBit (setBit (shlTruncWord 28 k) 1 ((1 : Wire) + k[0])) 2 ((1 : Wire) + k[1])) ((1 : Wire) + k[2])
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

theorem target_delta (env : Environment K) (d : Word 31) :
    (2^31 : ℤ) ∣ ((wordVal env (target d) : ℤ) - wordVal env d - 2^30) := by
  have h := wordVal_setBit env (w := 31) (j := 30) (by decide) d ((1 : Wire) + d[30])
  have hb : (((1 : Wire) + d[30]).eval env).val + (d[30].eval env).val = 1 := by
    rcases f2_cases (d[30].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide, show (1 : K) + 1 = 0 by decide]
  change wordVal env (target d) + _ = _ at h
  refine ⟨-((d[30].eval env).val : ℤ), ?_⟩
  zify at h hb
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.reducePow] at h hb ⊢
  linarith

def assertLow (rows : List (Word 31)) (d k : Word 31) : Circuit K Unit := do
  let (s,c) ← wallaceMod .pow2 (rows ++ [negRow k, highRow k])
  assertWord (by decide) s c (target d)

theorem assertLow_cost (rows : List (Word 31)) (d k : Word 31) :
    CostIs (assertLow rows d k) ⟨rows.length * 31, rows.length * 31 + 31⟩ := by
  unfold assertLow
  refine costIs_eq (CostIs.bind (wallaceMod_cost .pow2 _) fun r => assertWord_cost (by decide) r.1 r.2 _) ?_
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
  rfl

theorem assertLow_elab (rows : List (Word 31)) (d k : Word 31) :
    ElabSpec (assertLow rows d k) (rows.length * 31) := by
  unfold assertLow
  refine ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .pow2 _) fun r => (show ElabSpec (assertWord (by decide) r.1 r.2 _) 0 from reverseAdd_elab _ _ _ _ _)) ?_
  simp [List.length_append]

private theorem old_new_sum (env : Environment K) (rows : List (Word 31)) (d k : Word 31) :
    listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 8 =
      listWordSum env (rows ++ [negRow k, highRow k]) - wordVal env d + (2^31 : ℤ) := by
  have hn := wordVal_notWord env d
  have hr := relocated_value env k
  simp only [listWordSum_append, listWordSum, add_zero]
  exact_mod_cast (by omega : _)

theorem assertLow_sound (env : Environment K) (rows : List (Word 31)) (d k : Word 31) :
    soundJudge env (assertLow rows d k) (fun _ =>
      (2^31 : ℤ) ∣ (listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 8 - 2^30)) := by
  unfold assertLow
  refine soundJudge.bind (wallaceMod_sound .pow2 env (by decide) _) fun r hr => ?_
  refine soundJudge.weaken (assertWord_sound env (by decide) r.1 r.2 (target d)) fun _ hd => ?_
  have hr' := Int.modEq_iff_dvd.mp hr
  simp only [csaBias, Nat.mul_zero, Nat.cast_zero, add_zero, modVal] at hr'
  have ht := target_delta env d
  rw [old_new_sum]
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hr'
  obtain ⟨c, hc⟩ := ht
  refine ⟨a + b + c + 1, ?_⟩
  push_cast at hb
  linarith

theorem assertLow_complete (env : ProverEnvironment K) (rows : List (Word 31)) (d k : Word 31)
    (h : (2^31 : ℤ) ∣ (listWordSum env.toEnvironment (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 8 - 2^30)) :
    completeJudge env (assertLow rows d k) (fun _ => True) := by
  unfold assertLow
  refine completeJudge.bind (wallaceMod_complete .pow2 env (by decide) _) fun r hr => ?_
  apply assertWord_complete env (by decide) r.1 r.2 (target d)
  have hr' := Int.modEq_iff_dvd.mp hr
  simp only [csaBias, Nat.mul_zero, Nat.cast_zero, add_zero, modVal] at hr'
  have ht := target_delta env.toEnvironment d
  rw [old_new_sum] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hr'
  obtain ⟨c, hc⟩ := ht
  refine ⟨a - b - c - 1, ?_⟩
  push_cast at hb
  linarith

theorem assertLow_checked {aff : Prop} (rows : List (Word 31)) (d k : Word 31)
    (hr : aff → ∀ x ∈ rows, GF2Core.AffineW x) (hd : aff → GF2Core.AffineW d) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertLow rows d k) (fun _ => True) := by
  unfold assertLow
  refine Checked.bind (wallaceMod_checked .pow2 _ fun h x hx => ?_) fun r hh => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hr h x hx
    · exact affine_setBit (affine_setBit (affine_setBit (affine_notWord (hk h)) (hk h 0 (by decide))) (hk h 1 (by decide))) (hk h 2 (by decide))
    · exact affine_setBit (affine_setBit (affine_setBit (affine_shlTruncWord 28 (hk h)) (affine_add (affine_const 1) (hk h 0 (by decide)))) (affine_add (affine_const 1) (hk h 1 (by decide)))) (affine_add (affine_const 1) (hk h 2 (by decide)))
  · exact assertWord_checked (by decide) r.1 r.2 (target d) (fun h => (hh h).1) (fun h => (hh h).2)
      (fun h => affine_setBit (hd h) (affine_add (affine_const 1) (hd h 30 (by decide))))

theorem assertLow_safe {n : ℕ} (rows : List (Word 31)) (d k : Word 31)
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

end Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
