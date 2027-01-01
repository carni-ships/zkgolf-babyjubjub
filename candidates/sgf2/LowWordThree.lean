import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.LowWordTarget
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace Solution.BabyJubJubScalarMulGF2.LowWordThree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps LowWordTarget

def negRow (k : Word 31) : Word 31 := setBit (notWord k) 1 k[1]
def highRow (k : Word 31) : Word 31 := setBit (shlTruncWord 28 k) 2 ((1 : Wire) + k[1])

theorem relocated_value (env : Environment K) (k : Word 31) :
    wordVal env (negRow k) + wordVal env (highRow k) =
      wordVal env (notWord k) + wordVal env (shlTruncWord 28 k) + 2 := by
  have h0 := wordVal_setBit env (w := 31) (j := 1) (by decide) (notWord k) k[1]
  have h1 := wordVal_setBit env (w := 31) (j := 2) (by decide) (shlTruncWord 28 k) ((1 : Wire) + k[1])
  have hb : (((1 : Wire) + k[1]).eval env).val + (k[1].eval env).val = 1 := by
    rcases f2_cases (k[1].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide,
        show (1 : K) + 1 = 0 by decide]
  have hn : ((notWord k)[1].eval env).val = (((1 : Wire) + k[1]).eval env).val := by
    simp [notWord, Vector.getElem_map]
  have hs : ((shlTruncWord 28 k)[2].eval env).val = 0 := by
    simp [shlTruncWord, Vector.getElem_ofFn, Expression.eval]
  rw [hn] at h0
  rw [hs] at h1
  dsimp only [negRow, highRow]
  norm_num at h0 h1
  omega

def assertLow (rows : List (Word 31)) (d k : Word 31) : Circuit K Unit := do
  let (s,c) ← wallaceMod .pow2 (rows ++ [negRow k, highRow k])
  assertWord (by decide) s c d

theorem assertLow_cost (rows : List (Word 31)) (d k : Word 31) :
    CostIs (assertLow rows d k) ⟨rows.length * 31, rows.length * 31 + 31⟩ := by
  unfold assertLow
  refine costIs_eq (CostIs.bind (wallaceMod_cost .pow2 _) fun r => assertWord_cost (by decide) r.1 r.2 d) ?_
  simp only [List.length_append, List.length_cons, List.length_nil]
  simp only [Nat.add_sub_cancel]
  rfl

theorem assertLow_elab (rows : List (Word 31)) (d k : Word 31) :
    ElabSpec (assertLow rows d k) (rows.length * 31) := by
  unfold assertLow
  refine ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .pow2 _) fun r => (show ElabSpec (assertWord (by decide) r.1 r.2 d) 0 from reverseAdd_elab _ _ _ _ _)) ?_
  · simp [List.length_append]

private theorem old_new_sum (env : Environment K) (rows : List (Word 31)) (d k : Word 31) :
    listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 3 =
      listWordSum env (rows ++ [negRow k, highRow k]) - wordVal env d + (2^31 : ℤ) := by
  have hn := wordVal_notWord env d
  have hr := relocated_value env k
  simp only [listWordSum_append, listWordSum, add_zero]
  exact_mod_cast (by omega : _)

theorem assertLow_sound (env : Environment K) (rows : List (Word 31)) (d k : Word 31) :
    soundJudge env (assertLow rows d k) (fun _ =>
      (2^31 : ℤ) ∣ (listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 3)) := by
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

theorem assertLow_complete (env : ProverEnvironment K) (rows : List (Word 31)) (d k : Word 31)
    (h : (2^31 : ℤ) ∣ (listWordSum env.toEnvironment (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 3)) :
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

theorem assertLow_checked {aff : Prop} (rows : List (Word 31)) (d k : Word 31)
    (hr : aff → ∀ x ∈ rows, GF2Core.AffineW x) (hd : aff → GF2Core.AffineW d) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertLow rows d k) (fun _ => True) := by
  unfold assertLow
  refine Checked.bind (wallaceMod_checked .pow2 _ fun h x hx => ?_) fun r hh => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hr h x hx
    · exact affine_setBit (affine_notWord (hk h)) (hk h 1 (by decide))
    · exact affine_setBit (affine_shlTruncWord 28 (hk h)) (affine_add (affine_const 1) (hk h 1 (by decide)))
  · exact assertWord_checked (by decide) r.1 r.2 d (fun h => (hh h).1) (fun h => (hh h).2) hd

theorem assertLow_safe {n : ℕ} (rows : List (Word 31)) (d k : Word 31)
    (hr : ∀ x ∈ rows, ReadsW n x) (hd : ReadsW n d) (hk : ReadsW n k) :
    Safe n (assertLow rows d k) (fun _ _ => True) := by
  unfold assertLow
  refine Safe.bind (wallaceMod_safe .pow2 _ fun x hx => ?_) fun m hm r hh => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hr x hx
    · exact reads_setBit (reads_notWord hk) (hk 1 (by decide))
    · exact reads_setBit (reads_shlTruncWord 28 hk) (Reads.add (Reads.const n 1) (hk 1 (by decide)))
  · exact reverseAdd_safe _ _ _ _ _ _

end Solution.BabyJubJubScalarMulGF2.LowWordThree
