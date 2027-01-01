import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.TangentSkipRep

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
open Solution.BabyJubJubScalarMulGF2.LowWordTarget
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

/-! ## Two-negative low assertion for the duplicate-negative retained square -/

private def low2Row1 (k : Word 31) : Word 31 :=
  setBit (setBit (notWord k) 1 k[1]) 2 k[2]

private def low2Row2 (k : Word 31) : Word 31 :=
  setBit (setBit (shlTruncWord 28 k) 2 ((1 : Wire) + k[1])) 3 ((1 : Wire) + k[2])

private theorem low2_relocated_value (env : Environment K) (k : Word 31) :
    wordVal env (low2Row1 k) + wordVal env (low2Row2 k) =
      wordVal env (notWord k) + wordVal env (shlTruncWord 28 k) + 6 := by
  have h10 := wordVal_setBit env (w := 31) (j := 1) (by decide) (notWord k) k[1]
  have h12 := wordVal_setBit env (w := 31) (j := 2) (by decide) (setBit (notWord k) 1 k[1]) k[2]
  have h22 := wordVal_setBit env (w := 31) (j := 2) (by decide) (shlTruncWord 28 k) ((1 : Wire) + k[1])
  have h23 := wordVal_setBit env (w := 31) (j := 3) (by decide) (setBit (shlTruncWord 28 k) 2 ((1 : Wire) + k[1])) ((1 : Wire) + k[2])
  have hb1 : (((1 : Wire) + k[1]).eval env).val + (k[1].eval env).val = 1 := by
    rcases f2_cases (k[1].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide, show (1 : K) + 1 = 0 by decide]
  have hb2 : (((1 : Wire) + k[2]).eval env).val + (k[2].eval env).val = 1 := by
    rcases f2_cases (k[2].eval env) with h | h <;>
      simp [Expression.eval, h, show (1 : K).val = 1 by decide, show (1 : K) + 1 = 0 by decide]
  have hn1 : ((notWord k)[1].eval env).val = (((1 : Wire) + k[1]).eval env).val := by
    simp [notWord, Vector.getElem_map]
  have hn2 : ((setBit (notWord k) 1 k[1])[2].eval env).val = (((1 : Wire) + k[2]).eval env).val := by
    simp [setBit, notWord, Vector.getElem_ofFn, Vector.getElem_map]
  have hs2 : ((shlTruncWord 28 k)[2].eval env).val = 0 := by
    simp [shlTruncWord, Vector.getElem_ofFn, Expression.eval]
  have hs3 : ((setBit (shlTruncWord 28 k) 2 ((1 : Wire) + k[1]))[3].eval env).val = 0 := by
    simp [setBit, shlTruncWord, Vector.getElem_ofFn, Expression.eval]
  rw [hn1] at h10
  rw [hn2] at h12
  rw [hs2] at h22
  rw [hs3] at h23
  simp only [Expression.eval, ZMod.val_zero] at h10 h12 h22 h23 hb1 hb2
  dsimp only [low2Row1, low2Row2]
  norm_num at h10 h12 h22 h23 hb1 hb2 ⊢
  omega

private theorem low2_old_new_sum (env : Environment K) (rows : List (Word 31)) (d k : Word 31) :
    listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 7 =
      listWordSum env (rows ++ [low2Row1 k, low2Row2 k]) - wordVal env d + (2^31 : ℤ) := by
  have hn := wordVal_notWord env d
  have hr := low2_relocated_value env k
  simp only [listWordSum_append, listWordSum, add_zero]
  exact_mod_cast (by omega : _)

private def low2AssertLow (rows : List (Word 31)) (d k : Word 31) : Circuit K Unit := do
  let (s, c) ← wallaceMod .pow2 (rows ++ [low2Row1 k, low2Row2 k])
  assertWord (by decide) s c (target d)

private theorem low2AssertLow_cost (rows : List (Word 31)) (d k : Word 31) :
    CostIs (low2AssertLow rows d k) ⟨rows.length * 31, rows.length * 31 + 31⟩ := by
  unfold low2AssertLow
  refine costIs_eq (CostIs.bind (wallaceMod_cost .pow2 _) fun r => assertWord_cost (by decide) r.1 r.2 _) ?_
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel]
  rfl

private theorem low2AssertLow_elab (rows : List (Word 31)) (d k : Word 31) :
    ElabSpec (low2AssertLow rows d k) (rows.length * 31) := by
  unfold low2AssertLow
  refine ElabSpec.eq (ElabSpec.bind (wallaceMod_elab .pow2 _) fun r => (show ElabSpec (assertWord (by decide) r.1 r.2 _) 0 from reverseAdd_elab _ _ _ _ _)) ?_
  simp [List.length_append]

private theorem low2AssertLow_checked {aff : Prop} (rows : List (Word 31)) (d k : Word 31)
    (hr : aff → ∀ x ∈ rows, Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x) (hd : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW d) (hk : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW k) :
    Checked aff (low2AssertLow rows d k) (fun _ => True) := by
  unfold low2AssertLow
  refine Checked.bind (wallaceMod_checked .pow2 _ fun h x hx => ?_) fun r hh => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hr h x hx
    · exact affine_setBit (affine_setBit (affine_notWord (hk h)) (hk h 1 (by decide))) (hk h 2 (by decide))
    · exact affine_setBit (affine_setBit (affine_shlTruncWord 28 (hk h)) (affine_add (affine_const 1) (hk h 1 (by decide)))) (affine_add (affine_const 1) (hk h 2 (by decide)))
  · exact assertWord_checked (by decide) r.1 r.2 (target d) (fun h => (hh h).1) (fun h => (hh h).2)
      (fun h => affine_setBit (hd h) (affine_add (affine_const 1) (hd h 30 (by decide))))

private theorem low2AssertLow_safe {n : ℕ} (rows : List (Word 31)) (d k : Word 31)
    (hr : ∀ x ∈ rows, ReadsW n x) (hd : ReadsW n d) (hk : ReadsW n k) :
    Safe n (low2AssertLow rows d k) (fun _ _ => True) := by
  unfold low2AssertLow
  refine Safe.bind (wallaceMod_safe .pow2 _ fun x hx => ?_) fun m hm r hh => ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hr x hx
    · exact reads_setBit (reads_setBit (reads_notWord hk) (hk 1 (by decide))) (hk 2 (by decide))
    · exact reads_setBit (reads_setBit (reads_shlTruncWord 28 hk) (Reads.add (Reads.const n 1) (hk 1 (by decide)))) (Reads.add (Reads.const n 1) (hk 2 (by decide)))
  · exact reverseAdd_safe _ _ _ _ _ _

private theorem low2AssertLow_sound (env : Environment K) (rows : List (Word 31)) (d k : Word 31) :
    soundJudge env (low2AssertLow rows d k) (fun _ =>
      (2^31 : ℤ) ∣ (listWordSum env (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 7 - 2^30)) := by
  unfold low2AssertLow
  refine soundJudge.bind (wallaceMod_sound .pow2 env (by decide) _) fun r hr => ?_
  refine soundJudge.weaken (assertWord_sound env (by decide) r.1 r.2 (target d)) fun _ hd => ?_
  have hr' := Int.modEq_iff_dvd.mp hr
  simp only [csaBias, Nat.mul_zero, Nat.cast_zero, add_zero, modVal] at hr'
  rw [low2_old_new_sum]
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := hr'
  obtain ⟨c, hc⟩ := target_delta env d
  refine ⟨a + b + c + 1, ?_⟩
  push_cast at hb
  linarith

private theorem low2AssertLow_complete (env : ProverEnvironment K) (rows : List (Word 31)) (d k : Word 31)
    (h : (2^31 : ℤ) ∣ (listWordSum env.toEnvironment (rows ++ [notWord d, notWord k, shlTruncWord 28 k]) + 7 - 2^30)) :
    completeJudge env (low2AssertLow rows d k) (fun _ => True) := by
  unfold low2AssertLow
  refine completeJudge.bind (wallaceMod_complete .pow2 env (by decide) _) fun r hr => ?_
  apply assertWord_complete env (by decide) r.1 r.2 (target d)
  have hr' := Int.modEq_iff_dvd.mp hr
  simp only [csaBias, Nat.mul_zero, Nat.cast_zero, add_zero, modVal] at hr'
  rw [low2_old_new_sum] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hr'
  obtain ⟨c, hc⟩ := target_delta env.toEnvironment d
  refine ⟨a - b - c - 1, ?_⟩
  push_cast at hb
  linarith

def retainedSquareLow2 (a d2 x3 k : RnsVal) : Circuit K Unit := do
  let rows ← quadPow2RowsP2 (pw := 31) (by simp [pow2W]) (.sqr a)
  low2AssertLow (rows ++ [notWord (truncPow2 (by simp [pow2W]) x3.p2)]) (truncPow2 (by simp [pow2W]) d2.p2) (truncPow2 (by simp [pow2W]) k.p2)

def retainedSquareLow2Cost : Count := ⟨quadPow2AndsP2 31 .sqr, quadPow2AndsP2 31 .sqr⟩ +
  ⟨(quadPow2RowCountP2 31 .sqr + 1) * 31, (quadPow2RowCountP2 31 .sqr + 1) * 31 + 31⟩

def retainedSquareLow2Elab : ℕ := quadPow2AndsP2 31 .sqr + (quadPow2RowCountP2 31 .sqr + 1) * 31

theorem retainedSquareLow2_cost (a d2 x3 k : RnsVal) : CostIs (retainedSquareLow2 a d2 x3 k) retainedSquareLow2Cost := by
  unfold retainedSquareLow2 retainedSquareLow2Cost
  refine costIs_bind_pred
    (quadPow2RowsP2_cost (pw := 31) (by simp [pow2W]) (.sqr a))
    (quadPow2RowsP2_output_len (pw := 31) (by simp [pow2W]) (.sqr a)) fun rows hr => ?_
  exact costIs_eq (low2AssertLow_cost (rows ++ [notWord (truncPow2 (by simp [pow2W]) x3.p2)]) _ _) (by simp only [List.length_append, List.length_cons, List.length_nil, hr]; rfl)

theorem retainedSquareLow2_elab (a d2 x3 k : RnsVal) : ElabSpec (retainedSquareLow2 a d2 x3 k) retainedSquareLow2Elab := by
  unfold retainedSquareLow2 retainedSquareLow2Elab
  refine elabSpec_bind_pred (quadPow2RowsP2_elab (pw := 31) (by simp [pow2W]) (.sqr a))
    (quadPow2RowsP2_output_len (pw := 31) (by simp [pow2W]) (.sqr a)) ?_
  intro rows hr
  exact ElabSpec.eq (low2AssertLow_elab (rows ++ [notWord (truncPow2 (by simp [pow2W]) x3.p2)]) _ _)
    (by simp only [List.length_append, List.length_cons, List.length_nil, hr]; rfl)

theorem retainedSquareLow2_checked {aff : Prop} (a d2 x3 k : RnsVal)
    (ha : aff → RnsAffine a) (hd2 : aff → RnsAffine d2) (hx3 : aff → RnsAffine x3) (hk : aff → RnsAffine k) :
    Checked aff (retainedSquareLow2 a d2 x3 k) (fun _ => True) := by
  unfold retainedSquareLow2
  refine Checked.bind (quadPow2RowsP2_checked (pw := 31) (by simp [pow2W]) (.sqr a) (fun h => ha h)) fun rows hr => ?_
  exact low2AssertLow_checked (rows ++ [notWord (truncPow2 (by simp [pow2W]) x3.p2)]) _ _
    (fun h x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · exact hr h x hx
      · exact affine_notWord (affine_truncPow2 (by simp [pow2W]) (hx3 h).1))
    (fun h => affine_truncPow2 (by simp [pow2W]) (hd2 h).1)
    (fun h => affine_truncPow2 (by simp [pow2W]) (hk h).1)

theorem retainedSquareLow2_safe {n : ℕ} (a d2 x3 k : RnsVal)
    (ha : RnsReads n a) (hd2 : RnsReads n d2) (hx3 : RnsReads n x3) (hk : RnsReads n k) :
    Safe n (retainedSquareLow2 a d2 x3 k) (fun _ _ => True) := by
  unfold retainedSquareLow2
  refine Safe.bind (quadPow2RowsP2_safe (pw := 31) (by simp [pow2W]) (.sqr a) ha) fun m hm rows hr => ?_
  exact low2AssertLow_safe (rows ++ [notWord (truncPow2 (by simp [pow2W]) x3.p2)]) _ _
    (fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl
      · exact hr x hx
      · exact reads_notWord (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm hx3).1))
    (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm hd2).1)
    (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm hk).1)

private theorem low2_qneg_digits : (nafDigitsAux 31 0 (negModConst .pow2 31 q)).1 = [(0, true), (28, false)] := by decide

private theorem low2_qneg_rows (k : Word 31) : nafPow2Rows (negModConst .pow2 31 q) k = [notWord k, shlTruncWord 28 k] := by
  simp [nafPow2Rows, low2_qneg_digits, nafPow2Row, shlTruncWord]

private theorem low2_qneg_bias : nafPow2Bias 31 (negModConst .pow2 31 q) = -1 := by
  simp [nafPow2Bias, low2_qneg_digits]

private theorem low2_bias_div : (2^31 : ℤ) ∣ (4 * (q : ℤ) - 4 + 2^30) := by
  norm_num [Specs.BabyJubJub.q]

private theorem low2_forall2_map_left_sk {α β γ : Type} {f : α → β} {R : β → γ → Prop} {xs : List α} {ys : List γ}
    (h : List.Forall₂ (fun x y => R (f x) y) xs ys) : List.Forall₂ R (xs.map f) ys := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

private theorem low2_pow2_congr (env : Environment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    {qrows : List (Word pw)} {pos neg : List RnsVal} {k : RnsVal}
    {qConst : ℕ} {cBias vq vk : ℤ} {vpos vneg : List ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)])
    (hp : List.Forall₂ (RnsRepresentsSkip 31 env) pos vpos)
    (hn : List.Forall₂ (RnsRepresentsSkip 31 env) neg vneg)
    (hk : RnsRepresentsSkip 31 env k vk) :
    listWordSum env (qrows ++ pos.map (fun x => truncPow2 hle x.p2) ++
        neg.map (fun x => notWord (truncPow2 hle x.p2)) ++
        nafPow2Rows (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)) -
      (nafPow2Bias pw (negModConst .pow2 pw qConst) - (neg.length : ℤ) - cBias) ≡
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .pow2 pw : ℤ)] := by
  simp only [listWordSum_append]
  have hpos := listWordSum_pos_mod .pow2 env (pos.map (fun x => truncPow2 hle x.p2)) vpos
    (low2_forall2_map_left_sk (hp.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  have hneg_map : neg.map (fun x => notWord (truncPow2 hle x.p2)) =
      (neg.map (fun x => truncPow2 hle x.p2)).map notWord := by rw [List.map_map]; rfl
  have hneg := listWordSum_map_notWord_pow2 env (neg.map (fun x => truncPow2 hle x.p2)) vneg
    (low2_forall2_map_left_sk (hn.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  rw [← hneg_map, List.length_map] at hneg
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)).trans
    ((negModConst_mod .pow2 hpw qConst).mul (wordVal_truncPow2_mod env hle _ hk.1))
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right (-(neg.length : ℤ) - cBias)
  convert h1 using 1 <;> ring

private theorem low2_congr_sk (env : Environment K) {rows : List (Word 31)} {d2 x3 k : RnsVal}
    {va vd2 vx3 vk : ℤ} (hrows : listWordSum env rows ≡ va * va [ZMOD (modVal .pow2 31 : ℤ)])
    (hd2 : RnsRepresentsSkip 31 env d2 vd2) (hx3 : RnsRepresentsSkip 31 env x3 vx3) (hk : RnsRepresentsSkip 31 env k vk) :
    listWordSum env (rows ++ [notWord (truncPow2 (by simp [pow2W]) x3.p2),
      notWord (truncPow2 (by simp [pow2W]) d2.p2),
      notWord (truncPow2 (by simp [pow2W]) k.p2), shlTruncWord 28 (truncPow2 (by simp [pow2W]) k.p2)]) + 3 + (4 * (q : ℤ)) ≡
    va * va - (vd2 + vx3) - (q : ℤ) * vk + (4 * (q : ℤ)) [ZMOD (2^31 : ℤ)] := by
  have h := low2_pow2_congr env (pw := 31) (by decide) (by simp [pow2W])
    (qConst := q) (cBias := 4 * (q : ℤ)) hrows (pos := []) (neg := [x3, d2])
    (vpos := []) (vneg := [vx3, vd2]) List.Forall₂.nil
    (List.Forall₂.cons hx3 (List.Forall₂.cons hd2 List.Forall₂.nil)) hk
  simp only [List.map_nil, List.map_cons, List.map_singleton, List.length_cons, List.length_nil,
    List.sum_nil, List.sum_cons, Nat.cast_one, low2_qneg_rows, low2_qneg_bias, modVal] at h
  simp only [List.append_nil, ← List.append_assoc, List.cons_append, List.nil_append] at h
  rw [List.append_assoc] at h
  simp only [List.cons_append, List.nil_append] at h
  simp only [listWordSum_append, listWordSum, add_zero] at h ⊢
  convert h using 1 <;> ring

theorem retainedSquareLow2_sound_skip (env : Environment K) (a d2 x3 k : RnsVal) (va vd2 vx3 vk : ℤ)
    (ha : RnsRepresentsSkip 31 env a va)
    (hd2 : RnsRepresentsSkip 31 env d2 vd2) (hx3 : RnsRepresentsSkip 31 env x3 vx3)
    (hk : RnsRepresentsSkip 31 env k vk) :
    soundJudge env (retainedSquareLow2 a d2 x3 k)
      (fun _ => (2^31 : ℤ) ∣ va * va - (vd2 + vx3) - (q : ℤ) * vk + (4 * (q : ℤ))) := by
  unfold retainedSquareLow2
  have hq : soundJudge env (quadPow2RowsP2 (pw := 31) (by simp [pow2W]) (.sqr a))
      (fun rs => listWordSum env rs ≡ va * va [ZMOD (modVal .pow2 31 : ℤ)]) := by
    exact soundJudge.weaken (xorSqrPow2Rows_sound env _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env (by simp [pow2W]) a.p2 ha.1).mul
        (wordVal_truncPow2_mod env (by simp [pow2W]) a.p2 ha.1))
  refine soundJudge.bind hq fun rows hrows => ?_
  refine soundJudge.weaken (low2AssertLow_sound env (rows ++ [notWord (truncPow2 (by simp [pow2W]) x3.p2)]) _ _) fun _ hlow => ?_
  have hz := Int.modEq_zero_iff_dvd.mpr (dvd_add hlow low2_bias_div)
  have hc := low2_congr_sk env hrows hd2 hx3 hk
  have hz' : listWordSum env (rows ++ [notWord (truncPow2 (by simp [pow2W]) x3.p2),
    notWord (truncPow2 (by simp [pow2W]) d2.p2),
    notWord (truncPow2 (by simp [pow2W]) k.p2), shlTruncWord 28 (truncPow2 (by simp [pow2W]) k.p2)]) + 3 + (4 * (q : ℤ)) ≡ 0 [ZMOD (2^31 : ℤ)] := by
    convert hz using 1 <;> simp only [List.append_assoc, List.cons_append, List.nil_append] <;> ring
  simpa using Int.modEq_zero_iff_dvd.mp (hc.symm.trans hz')

theorem retainedSquareLow2_complete_skip (env : ProverEnvironment K) (a d2 x3 k : RnsVal) (va vd2 vx3 vk : ℤ)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va)
    (hd2 : RnsRepresentsSkip 31 env.toEnvironment d2 vd2) (hx3 : RnsRepresentsSkip 31 env.toEnvironment x3 vx3)
    (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - (vd2 + vx3) - (q : ℤ) * vk + (4 * (q : ℤ)) = 0) :
    completeJudge env (retainedSquareLow2 a d2 x3 k) (fun _ => True) := by
  unfold retainedSquareLow2
  have hq : completeJudge env (quadPow2RowsP2 (pw := 31) (by simp [pow2W]) (.sqr a))
      (fun rs => listWordSum env.toEnvironment rs ≡ va * va [ZMOD (modVal .pow2 31 : ℤ)]) := by
    exact completeJudge.weaken (xorSqrPow2Rows_complete env _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env.toEnvironment (by simp [pow2W]) a.p2 ha.1).mul
        (wordVal_truncPow2_mod env.toEnvironment (by simp [pow2W]) a.p2 ha.1))
  refine completeJudge.bind hq fun rows hrows => ?_
  refine low2AssertLow_complete env (rows ++ [notWord (truncPow2 (by simp [pow2W]) x3.p2)]) _ _ ?_
  have hc := low2_congr_sk env.toEnvironment hrows hd2 hx3 hk
  rw [hz] at hc
  have hdiv := Int.modEq_zero_iff_dvd.mp hc
  have h := dvd_sub hdiv low2_bias_div
  convert h using 1 <;> (try simp only [List.append_assoc, List.cons_append, List.nil_append]) <;> (try ring) <;> rfl

end GF2BatchTileTree.HighWindow
