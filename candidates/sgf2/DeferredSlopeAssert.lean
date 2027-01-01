import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.FermDoublePair
import Solution.BabyJubJubScalarMulGF2.LowWordTarget
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace Solution.BabyJubJubScalarMulGF2.DeferredSlopeAssert
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec LowWordTarget
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def assertion (a b d k : RnsVal) : Circuit K Unit := do
  let rows ← quadPow2RowsP2 (pw := 32) (by simp [pow2W]) (.mul a b)
  assertLow rows (truncPow2 (by simp [pow2W]) (shl1Trunc d.p2)) (truncPow2 (by simp [pow2W]) k.p2)
  FermDouble.pairs pairWs_pos a.pairs b.pairs d.pairs k.pairs q (4 * 2^254 * q : ℤ)
  FermDouble.ferms fermWs_pos a.ferms b.ferms d.ferms k.ferms q (4 * 2^254 * q : ℤ)

def cost : Count := ⟨quadPow2AndsP2 32 .mul, quadPow2AndsP2 32 .mul⟩ +
  ⟨quadPow2RowCountP2 32 .mul * 32, quadPow2RowCountP2 32 .mul * 32 + 32⟩ +
  FermDouble.pairsCost pairWs q (4 * 2^254 * q : ℤ) +
  FermDouble.fermsCost fermWs q (4 * 2^254 * q : ℤ)


private theorem assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

theorem assertion_cost (a b d k : RnsVal) : CostIs (assertion a b d k) cost := by
  unfold assertion
  refine costIs_eq (costIs_bind_pred
    (quadPow2RowsP2_cost (pw := 32) (by simp [pow2W]) (.mul a b))
    (quadPow2RowsP2_output_len (pw := 32) (by simp [pow2W]) (.mul a b)) fun rows hr =>
    CostIs.bind (costIs_eq (c₂ := ⟨quadPow2RowCountP2 32 .mul * 32, quadPow2RowCountP2 32 .mul * 32 + 32⟩)
      (assertLow_cost rows _ _) (by rw [hr]; rfl)) fun _ =>
    CostIs.bind (FermDouble.pairs_cost pairWs_pos _ _ _ _ q _) fun _ =>
    FermDouble.ferms_cost fermWs_pos _ _ _ _ q _) ?_
  simp only [cost, assoc, RnsQuad.kind, PairQuad.kind, FermQuad.kind, List.length_nil, List.length_cons]

def elabCount : ℕ := quadPow2AndsP2 32 .mul + quadPow2RowCountP2 32 .mul * 32 +
  FermDouble.pairsElab pairWs q (4 * 2^254 * q : ℤ) +
  FermDouble.fermsElab fermWs q

theorem assertion_elab (a b d k : RnsVal) : ElabSpec (assertion a b d k) elabCount := by
  unfold assertion
  refine ElabSpec.eq (elabSpec_bind_pred
    (quadPow2RowsP2_elab (pw := 32) (by simp [pow2W]) (.mul a b))
    (quadPow2RowsP2_output_len (pw := 32) (by simp [pow2W]) (.mul a b)) fun rows hr =>
    ElabSpec.bind (ElabSpec.eq (l₂ := quadPow2RowCountP2 32 .mul * 32)
      (assertLow_elab rows _ _) (by rw [hr]; rfl)) fun _ =>
    ElabSpec.bind (FermDouble.pairs_elab pairWs_pos _ _ _ _ q _) fun _ =>
    FermDouble.ferms_elab fermWs_pos _ _ _ _ q _) ?_
  simp only [elabCount, RnsQuad.kind, PairQuad.kind, FermQuad.kind, List.length_nil, List.length_cons, Nat.add_assoc]

theorem assertion_checked {aff : Prop} (a b d k : RnsVal)
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b)
    (hd : aff → RnsAffine d) (hk : aff → RnsAffine k) :
    Checked aff (assertion a b d k) (fun _ => True) := by
  unfold assertion
  refine Checked.bind (quadPow2RowsP2_checked (pw := 32) (by simp [pow2W]) (.mul a b)
    (fun h => ⟨ha h, hb h⟩)) fun rows hr => ?_
  refine Checked.bind (assertLow_checked rows _ _ hr
    (fun h => affine_truncPow2 (by simp [pow2W]) (affine_shl1Trunc (hd h).1))
    (fun h => affine_truncPow2 (by simp [pow2W]) (hk h).1)) fun _ _ => ?_
  refine Checked.bind (FermDouble.pairs_checked pairWs_pos _ _ _ _ q _
    (fun h => (ha h).2.1) (fun h => (hb h).2.1) (fun h => (hd h).2.1) (fun h => (hk h).2.1)) fun _ _ => ?_
  exact FermDouble.ferms_checked fermWs_pos _ _ _ _ q _
    (fun h => (ha h).2.2) (fun h => (hb h).2.2) (fun h => (hd h).2.2) (fun h => (hk h).2.2)

theorem assertion_safe {n : ℕ} (a b d k : RnsVal)
    (ha : RnsReads n a) (hb : RnsReads n b) (hd : RnsReads n d) (hk : RnsReads n k) :
    Safe n (assertion a b d k) (fun _ _ => True) := by
  unfold assertion
  refine Safe.bind (quadPow2RowsP2_safe (pw := 32) (by simp [pow2W]) (.mul a b) ⟨ha, hb⟩) fun m hm rows hr => ?_
  refine Safe.bind (assertLow_safe rows _ _ hr
    (reads_truncPow2 (by simp [pow2W]) (reads_shl1Trunc (rnsReads_mono hm hd).1))
    (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm hk).1)) fun _ hm2 _ _ => ?_
  have hm12 := le_trans hm hm2
  refine Safe.bind (FermDouble.pairs_safe pairWs_pos _ _ _ _ q _
    (pairReads_mono hm12 ha.2.1) (pairReads_mono hm12 hb.2.1)
    (pairReads_mono hm12 hd.2.1) (pairReads_mono hm12 hk.2.1)) fun _ hm3 _ _ => ?_
  have hm123 := le_trans hm12 hm3
  exact FermDouble.ferms_safe fermWs_pos _ _ _ _ q _
    (fermReads_mono hm123 ha.2.2) (fermReads_mono hm123 hb.2.2)
    (fermReads_mono hm123 hd.2.2) (fermReads_mono hm123 hk.2.2)

private theorem forall2_map_left {α β γ : Type} {f : α → β} {R : β → γ → Prop} {xs : List α} {ys : List γ}
    (h : List.Forall₂ (fun x y => R (f x) y) xs ys) : List.Forall₂ R (xs.map f) ys := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

private theorem pow2_congr (env : Environment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    {qrows : List (Word pw)} {pos neg : List RnsVal} {k : RnsVal}
    {qConst : ℕ} {cBias vq vk : ℤ} {vpos vneg : List ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)])
    (hp : List.Forall₂ (fun x v => (wordVal env x.p2 : ℤ) ≡ v [ZMOD (2 ^ pow2W : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env x.p2 : ℤ) ≡ v [ZMOD (2 ^ pow2W : ℤ)]) neg vneg)
    (hk : (wordVal env k.p2 : ℤ) ≡ vk [ZMOD (2 ^ pow2W : ℤ)]) :
    listWordSum env (qrows ++ pos.map (fun x => truncPow2 hle x.p2) ++
        neg.map (fun x => notWord (truncPow2 hle x.p2)) ++
        nafPow2Rows (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)) -
      (nafPow2Bias pw (negModConst .pow2 pw qConst) - (neg.length : ℤ) - cBias) ≡
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .pow2 pw : ℤ)] := by
  simp only [listWordSum_append]
  have trunc_reps {xs : List RnsVal} {vs : List ℤ}
      (hs : List.Forall₂ (fun x v => (wordVal env x.p2 : ℤ) ≡ v [ZMOD (2 ^ pow2W : ℤ)]) xs vs) :
      List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .pow2 pw : ℤ)])
        (xs.map (fun x => truncPow2 hle x.p2)) vs := by
    apply forall2_map_left (f := fun x : RnsVal => truncPow2 hle x.p2)
    induction hs with
    | nil => exact .nil
    | @cons x v xs vs h hs ih =>
      apply List.Forall₂.cons _ ih
      change (wordVal env (truncPow2 hle x.p2) : ℤ) ≡ v [ZMOD (2 ^ pw : ℤ)]
      exact wordVal_truncPow2_mod env hle x.p2 h
  have hpos := listWordSum_pos_mod .pow2 env (pos.map (fun x => truncPow2 hle x.p2)) vpos (trunc_reps hp)
  have hneg_map : neg.map (fun x => notWord (truncPow2 hle x.p2)) =
      (neg.map (fun x => truncPow2 hle x.p2)).map notWord := by rw [List.map_map]; rfl
  have hneg := listWordSum_map_notWord_pow2 env (neg.map (fun x => truncPow2 hle x.p2)) vneg (trunc_reps hn)
  rw [← hneg_map, List.length_map] at hneg
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)).trans
    ((negModConst_mod .pow2 hpw qConst).mul (wordVal_truncPow2_mod env hle _ hk))
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right (-(neg.length : ℤ) - cBias)
  convert h1 using 1 <;> ring




private theorem qneg_digits : (nafDigitsAux 32 0 (negModConst .pow2 32 q)).1 = [(0, true), (28, false)] := by decide

private theorem qneg_rows (k : Word 32) : nafPow2Rows (negModConst .pow2 32 q) k = [notWord k, shlTruncWord 28 k] := by
  simp [nafPow2Rows, qneg_digits, nafPow2Row, shlTruncWord]

private theorem qneg_bias : nafPow2Bias 32 (negModConst .pow2 32 q) = -1 := by
  simp [nafPow2Bias, qneg_digits]

private theorem bias_div : (2^32 : ℤ) ∣ (4 * 2^254 * q : ℤ) := by
  refine ⟨4 * 2^222 * q, ?_⟩
  norm_num [Specs.BabyJubJub.q]

private theorem low_congr (env : Environment K) {rows : List (Word 32)} {d k : RnsVal}
    {va vb vd vk : ℤ} (hrows : listWordSum env rows ≡ va * vb [ZMOD (modVal .pow2 32 : ℤ)])
    (hd : RnsRepresents env d vd) (hk : RnsRepresents env k vk) :
    listWordSum env (rows ++ [notWord (truncPow2 (by simp [pow2W]) (shl1Trunc d.p2)),
      notWord (truncPow2 (by simp [pow2W]) k.p2), shlTruncWord 28 (truncPow2 (by simp [pow2W]) k.p2)]) + 2 + (4 * 2^254 * q : ℤ) ≡
    va * vb - 2*vd - (q : ℤ) * vk + (4 * 2^254 * q : ℤ) [ZMOD (2^32 : ℤ)] := by
  let d2 : RnsVal := ⟨shl1Trunc d.p2, d.pairs, d.ferms⟩
  have hd2 : (wordVal env d2.p2 : ℤ) ≡ 2*vd [ZMOD (2 ^ pow2W : ℤ)] := by
    have h := wordVal_carryShift_mod .pow2 env (w := pow2W) (by simp [pow2W]) d.p2
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero, modVal] at h
    exact h.trans (hd.1.mul_left 2)
  have h := pow2_congr env (pw := 32) (by decide) (by simp [pow2W])
    (qConst := q) (cBias := 4 * 2^254 * q) hrows (pos := []) (neg := [d2])
    (vpos := []) (vneg := [2*vd]) List.Forall₂.nil (List.Forall₂.cons hd2 List.Forall₂.nil) hk.1
  simp only [List.map_nil, List.map_cons, List.map_singleton, List.length_cons, List.length_nil,
    List.sum_nil, List.sum_cons, Nat.cast_one, qneg_rows, qneg_bias, modVal] at h
  simp only [List.append_nil, ← List.append_assoc, List.cons_append, List.nil_append] at h
  rw [List.append_assoc] at h
  simp only [List.cons_append, List.nil_append] at h
  dsimp [d2] at h
  convert h using 1 <;> ring


theorem assertion_sound (env : Environment K) (a b d k : RnsVal) (va vb vd vk : ℤ)
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb)
    (hd : RnsRepresents env d vd) (hk : RnsRepresents env k vk)
    (habs : 2 * |va * vb - 2*vd - (q : ℤ) * vk + (4 * 2^254 * q : ℤ)| < (rnsLimitTrunc 32 : ℤ)) :
    soundJudge env (assertion a b d k) (fun _ => va * vb - 2*vd - (q : ℤ) * vk + (4 * 2^254 * q : ℤ) = 0) := by
  unfold assertion
  have hq : soundJudge env (quadPow2RowsP2 (pw := 32) (by simp [pow2W]) (.mul a b))
      (fun rs => listWordSum env rs ≡ va * vb [ZMOD (modVal .pow2 32 : ℤ)]) := by
    exact soundJudge.weaken (xorMulPow2Rows_sound env _ _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env (by simp [pow2W]) a.p2 ha.1).mul
        (wordVal_truncPow2_mod env (by simp [pow2W]) b.p2 hb.1))
  refine soundJudge.bind hq fun rows hrows => ?_
  refine soundJudge.bind (assertLow_sound env rows _ _) fun _ hlow => ?_
  refine soundJudge.bind (FermDouble.pairs_sound env pairWs_pos a.pairs b.pairs d.pairs k.pairs q _ va vb vd vk ha.2.1 hb.2.1 hd.2.1 hk.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (FermDouble.ferms_sound env fermWs_pos a.ferms b.ferms d.ferms k.ferms q _ va vb vd vk ha.2.2 hb.2.2 hd.2.2 hk.2.2) fun _ hferm => ?_
  apply rnsCRT_unique_trunc 32 _ habs
  intro m hmem
  simp only [rnsModListTrunc, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have hz := Int.modEq_zero_iff_dvd.mpr (dvd_add hlow bias_div)
    have hc := low_congr env hrows hd hk
    simpa using Int.modEq_zero_iff_dvd.mp (hc.symm.trans hz)
  · simpa using hpair m hmem
  · simpa using hferm m hmem

theorem assertion_complete (env : ProverEnvironment K) (a b d k : RnsVal) (va vb vd vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb)
    (hd : RnsRepresents env.toEnvironment d vd) (hk : RnsRepresents env.toEnvironment k vk)
    (hz : va * vb - 2*vd - (q : ℤ) * vk + (4 * 2^254 * q : ℤ) = 0) :
    completeJudge env (assertion a b d k) (fun _ => True) := by
  unfold assertion
  have hq : completeJudge env (quadPow2RowsP2 (pw := 32) (by simp [pow2W]) (.mul a b))
      (fun rs => listWordSum env.toEnvironment rs ≡ va * vb [ZMOD (modVal .pow2 32 : ℤ)]) := by
    exact completeJudge.weaken (xorMulPow2Rows_complete env _ _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env.toEnvironment (by simp [pow2W]) a.p2 ha.1).mul
        (wordVal_truncPow2_mod env.toEnvironment (by simp [pow2W]) b.p2 hb.1))
  refine completeJudge.bind hq fun rows hrows => ?_
  refine completeJudge.bind (assertLow_complete env rows _ _ ?_) fun _ _ => ?_
  · have hc := low_congr env.toEnvironment hrows hd hk
    rw [hz] at hc
    have hdiv := Int.modEq_zero_iff_dvd.mp hc
    have h := dvd_sub hdiv bias_div
    simpa using h
  refine completeJudge.bind (FermDouble.pairs_complete env pairWs_pos a.pairs b.pairs d.pairs k.pairs q _ va vb vd vk ha.2.1 hb.2.1 hd.2.1 hk.2.1 hz) fun _ _ => ?_
  exact FermDouble.ferms_complete env fermWs_pos a.ferms b.ferms d.ferms k.ferms q _ va vb vd vk ha.2.2 hb.2.2 hd.2.2 hk.2.2 hz

end Solution.BabyJubJubScalarMulGF2.DeferredSlopeAssert



