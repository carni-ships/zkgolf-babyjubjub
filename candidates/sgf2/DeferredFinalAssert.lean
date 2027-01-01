import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Solution.BabyJubJubScalarMulGF2.LowWordThree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

namespace Solution.BabyJubJubScalarMulGF2.DeferredFinalAssert
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec LowWordThree
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def assertion (a b d e k : RnsVal) : Circuit K Unit := do
  let rows ← quadPow2RowsP2 (pw := 31) (by simp [pow2W]) (.mul a b)
  assertLow (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2)]) (truncPow2 (by simp [pow2W]) d.p2) (truncPow2 (by simp [pow2W]) k.p2)
  assertPairQuadLinZero pairWs_pos (.mul a.pairs b.pairs) [] [d.pairs, e.pairs] k.pairs q (2 * 2^254 * q : ℤ)
  assertFermVecQuadLinZero fermWs_pos (.mul a.ferms b.ferms) [] [d.ferms, e.ferms] k.ferms q (2 * 2^254 * q : ℤ)

def cost : Count := ⟨quadPow2AndsP2 31 .mul, quadPow2AndsP2 31 .mul⟩ +
  ⟨(quadPow2RowCountP2 31 .mul + 1) * 31, (quadPow2RowCountP2 31 .mul + 1) * 31 + 31⟩ +
  assertPairQuadLinZeroCost pairWs .mul 0 2 q (2 * 2^254 * q : ℤ) +
  assertFermVecQuadLinZeroCost fermWs .mul 0 2 q (2 * 2^254 * q : ℤ)


private theorem assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

theorem assertion_cost (a b d e k : RnsVal) : CostIs (assertion a b d e k) cost := by
  unfold assertion
  refine costIs_eq (costIs_bind_pred
    (quadPow2RowsP2_cost (pw := 31) (by simp [pow2W]) (.mul a b))
    (quadPow2RowsP2_output_len (pw := 31) (by simp [pow2W]) (.mul a b)) fun rows hr =>
    CostIs.bind (costIs_eq (c₂ := ⟨(quadPow2RowCountP2 31 .mul + 1) * 31, (quadPow2RowCountP2 31 .mul + 1) * 31 + 31⟩)
      (assertLow_cost (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2)]) _ _) (by simp only [List.length_append, List.length_cons, List.length_nil, hr]; rfl)) fun _ =>
    CostIs.bind (assertPairQuadLinZero_cost pairWs_pos _ _ _ _ q _) fun _ =>
    assertFermVecQuadLinZero_cost fermWs_pos _ _ _ _ q _) ?_
  simp only [cost, assoc, RnsQuad.kind, PairQuad.kind, FermQuad.kind, List.length_nil, List.length_cons]

def elabCount : ℕ := quadPow2AndsP2 31 .mul + ((quadPow2RowCountP2 31 .mul + 1) * 31 +
  (assertPairQuadLinZeroElab pairWs .mul 0 2 q (2 * 2^254 * q : ℤ) +
   assertFermVecQuadLinZeroElab fermWs .mul 0 2 q (2 * 2^254 * q : ℤ)))

theorem assertion_elab (a b d e k : RnsVal) : ElabSpec (assertion a b d e k) elabCount := by
  unfold assertion elabCount
  refine elabSpec_bind_pred
    (quadPow2RowsP2_elab (pw := 31) (by simp [pow2W]) (.mul a b))
    (quadPow2RowsP2_output_len (pw := 31) (by simp [pow2W]) (.mul a b)) ?_
  intro rows hr
  refine ElabSpec.bind (ElabSpec.eq (l₂ := (quadPow2RowCountP2 31 .mul + 1) * 31)
    (assertLow_elab (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2)]) _ _) (by simp only [List.length_append, List.length_cons, List.length_nil, hr]; rfl)) ?_
  intro _
  exact ElabSpec.bind (assertPairQuadLinZero_elab pairWs_pos _ _ _ _ q _) fun _ =>
    assertFermVecQuadLinZero_elab fermWs_pos _ _ _ _ q _

theorem assertion_checked {aff : Prop} (a b d e k : RnsVal)
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b)
    (hd : aff → RnsAffine d) (he : aff → RnsAffine e) (hk : aff → RnsAffine k) :
    Checked aff (assertion a b d e k) (fun _ => True) := by
  unfold assertion
  refine Checked.bind (quadPow2RowsP2_checked (pw := 31) (by simp [pow2W]) (.mul a b)
    (fun h => ⟨ha h, hb h⟩)) fun rows hr => ?_
  refine Checked.bind (assertLow_checked (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2)]) _ _
    (fun h x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hr h x hx
      · exact affine_notWord (affine_truncPow2 (by simp [pow2W]) (he h).1))
    (fun h => affine_truncPow2 (by simp [pow2W]) (hd h).1)
    (fun h => affine_truncPow2 (by simp [pow2W]) (hk h).1)) fun _ _ => ?_
  refine Checked.bind (assertPairQuadLinZero_checked pairWs_pos _ _ _ _ q _
    (fun h => ⟨(ha h).2.1, (hb h).2.1⟩)
    (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact (hd h).2.1; exact (he h).2.1)
    (fun h => (hk h).2.1)) fun _ _ => ?_
  exact assertFermVecQuadLinZero_checked fermWs_pos _ _ _ _ q _
    (fun h => ⟨(ha h).2.2, (hb h).2.2⟩)
    (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact (hd h).2.2; exact (he h).2.2)
    (fun h => (hk h).2.2)

theorem assertion_safe {n : ℕ} (a b d e k : RnsVal)
    (ha : RnsReads n a) (hb : RnsReads n b) (hd : RnsReads n d) (he : RnsReads n e) (hk : RnsReads n k) :
    Safe n (assertion a b d e k) (fun _ _ => True) := by
  unfold assertion
  refine Safe.bind (quadPow2RowsP2_safe (pw := 31) (by simp [pow2W]) (.mul a b) ⟨ha, hb⟩) fun m hm rows hr => ?_
  refine Safe.bind (assertLow_safe (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2)]) _ _
    (fun x hx => by
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hr x hx
      · exact reads_notWord (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm he).1))
    (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm hd).1)
    (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm hk).1)) fun _ hm2 _ _ => ?_
  have hm12 := le_trans hm hm2
  refine Safe.bind (assertPairQuadLinZero_safe pairWs_pos _ _ _ _ q _
    ⟨pairReads_mono hm12 ha.2.1, pairReads_mono hm12 hb.2.1⟩
    (fun _ hx => by simp at hx)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact pairReads_mono hm12 hd.2.1 | exact pairReads_mono hm12 he.2.1)
    (pairReads_mono hm12 hk.2.1)) fun _ hm3 _ _ => ?_
  have hm123 := le_trans hm12 hm3
  exact assertFermVecQuadLinZero_safe fermWs_pos _ _ _ _ q _
    ⟨fermReads_mono hm123 ha.2.2, fermReads_mono hm123 hb.2.2⟩
    (fun _ hx => by simp at hx)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact fermReads_mono hm123 hd.2.2 | exact fermReads_mono hm123 he.2.2)
    (fermReads_mono hm123 hk.2.2)

private theorem forall2_map_left {α β γ : Type} {f : α → β} {R : β → γ → Prop} {xs : List α} {ys : List γ}
    (h : List.Forall₂ (fun x y => R (f x) y) xs ys) : List.Forall₂ R (xs.map f) ys := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

private theorem pow2_congr (env : Environment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    {qrows : List (Word pw)} {pos neg : List RnsVal} {k : RnsVal}
    {qConst : ℕ} {cBias vq vk : ℤ} {vpos vneg : List ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)])
    (hp : List.Forall₂ (RnsRepresents env) pos vpos)
    (hn : List.Forall₂ (RnsRepresents env) neg vneg)
    (hk : RnsRepresents env k vk) :
    listWordSum env (qrows ++ pos.map (fun x => truncPow2 hle x.p2) ++
        neg.map (fun x => notWord (truncPow2 hle x.p2)) ++
        nafPow2Rows (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)) -
      (nafPow2Bias pw (negModConst .pow2 pw qConst) - (neg.length : ℤ) - cBias) ≡
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .pow2 pw : ℤ)] := by
  simp only [listWordSum_append]
  have hpos := listWordSum_pos_mod .pow2 env (pos.map (fun x => truncPow2 hle x.p2)) vpos
    (forall2_map_left (hp.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  have hneg_map : neg.map (fun x => notWord (truncPow2 hle x.p2)) =
      (neg.map (fun x => truncPow2 hle x.p2)).map notWord := by rw [List.map_map]; rfl
  have hneg := listWordSum_map_notWord_pow2 env (neg.map (fun x => truncPow2 hle x.p2)) vneg
    (forall2_map_left (hn.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  rw [← hneg_map, List.length_map] at hneg
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)).trans
    ((negModConst_mod .pow2 hpw qConst).mul (wordVal_truncPow2_mod env hle _ hk.1))
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right (-(neg.length : ℤ) - cBias)
  convert h1 using 1 <;> ring


private theorem qneg_digits : (nafDigitsAux 31 0 (negModConst .pow2 31 q)).1 = [(0, true), (28, false)] := by decide

private theorem qneg_rows (k : Word 31) : nafPow2Rows (negModConst .pow2 31 q) k = [notWord k, shlTruncWord 28 k] := by
  simp [nafPow2Rows, qneg_digits, nafPow2Row, shlTruncWord]

private theorem qneg_bias : nafPow2Bias 31 (negModConst .pow2 31 q) = -1 := by
  simp [nafPow2Bias, qneg_digits]

private theorem bias_div : (2^31 : ℤ) ∣ (2 * 2^254 * q : ℤ) := by
  norm_num [Specs.BabyJubJub.q]

private theorem low_congr (env : Environment K) {rows : List (Word 31)} {d e k : RnsVal}
    {va vb vd ve vk : ℤ} (hrows : listWordSum env rows ≡ va * vb [ZMOD (modVal .pow2 31 : ℤ)])
    (hd : RnsRepresents env d vd) (he : RnsRepresents env e ve) (hk : RnsRepresents env k vk) :
    listWordSum env (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2),
      notWord (truncPow2 (by simp [pow2W]) d.p2),
      notWord (truncPow2 (by simp [pow2W]) k.p2), shlTruncWord 28 (truncPow2 (by simp [pow2W]) k.p2)]) + 3 + (2 * 2^254 * q : ℤ) ≡
    va * vb - (vd + ve) - (q : ℤ) * vk + (2 * 2^254 * q : ℤ) [ZMOD (2^31 : ℤ)] := by
  have h := pow2_congr env (pw := 31) (by decide) (by simp [pow2W])
    (qConst := q) (cBias := 2 * 2^254 * q) hrows (pos := []) (neg := [d,e])
    (vpos := []) (vneg := [vd,ve]) List.Forall₂.nil (List.Forall₂.cons hd (List.Forall₂.cons he List.Forall₂.nil)) hk
  simp only [List.map_nil, List.map_cons, List.map_singleton, List.length_cons, List.length_nil,
    List.sum_nil, List.sum_cons, Nat.cast_one, qneg_rows, qneg_bias, modVal] at h
  simp only [List.append_nil, ← List.append_assoc, List.cons_append, List.nil_append] at h
  rw [List.append_assoc] at h
  simp only [List.cons_append, List.nil_append] at h
  simp only [listWordSum_append, listWordSum, add_zero] at h ⊢
  convert h using 1 <;> ring

theorem assertion_sound (env : Environment K) (a b d e k : RnsVal) (va vb vd ve vk : ℤ)
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb)
    (hd : RnsRepresents env d vd) (he : RnsRepresents env e ve) (hk : RnsRepresents env k vk)
    (habs : 2 * |va * vb - (vd + ve) - (q : ℤ) * vk + (2 * 2^254 * q : ℤ)| < (rnsLimitTrunc 31 : ℤ)) :
    soundJudge env (assertion a b d e k) (fun _ => va * vb - (vd + ve) - (q : ℤ) * vk + (2 * 2^254 * q : ℤ) = 0) := by
  unfold assertion
  have hq : soundJudge env (quadPow2RowsP2 (pw := 31) (by simp [pow2W]) (.mul a b))
      (fun rs => listWordSum env rs ≡ va * vb [ZMOD (modVal .pow2 31 : ℤ)]) := by
    exact soundJudge.weaken (xorMulPow2Rows_sound env _ _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env (by simp [pow2W]) a.p2 ha.1).mul
        (wordVal_truncPow2_mod env (by simp [pow2W]) b.p2 hb.1))
  refine soundJudge.bind hq fun rows hrows => ?_
  refine soundJudge.bind (assertLow_sound env (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2)]) _ _) fun _ hlow => ?_
  refine soundJudge.bind (assertPairQuadLinZero_sound env pairWs_pos (.mul a.pairs b.pairs) [] [d.pairs, e.pairs] k.pairs q _ (va*vb) vk [] [vd,ve]
    ⟨va, vb, ha.2.1, hb.2.1, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hd.2.1 (List.Forall₂.cons he.2.1 List.Forall₂.nil)) hk.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos (.mul a.ferms b.ferms) [] [d.ferms, e.ferms] k.ferms q _ (va*vb) vk [] [vd,ve]
    ⟨va, vb, ha.2.2, hb.2.2, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hd.2.2 (List.Forall₂.cons he.2.2 List.Forall₂.nil)) hk.2.2) fun _ hferm => ?_
  apply rnsCRT_unique_trunc 31 _ habs
  intro m hmem
  simp only [rnsModListTrunc, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have hz := Int.modEq_zero_iff_dvd.mpr (dvd_add hlow bias_div)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hz
    have hc := low_congr env hrows hd he hk
    simpa using Int.modEq_zero_iff_dvd.mp (hc.symm.trans hz)
  · simpa using hpair m hmem
  · simpa using hferm m hmem

theorem assertion_complete (env : ProverEnvironment K) (a b d e k : RnsVal) (va vb vd ve vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb)
    (hd : RnsRepresents env.toEnvironment d vd) (he : RnsRepresents env.toEnvironment e ve) (hk : RnsRepresents env.toEnvironment k vk)
    (hz : va * vb - (vd + ve) - (q : ℤ) * vk + (2 * 2^254 * q : ℤ) = 0) :
    completeJudge env (assertion a b d e k) (fun _ => True) := by
  unfold assertion
  have hq : completeJudge env (quadPow2RowsP2 (pw := 31) (by simp [pow2W]) (.mul a b))
      (fun rs => listWordSum env.toEnvironment rs ≡ va * vb [ZMOD (modVal .pow2 31 : ℤ)]) := by
    exact completeJudge.weaken (xorMulPow2Rows_complete env _ _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env.toEnvironment (by simp [pow2W]) a.p2 ha.1).mul
        (wordVal_truncPow2_mod env.toEnvironment (by simp [pow2W]) b.p2 hb.1))
  refine completeJudge.bind hq fun rows hrows => ?_
  refine completeJudge.bind (assertLow_complete env (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2)]) _ _ ?_) fun _ _ => ?_
  · have hc := low_congr env.toEnvironment hrows hd he hk
    rw [hz] at hc
    have hdiv := Int.modEq_zero_iff_dvd.mp hc
    have h := dvd_sub hdiv bias_div
    simpa only [List.append_assoc, List.cons_append, List.nil_append, add_sub_cancel_right] using h
  refine completeJudge.bind (assertPairQuadLinZero_complete env pairWs_pos (.mul a.pairs b.pairs) [] [d.pairs, e.pairs] k.pairs q _ (va*vb) vk [] [vd,ve]
    ⟨va, vb, ha.2.1, hb.2.1, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hd.2.1 (List.Forall₂.cons he.2.1 List.Forall₂.nil)) hk.2.1 (by simpa using hz)) fun _ _ => ?_
  exact assertFermVecQuadLinZero_complete env fermWs_pos (.mul a.ferms b.ferms) [] [d.ferms, e.ferms] k.ferms q _ (va*vb) vk [] [vd,ve]
    ⟨va, vb, ha.2.2, hb.2.2, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hd.2.2 (List.Forall₂.cons he.2.2 List.Forall₂.nil)) hk.2.2 (by simpa using hz)


end Solution.BabyJubJubScalarMulGF2.DeferredFinalAssert


