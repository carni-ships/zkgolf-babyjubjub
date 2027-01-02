import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec

/- UNELABORATED research draft. No circuit or top-level theorem is changed. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2P2Left30AssertionDraft

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec

/-- Only the left operand of the edX product gets this weaker property. -/
def Left30Represents (env : Environment K) (hle : 30 ≤ pow2W) (v : RnsVal) (x : ℤ) : Prop :=
  (wordVal env (truncPow2 hle v.p2) : ℤ) ≡ x [ZMOD (modVal .pow2 30 : ℤ)] ∧
  PairRepresents env v.pairs x ∧ FermRepresents env v.ferms x

/-- Existing full representation is sufficient, but not necessary. -/
theorem left30_of_full (env : Environment K) (hle : 30 ≤ pow2W)
    {v : RnsVal} {x : ℤ} (h : RnsRepresents env v x) :
    Left30Represents env hle v x := by
  refine ⟨?_, h.2.1, h.2.2⟩
  exact wordVal_truncPow2_mod env hle v.p2 h.1

/-- Product pow2 rows only: this is not the CRT assertion soundness theorem. -/
theorem left30_mul_rows_sound (env : Environment K) (hle : 30 ≤ pow2W)
    (a b : RnsVal) (va vb : ℤ)
    (ha : Left30Represents env hle a va) (hb : RnsRepresents env b vb) :
    soundJudge env (quadPow2RowsP2 hle (.mul a b)) (fun rows =>
      listWordSum env rows ≡ va * vb [ZMOD (modVal .pow2 30 : ℤ)]) := by
  exact soundJudge.weaken (xorMulPow2Rows_sound env _ _) fun _ ⟨_, h⟩ =>
    h.trans (ha.1.mul (wordVal_truncPow2_mod env hle b.p2 hb.1))

/-- Honest row generation with the identical one-sided assumptions. -/
theorem left30_mul_rows_complete (env : ProverEnvironment K) (hle : 30 ≤ pow2W)
    (a b : RnsVal) (va vb : ℤ)
    (ha : Left30Represents env.toEnvironment hle a va)
    (hb : RnsRepresents env.toEnvironment b vb) :
    completeJudge env (quadPow2RowsP2 hle (.mul a b)) (fun rows =>
      listWordSum env.toEnvironment rows ≡ va * vb [ZMOD (modVal .pow2 30 : ℤ)]) := by
  exact completeJudge.weaken (xorMulPow2Rows_complete env _ _) fun _ ⟨_, h⟩ =>
    h.trans (ha.1.mul (wordVal_truncPow2_mod env.toEnvironment hle b.p2 hb.1))

private theorem forall2_map_left_draft {α β γ : Type} {f : α → β} {R : β → γ → Prop}
    {xs : List α} {ys : List γ}
    (h : List.Forall₂ (fun x y => R (f x) y) xs ys) : List.Forall₂ R (xs.map f) ys := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

/-- Local reproduction of the release's private truncated linear congruence. -/
private theorem pow2_quad_lin_congr_trunc_draft (env : Environment K) {pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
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
    (forall2_map_left_draft (hp.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  have hneg_map : neg.map (fun x => notWord (truncPow2 hle x.p2)) =
      (neg.map (fun x => truncPow2 hle x.p2)).map notWord := by rw [List.map_map]; rfl
  have hneg := listWordSum_map_notWord_pow2 env (neg.map (fun x => truncPow2 hle x.p2)) vneg
    (forall2_map_left_draft (hn.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  rw [← hneg_map, List.length_map] at hneg
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)).trans
    ((negModConst_mod .pow2 hpw qConst).mul (wordVal_truncPow2_mod env hle _ hk.1))
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right (-(neg.length : ℤ) - cBias)
  convert h1 using 1 <;> ring

/-- Unelaborated soundness draft for the unchanged multiplication assertion. -/
theorem left30_assert_sound (env : Environment K) (hpw : 1 ≤ 30) (hle : 30 ≤ pow2W)
    (a b : RnsVal) (pos neg : List RnsVal) (k : RnsVal)
    (qConst : ℕ) (cBias va vb vk : ℤ) (vpos vneg : List ℤ)
    (ha : Left30Represents env hle a va) (hb : RnsRepresents env b vb)
    (hp : List.Forall₂ (RnsRepresents env) pos vpos)
    (hn : List.Forall₂ (RnsRepresents env) neg vneg)
    (hk : RnsRepresents env k vk)
    (habs : 2 * |va * vb + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias| <
      (rnsLimitTrunc 30 : ℤ)) :
    soundJudge env (rnsAssertQuadLinZeroP2 hpw hle (.mul a b) pos neg k qConst cBias)
      (fun _ => va * vb + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0) := by
  refine soundJudge.bind (left30_mul_rows_sound env hle a b va vb ha hb) fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env hpw _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairQuadLinZero_sound env pairWs_pos (RnsQuad.mul a b).toPair _ _ _ qConst cBias (va * vb) vk vpos vneg
    ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
    (forall2_map_left_draft (hp.imp fun {_ _} h => h.2.1))
    (forall2_map_left_draft (hn.imp fun {_ _} h => h.2.1)) hk.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos (RnsQuad.mul a b).toFerm _ _ _ qConst cBias (va * vb) vk vpos vneg
    ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
    (forall2_map_left_draft (hp.imp fun {_ _} h => h.2.2))
    (forall2_map_left_draft (hn.imp fun {_ _} h => h.2.2)) hk.2.2) fun _ hferm => ?_
  apply rnsCRT_unique_trunc 30 _ habs
  intro m hmem
  simp only [rnsModListTrunc, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp ((pow2_quad_lin_congr_trunc_draft env hpw hle hqr hp hn hk).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · exact hferm m hmem

/-- Unelaborated honest-completeness draft for the same unchanged assertion. -/
theorem left30_assert_complete (env : ProverEnvironment K) (hpw : 1 ≤ 30) (hle : 30 ≤ pow2W)
    (a b : RnsVal) (pos neg : List RnsVal) (k : RnsVal)
    (qConst : ℕ) (cBias va vb vk : ℤ) (vpos vneg : List ℤ)
    (ha : Left30Represents env.toEnvironment hle a va) (hb : RnsRepresents env.toEnvironment b vb)
    (hp : List.Forall₂ (RnsRepresents env.toEnvironment) pos vpos)
    (hn : List.Forall₂ (RnsRepresents env.toEnvironment) neg vneg)
    (hk : RnsRepresents env.toEnvironment k vk)
    (hzero : va * vb + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (rnsAssertQuadLinZeroP2 hpw hle (.mul a b) pos neg k qConst cBias) (fun _ => True) := by
  let E := env.toEnvironment
  refine completeJudge.bind (left30_mul_rows_complete env hle a b va vb ha hb) fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env hpw _ _ (by
    have hcon := pow2_quad_lin_congr_trunc_draft E hpw hle (qConst := qConst) (cBias := cBias) hqr hp hn hk
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairQuadLinZero_complete env pairWs_pos (RnsQuad.mul a b).toPair _ _ _ qConst cBias (va * vb) vk vpos vneg
    ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
    (forall2_map_left_draft (hp.imp fun {_ _} h => h.2.1))
    (forall2_map_left_draft (hn.imp fun {_ _} h => h.2.1)) hk.2.1 hzero) fun _ _ => ?_
  exact assertFermVecQuadLinZero_complete env fermWs_pos (RnsQuad.mul a b).toFerm _ _ _ qConst cBias (va * vb) vk vpos vneg
    ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
    (forall2_map_left_draft (hp.imp fun {_ _} h => h.2.2))
    (forall2_map_left_draft (hn.imp fun {_ _} h => h.2.2)) hk.2.2 hzero

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2P2Left30AssertionDraft
