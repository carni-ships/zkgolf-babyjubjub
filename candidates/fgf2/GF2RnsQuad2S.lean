import Solution.BabyJubJubScalarMulFixedBaseGF2.SlotCheck

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsQuad2S

open Challenge.F2Bits Challenge.CostR1CS
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec

private theorem cadd_assoc' (a b c : Count) : a + (b + c) = (a + b) + c := by
  cases a; cases b; cases c
  change Count.mk (_ + (_ + _)) (_ + (_ + _)) = Count.mk ((_ + _) + _) ((_ + _) + _)
  simp only [Nat.add_assoc]

private theorem cmk_add' (a b : ℕ) :
    (⟨a, a⟩ : Count) + (⟨b, b⟩ : Count) = (⟨a + b, a + b⟩ : Count) := rfl

/-! ## Mersenne two-product check (`assertScaled` + `mulMersRowsNoBias` + `mulMersRowsOpt`) -/

def assertMersQuadLinZero2S {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 : Word w) (n1 n2 k : Word w) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let q1 ← mulMersRowsOpt a1 b1
  let q2 ← mulMersRowsNoBias a2 b2
  assertScaled hw (negModConst .mers w qConst) k (q1 ++ q2 ++ [notWord n1, notWord n2]) (-mulMersBiasOpt w - cBias)

def assertMersQuadLinZero2SCost (w : ℕ) (qConst : ℕ) (cBias : ℤ) : Count :=
  let nRows := 2 * mulMersRowCountOpt w + 2
  ⟨mulMersAndsOpt w + mulMersAndsNoBias w, mulMersAndsOpt w + mulMersAndsNoBias w⟩ +
    assertScaledCost w (negModConst .mers w qConst) nRows (-mulMersBiasOpt w - cBias)

def assertMersQuadLinZero2SElab (w : ℕ) (qConst : ℕ) (cBias : ℤ) : ℕ :=
  let nRows := 2 * mulMersRowCountOpt w + 2
  mulMersAndsOpt w + mulMersAndsNoBias w +
    assertScaledElab w (negModConst .mers w qConst) nRows (-mulMersBiasOpt w - cBias)

theorem assertMersQuadLinZero2S_cost {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word w) (qConst : ℕ) (cBias : ℤ) :
    CostIs (assertMersQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias)
      (assertMersQuadLinZero2SCost w qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (mulMersRowsOpt_cost a1 b1) (mulMersRowsOpt_output_len a1 b1) fun q1 hq1 =>
     costIs_bind_pred (mulMersRowsNoBias_cost a2 b2) (mulMersRowsNoBias_output_len a2 b2) fun q2 hq2 =>
     costIs_eq (assertScaled_cost hw _ k _ _)
       (by simp only [List.length_append, List.length_cons, List.length_nil, hq1, hq2]
           rw [show mulMersRowCountOpt w + mulMersRowCountOpt w + (0 + 1 + 1) = 2 * mulMersRowCountOpt w + 2 by omega]))
    (by dsimp [assertMersQuadLinZero2SCost]; rw [cadd_assoc', cmk_add'])

theorem assertMersQuadLinZero2S_elab {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word w) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (assertMersQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias)
      (assertMersQuadLinZero2SElab w qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (mulMersRowsOpt_elab a1 b1) (mulMersRowsOpt_output_len a1 b1) fun q1 hq1 =>
     elabSpec_bind_pred (mulMersRowsNoBias_elab a2 b2) (mulMersRowsNoBias_output_len a2 b2) fun q2 hq2 =>
     ElabSpec.eq (assertScaled_elab hw _ k _ _)
       (by simp only [List.length_append, List.length_cons, List.length_nil, hq1, hq2]
           rw [show mulMersRowCountOpt w + mulMersRowCountOpt w + (0 + 1 + 1) = 2 * mulMersRowCountOpt w + 2 by omega]))
    (by dsimp [assertMersQuadLinZero2SElab]; omega)

theorem assertMersQuadLinZero2S_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word w) (qConst : ℕ) (cBias : ℤ)
    (ha1 : aff → GF2Core.AffineW a1) (hb1 : aff → GF2Core.AffineW b1)
    (ha2 : aff → GF2Core.AffineW a2) (hb2 : aff → GF2Core.AffineW b2)
    (hn1 : aff → GF2Core.AffineW n1) (hn2 : aff → GF2Core.AffineW n2) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertMersQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True) :=
  Checked.bind (mulMersRowsOpt_checked a1 b1 ha1 hb1) fun q1 hq1 =>
  Checked.bind (mulMersRowsNoBias_checked a2 b2 ha2 hb2) fun q2 hq2 =>
  assertScaled_checked hw _ k _ _ hk fun h x hx => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | (rfl | rfl)
    · exact (hq1 h).2 x hx
    · exact (hq2 h).2 x hx
    · exact affine_notWord (hn1 h)
    · exact affine_notWord (hn2 h)

theorem assertMersQuadLinZero2S_safe {n w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word w) (qConst : ℕ) (cBias : ℤ)
    (ha1 : ReadsW n a1) (hb1 : ReadsW n b1) (ha2 : ReadsW n a2) (hb2 : ReadsW n b2)
    (hn1 : ReadsW n n1) (hn2 : ReadsW n n2) (hk : ReadsW n k) :
    Safe n (assertMersQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ _ => True) :=
  Safe.bind (mulMersRowsOpt_safe a1 b1 ha1 hb1) fun _ hm1 q1 hq1 =>
  Safe.bind (mulMersRowsNoBias_safe a2 b2 (ha2.mono hm1) (hb2.mono hm1)) fun _ hm2 q2 hq2 =>
  assertScaled_safe hw _ k _ _ (hk.mono (le_trans hm1 hm2)) fun x hx => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | (rfl | rfl)
    · exact fun i hi => (hq1.2 x hx i hi).mono hm2
    · exact hq2.2 x hx
    · exact reads_notWord (hn1.mono (le_trans hm1 hm2))
    · exact reads_notWord (hn2.mono (le_trans hm1 hm2))

private theorem mers_quad2S_congr (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {q1 q2 : List (Word w)} {n1 n2 k : Word w} {qConst : ℕ} {cBias v1 v2 vn1 vn2 vk : ℤ}
    (hq1 : listWordSum env q1 + mulMersBiasOpt w ≡ v1 [ZMOD (modVal .mers w : ℤ)])
    (hq2 : listWordSum env q2 ≡ v2 [ZMOD (modVal .mers w : ℤ)])
    (hn1 : (wordVal env n1 : ℤ) ≡ vn1 [ZMOD (modVal .mers w : ℤ)])
    (hn2 : (wordVal env n2 : ℤ) ≡ vn2 [ZMOD (modVal .mers w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env (q1 ++ q2 ++ [notWord n1, notWord n2] ++ nafMersRows (negModConst .mers w qConst) k) -
      (-mulMersBiasOpt w - cBias) ≡
      v1 + v2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias [ZMOD (modVal .mers w : ℤ)] := by
  simp only [listWordSum_append]
  have h1 : listWordSum env q1 ≡ v1 - mulMersBiasOpt w [ZMOD (modVal .mers w : ℤ)] := by
    convert hq1.sub_right (mulMersBiasOpt w) using 1; ring
  have hneg := listWordSum_map_notWord_mers env [n1, n2] [vn1, vn2]
    (List.Forall₂.cons hn1 (List.Forall₂.cons hn2 List.Forall₂.nil))
  have hcm := (listWordSum_nafMersRows env hw (negModConst .mers w qConst) k).trans
    ((negModConst_mod .mers hw qConst).mul hk)
  convert (((h1.add hq2).add hneg).add hcm).sub_right (-mulMersBiasOpt w - cBias) using 1
  · simp only [List.map_cons, List.map_nil]
  · simp only [List.sum_cons, List.sum_nil]; ring

theorem assertMersQuadLinZero2S_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word w) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ)
    (ha1 : (wordVal env a1 : ℤ) ≡ va1 [ZMOD (modVal .mers w : ℤ)])
    (hb1 : (wordVal env b1 : ℤ) ≡ vb1 [ZMOD (modVal .mers w : ℤ)])
    (ha2 : (wordVal env a2 : ℤ) ≡ va2 [ZMOD (modVal .mers w : ℤ)])
    (hb2 : (wordVal env b2 : ℤ) ≡ vb2 [ZMOD (modVal .mers w : ℤ)])
    (hn1 : (wordVal env n1 : ℤ) ≡ vn1 [ZMOD (modVal .mers w : ℤ)])
    (hn2 : (wordVal env n2 : ℤ) ≡ vn2 [ZMOD (modVal .mers w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)]) :
    soundJudge env (assertMersQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias)
      (fun _ => (modVal .mers w : ℤ) ∣ (va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias)) :=
  soundJudge.bind (mulMersRowsOpt_sound env a1 b1) fun _ ⟨_, hq1⟩ =>
  soundJudge.bind (mulMersRowsNoBias_sound env a2 b2) fun _ ⟨_, hq2⟩ =>
  soundJudge.weaken (assertScaled_sound env hw _ k _ _) fun _ hd =>
    Int.modEq_zero_iff_dvd.mp
      ((mers_quad2S_congr env hw (qConst := qConst) (cBias := cBias)
        (hq1.trans (ha1.mul hb1)) (hq2.trans (ha2.mul hb2)) hn1 hn2 hk).symm.trans
        (by simpa only [wireListVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, add_zero, add_assoc] using Int.modEq_zero_iff_dvd.mpr hd))

theorem assertMersQuadLinZero2S_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word w) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ)
    (ha1 : (wordVal env.toEnvironment a1 : ℤ) ≡ va1 [ZMOD (modVal .mers w : ℤ)])
    (hb1 : (wordVal env.toEnvironment b1 : ℤ) ≡ vb1 [ZMOD (modVal .mers w : ℤ)])
    (ha2 : (wordVal env.toEnvironment a2 : ℤ) ≡ va2 [ZMOD (modVal .mers w : ℤ)])
    (hb2 : (wordVal env.toEnvironment b2 : ℤ) ≡ vb2 [ZMOD (modVal .mers w : ℤ)])
    (hn1 : (wordVal env.toEnvironment n1 : ℤ) ≡ vn1 [ZMOD (modVal .mers w : ℤ)])
    (hn2 : (wordVal env.toEnvironment n2 : ℤ) ≡ vn2 [ZMOD (modVal .mers w : ℤ)])
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)])
    (hzero : va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (assertMersQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True) :=
  completeJudge.bind (mulMersRowsOpt_complete env a1 b1) fun _ ⟨_, hq1⟩ =>
  completeJudge.bind (mulMersRowsNoBias_complete env a2 b2) fun _ ⟨_, hq2⟩ =>
  assertScaled_complete env hw _ k _ _ (by
    have hcon := mers_quad2S_congr env.toEnvironment hw (qConst := qConst) (cBias := cBias)
      (hq1.trans (ha1.mul hb1)) (hq2.trans (ha2.mul hb2)) hn1 hn2 hk
    rw [hzero] at hcon
    simpa only [wireListVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, add_zero, add_assoc] using Int.modEq_zero_iff_dvd.mp hcon)

/-! ## Fermat two-product check (`SlotCheck.check` + `signedMulFermRows`) -/

def assertFermQuadLinZero2S {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let q2 ← signedMulFermRows a2 b2
  let qNeg := negModConst .ferm w qConst
  SlotCheck.check hw qNeg a1 b1 k
    (q2 ++ [notWord (vpop n1), notWord (vpop n2)])
    [n1[w], n2[w]]
    (signedMulFermBias w - 4 + nafFermBias w qNeg - cBias)

def assertFermQuadLinZero2SCost (w : ℕ) (qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .ferm w qConst
  ⟨signedMulFermAnds w, signedMulFermAnds w⟩ +
    SlotCheck.cost w qNeg (signedMulFermRowCount w + 2) 2 (signedMulFermBias w - 4 + nafFermBias w qNeg - cBias)

def assertFermQuadLinZero2SElab (w : ℕ) (qConst : ℕ) : ℕ :=
  let qNeg := negModConst .ferm w qConst
  signedMulFermAnds w +
    SlotCheck.elabCount w qNeg (signedMulFermRowCount w + 2) 2

theorem assertFermQuadLinZero2S_cost {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) :
    CostIs (assertFermQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias)
      (assertFermQuadLinZero2SCost w qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (signedMulFermRows_cost a2 b2) (signedMulFermRows_output_len a2 b2) fun q2 hq2 =>
     costIs_eq (SlotCheck.check_cost hw _ a1 b1 k _ _ _)
       (by simp only [List.length_append, List.length_cons, List.length_nil, hq2]))
    rfl

theorem assertFermQuadLinZero2S_elab {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (assertFermQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias)
      (assertFermQuadLinZero2SElab w qConst) :=
  ElabSpec.eq
    (elabSpec_bind_pred (signedMulFermRows_elab a2 b2) (signedMulFermRows_output_len a2 b2) fun q2 hq2 =>
     ElabSpec.eq (SlotCheck.check_elab hw _ a1 b1 k _ _ _)
       (by simp only [List.length_append, List.length_cons, List.length_nil, hq2]))
    rfl

theorem assertFermQuadLinZero2S_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ)
    (ha1 : aff → GF2Core.AffineW a1) (hb1 : aff → GF2Core.AffineW b1)
    (ha2 : aff → GF2Core.AffineW a2) (hb2 : aff → GF2Core.AffineW b2)
    (hn1 : aff → GF2Core.AffineW n1) (hn2 : aff → GF2Core.AffineW n2) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertFermQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True) :=
  Checked.bind (signedMulFermRows_checked a2 b2 ha2 hb2) fun q2 hq2 =>
  SlotCheck.check_checked hw _ a1 b1 k _ _ _ ha1 hb1 hk
    (fun h x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | (rfl | rfl)
      · exact (hq2 h).2 x hx
      · exact affine_notWord (fun i hi => by simpa [vpop, Vector.getElem_pop] using hn1 h i (by omega))
      · exact affine_notWord (fun i hi => by simpa [vpop, Vector.getElem_pop] using hn2 h i (by omega)))
    (fun h b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hn1 h w (by omega)
      · exact hn2 h w (by omega))

theorem assertFermQuadLinZero2S_safe {n w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ)
    (ha1 : ReadsW n a1) (hb1 : ReadsW n b1) (ha2 : ReadsW n a2) (hb2 : ReadsW n b2)
    (hn1 : ReadsW n n1) (hn2 : ReadsW n n2) (hk : ReadsW n k) :
    Safe n (assertFermQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ _ => True) :=
  Safe.bind (signedMulFermRows_safe a2 b2 ha2 hb2) fun _ hm1 q2 hq2 =>
  SlotCheck.check_safe hw _ a1 b1 k _ _ _ (ha1.mono hm1) (hb1.mono hm1) (hk.mono hm1)
    (fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | (rfl | rfl)
      · exact hq2.2 x hx
      · exact reads_notWord (fun i hi => by simpa [vpop, Vector.getElem_pop] using (hn1 i (by omega)).mono hm1)
      · exact reads_notWord (fun i hi => by simpa [vpop, Vector.getElem_pop] using (hn2 i (by omega)).mono hm1))
    (fun b hb => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (hn1 w (by omega)).mono hm1
      · exact (hn2 w (by omega)).mono hm1)

private theorem ferm_quad2S_congr (e : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {q2 : List (Word w)} {n1 n2 k : Word (w + 1)} {qConst : ℕ} {cBias v1 v2 vn1 vn2 vk : ℤ}
    (hq2 : listWordSum e q2 ≡ v2 + signedMulFermBias w [ZMOD (modVal .ferm w : ℤ)])
    (hn1 : (wordVal e n1 : ℤ) ≡ vn1 [ZMOD (modVal .ferm w : ℤ)])
    (hn2 : (wordVal e n2 : ℤ) ≡ vn2 [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal e k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    v1 + listWordSum e (q2 ++ [notWord (vpop n1), notWord (vpop n2)]) +
      listWordSum e (nafFermRows (negModConst .ferm w qConst) k) +
      (((n1[w].eval e).val : ℤ) + ((n2[w].eval e).val : ℤ)) -
      (signedMulFermBias w - 4 + nafFermBias w (negModConst .ferm w qConst) - cBias) ≡
      v1 + v2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias [ZMOD (modVal .ferm w : ℤ)] := by
  simp only [listWordSum_append, listWordSum]
  have hng1 := (listWordSum_fermNegRows e hw n1).trans (hn1.neg.add_right (-2))
  have hng2 := (listWordSum_fermNegRows e hw n2).trans (hn2.neg.add_right (-2))
  have heq1 : listWordSum e (fermNegRows n1) = (wordVal e (notWord (vpop n1)) : ℤ) + ((n1[w].eval e).val : ℤ) := by
    simp only [fermNegRows, listWordSum, wordVal_bit0Word e hw, add_zero]
  have heq2 : listWordSum e (fermNegRows n2) = (wordVal e (notWord (vpop n2)) : ℤ) + ((n2[w].eval e).val : ℤ) := by
    simp only [fermNegRows, listWordSum, wordVal_bit0Word e hw, add_zero]
  rw [heq1] at hng1; rw [heq2] at hng2
  have hcm := (listWordSum_nafFermRows e hw (negModConst .ferm w qConst) k).trans
    (((negModConst_mod .ferm hw qConst).mul hk).add_right (nafFermBias w (negModConst .ferm w qConst)))
  convert ((((Int.ModEq.refl v1).add hq2).add (hng1.add hng2)).add hcm).sub_right
    (signedMulFermBias w - 4 + nafFermBias w (negModConst .ferm w qConst) - cBias) using 1 <;> ring

theorem assertFermQuadLinZero2S_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word (w + 1)) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ)
    (ha1 : (wordVal env a1 : ℤ) ≡ va1 [ZMOD (modVal .ferm w : ℤ)])
    (hb1 : (wordVal env b1 : ℤ) ≡ vb1 [ZMOD (modVal .ferm w : ℤ)])
    (ha2 : (wordVal env a2 : ℤ) ≡ va2 [ZMOD (modVal .ferm w : ℤ)])
    (hb2 : (wordVal env b2 : ℤ) ≡ vb2 [ZMOD (modVal .ferm w : ℤ)])
    (hn1 : (wordVal env n1 : ℤ) ≡ vn1 [ZMOD (modVal .ferm w : ℤ)])
    (hn2 : (wordVal env n2 : ℤ) ≡ vn2 [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge env (assertFermQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias)
      (fun _ => (modVal .ferm w : ℤ) ∣ (va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias)) :=
  soundJudge.bind (signedMulFermRows_sound env hw a2 b2) fun _ ⟨_, hq2⟩ =>
  soundJudge.weaken (SlotCheck.check_sound env hw _ a1 b1 k _ _ _ va1 vb1 ha1 hb1) fun _ hd =>
    Int.modEq_zero_iff_dvd.mp
      ((ferm_quad2S_congr env hw (v1 := va1 * vb1) (qConst := qConst) (cBias := cBias)
        (hq2.trans ((ha2.mul hb2).add_right _)) hn1 hn2 hk).symm.trans
        (by simpa only [wireListVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, add_zero, add_assoc] using Int.modEq_zero_iff_dvd.mpr hd))

theorem assertFermQuadLinZero2S_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (a1 b1 a2 b2 n1 n2 k : Word (w + 1)) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ)
    (ha1 : (wordVal env.toEnvironment a1 : ℤ) ≡ va1 [ZMOD (modVal .ferm w : ℤ)])
    (hb1 : (wordVal env.toEnvironment b1 : ℤ) ≡ vb1 [ZMOD (modVal .ferm w : ℤ)])
    (ha2 : (wordVal env.toEnvironment a2 : ℤ) ≡ va2 [ZMOD (modVal .ferm w : ℤ)])
    (hb2 : (wordVal env.toEnvironment b2 : ℤ) ≡ vb2 [ZMOD (modVal .ferm w : ℤ)])
    (hn1 : (wordVal env.toEnvironment n1 : ℤ) ≡ vn1 [ZMOD (modVal .ferm w : ℤ)])
    (hn2 : (wordVal env.toEnvironment n2 : ℤ) ≡ vn2 [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hzero : va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (assertFermQuadLinZero2S hw a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True) :=
  completeJudge.bind (signedMulFermRows_complete env hw a2 b2) fun _ ⟨_, hq2⟩ =>
  SlotCheck.check_complete env hw _ a1 b1 k _ _ _ va1 vb1 ha1 hb1 (by
    have hcon := ferm_quad2S_congr env.toEnvironment hw (v1 := va1 * vb1) (qConst := qConst) (cBias := cBias)
      (hq2.trans ((ha2.mul hb2).add_right _)) hn1 hn2 hk
    rw [hzero] at hcon
    simpa only [wireListVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, add_zero, add_assoc] using Int.modEq_zero_iff_dvd.mp hcon)

/-! ## PairVec, FermVec, and Top-level `rnsAssertQuadLinZero2S` (`pow2W = 35`) -/

def assertPairQuadLinZero2S : {ws : List ℕ} → AllPos ws →
    PairVec ws → PairVec ws → PairVec ws → PairVec ws → PairVec ws → PairVec ws → PairVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _ => pure ()
  | w :: _, hws, .cons a1m a1f a1r, .cons b1m b1f b1r, .cons a2m a2f a2r, .cons b2m b2f b2r,
      .cons n1m n1f n1r, .cons n2m n2f n2r, .cons km kf kr, qConst, cBias => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    assertMersQuadLinZero2S hw a1m b1m a2m b2m n1m n2m km qConst cBias
    assertFermQuadLinZero2S hw a1f b1f a2f b2f n1f n2f kf qConst cBias
    assertPairQuadLinZero2S (fun u hu => hws u (List.mem_cons_of_mem w hu))
      a1r b1r a2r b2r n1r n2r kr qConst cBias

def assertPairQuadLinZero2SCost : List ℕ → ℕ → ℤ → Count
  | [], _, _ => Count.zero
  | w :: ws, qConst, cBias =>
    assertMersQuadLinZero2SCost w qConst cBias +
    assertFermQuadLinZero2SCost w qConst cBias +
    assertPairQuadLinZero2SCost ws qConst cBias

def assertPairQuadLinZero2SElab : List ℕ → ℕ → ℤ → ℕ
  | [], _, _ => 0
  | w :: ws, qConst, cBias =>
    assertMersQuadLinZero2SElab w qConst cBias +
    assertFermQuadLinZero2SElab w qConst +
    assertPairQuadLinZero2SElab ws qConst cBias

theorem assertPairQuadLinZero2S_cost : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    CostIs (assertPairQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias)
      (assertPairQuadLinZero2SCost ws qConst cBias)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: _, hws, .cons a1m a1f a1r, .cons b1m b1f b1r, .cons a2m a2f a2r, .cons b2m b2f b2r,
      .cons n1m n1f n1r, .cons n2m n2f n2r, .cons km kf kr, qConst, cBias =>
    costIs_eq
      (CostIs.bind (assertMersQuadLinZero2S_cost (hws w (List.mem_cons_self ..)) a1m b1m a2m b2m n1m n2m km qConst cBias) fun _ =>
       CostIs.bind (assertFermQuadLinZero2S_cost (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias) fun _ =>
       assertPairQuadLinZero2S_cost _ a1r b1r a2r b2r n1r n2r kr qConst cBias)
      (by dsimp [assertPairQuadLinZero2SCost]; exact cadd_assoc' _ _ _)

theorem assertPairQuadLinZero2S_elab : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    ElabSpec (assertPairQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias)
      (assertPairQuadLinZero2SElab ws qConst cBias)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _ => ElabSpec.pure _
  | w :: _, hws, .cons a1m a1f a1r, .cons b1m b1f b1r, .cons a2m a2f a2r, .cons b2m b2f b2r,
      .cons n1m n1f n1r, .cons n2m n2f n2r, .cons km kf kr, qConst, cBias =>
    ElabSpec.eq
      (ElabSpec.bind (assertMersQuadLinZero2S_elab (hws w (List.mem_cons_self ..)) a1m b1m a2m b2m n1m n2m km qConst cBias) fun _ =>
       ElabSpec.bind (assertFermQuadLinZero2S_elab (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias) fun _ =>
       assertPairQuadLinZero2S_elab _ a1r b1r a2r b2r n1r n2r kr qConst cBias)
      (by simp [assertPairQuadLinZero2SElab, add_assoc])

theorem assertPairQuadLinZero2S_checked {aff : Prop} : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    (aff → PairAffine a1) → (aff → PairAffine b1) → (aff → PairAffine a2) → (aff → PairAffine b2) →
    (aff → PairAffine n1) → (aff → PairAffine n2) → (aff → PairAffine k) →
    Checked aff (assertPairQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: _, hws, .cons a1m a1f a1r, .cons b1m b1f b1r, .cons a2m a2f a2r, .cons b2m b2f b2r,
      .cons n1m n1f n1r, .cons n2m n2f n2r, .cons km kf kr, qConst, cBias, ha1, hb1, ha2, hb2, hn1, hn2, hk =>
    Checked.bind (assertMersQuadLinZero2S_checked (hws w (List.mem_cons_self ..)) a1m b1m a2m b2m n1m n2m km qConst cBias
      (fun h => (ha1 h).1) (fun h => (hb1 h).1) (fun h => (ha2 h).1) (fun h => (hb2 h).1)
      (fun h => (hn1 h).1) (fun h => (hn2 h).1) (fun h => (hk h).1)) fun _ _ =>
    Checked.bind (assertFermQuadLinZero2S_checked (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias
      (fun h => (ha1 h).2.1) (fun h => (hb1 h).2.1) (fun h => (ha2 h).2.1) (fun h => (hb2 h).2.1)
      (fun h => (hn1 h).2.1) (fun h => (hn2 h).2.1) (fun h => (hk h).2.1)) fun _ _ =>
    assertPairQuadLinZero2S_checked _ a1r b1r a2r b2r n1r n2r kr qConst cBias
      (fun h => (ha1 h).2.2) (fun h => (hb1 h).2.2) (fun h => (ha2 h).2.2) (fun h => (hb2 h).2.2)
      (fun h => (hn1 h).2.2) (fun h => (hn2 h).2.2) (fun h => (hk h).2.2)

theorem assertPairQuadLinZero2S_safe {n : ℕ} : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    PairReads n a1 → PairReads n b1 → PairReads n a2 → PairReads n b2 →
    PairReads n n1 → PairReads n n2 → PairReads n k →
    Safe n (assertPairQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ _ => True)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: _, hws, .cons a1m a1f a1r, .cons b1m b1f b1r, .cons a2m a2f a2r, .cons b2m b2f b2r,
      .cons n1m n1f n1r, .cons n2m n2f n2r, .cons km kf kr, qConst, cBias, ha1, hb1, ha2, hb2, hn1, hn2, hk =>
    Safe.bind (assertMersQuadLinZero2S_safe (hws w (List.mem_cons_self ..)) a1m b1m a2m b2m n1m n2m km qConst cBias
      ha1.1 hb1.1 ha2.1 hb2.1 hn1.1 hn2.1 hk.1) fun _ hm1 _ _ =>
    Safe.bind (assertFermQuadLinZero2S_safe (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias
      (ha1.2.1.mono hm1) (hb1.2.1.mono hm1) (ha2.2.1.mono hm1) (hb2.2.1.mono hm1)
      (hn1.2.1.mono hm1) (hn2.2.1.mono hm1) (hk.2.1.mono hm1)) fun _ hm2 _ _ =>
    assertPairQuadLinZero2S_safe _ a1r b1r a2r b2r n1r n2r kr qConst cBias
      (pairReads_mono (le_trans hm1 hm2) ha1.2.2) (pairReads_mono (le_trans hm1 hm2) hb1.2.2)
      (pairReads_mono (le_trans hm1 hm2) ha2.2.2) (pairReads_mono (le_trans hm1 hm2) hb2.2.2)
      (pairReads_mono (le_trans hm1 hm2) hn1.2.2) (pairReads_mono (le_trans hm1 hm2) hn2.2.2)
      (pairReads_mono (le_trans hm1 hm2) hk.2.2)

theorem assertPairQuadLinZero2S_sound (env : Environment K) : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : PairVec ws) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ),
    PairRepresents env a1 va1 → PairRepresents env b1 vb1 →
    PairRepresents env a2 va2 → PairRepresents env b2 vb2 →
    PairRepresents env n1 vn1 → PairRepresents env n2 vn2 → PairRepresents env k vk →
    soundJudge env (assertPairQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias)
      (fun _ => ∀ m ∈ pairModList ws, (m : ℤ) ∣ (va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias))
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    soundJudge.pure _ fun _ hm => by cases hm
  | w :: _, hws, .cons a1m a1f a1r, .cons b1m b1f b1r, .cons a2m a2f a2r, .cons b2m b2f b2r,
      .cons n1m n1f n1r, .cons n2m n2f n2r, .cons km kf kr, qConst, cBias, va1, vb1, va2, vb2, vn1, vn2, vk,
      ha1, hb1, ha2, hb2, hn1, hn2, hk =>
    soundJudge.bind (assertMersQuadLinZero2S_sound env (hws w (List.mem_cons_self ..)) a1m b1m a2m b2m n1m n2m km qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.1 hb1.1 ha2.1 hb2.1 hn1.1 hn2.1 hk.1) fun _ hm =>
    soundJudge.bind (assertFermQuadLinZero2S_sound env (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.2.1 hb1.2.1 ha2.2.1 hb2.2.1 hn1.2.1 hn2.2.1 hk.2.1) fun _ hf =>
    soundJudge.weaken (assertPairQuadLinZero2S_sound env _ a1r b1r a2r b2r n1r n2r kr qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.2.2 hb1.2.2 ha2.2.2 hb2.2.2 hn1.2.2 hn2.2.2 hk.2.2) fun _ hr m hmem => by
      simp only [pairModList, List.mem_cons] at hmem
      rcases hmem with rfl | rfl | hmem
      · simpa [modVal] using hm
      · simpa [modVal] using hf
      · exact hr m hmem

theorem assertPairQuadLinZero2S_complete (env : ProverEnvironment K) : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : PairVec ws) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ),
    PairRepresents env.toEnvironment a1 va1 → PairRepresents env.toEnvironment b1 vb1 →
    PairRepresents env.toEnvironment a2 va2 → PairRepresents env.toEnvironment b2 vb2 →
    PairRepresents env.toEnvironment n1 vn1 → PairRepresents env.toEnvironment n2 vn2 → PairRepresents env.toEnvironment k vk →
    va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias = 0 →
    completeJudge env (assertPairQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    completeJudge.pure _ trivial
  | w :: _, hws, .cons a1m a1f a1r, .cons b1m b1f b1r, .cons a2m a2f a2r, .cons b2m b2f b2r,
      .cons n1m n1f n1r, .cons n2m n2f n2r, .cons km kf kr, qConst, cBias, va1, vb1, va2, vb2, vn1, vn2, vk,
      ha1, hb1, ha2, hb2, hn1, hn2, hk, hzero =>
    completeJudge.bind (assertMersQuadLinZero2S_complete env (hws w (List.mem_cons_self ..)) a1m b1m a2m b2m n1m n2m km qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.1 hb1.1 ha2.1 hb2.1 hn1.1 hn2.1 hk.1 hzero) fun _ _ =>
    completeJudge.bind (assertFermQuadLinZero2S_complete env (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.2.1 hb1.2.1 ha2.2.1 hb2.2.1 hn1.2.1 hn2.2.1 hk.2.1 hzero) fun _ _ =>
    assertPairQuadLinZero2S_complete env _ a1r b1r a2r b2r n1r n2r kr qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.2.2 hb1.2.2 ha2.2.2 hb2.2.2 hn1.2.2 hn2.2.2 hk.2.2 hzero

def assertFermVecQuadLinZero2S : {ws : List ℕ} → AllPos ws →
    FermVec ws → FermVec ws → FermVec ws → FermVec ws → FermVec ws → FermVec ws → FermVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _ => pure ()
  | w :: _, hws, .cons a1f a1r, .cons b1f b1r, .cons a2f a2r, .cons b2f b2r,
      .cons n1f n1r, .cons n2f n2r, .cons kf kr, qConst, cBias => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    assertFermQuadLinZero2S hw a1f b1f a2f b2f n1f n2f kf qConst cBias
    assertFermVecQuadLinZero2S (fun u hu => hws u (List.mem_cons_of_mem w hu))
      a1r b1r a2r b2r n1r n2r kr qConst cBias

def assertFermVecQuadLinZero2SCost : List ℕ → ℕ → ℤ → Count
  | [], _, _ => Count.zero
  | w :: ws, qConst, cBias =>
    assertFermQuadLinZero2SCost w qConst cBias +
    assertFermVecQuadLinZero2SCost ws qConst cBias

def assertFermVecQuadLinZero2SElab : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, qConst =>
    assertFermQuadLinZero2SElab w qConst +
    assertFermVecQuadLinZero2SElab ws qConst

theorem assertFermVecQuadLinZero2S_cost : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
    CostIs (assertFermVecQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias)
      (assertFermVecQuadLinZero2SCost ws qConst cBias)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: _, hws, .cons a1f a1r, .cons b1f b1r, .cons a2f a2r, .cons b2f b2r,
      .cons n1f n1r, .cons n2f n2r, .cons kf kr, qConst, cBias =>
    costIs_eq
      (CostIs.bind (assertFermQuadLinZero2S_cost (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias) fun _ =>
       assertFermVecQuadLinZero2S_cost _ a1r b1r a2r b2r n1r n2r kr qConst cBias)
      rfl

theorem assertFermVecQuadLinZero2S_elab : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
    ElabSpec (assertFermVecQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias)
      (assertFermVecQuadLinZero2SElab ws qConst)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _ => ElabSpec.pure _
  | w :: _, hws, .cons a1f a1r, .cons b1f b1r, .cons a2f a2r, .cons b2f b2r,
      .cons n1f n1r, .cons n2f n2r, .cons kf kr, qConst, cBias =>
    ElabSpec.eq
      (ElabSpec.bind (assertFermQuadLinZero2S_elab (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias) fun _ =>
       assertFermVecQuadLinZero2S_elab _ a1r b1r a2r b2r n1r n2r kr qConst cBias)
      rfl

theorem assertFermVecQuadLinZero2S_checked {aff : Prop} : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
    (aff → FermAffine a1) → (aff → FermAffine b1) → (aff → FermAffine a2) → (aff → FermAffine b2) →
    (aff → FermAffine n1) → (aff → FermAffine n2) → (aff → FermAffine k) →
    Checked aff (assertFermVecQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: _, hws, .cons a1f a1r, .cons b1f b1r, .cons a2f a2r, .cons b2f b2r,
      .cons n1f n1r, .cons n2f n2r, .cons kf kr, qConst, cBias, ha1, hb1, ha2, hb2, hn1, hn2, hk =>
    Checked.bind (assertFermQuadLinZero2S_checked (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias
      (fun h => (ha1 h).1) (fun h => (hb1 h).1) (fun h => (ha2 h).1) (fun h => (hb2 h).1)
      (fun h => (hn1 h).1) (fun h => (hn2 h).1) (fun h => (hk h).1)) fun _ _ =>
    assertFermVecQuadLinZero2S_checked _ a1r b1r a2r b2r n1r n2r kr qConst cBias
      (fun h => (ha1 h).2) (fun h => (hb1 h).2) (fun h => (ha2 h).2) (fun h => (hb2 h).2)
      (fun h => (hn1 h).2) (fun h => (hn2 h).2) (fun h => (hk h).2)

theorem assertFermVecQuadLinZero2S_safe {n : ℕ} : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
    FermReads n a1 → FermReads n b1 → FermReads n a2 → FermReads n b2 →
    FermReads n n1 → FermReads n n2 → FermReads n k →
    Safe n (assertFermVecQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ _ => True)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: _, hws, .cons a1f a1r, .cons b1f b1r, .cons a2f a2r, .cons b2f b2r,
      .cons n1f n1r, .cons n2f n2r, .cons kf kr, qConst, cBias, ha1, hb1, ha2, hb2, hn1, hn2, hk =>
    Safe.bind (assertFermQuadLinZero2S_safe (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias
      ha1.1 hb1.1 ha2.1 hb2.1 hn1.1 hn2.1 hk.1) fun _ hm1 _ _ =>
    assertFermVecQuadLinZero2S_safe _ a1r b1r a2r b2r n1r n2r kr qConst cBias
      (fermReads_mono hm1 ha1.2) (fermReads_mono hm1 hb1.2) (fermReads_mono hm1 ha2.2) (fermReads_mono hm1 hb2.2)
      (fermReads_mono hm1 hn1.2) (fermReads_mono hm1 hn2.2) (fermReads_mono hm1 hk.2)

theorem assertFermVecQuadLinZero2S_sound (env : Environment K) : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : FermVec ws) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ),
    FermRepresents env a1 va1 → FermRepresents env b1 vb1 →
    FermRepresents env a2 va2 → FermRepresents env b2 vb2 →
    FermRepresents env n1 vn1 → FermRepresents env n2 vn2 → FermRepresents env k vk →
    soundJudge env (assertFermVecQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias)
      (fun _ => ∀ m ∈ fermModList ws, (m : ℤ) ∣ (va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias))
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    soundJudge.pure _ fun _ hm => by cases hm
  | w :: _, hws, .cons a1f a1r, .cons b1f b1r, .cons a2f a2r, .cons b2f b2r,
      .cons n1f n1r, .cons n2f n2r, .cons kf kr, qConst, cBias, va1, vb1, va2, vb2, vn1, vn2, vk,
      ha1, hb1, ha2, hb2, hn1, hn2, hk =>
    soundJudge.bind (assertFermQuadLinZero2S_sound env (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.1 hb1.1 ha2.1 hb2.1 hn1.1 hn2.1 hk.1) fun _ hf =>
    soundJudge.weaken (assertFermVecQuadLinZero2S_sound env _ a1r b1r a2r b2r n1r n2r kr qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.2 hb1.2 ha2.2 hb2.2 hn1.2 hn2.2 hk.2) fun _ hr m hmem => by
      simp only [fermModList, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simpa [modVal] using hf
      · exact hr m hmem

theorem assertFermVecQuadLinZero2S_complete (env : ProverEnvironment K) : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a1 b1 a2 b2 n1 n2 k : FermVec ws) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ),
    FermRepresents env.toEnvironment a1 va1 → FermRepresents env.toEnvironment b1 vb1 →
    FermRepresents env.toEnvironment a2 va2 → FermRepresents env.toEnvironment b2 vb2 →
    FermRepresents env.toEnvironment n1 vn1 → FermRepresents env.toEnvironment n2 vn2 → FermRepresents env.toEnvironment k vk →
    va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias = 0 →
    completeJudge env (assertFermVecQuadLinZero2S hws a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    completeJudge.pure _ trivial
  | w :: _, hws, .cons a1f a1r, .cons b1f b1r, .cons a2f a2r, .cons b2f b2r,
      .cons n1f n1r, .cons n2f n2r, .cons kf kr, qConst, cBias, va1, vb1, va2, vb2, vn1, vn2, vk,
      ha1, hb1, ha2, hb2, hn1, hn2, hk, hzero =>
    completeJudge.bind (assertFermQuadLinZero2S_complete env (hws w (List.mem_cons_self ..)) a1f b1f a2f b2f n1f n2f kf qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.1 hb1.1 ha2.1 hb2.1 hn1.1 hn2.1 hk.1 hzero) fun _ _ =>
    assertFermVecQuadLinZero2S_complete env _ a1r b1r a2r b2r n1r n2r kr qConst cBias
      va1 vb1 va2 vb2 vn1 vn2 vk ha1.2 hb1.2 ha2.2 hb2.2 hn1.2 hn2.2 hk.2 hzero


/-- Only the low 31 bits are needed for a fused slope certificate. -/
private abbrev chordW : ℕ := 31
private theorem chordW_pos : 1 ≤ chordW := by decide
private theorem chordW_le : chordW ≤ pow2W := by decide

def rnsAssertQuadLinZero2S (a1 b1 a2 b2 n1 n2 k : RnsVal) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let q1 ← xorMulPow2Rows (truncPow2 chordW_le a1.p2) (truncPow2 chordW_le b1.p2)
  let q2 ← xorMulPow2Rows (truncPow2 chordW_le a2.p2) (truncPow2 chordW_le b2.p2)
  let qNeg := negModConst .pow2 chordW qConst
  let p2rows := q1 ++ q2 ++ [notWord (truncPow2 chordW_le n1.p2), notWord (truncPow2 chordW_le n2.p2)] ++ nafPow2Rows qNeg (truncPow2 chordW_le k.p2)
  assertZeroModRows .pow2 chordW_pos p2rows (nafPow2Bias chordW qNeg - 2 - cBias)
  assertPairQuadLinZero2S pairWs_pos a1.pairs b1.pairs a2.pairs b2.pairs n1.pairs n2.pairs k.pairs qConst cBias
  assertFermVecQuadLinZero2S fermWs_pos a1.ferms b1.ferms a2.ferms b2.ferms n1.ferms n2.ferms k.ferms qConst cBias

def rnsAssertQuadLinZero2SCost (qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 chordW qConst
  let nP2 := 2 * xorMulPow2RowCount chordW + 2 + nafPow2RowCount chordW qNeg
  ⟨2 * xorMulPow2Cost chordW, 2 * xorMulPow2Cost chordW⟩ +
  assertZeroModRowsCost .pow2 chordW nP2 (nafPow2Bias chordW qNeg - 2 - cBias) +
  assertPairQuadLinZero2SCost pairWs qConst cBias +
  assertFermVecQuadLinZero2SCost fermWs qConst cBias

def rnsAssertQuadLinZero2SElab (qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 chordW qConst
  let nP2 := 2 * xorMulPow2RowCount chordW + 2 + nafPow2RowCount chordW qNeg
  2 * xorMulPow2Cost chordW +
  assertZeroModRowsElab .pow2 chordW nP2 (nafPow2Bias chordW qNeg - 2 - cBias) +
  assertPairQuadLinZero2SElab pairWs qConst cBias +
  assertFermVecQuadLinZero2SElab fermWs qConst

theorem rnsAssertQuadLinZero2S_cost (a1 b1 a2 b2 n1 n2 k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinZero2S a1 b1 a2 b2 n1 n2 k qConst cBias)
      (rnsAssertQuadLinZero2SCost qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (xorMulPow2Rows_cost (truncPow2 chordW_le a1.p2) (truncPow2 chordW_le b1.p2)) (xorMulPow2Rows_output_len (truncPow2 chordW_le a1.p2) (truncPow2 chordW_le b1.p2)) fun q1 hq1 =>
     costIs_bind_pred (xorMulPow2Rows_cost (truncPow2 chordW_le a2.p2) (truncPow2 chordW_le b2.p2)) (xorMulPow2Rows_output_len (truncPow2 chordW_le a2.p2) (truncPow2 chordW_le b2.p2)) fun q2 hq2 =>
     CostIs.bind (costIs_eq (assertZeroModRows_cost .pow2 chordW_pos _ _)
       (by simp only [List.length_append, List.length_cons, List.length_nil, hq1, hq2, nafPow2Rows_len]
           rw [show xorMulPow2RowCount chordW + xorMulPow2RowCount chordW + (0 + 1 + 1) + nafPow2RowCount chordW (negModConst .pow2 chordW qConst) =
                   2 * xorMulPow2RowCount chordW + 2 + nafPow2RowCount chordW (negModConst .pow2 chordW qConst) by omega])) fun _ =>
     CostIs.bind (assertPairQuadLinZero2S_cost pairWs_pos a1.pairs b1.pairs a2.pairs b2.pairs n1.pairs n2.pairs k.pairs qConst cBias) fun _ =>
     assertFermVecQuadLinZero2S_cost fermWs_pos a1.ferms b1.ferms a2.ferms b2.ferms n1.ferms n2.ferms k.ferms qConst cBias)
    (by dsimp [rnsAssertQuadLinZero2SCost]
        rw [cadd_assoc', cadd_assoc', cadd_assoc', cmk_add', show xorMulPow2Cost chordW + xorMulPow2Cost chordW = 2 * xorMulPow2Cost chordW by omega])

theorem rnsAssertQuadLinZero2S_elab (a1 b1 a2 b2 n1 n2 k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinZero2S a1 b1 a2 b2 n1 n2 k qConst cBias)
      (rnsAssertQuadLinZero2SElab qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (xorMulPow2Rows_elab (truncPow2 chordW_le a1.p2) (truncPow2 chordW_le b1.p2)) (xorMulPow2Rows_output_len (truncPow2 chordW_le a1.p2) (truncPow2 chordW_le b1.p2)) fun q1 hq1 =>
     elabSpec_bind_pred (xorMulPow2Rows_elab (truncPow2 chordW_le a2.p2) (truncPow2 chordW_le b2.p2)) (xorMulPow2Rows_output_len (truncPow2 chordW_le a2.p2) (truncPow2 chordW_le b2.p2)) fun q2 hq2 =>
     ElabSpec.bind (ElabSpec.eq (assertZeroModRows_elab .pow2 chordW_pos _ _)
       (by simp only [List.length_append, List.length_cons, List.length_nil, hq1, hq2, nafPow2Rows_len]
           rw [show xorMulPow2RowCount chordW + xorMulPow2RowCount chordW + (0 + 1 + 1) + nafPow2RowCount chordW (negModConst .pow2 chordW qConst) =
                   2 * xorMulPow2RowCount chordW + 2 + nafPow2RowCount chordW (negModConst .pow2 chordW qConst) by omega])) fun _ =>
     ElabSpec.bind (assertPairQuadLinZero2S_elab pairWs_pos a1.pairs b1.pairs a2.pairs b2.pairs n1.pairs n2.pairs k.pairs qConst cBias) fun _ =>
     assertFermVecQuadLinZero2S_elab fermWs_pos a1.ferms b1.ferms a2.ferms b2.ferms n1.ferms n2.ferms k.ferms qConst cBias)
    (by dsimp [rnsAssertQuadLinZero2SElab]; omega)

theorem rnsAssertQuadLinZero2S_checked {aff : Prop} (a1 b1 a2 b2 n1 n2 k : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (ha1 : aff → RnsAffine a1) (hb1 : aff → RnsAffine b1) (ha2 : aff → RnsAffine a2) (hb2 : aff → RnsAffine b2)
    (hn1 : aff → RnsAffine n1) (hn2 : aff → RnsAffine n2) (hk : aff → RnsAffine k) :
    Checked aff (rnsAssertQuadLinZero2S a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True) :=
  Checked.bind (xorMulPow2Rows_checked (truncPow2 chordW_le a1.p2) (truncPow2 chordW_le b1.p2) (fun h => (affine_truncPow2 chordW_le (ha1 h).1)) (fun h => (affine_truncPow2 chordW_le (hb1 h).1))) fun q1 hq1 =>
  Checked.bind (xorMulPow2Rows_checked (truncPow2 chordW_le a2.p2) (truncPow2 chordW_le b2.p2) (fun h => (affine_truncPow2 chordW_le (ha2 h).1)) (fun h => (affine_truncPow2 chordW_le (hb2 h).1))) fun q2 hq2 =>
  Checked.bind (assertZeroModRows_checked .pow2 chordW_pos _ _ fun h x hx => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((hx | hx) | (rfl | rfl)) | hx
    · exact (hq1 h).2 x hx
    · exact (hq2 h).2 x hx
    · exact affine_notWord (affine_truncPow2 chordW_le (hn1 h).1)
    · exact affine_notWord (affine_truncPow2 chordW_le (hn2 h).1)
    · exact affine_nafPow2Rows _ (affine_truncPow2 chordW_le (hk h).1) x hx) fun _ _ =>
  Checked.bind (assertPairQuadLinZero2S_checked pairWs_pos a1.pairs b1.pairs a2.pairs b2.pairs n1.pairs n2.pairs k.pairs qConst cBias
    (fun h => (ha1 h).2.1) (fun h => (hb1 h).2.1) (fun h => (ha2 h).2.1) (fun h => (hb2 h).2.1)
    (fun h => (hn1 h).2.1) (fun h => (hn2 h).2.1) (fun h => (hk h).2.1)) fun _ _ =>
  assertFermVecQuadLinZero2S_checked fermWs_pos a1.ferms b1.ferms a2.ferms b2.ferms n1.ferms n2.ferms k.ferms qConst cBias
    (fun h => (ha1 h).2.2) (fun h => (hb1 h).2.2) (fun h => (ha2 h).2.2) (fun h => (hb2 h).2.2)
    (fun h => (hn1 h).2.2) (fun h => (hn2 h).2.2) (fun h => (hk h).2.2)

theorem rnsAssertQuadLinZero2S_safe {n : ℕ} (a1 b1 a2 b2 n1 n2 k : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (ha1 : RnsReads n a1) (hb1 : RnsReads n b1) (ha2 : RnsReads n a2) (hb2 : RnsReads n b2)
    (hn1 : RnsReads n n1) (hn2 : RnsReads n n2) (hk : RnsReads n k) :
    Safe n (rnsAssertQuadLinZero2S a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ _ => True) :=
  Safe.bind (xorMulPow2Rows_safe (truncPow2 chordW_le a1.p2) (truncPow2 chordW_le b1.p2) (reads_truncPow2 chordW_le ha1.1) (reads_truncPow2 chordW_le hb1.1)) fun _ hm1 q1 hq1 =>
  Safe.bind (xorMulPow2Rows_safe (truncPow2 chordW_le a2.p2) (truncPow2 chordW_le b2.p2) (reads_truncPow2 chordW_le (ha2.1.mono hm1)) (reads_truncPow2 chordW_le (hb2.1.mono hm1))) fun _ hm2 q2 hq2 =>
  Safe.bind (assertZeroModRows_safe .pow2 chordW_pos _ _ fun x hx => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((hx | hx) | (rfl | rfl)) | hx
    · exact fun i hi => (hq1.2 x hx i hi).mono hm2
    · exact hq2.2 x hx
    · exact reads_notWord (reads_truncPow2 chordW_le (hn1.1.mono (le_trans hm1 hm2)))
    · exact reads_notWord (reads_truncPow2 chordW_le (hn2.1.mono (le_trans hm1 hm2)))
    · exact reads_nafPow2Rows _ (reads_truncPow2 chordW_le (hk.1.mono (le_trans hm1 hm2))) x hx) fun _ hm3 _ _ =>
  have h13 := le_trans hm1 (le_trans hm2 hm3)
  Safe.bind (assertPairQuadLinZero2S_safe pairWs_pos a1.pairs b1.pairs a2.pairs b2.pairs n1.pairs n2.pairs k.pairs qConst cBias
    (pairReads_mono h13 ha1.2.1) (pairReads_mono h13 hb1.2.1) (pairReads_mono h13 ha2.2.1) (pairReads_mono h13 hb2.2.1)
    (pairReads_mono h13 hn1.2.1) (pairReads_mono h13 hn2.2.1) (pairReads_mono h13 hk.2.1)) fun _ hm4 _ _ =>
  have h14 := le_trans h13 hm4
  assertFermVecQuadLinZero2S_safe fermWs_pos a1.ferms b1.ferms a2.ferms b2.ferms n1.ferms n2.ferms k.ferms qConst cBias
    (fermReads_mono h14 ha1.2.2) (fermReads_mono h14 hb1.2.2) (fermReads_mono h14 ha2.2.2) (fermReads_mono h14 hb2.2.2)
    (fermReads_mono h14 hn1.2.2) (fermReads_mono h14 hn2.2.2) (fermReads_mono h14 hk.2.2)

private theorem pow2_quad2S_congr (env : Environment K)
    {q1 q2 : List (Word chordW)} {n1 n2 k : RnsVal} {qConst : ℕ} {cBias v1 v2 vn1 vn2 vk : ℤ}
    (hq1 : listWordSum env q1 ≡ v1 [ZMOD (modVal .pow2 chordW : ℤ)])
    (hq2 : listWordSum env q2 ≡ v2 [ZMOD (modVal .pow2 chordW : ℤ)])
    (hn1 : (wordVal env (truncPow2 chordW_le n1.p2) : ℤ) ≡ vn1 [ZMOD (modVal .pow2 chordW : ℤ)])
    (hn2 : (wordVal env (truncPow2 chordW_le n2.p2) : ℤ) ≡ vn2 [ZMOD (modVal .pow2 chordW : ℤ)])
    (hk : (wordVal env (truncPow2 chordW_le k.p2) : ℤ) ≡ vk [ZMOD (modVal .pow2 chordW : ℤ)]) :
    listWordSum env (q1 ++ q2 ++ [notWord (truncPow2 chordW_le n1.p2), notWord (truncPow2 chordW_le n2.p2)] ++ nafPow2Rows (negModConst .pow2 chordW qConst) (truncPow2 chordW_le k.p2)) -
      (nafPow2Bias chordW (negModConst .pow2 chordW qConst) - 2 - cBias) ≡
      v1 + v2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias [ZMOD (modVal .pow2 chordW : ℤ)] := by
  simp only [listWordSum_append]
  have hneg := listWordSum_map_notWord_pow2 env [(truncPow2 chordW_le n1.p2), (truncPow2 chordW_le n2.p2)] [vn1, vn2]
    (List.Forall₂.cons hn1 (List.Forall₂.cons hn2 List.Forall₂.nil))
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 chordW qConst) (truncPow2 chordW_le k.p2)).trans
    ((negModConst_mod .pow2 chordW_pos qConst).mul hk)
  have h1 := (((hq1.add hq2).add hneg).add hcm).sub_right (-2 - cBias)
  convert h1 using 1 <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] <;> push_cast <;> ring

theorem rnsAssertQuadLinZero2S_sound (env : Environment K)
    (a1 b1 a2 b2 n1 n2 k : RnsVal) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ)
    (ha1 : RnsRepresents env a1 va1) (hb1 : RnsRepresents env b1 vb1)
    (ha2 : RnsRepresents env a2 va2) (hb2 : RnsRepresents env b2 vb2)
    (hn1 : RnsRepresents env n1 vn1) (hn2 : RnsRepresents env n2 vn2) (hk : RnsRepresents env k vk)
    (habs : 2 * |va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias| < (rnsLimitTrunc chordW : ℤ)) :
    soundJudge env (rnsAssertQuadLinZero2S a1 b1 a2 b2 n1 n2 k qConst cBias)
      (fun _ => va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias = 0) :=
  soundJudge.bind (xorMulPow2Rows_sound env (truncPow2 chordW_le a1.p2) (truncPow2 chordW_le b1.p2)) fun _ ⟨_, hq1⟩ =>
  soundJudge.bind (xorMulPow2Rows_sound env (truncPow2 chordW_le a2.p2) (truncPow2 chordW_le b2.p2)) fun _ ⟨_, hq2⟩ =>
  soundJudge.bind (assertZeroModRows_sound .pow2 env chordW_pos _ _) fun _ hp2 =>
  soundJudge.bind (assertPairQuadLinZero2S_sound env pairWs_pos a1.pairs b1.pairs a2.pairs b2.pairs n1.pairs n2.pairs k.pairs
    qConst cBias va1 vb1 va2 vb2 vn1 vn2 vk ha1.2.1 hb1.2.1 ha2.2.1 hb2.2.1 hn1.2.1 hn2.2.1 hk.2.1) fun _ hpairs =>
  soundJudge.weaken (assertFermVecQuadLinZero2S_sound env fermWs_pos a1.ferms b1.ferms a2.ferms b2.ferms n1.ferms n2.ferms k.ferms
    qConst cBias va1 vb1 va2 vb2 vn1 vn2 vk ha1.2.2 hb1.2.2 ha2.2.2 hb2.2.2 hn1.2.2 hn2.2.2 hk.2.2) fun _ hferms => by
    have hd_p2 : (modVal .pow2 chordW : ℤ) ∣ (va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias) :=
      Int.modEq_zero_iff_dvd.mp
        ((pow2_quad2S_congr env (qConst := qConst) (cBias := cBias)
          (hq1.trans ((wordVal_truncPow2_mod env chordW_le a1.p2 ha1.1).mul (wordVal_truncPow2_mod env chordW_le b1.p2 hb1.1))) (hq2.trans ((wordVal_truncPow2_mod env chordW_le a2.p2 ha2.1).mul (wordVal_truncPow2_mod env chordW_le b2.p2 hb2.1))) (wordVal_truncPow2_mod env chordW_le n1.p2 hn1.1) (wordVal_truncPow2_mod env chordW_le n2.p2 hn2.1) (wordVal_truncPow2_mod env chordW_le k.p2 hk.1)).symm.trans
          (Int.modEq_zero_iff_dvd.mpr hp2))
    have hmods : ∀ m ∈ rnsModListTrunc chordW, (m : ℤ) ∣ (va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias) := by
      intro m hm
      simp only [rnsModListTrunc, List.mem_cons, List.mem_append] at hm
      rcases hm with rfl | hm | hm
      · simpa [modVal] using hd_p2
      · exact hpairs m hm
      · exact hferms m hm
    exact rnsCRT_unique_trunc chordW _ habs hmods

theorem rnsAssertQuadLinZero2S_complete (env : ProverEnvironment K)
    (a1 b1 a2 b2 n1 n2 k : RnsVal) (qConst : ℕ) (cBias va1 vb1 va2 vb2 vn1 vn2 vk : ℤ)
    (ha1 : RnsRepresents env.toEnvironment a1 va1) (hb1 : RnsRepresents env.toEnvironment b1 vb1)
    (ha2 : RnsRepresents env.toEnvironment a2 va2) (hb2 : RnsRepresents env.toEnvironment b2 vb2)
    (hn1 : RnsRepresents env.toEnvironment n1 vn1) (hn2 : RnsRepresents env.toEnvironment n2 vn2) (hk : RnsRepresents env.toEnvironment k vk)
    (hzero : va1 * vb1 + va2 * vb2 - (vn1 + vn2) - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (rnsAssertQuadLinZero2S a1 b1 a2 b2 n1 n2 k qConst cBias) (fun _ => True) :=
  completeJudge.bind (xorMulPow2Rows_complete env (truncPow2 chordW_le a1.p2) (truncPow2 chordW_le b1.p2)) fun _ ⟨_, hq1⟩ =>
  completeJudge.bind (xorMulPow2Rows_complete env (truncPow2 chordW_le a2.p2) (truncPow2 chordW_le b2.p2)) fun _ ⟨_, hq2⟩ =>
  completeJudge.bind (assertZeroModRows_complete .pow2 env chordW_pos _ _ (by
    have hcon := pow2_quad2S_congr env.toEnvironment (qConst := qConst) (cBias := cBias)
      (hq1.trans ((wordVal_truncPow2_mod env.toEnvironment chordW_le a1.p2 ha1.1).mul (wordVal_truncPow2_mod env.toEnvironment chordW_le b1.p2 hb1.1))) (hq2.trans ((wordVal_truncPow2_mod env.toEnvironment chordW_le a2.p2 ha2.1).mul (wordVal_truncPow2_mod env.toEnvironment chordW_le b2.p2 hb2.1))) (wordVal_truncPow2_mod env.toEnvironment chordW_le n1.p2 hn1.1) (wordVal_truncPow2_mod env.toEnvironment chordW_le n2.p2 hn2.1) (wordVal_truncPow2_mod env.toEnvironment chordW_le k.p2 hk.1)
    rw [hzero] at hcon
    simpa only [wireListVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add, add_zero, add_assoc] using Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ =>
  completeJudge.bind (assertPairQuadLinZero2S_complete env pairWs_pos a1.pairs b1.pairs a2.pairs b2.pairs n1.pairs n2.pairs k.pairs
    qConst cBias va1 vb1 va2 vb2 vn1 vn2 vk ha1.2.1 hb1.2.1 ha2.2.1 hb2.2.1 hn1.2.1 hn2.2.1 hk.2.1 hzero) fun _ _ =>
  assertFermVecQuadLinZero2S_complete env fermWs_pos a1.ferms b1.ferms a2.ferms b2.ferms n1.ferms n2.ferms k.ferms
    qConst cBias va1 vb1 va2 vb2 vn1 vn2 vk ha1.2.2 hb1.2.2 ha2.2.2 hb2.2.2 hn1.2.2 hn2.2.2 hk.2.2 hzero

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsQuad2S
