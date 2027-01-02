import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsExtra

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.C2uRLow29

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsExtra

private theorem h29_le : 29 ≤ pow2W := by decide
private theorem h29_pos : 1 ≤ 29 := by decide

/-- RNS representation whose `p2` limb is only guaranteed modulo `2 ^ 29`. -/
def Low29Represents (env : Environment K) (v : RnsVal) (x : ℤ) : Prop :=
  (wordVal env (truncPow2 h29_le v.p2) : ℤ) ≡ x [ZMOD (modVal .pow2 29 : ℤ)] ∧
  PairRepresents env v.pairs x ∧
  FermRepresents env v.ferms x

/-- Zero-cost pad from `Word 29` to `Word 31` (`Word pow2W`). -/
def pad29 (w : Word 29) : Word pow2W :=
  Vector.ofFn fun i => if h : i.val < 29 then w[i.val] else (0 : Wire)

theorem affine_pad29 {w : Word 29} (hw : GF2Core.AffineW w) : GF2Core.AffineW (pad29 w) := by
  intro i hi
  simp only [pad29, Vector.getElem_ofFn]
  split_ifs with h
  · exact hw i h
  · exact affine_const 0

theorem reads_pad29 {n : ℕ} {w : Word 29} (hw : ReadsW n w) : ReadsW n (pad29 w) := by
  intro i hi
  simp only [pad29, Vector.getElem_ofFn]
  split_ifs with h
  · exact hw i h
  · exact Reads.const n 0

theorem trunc29_pad29 (w : Word 29) : truncPow2 h29_le (pad29 w) = w := by
  apply Vector.ext
  intro i hi
  simp only [truncPow2, GF2RnsOps.sliceWord, pad29, Vector.getElem_ofFn, zero_add]
  have hi' : i < pow2W := Nat.lt_of_lt_of_le hi h29_le
  simp only [Vector.getElem?_eq_getElem, hi', ↓reduceDIte, Option.getD_some, dif_pos hi]

/-- Multiply by constant `c` computing the `p2` limb only modulo `2 ^ 29` (saves `22 A / 22 C` for `q - v4Nat`). -/
def rnsMulConstLow29 (c : ℕ) (a : RnsVal) : Circuit K RnsVal := do
  let p2_29 ← evalPow2Rows (nafPow2Rows c (truncPow2 h29_le a.p2)) (nafPow2Bias 29 c)
  let pairs ← pairMulConst c pairWs_pos a.pairs
  let ferms ← fermMulConst c fermWs_pos a.ferms
  return ⟨pad29 p2_29, pairs, ferms⟩

def rnsMulConstLow29Cost (c : ℕ) : Count :=
  evalPow2RowsCost 29 (nafPow2RowCount 29 c) (nafPow2Bias 29 c) +
  pairMulConstCost c pairWs + fermMulConstCost c fermWs

def rnsMulConstLow29Elab (c : ℕ) : ℕ :=
  evalPow2RowsElab 29 (nafPow2RowCount 29 c) (nafPow2Bias 29 c) +
  pairMulConstElab c pairWs + fermMulConstElab c fermWs

private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

theorem rnsMulConstLow29_cost (c : ℕ) (a : RnsVal) :
    CostIs (rnsMulConstLow29 c a) (rnsMulConstLow29Cost c) :=
  costIs_eq
    (CostIs.bind (costIs_eq (c₂ := evalPow2RowsCost 29 (nafPow2RowCount 29 c) (nafPow2Bias 29 c))
      (evalPow2Rows_cost (nafPow2Rows c (truncPow2 h29_le a.p2)) (nafPow2Bias 29 c))
      (by simp [nafPow2Rows_len])) fun _ =>
     CostIs.bind (pairMulConst_cost c pairWs_pos a.pairs) fun _ =>
     CostIs.bind (fermMulConst_cost c fermWs_pos a.ferms) fun _ => CostIs.pure _)
    (by simp [rnsMulConstLow29Cost, count_add_zero, count_add_assoc])

theorem rnsMulConstLow29_elab (c : ℕ) (a : RnsVal) :
    ElabSpec (rnsMulConstLow29 c a) (rnsMulConstLow29Elab c) :=
  ElabSpec.eq
    (ElabSpec.bind (ElabSpec.eq (l₂ := evalPow2RowsElab 29 (nafPow2RowCount 29 c) (nafPow2Bias 29 c))
      (evalPow2Rows_elab (nafPow2Rows c (truncPow2 h29_le a.p2)) (nafPow2Bias 29 c))
      (by simp [nafPow2Rows_len])) fun _ =>
     ElabSpec.bind (pairMulConst_elab c pairWs_pos a.pairs) fun _ =>
     ElabSpec.bind (fermMulConst_elab c fermWs_pos a.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsMulConstLow29Elab, Nat.add_assoc])

theorem rnsMulConstLow29_checked {aff : Prop} (c : ℕ) {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsMulConstLow29 c a) RnsAffine :=
  Checked.bind (evalPow2Rows_checked (nafPow2Rows c (truncPow2 h29_le a.p2)) (nafPow2Bias 29 c)
    fun h x hx => affine_nafPow2Rows c (affine_truncPow2 h29_le (ha h).1) x hx) fun _ hp2 =>
  Checked.bind (pairMulConst_checked c pairWs_pos (fun h => (ha h).2.1)) fun _ hpairs =>
  Checked.bind (fermMulConst_checked c fermWs_pos (fun h => (ha h).2.2)) fun _ hferms =>
  Checked.pure _ fun h => ⟨affine_pad29 (hp2 h), hpairs h, hferms h⟩

theorem rnsMulConstLow29_safe {n : ℕ} (c : ℕ) {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsMulConstLow29 c a) (fun m v => RnsReads m v) :=
  Safe.bind (evalPow2Rows_safe (nafPow2Rows c (truncPow2 h29_le a.p2)) (nafPow2Bias 29 c)
    fun x hx => reads_nafPow2Rows c (reads_truncPow2 h29_le ha.1) x hx) fun _ hm1 p2 hp2 =>
  Safe.bind (pairMulConst_safe c pairWs_pos (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hpairs =>
  Safe.bind (fermMulConst_safe c fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hferms =>
  Safe.pure _ fun _ hm4 =>
    ⟨reads_pad29 (fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4))),
     pairReads_mono (le_trans hm3 hm4) hpairs,
     fermReads_mono hm4 hferms⟩

set_option maxHeartbeats 4000000 in
theorem rnsMulConstLow29_sound (env : Environment K) (c : ℕ) {a : RnsVal} {va : ℤ}
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsMulConstLow29 c a) (fun r => Low29Represents env r ((c : ℤ) * va)) :=
  soundJudge.bind (evalPow2Rows_sound env h29_pos (nafPow2Rows c (truncPow2 h29_le a.p2)) (nafPow2Bias 29 c))
    fun p2 hp2 =>
  soundJudge.bind (pairMulConst_sound env c pairWs_pos ha.2.1) fun pairs hpairs =>
  soundJudge.bind (fermMulConst_sound env c fermWs_pos ha.2.2) fun ferms hferms =>
  soundJudge.pure _ ⟨by
    change (wordVal env (truncPow2 h29_le (pad29 p2)) : ℤ) ≡ (c : ℤ) * va [ZMOD (modVal .pow2 29 : ℤ)]
    rw [trunc29_pad29]
    exact hp2.trans ((listWordSum_nafPow2Rows env c (truncPow2 h29_le a.p2)).trans
      ((wordVal_truncPow2_mod env h29_le a.p2 ha.1).mul_left (c : ℤ))),
    hpairs, hferms⟩

set_option maxHeartbeats 4000000 in
theorem rnsMulConstLow29_complete (env : ProverEnvironment K) (c : ℕ) {a : RnsVal} {va : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsMulConstLow29 c a) (fun r => Low29Represents env.toEnvironment r ((c : ℤ) * va)) :=
  completeJudge.bind (evalPow2Rows_complete env h29_pos (nafPow2Rows c (truncPow2 h29_le a.p2)) (nafPow2Bias 29 c))
    fun p2 hp2 =>
  completeJudge.bind (pairMulConst_complete env c pairWs_pos ha.2.1) fun pairs hpairs =>
  completeJudge.bind (fermMulConst_complete env c fermWs_pos ha.2.2) fun ferms hferms =>
  completeJudge.pure _ ⟨by
    change (wordVal env.toEnvironment (truncPow2 h29_le (pad29 p2)) : ℤ) ≡ (c : ℤ) * va [ZMOD (modVal .pow2 29 : ℤ)]
    rw [trunc29_pad29]
    exact hp2.trans ((listWordSum_nafPow2Rows env.toEnvironment c (truncPow2 h29_le a.p2)).trans
      ((wordVal_truncPow2_mod env.toEnvironment h29_le a.p2 ha.1).mul_left (c : ℤ))),
    hpairs, hferms⟩

set_option maxHeartbeats 4000000 in
/-- Soundness wrapper for `rnsAssertQuadLinZeroP2 (pw := 29)` with a single `Low29Represents` linear operand. -/
theorem assertEdYLow29_sound (env : Environment K)
    (yR vR c2uR kYR : RnsVal) (qConst : ℕ) (vy vv vc vk : ℤ)
    (hy : RnsRepresents env yR vy) (hv : RnsRepresents env vR vv)
    (hc : Low29Represents env c2uR vc) (hk : RnsRepresents env kYR vk)
    (habs : 2 * |vy * vv + vc - (qConst : ℤ) * vk| < (rnsLimitTrunc 29 : ℤ)) :
    soundJudge env (rnsAssertQuadLinZeroP2 (pw := 29) h29_pos h29_le (.mul yR vR) [c2uR] [] kYR qConst 0)
      (fun _ => vy * vv + vc - (qConst : ℤ) * vk = 0) := by
  unfold rnsAssertQuadLinZeroP2
  refine soundJudge.bind (soundJudge.weaken (xorMulPow2Rows_sound env _ _) fun _ ⟨_, h⟩ =>
    h.trans ((wordVal_truncPow2_mod env h29_le yR.p2 hy.1).mul (wordVal_truncPow2_mod env h29_le vR.p2 hv.1)))
    fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env h29_pos _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairQuadLinZero_sound env pairWs_pos (.mul yR vR).toPair [c2uR.pairs] [] kYR.pairs qConst 0
    (vy * vv) vk [vc] [] ⟨_, _, hy.2.1, hv.2.1, rfl⟩ (.cons hc.2.1 .nil) .nil hk.2.1) fun _ hpair => ?_
  refine soundJudge.bind (assertFermVecQuadLinZero_sound env fermWs_pos (.mul yR vR).toFerm [c2uR.ferms] [] kYR.ferms qConst 0
    (vy * vv) vk [vc] [] ⟨_, _, hy.2.2, hv.2.2, rfl⟩ (.cons hc.2.2 .nil) .nil hk.2.2) fun _ hferm => ?_
  have hp2' : vy * vv + vc - (qConst : ℤ) * vk ≡ 0 [ZMOD (modVal .pow2 29 : ℤ)] := by
    have h1 := ((hqr.add (by simpa only [listWordSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hc.1)).add
      ((listWordSum_nafPow2Rows env (negModConst .pow2 29 qConst) (truncPow2 h29_le kYR.p2)).trans
        ((negModConst_mod .pow2 h29_pos qConst).mul (wordVal_truncPow2_mod env h29_le _ hk.1)))).sub_right
      (nafPow2Bias 29 (negModConst .pow2 29 qConst))
    have h2 : listWordSum env (qrows ++ [truncPow2 h29_le c2uR.p2] ++
        nafPow2Rows (negModConst .pow2 29 qConst) (truncPow2 h29_le kYR.p2)) -
        nafPow2Bias 29 (negModConst .pow2 29 qConst) ≡ 0 [ZMOD (modVal .pow2 29 : ℤ)] := by
      simpa [sub_zero, Nat.cast_zero] using hp2
    have hcong : listWordSum env (qrows ++ [truncPow2 h29_le c2uR.p2] ++
        nafPow2Rows (negModConst .pow2 29 qConst) (truncPow2 h29_le kYR.p2)) -
        nafPow2Bias 29 (negModConst .pow2 29 qConst) ≡
        vy * vv + vc - (qConst : ℤ) * vk [ZMOD (modVal .pow2 29 : ℤ)] := by
      rw [listWordSum_append, listWordSum_append]
      convert h1 using 1 <;> ring
    exact hcong.symm.trans h2
  have hzero := rns_trunc_eq_zero_of_abs_lt (pw := 29) h29_pos
    (by simpa [List.sum_cons, List.sum_nil, add_zero, sub_zero] using hp2')
    (by simpa [List.sum_cons, List.sum_nil, add_zero, sub_zero] using hpair)
    (by simpa [List.sum_cons, List.sum_nil, add_zero, sub_zero] using hferm)
    habs
  exact soundJudge.pure () hzero

set_option maxHeartbeats 4000000 in
/-- Completeness wrapper for `rnsAssertQuadLinZeroP2 (pw := 29)` with a single `Low29Represents` linear operand. -/
theorem assertEdYLow29_complete (env : ProverEnvironment K)
    (yR vR c2uR kYR : RnsVal) (qConst : ℕ) (vy vv vc vk : ℤ)
    (hy : RnsRepresents env.toEnvironment yR vy) (hv : RnsRepresents env.toEnvironment vR vv)
    (hc : Low29Represents env.toEnvironment c2uR vc) (hk : RnsRepresents env.toEnvironment kYR vk)
    (hzero : vy * vv + vc - (qConst : ℤ) * vk = 0) :
    completeJudge env (rnsAssertQuadLinZeroP2 (pw := 29) h29_pos h29_le (.mul yR vR) [c2uR] [] kYR qConst 0)
      (fun _ => True) := by
  set E := env.toEnvironment
  unfold rnsAssertQuadLinZeroP2
  refine completeJudge.bind (completeJudge.weaken (xorMulPow2Rows_complete env _ _) fun _ ⟨_, h⟩ =>
    h.trans ((wordVal_truncPow2_mod E h29_le yR.p2 hy.1).mul (wordVal_truncPow2_mod E h29_le vR.p2 hv.1)))
    fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env h29_pos _ _ (by
    have hc1 : listWordSum E [truncPow2 h29_le c2uR.p2] ≡ vc [ZMOD (modVal .pow2 29 : ℤ)] := by
      simpa only [listWordSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using hc.1
    have hneg : listWordSum E (nafPow2Rows (negModConst .pow2 29 qConst) (truncPow2 h29_le kYR.p2)) -
        (nafPow2Bias 29 (negModConst .pow2 29 qConst) : ℤ) ≡
        -(qConst : ℤ) * vk [ZMOD (modVal .pow2 29 : ℤ)] :=
      ((listWordSum_nafPow2Rows E (negModConst .pow2 29 qConst) (truncPow2 h29_le kYR.p2)).trans
        ((negModConst_mod .pow2 h29_pos qConst).mul (wordVal_truncPow2_mod E h29_le _ hk.1)))
    have h1 := (hqr.add hc1).add hneg
    have hcong : listWordSum E (qrows ++ [truncPow2 h29_le c2uR.p2] ++
        nafPow2Rows (negModConst .pow2 29 qConst) (truncPow2 h29_le kYR.p2)) -
        (nafPow2Bias 29 (negModConst .pow2 29 qConst) : ℤ) ≡
        vy * vv + vc - (qConst : ℤ) * vk [ZMOD (modVal .pow2 29 : ℤ)] := by
      rw [listWordSum_append, listWordSum_append]
      convert h1 using 1 <;> ring
    rw [hzero] at hcong
    exact hcong)) fun _ _ => ?_
  refine completeJudge.bind (assertPairQuadLinZero_complete env pairWs_pos (.mul yR vR).toPair [c2uR.pairs] [] kYR.pairs qConst 0
    (vy * vv) vk [vc] [] ⟨_, _, hy.2.1, hv.2.1, rfl⟩ (.cons hc.2.1 .nil) .nil hk.2.1
    (by simpa [List.sum_cons, List.sum_nil, add_zero, sub_zero] using hzero)) fun _ _ => ?_
  refine completeJudge.bind (assertFermVecQuadLinZero_complete env fermWs_pos (.mul yR vR).toFerm [c2uR.ferms] [] kYR.ferms qConst 0
    (vy * vv) vk [vc] [] ⟨_, _, hy.2.2, hv.2.2, rfl⟩ (.cons hc.2.2 .nil) .nil hk.2.2
    (by simpa [List.sum_cons, List.sum_nil, add_zero, sub_zero] using hzero)) fun _ _ => ?_
  exact completeJudge.pure () trivial

end Solution.BabyJubJubScalarMulFixedBaseGF2.C2uRLow29
