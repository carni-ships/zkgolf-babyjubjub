import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.RetainedSquareInterface
import Solution.BabyJubJubScalarMulGF2.RetainedSquareLow
import Solution.BabyJubJubScalarMulGF2.SquareCallerWords
import Solution.BabyJubJubScalarMulGF2.SquareCost
import Solution.BabyJubJubScalarMulGF2.TangentFastSkip

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

/-! ### Retained square semantics for skip-31 representations -/

theorem pairPrefix_representsSkip (env : Environment K) (x : ℤ) :
    ∀ (ws : List ℕ) (v : PairVec (ws ++ [31])), (∀ w ∈ ws, w ≠ 31) →
      PairRepresentsSkip 31 env v x → PairRepresents env (pairPrefix ws v) x
  | [], _, _, _ => trivial
  | w :: ws, v, hne, h => by
    cases v with
    | cons m f rest =>
      rcases h with ⟨hm, hf, hrest⟩
      have hf' : (wordVal env f : ℤ) ≡ x [ZMOD (modVal .ferm w : ℤ)] :=
        hf.resolve_left (hne w (List.mem_cons_self ..))
      exact ⟨hm, hf', pairPrefix_representsSkip env x ws rest
        (fun u hu => hne u (List.mem_cons_of_mem w hu)) hrest⟩

theorem pairLastM_representsSkip (env : Environment K) (x : ℤ) :
    ∀ (ws : List ℕ) (v : PairVec (ws ++ [31])),
      PairRepresentsSkip 31 env v x →
      (wordVal env (pairLastM ws v) : ℤ) ≡ x [ZMOD (modVal .mers 31 : ℤ)]
  | [], v, h => by cases v with | cons m _ _ => exact h.1
  | _ :: ws, v, h => by cases v with | cons _ _ rest => exact pairLastM_representsSkip env x ws rest h.2.2

private theorem squarePrefix_no31 : ∀ w ∈ squarePairPrefix, w ≠ 31 := by
  intro w hw
  simp only [squarePairPrefix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem forall2_map_left_sk {α β γ : Type} {f : α → β} {R : β → γ → Prop} {xs : List α} {ys : List γ}
    (h : List.Forall₂ (fun x y => R (f x) y) xs ys) : List.Forall₂ R (xs.map f) ys := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

private theorem pow2_congr_sk (env : Environment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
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
    (forall2_map_left_sk (hp.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  have hneg_map : neg.map (fun x => notWord (truncPow2 hle x.p2)) =
      (neg.map (fun x => truncPow2 hle x.p2)).map notWord := by rw [List.map_map]; rfl
  have hneg := listWordSum_map_notWord_pow2 env (neg.map (fun x => truncPow2 hle x.p2)) vneg
    (forall2_map_left_sk (hn.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  rw [← hneg_map, List.length_map] at hneg
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)).trans
    ((negModConst_mod .pow2 hpw qConst).mul (wordVal_truncPow2_mod env hle _ hk.1))
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right (-(neg.length : ℤ) - cBias)
  convert h1 using 1 <;> ring

private theorem qneg_digits_sk : (nafDigitsAux 31 0 (negModConst .pow2 31 q)).1 = [(0, true), (28, false)] := by decide

private theorem qneg_rows_sk (k : Word 31) : nafPow2Rows (negModConst .pow2 31 q) k = [notWord k, shlTruncWord 28 k] := by
  simp [nafPow2Rows, qneg_digits_sk, nafPow2Row, shlTruncWord]

private theorem qneg_bias_sk : nafPow2Bias 31 (negModConst .pow2 31 q) = -1 := by
  simp [nafPow2Bias, qneg_digits_sk]

private theorem bias_div_sk : (2^31 : ℤ) ∣ (4 * (q : ℤ) - 4 + 2^30) := by
  norm_num [Specs.BabyJubJub.q]

private theorem low_congr_sk (env : Environment K) {rows : List (Word 31)} {d e f k : RnsVal}
    {va vd ve vf vk : ℤ} (hrows : listWordSum env rows ≡ va * va [ZMOD (modVal .pow2 31 : ℤ)])
    (hd : RnsRepresentsSkip 31 env d vd) (he : RnsRepresentsSkip 31 env e ve)
    (hf : RnsRepresentsSkip 31 env f vf) (hk : RnsRepresentsSkip 31 env k vk) :
    listWordSum env (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2),
      notWord (truncPow2 (by simp [pow2W]) f.p2), notWord (truncPow2 (by simp [pow2W]) d.p2),
      notWord (truncPow2 (by simp [pow2W]) k.p2), shlTruncWord 28 (truncPow2 (by simp [pow2W]) k.p2)]) + 4 + (4 * (q : ℤ)) ≡
    va * va - (vd + ve + vf) - (q : ℤ) * vk + (4 * (q : ℤ)) [ZMOD (2^31 : ℤ)] := by
  have h := pow2_congr_sk env (pw := 31) (by decide) (by simp [pow2W])
    (qConst := q) (cBias := 4 * (q : ℤ)) hrows (pos := []) (neg := [d,e,f])
    (vpos := []) (vneg := [vd,ve,vf]) List.Forall₂.nil
    (List.Forall₂.cons hd (List.Forall₂.cons he (List.Forall₂.cons hf List.Forall₂.nil))) hk
  simp only [List.map_nil, List.map_cons, List.map_singleton, List.length_cons, List.length_nil,
    List.sum_nil, List.sum_cons, Nat.cast_one, qneg_rows_sk, qneg_bias_sk, modVal] at h
  simp only [List.append_nil, ← List.append_assoc, List.cons_append, List.nil_append] at h
  rw [List.append_assoc] at h
  simp only [List.cons_append, List.nil_append] at h
  simp only [listWordSum_append, listWordSum, add_zero] at h ⊢
  convert h using 1 <;> ring

theorem retainedSquareLow_sound_skip (env : Environment K) (a d e f k : RnsVal) (va vd ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env a va)
    (hd : RnsRepresentsSkip 31 env d vd) (he : RnsRepresentsSkip 31 env e ve)
    (hf : RnsRepresentsSkip 31 env f vf) (hk : RnsRepresentsSkip 31 env k vk) :
    soundJudge env (retainedSquareLow a d e f k)
      (fun _ => (2^31 : ℤ) ∣ va * va - (vd + ve + vf) - (q : ℤ) * vk + (4 * (q : ℤ))) := by
  unfold retainedSquareLow
  have hq : soundJudge env (quadPow2RowsP2 (pw := 31) (by simp [pow2W]) (.sqr a))
      (fun rs => listWordSum env rs ≡ va * va [ZMOD (modVal .pow2 31 : ℤ)]) := by
    exact soundJudge.weaken (xorSqrPow2Rows_sound env _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env (by simp [pow2W]) a.p2 ha.1).mul
        (wordVal_truncPow2_mod env (by simp [pow2W]) a.p2 ha.1))
  refine soundJudge.bind hq fun rows hrows => ?_
  refine soundJudge.weaken (assertLow_sound env (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2), notWord (truncPow2 (by simp [pow2W]) f.p2)]) _ _) fun _ hlow => ?_
  have hz := Int.modEq_zero_iff_dvd.mpr (dvd_add hlow bias_div_sk)
  have hc := low_congr_sk env hrows hd he hf hk
  have hz' : listWordSum env (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2),
    notWord (truncPow2 (by simp [pow2W]) f.p2), notWord (truncPow2 (by simp [pow2W]) d.p2),
    notWord (truncPow2 (by simp [pow2W]) k.p2), shlTruncWord 28 (truncPow2 (by simp [pow2W]) k.p2)]) + 4 + (4 * (q : ℤ)) ≡ 0 [ZMOD (2^31 : ℤ)] := by
    convert hz using 1 <;> simp only [List.append_assoc, List.cons_append, List.nil_append] <;> ring
  simpa using Int.modEq_zero_iff_dvd.mp (hc.symm.trans hz')

theorem retainedSquareLow_complete_skip (env : ProverEnvironment K) (a d e f k : RnsVal) (va vd ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va)
    (hd : RnsRepresentsSkip 31 env.toEnvironment d vd) (he : RnsRepresentsSkip 31 env.toEnvironment e ve)
    (hf : RnsRepresentsSkip 31 env.toEnvironment f vf) (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - (vd + ve + vf) - (q : ℤ) * vk + (4 * (q : ℤ)) = 0) :
    completeJudge env (retainedSquareLow a d e f k) (fun _ => True) := by
  unfold retainedSquareLow
  have hq : completeJudge env (quadPow2RowsP2 (pw := 31) (by simp [pow2W]) (.sqr a))
      (fun rs => listWordSum env.toEnvironment rs ≡ va * va [ZMOD (modVal .pow2 31 : ℤ)]) := by
    exact completeJudge.weaken (xorSqrPow2Rows_complete env _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env.toEnvironment (by simp [pow2W]) a.p2 ha.1).mul
        (wordVal_truncPow2_mod env.toEnvironment (by simp [pow2W]) a.p2 ha.1))
  refine completeJudge.bind hq fun rows hrows => ?_
  refine assertLow_complete env (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2), notWord (truncPow2 (by simp [pow2W]) f.p2)]) _ _ ?_
  have hc := low_congr_sk env.toEnvironment hrows hd he hf hk
  rw [hz] at hc
  have hdiv := Int.modEq_zero_iff_dvd.mp hc
  have h := dvd_sub hdiv bias_div_sk
  convert h using 1 <;> (try simp only [List.append_assoc, List.cons_append, List.nil_append]) <;> (try ring) <;> rfl

theorem retainedSquarePair_sound_skip (env : Environment K) {ws : List ℕ} (hws : AllPos ws)
    (hne : ∀ w ∈ ws, w ≠ 31)
    (a d e f k : PairVec (ws ++ [31])) (q : ℕ) (bias va vd ve vf vk : ℤ)
    (ha : PairRepresentsSkip 31 env a va) (hd : PairRepresentsSkip 31 env d vd)
    (he : PairRepresentsSkip 31 env e ve) (hf : PairRepresentsSkip 31 env f vf)
    (hk : PairRepresentsSkip 31 env k vk) :
    soundJudge env (retainedSquarePair hws a d e f k q bias) (fun _ =>
      (∀ m ∈ pairModList ws, (m : ℤ) ∣ va * va - vd - ve - vf - (q : ℤ) * vk + bias) ∧
      (modVal .mers 31 : ℤ) ∣ va * va - vd - ve - vf - (q : ℤ) * vk + bias) := by
  unfold retainedSquarePair
  refine soundJudge.bind (assertPairQuadLinZero_sound env hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws e, pairPrefix ws f] (pairPrefix ws k) q bias
    (va * va) vk [] [vd, ve, vf] ?_ ?_ ?_ (pairPrefix_representsSkip env vk ws k hne hk)) fun _ hp => ?_
  · exact ⟨va, pairPrefix_representsSkip env va ws a hne ha, rfl⟩
  · exact .nil
  · exact .cons (pairPrefix_representsSkip env vd ws d hne hd)
      (.cons (pairPrefix_representsSkip env ve ws e hne he)
        (.cons (pairPrefix_representsSkip env vf ws f hne hf) .nil))
  refine soundJudge.weaken (assertMersQuadLinZero_sound env (by decide)
    (some (pairLastM ws a, none)) [] [pairLastM ws d, pairLastM ws e, pairLastM ws f]
    (pairLastM ws k) q bias (va * va) vk [] [vd, ve, vf]
    ⟨va, pairLastM_representsSkip env va ws a ha, rfl⟩ .nil
    (.cons (pairLastM_representsSkip env vd ws d hd)
      (.cons (pairLastM_representsSkip env ve ws e he)
        (.cons (pairLastM_representsSkip env vf ws f hf) .nil)))
    (pairLastM_representsSkip env vk ws k hk)) fun _ hm => ?_
  simp only [List.sum_nil, List.sum_cons] at hp hm
  constructor
  · intro m hmem; convert hp m hmem using 1 <;> ring
  · convert hm using 1 <;> ring

theorem retainedSquarePair_complete_skip (env : ProverEnvironment K) {ws : List ℕ} (hws : AllPos ws)
    (hne : ∀ w ∈ ws, w ≠ 31)
    (a d e f k : PairVec (ws ++ [31])) (q : ℕ) (bias va vd ve vf vk : ℤ)
    (ha : PairRepresentsSkip 31 env.toEnvironment a va)
    (hd : PairRepresentsSkip 31 env.toEnvironment d vd)
    (he : PairRepresentsSkip 31 env.toEnvironment e ve)
    (hf : PairRepresentsSkip 31 env.toEnvironment f vf)
    (hk : PairRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - vd - ve - vf - (q : ℤ) * vk + bias = 0) :
    completeJudge env (retainedSquarePair hws a d e f k q bias) (fun _ => True) := by
  unfold retainedSquarePair
  have hz' : va * va + ([] : List ℤ).sum - [vd, ve, vf].sum - (q : ℤ) * vk + bias = 0 := by
    simp only [List.sum_nil, List.sum_cons]; linarith
  refine completeJudge.bind (assertPairQuadLinZero_complete env hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws e, pairPrefix ws f] (pairPrefix ws k) q bias
    (va * va) vk [] [vd, ve, vf] ?_ ?_ ?_
    (pairPrefix_representsSkip env.toEnvironment vk ws k hne hk) hz') fun _ _ => ?_
  · exact ⟨va, pairPrefix_representsSkip env.toEnvironment va ws a hne ha, rfl⟩
  · exact .nil
  · exact .cons (pairPrefix_representsSkip env.toEnvironment vd ws d hne hd)
      (.cons (pairPrefix_representsSkip env.toEnvironment ve ws e hne he)
        (.cons (pairPrefix_representsSkip env.toEnvironment vf ws f hne hf) .nil))
  exact assertMersQuadLinZero_complete env (by decide)
    (some (pairLastM ws a, none)) [] [pairLastM ws d, pairLastM ws e, pairLastM ws f]
    (pairLastM ws k) q bias (va * va) vk [] [vd, ve, vf]
    ⟨va, pairLastM_representsSkip env.toEnvironment va ws a ha, rfl⟩ .nil
    (.cons (pairLastM_representsSkip env.toEnvironment vd ws d hd)
      (.cons (pairLastM_representsSkip env.toEnvironment ve ws e he)
        (.cons (pairLastM_representsSkip env.toEnvironment vf ws f hf) .nil)))
    (pairLastM_representsSkip env.toEnvironment vk ws k hk) hz'

theorem retainedSquare_sound_skip (env : Environment K) (a d e f k : RnsVal) (va vd ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env a va)
    (hd : RnsRepresentsSkip 31 env d vd) (he : RnsRepresentsSkip 31 env e ve)
    (hf : RnsRepresentsSkip 31 env f vf) (hk : RnsRepresentsSkip 31 env k vk) :
    soundJudge env (retainedSquare a d e f k)
      (fun _ => squareRetainedModulus ∣ va * va - (vd + ve + vf) - (q : ℤ) * vk + (4 * (q : ℤ))) := by
  unfold retainedSquare
  refine soundJudge.bind (retainedSquareLow_sound_skip env a d e f k va vd ve vf vk ha hd he hf hk) fun _ hp => ?_
  refine soundJudge.bind (retainedSquarePair_sound_skip env squarePrefix_pos squarePrefix_no31 a.pairs d.pairs e.pairs f.pairs k.pairs q _ va vd ve vf vk ha.2.1 hd.2.1 he.2.1 hf.2.1 hk.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos (.sqr a.ferms) [] [d.ferms, e.ferms, f.ferms] k.ferms q _ (va*va) vk [] [vd,ve,vf]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hd.2.2 (List.Forall₂.cons he.2.2 (List.Forall₂.cons hf.2.2 List.Forall₂.nil))) hk.2.2) fun _ hferm => ?_
  apply square_retained_modulus_dvd _ hp
  · intro m hm
    convert hpair.1 m hm using 1 <;> ring
  · convert hpair.2 using 1 <;> ring
  · intro m hm
    simpa [add_assoc] using hferm m hm

theorem retainedSquare_complete_skip (env : ProverEnvironment K) (a d e f k : RnsVal) (va vd ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va)
    (hd : RnsRepresentsSkip 31 env.toEnvironment d vd) (he : RnsRepresentsSkip 31 env.toEnvironment e ve)
    (hf : RnsRepresentsSkip 31 env.toEnvironment f vf) (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - (vd + ve + vf) - (q : ℤ) * vk + (4 * (q : ℤ)) = 0) :
    completeJudge env (retainedSquare a d e f k) (fun _ => True) := by
  unfold retainedSquare
  refine completeJudge.bind (retainedSquareLow_complete_skip env a d e f k va vd ve vf vk ha hd he hf hk hz) fun _ _ => ?_
  refine completeJudge.bind (retainedSquarePair_complete_skip env squarePrefix_pos squarePrefix_no31 a.pairs d.pairs e.pairs f.pairs k.pairs q _ va vd ve vf vk ha.2.1 hd.2.1 he.2.1 hf.2.1 hk.2.1 (by linarith)) fun _ _ => ?_
  exact assertFermVecQuadLinZero_complete env fermWs_pos (.sqr a.ferms) [] [d.ferms, e.ferms, f.ferms] k.ferms q _ (va*va) vk [] [vd,ve,vf]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hd.2.2 (List.Forall₂.cons he.2.2 (List.Forall₂.cons hf.2.2 List.Forall₂.nil))) hk.2.2 (by simpa [add_assoc] using hz)





theorem word254_bound_sk (env : Environment K) (x : Word 254) :
    0 ≤ (wordVal env x : ℤ) ∧ (wordVal env x : ℤ) < certT := by
  constructor
  · exact Nat.cast_nonneg _
  · have h := wordVal_lt env x
    change (wordVal env x : ℤ) < (2 : ℤ)^254
    exact_mod_cast h







end GF2BatchTileTree.HighWindow
