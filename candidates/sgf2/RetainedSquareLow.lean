import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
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
import Solution.BabyJubJubScalarMulGF2.RetainedCRT


section




namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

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

private theorem bias_div : (2^31 : ℤ) ∣ (4 * (q : ℤ) - 4 + 2^30) := by
  norm_num [Specs.BabyJubJub.q]

private theorem low_congr (env : Environment K) {rows : List (Word 31)} {d e f k : RnsVal}
    {va vd ve vf vk : ℤ} (hrows : listWordSum env rows ≡ va * va [ZMOD (modVal .pow2 31 : ℤ)])
    (hd : RnsRepresents env d vd) (he : RnsRepresents env e ve) (hf : RnsRepresents env f vf) (hk : RnsRepresents env k vk) :
    listWordSum env (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2),
      notWord (truncPow2 (by simp [pow2W]) f.p2), notWord (truncPow2 (by simp [pow2W]) d.p2),
      notWord (truncPow2 (by simp [pow2W]) k.p2), shlTruncWord 28 (truncPow2 (by simp [pow2W]) k.p2)]) + 4 + (4 * (q : ℤ)) ≡
    va * va - (vd + ve + vf) - (q : ℤ) * vk + (4 * (q : ℤ)) [ZMOD (2^31 : ℤ)] := by
  have h := pow2_congr env (pw := 31) (by decide) (by simp [pow2W])
    (qConst := q) (cBias := 4 * (q : ℤ)) hrows (pos := []) (neg := [d,e,f])
    (vpos := []) (vneg := [vd,ve,vf]) List.Forall₂.nil (List.Forall₂.cons hd (List.Forall₂.cons he (List.Forall₂.cons hf List.Forall₂.nil))) hk
  simp only [List.map_nil, List.map_cons, List.map_singleton, List.length_cons, List.length_nil,
    List.sum_nil, List.sum_cons, Nat.cast_one, qneg_rows, qneg_bias, modVal] at h
  simp only [List.append_nil, ← List.append_assoc, List.cons_append, List.nil_append] at h
  rw [List.append_assoc] at h
  simp only [List.cons_append, List.nil_append] at h
  simp only [listWordSum_append, listWordSum, add_zero] at h ⊢
  convert h using 1 <;> ring


def retainedSquareLow (a d e f k : RnsVal) : Circuit K Unit := do
  let rows ← quadPow2RowsP2 (pw := 31) (by simp [pow2W]) (.sqr a)
  assertLow (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2), notWord (truncPow2 (by simp [pow2W]) f.p2)]) (truncPow2 (by simp [pow2W]) d.p2) (truncPow2 (by simp [pow2W]) k.p2)

theorem retainedSquareLow_sound (env : Environment K) (a d e f k : RnsVal) (va vd ve vf vk : ℤ)
    (ha : RnsRepresents env a va)
    (hd : RnsRepresents env d vd) (he : RnsRepresents env e ve) (hf : RnsRepresents env f vf) (hk : RnsRepresents env k vk) :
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
  have hz := Int.modEq_zero_iff_dvd.mpr (dvd_add hlow bias_div)
  have hc := low_congr env hrows hd he hf hk
  have hz' : listWordSum env (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2),
    notWord (truncPow2 (by simp [pow2W]) f.p2), notWord (truncPow2 (by simp [pow2W]) d.p2),
    notWord (truncPow2 (by simp [pow2W]) k.p2), shlTruncWord 28 (truncPow2 (by simp [pow2W]) k.p2)]) + 4 + (4 * (q : ℤ)) ≡ 0 [ZMOD (2^31 : ℤ)] := by
    convert hz using 1 <;> simp only [List.append_assoc, List.cons_append, List.nil_append] <;> ring
  simpa using Int.modEq_zero_iff_dvd.mp (hc.symm.trans hz')

theorem retainedSquareLow_complete (env : ProverEnvironment K) (a d e f k : RnsVal) (va vd ve vf vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va)
    (hd : RnsRepresents env.toEnvironment d vd) (he : RnsRepresents env.toEnvironment e ve) (hf : RnsRepresents env.toEnvironment f vf) (hk : RnsRepresents env.toEnvironment k vk)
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
  have hc := low_congr env.toEnvironment hrows hd he hf hk
  rw [hz] at hc
  have hdiv := Int.modEq_zero_iff_dvd.mp hc
  have h := dvd_sub hdiv bias_div
  convert h using 1 <;> (try simp only [List.append_assoc, List.cons_append, List.nil_append]) <;> (try ring) <;> rfl

end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara Solution.BabyJubJubScalarMulGF2.GF2RnsVec
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem squarePrefix_pos : AllPos squarePairPrefix := by
  intro w hw
  simp only [squarePairPrefix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

def retainedSquare (a d e f k : RnsVal) : Circuit K Unit := do
  retainedSquareLow a d e f k
  retainedSquarePair squarePrefix_pos a.pairs d.pairs e.pairs f.pairs k.pairs q (4 * (q : ℤ))
  assertFermVecQuadLinZero fermWs_pos (.sqr a.ferms) [] [d.ferms, e.ferms, f.ferms] k.ferms q (4 * (q : ℤ))

theorem retainedSquare_sound (env : Environment K) (a d e f k : RnsVal) (va vd ve vf vk : ℤ)
    (ha : RnsRepresents env a va)
    (hd : RnsRepresents env d vd) (he : RnsRepresents env e ve) (hf : RnsRepresents env f vf) (hk : RnsRepresents env k vk) :
    soundJudge env (retainedSquare a d e f k)
      (fun _ => squareRetainedModulus ∣ va * va - (vd + ve + vf) - (q : ℤ) * vk + (4 * (q : ℤ))) := by
  unfold retainedSquare
  refine soundJudge.bind (retainedSquareLow_sound env a d e f k va vd ve vf vk ha hd he hf hk) fun _ hp => ?_
  refine soundJudge.bind (retainedSquarePair_sound env squarePrefix_pos a.pairs d.pairs e.pairs f.pairs k.pairs q _ va vd ve vf vk ha.2.1 hd.2.1 he.2.1 hf.2.1 hk.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos (.sqr a.ferms) [] [d.ferms, e.ferms, f.ferms] k.ferms q _ (va*va) vk [] [vd,ve,vf]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hd.2.2 (List.Forall₂.cons he.2.2 (List.Forall₂.cons hf.2.2 List.Forall₂.nil))) hk.2.2) fun _ hferm => ?_
  apply square_retained_modulus_dvd _ hp
  · intro m hm
    convert hpair.1 m hm using 1 <;> ring
  · convert hpair.2 using 1 <;> ring
  · intro m hm
    simpa [add_assoc] using hferm m hm

theorem retainedSquare_complete (env : ProverEnvironment K) (a d e f k : RnsVal) (va vd ve vf vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va)
    (hd : RnsRepresents env.toEnvironment d vd) (he : RnsRepresents env.toEnvironment e ve) (hf : RnsRepresents env.toEnvironment f vf) (hk : RnsRepresents env.toEnvironment k vk)
    (hz : va * va - (vd + ve + vf) - (q : ℤ) * vk + (4 * (q : ℤ)) = 0) :
    completeJudge env (retainedSquare a d e f k) (fun _ => True) := by
  unfold retainedSquare
  refine completeJudge.bind (retainedSquareLow_complete env a d e f k va vd ve vf vk ha hd he hf hk hz) fun _ _ => ?_
  refine completeJudge.bind (retainedSquarePair_complete env squarePrefix_pos a.pairs d.pairs e.pairs f.pairs k.pairs q _ va vd ve vf vk ha.2.1 hd.2.1 he.2.1 hf.2.1 hk.2.1 (by linarith)) fun _ _ => ?_
  exact assertFermVecQuadLinZero_complete env fermWs_pos (.sqr a.ferms) [] [d.ferms, e.ferms, f.ferms] k.ferms q _ (va*va) vk [] [vd,ve,vf]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hd.2.2 (List.Forall₂.cons he.2.2 (List.Forall₂.cons hf.2.2 List.Forall₂.nil))) hk.2.2 (by simpa [add_assoc] using hz)

end GF2BatchTileTree.HighWindow

end
