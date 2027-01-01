import Solution.BabyJubJubScalarMulFixedBaseBLS12381.FinalProduct

/-! Verify the final quotient from the last chord, avoiding a full v reduction. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Last

open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def emit (last : Bool) (l : Lam) (u : Limb4) (x : WideX) (y : Four) : Circuit Host Twelve := do
  if last then
    let z ← rows (fun i => digits u i - x i) (singleDigits l) 12 channel
    return strip z y
  else
    return fun _ => constWire 0

instance emitCost (last : Bool) (l : Lam) (u : Limb4) (x : WideX) (y : Four) :
    Cost.HasCost (emit last l u x y) ⟨if last then 96 else 0,if last then 96 else 0⟩ := by
  cases last <;> simp only [emit, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance emitMeta (last : Bool) (l : Lam) (u : Limb4) (x : WideX) (y : Four) :
    Metadata.Facts (emit last l u x y) := by
  cases last <;> simp only [emit, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem emit_checked {aff : Prop} (last : Bool) {l : Lam} {u : Limb4} {x : WideX} {y : Four}
    (hl : aff → LamAffine l) (hu : aff → Limb4Affine u) (hx : aff → ∀ i, Affine (x i))
    (hy : aff → ∀ i, Affine (y i)) :
    Shape.Checked aff (emit last l u x y) (fun z => ∀ i, Affine (z i)) := by
  unfold emit; split
  · apply Shape.Checked.bind (rows_checked _ _ _ _
      (fun h i => (digits_affine (hu h) i).sub (hx h i)) (fun h => singleDigits_affine (hl h)))
    intro z hz
    exact Shape.Checked.pure _ fun h => strip_checked (hz h) (hy h)
  · exact Shape.Checked.pure _ fun _ _ => Affine.const _

theorem emit_safe {k : ℕ} (last : Bool) {l : Lam} {u : Limb4} {x : WideX} {y : Four}
    (hl : LamReads k l) (hu : Limb4Reads k u) (hx : ∀ i, Access.Reads k (x i))
    (hy : ∀ i, Access.Reads k (y i)) :
    Access.Safe k (emit last l u x y) (fun n z => ∀ i, Access.Reads n (z i)) := by
  unfold emit; split
  · apply Access.Safe.bind (rows_safe _ _ (fun i => Access.minus (digits_reads hu i) (hx i))
      (singleDigits_reads hl))
    intro k1 hk1 z hz
    exact Access.Safe.pure _ fun j hj => strip_reads (fun i => Access.readsLater (hz i) hj)
      (fun i => Access.readsLater (hy i) (hk1.trans hj))
  · exact Access.Safe.pure _ fun _ _ _ => Access.constReads _ _

theorem emit_sound (env : Environment Host) (last : Bool) {l : Lam} {u : Limb4} {x : WideX} {y : Four}
    {L U r : ℕ} {X Y : Fq} (hl : LamAt env l L) (hu : WideAt env (digits u) 0 (U:Fq)) (hx : WideAt env x r X)
    (hr : r ≤ 22) (hy : last = true → Parts env y 88 Y) :
    soundJudge env (emit last l u x y) (fun z => last = true → TAt env z (((U:Fq)-X)*L-Y)) := by
  unfold emit; split
  · obtain ⟨v,hva,hv,he⟩ := wide_difference hu hx (by omega)
    obtain ⟨w,hwb,hw,hf⟩ := singleDigits_at hl
    apply soundJudge.bind (rows_sound env _ _ _ _ _ _ hva hwb)
    intro z hz
    exact soundJudge.pure _ fun h => strip_at hv hw he hf (hy h) hz
  · exact soundJudge.pure _ (by simp_all)

theorem emit_complete (env : ProverEnvironment Host) (last : Bool) {l : Lam} {u : Limb4} {x : WideX} {y : Four}
    {L U r : ℕ} {X Y : Fq} (hl : LamAt env.toEnvironment l L) (hu : WideAt env.toEnvironment (digits u) 0 (U:Fq))
    (hx : WideAt env.toEnvironment x r X) (hr : r ≤ 22) (hy : last = true → Parts env.toEnvironment y 88 Y) :
    completeJudge env (emit last l u x y) (fun z => last = true → TAt env.toEnvironment z (((U:Fq)-X)*L-Y)) := by
  unfold emit; split
  · obtain ⟨v,hva,hv,he⟩ := wide_difference hu hx (by omega)
    obtain ⟨w,hwb,hw,hf⟩ := singleDigits_at hl
    apply completeJudge.bind (rows_complete env _ _ _ _ _ _ hva hwb)
    intro z hz
    exact completeJudge.pure _ fun h => strip_at hv hw he hf (hy h) hz
  · exact completeJudge.pure _ (by simp_all)

private def residual (r t : H2) : H2 := (r.1 - t.1, r.2 - t.2)

private theorem residual_at {env : Environment Host} {r : H2} {x : WideX} {V X : Fq} {s : ℕ}
    (c : ℕ) (hr : FoldSpec env r 115 V) (hx : WideAt env x s X) (hs : s ≤ 22) :
    FoldSpec env (residual r (wideConstant c x)) 116 (V-c*X) := by
  have ht := wideConstant_at (a:=x) (x:=X) (env:=env) c (by
    obtain ⟨v,he,hv,hf⟩ := hx
    exact ⟨v,he,fun i => by have := hv i; omega,hf⟩)
  obtain ⟨rl,rh,hrl,hrh,hbrl,hbrh,rfl⟩ := hr
  obtain ⟨tl,th,htl,hth,hbtl,hbth,het⟩ := ht
  refine ⟨rl - tl, rh - th, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [residual, circuit_norm, hrl, htl, Int.cast_sub]
  · simp only [residual, circuit_norm, hrh, hth, Int.cast_sub]
  · rw [abs_lt] at hbrl hbtl ⊢; omega
  · rw [abs_lt] at hbrh hbth ⊢; omega
  · rw [← het]; push_cast; ring

def finalDiv (c : ℕ) (l : Lam) (v : Twelve) (x : WideX) : Circuit Host Unit := do
  let r ← bilinear 12 254 22 1 v (singleDigits l)
  check 116 (by decide) (residual r (wideConstant c x))

instance finalDivCost (c : ℕ) (l : Lam) (v : Twelve) (x : WideX) :
    Cost.HasCost (finalDiv c l v x) ⟨258,260⟩ := by unfold finalDiv; infer_instance

instance finalDivMeta (c : ℕ) (l : Lam) (v : Twelve) (x : WideX) :
    Metadata.Facts (finalDiv c l v x) := by unfold finalDiv; infer_instance

theorem finalDiv_checked {aff : Prop} (c : ℕ) {l : Lam} {v : Twelve} {x : WideX}
    (hl : aff → LamAffine l) (hv : aff → ∀ i, Affine (v i)) (hx : aff → ∀ i, Affine (x i)) :
    Shape.Checked aff (finalDiv c l v x) (fun _ => True) := by
  unfold finalDiv
  apply Shape.Checked.bind (bilinear_checked _ _ _ _ _ _ hv (fun h => singleDigits_affine (hl h)))
  intro r hr
  apply check_checked
  intro h
  have ht := wideConstant_affine c (hx h)
  exact ⟨(hr h).1.sub ht.1,(hr h).2.sub ht.2⟩

theorem finalDiv_safe {n : ℕ} (c : ℕ) {l : Lam} {v : Twelve} {x : WideX}
    (hl : LamReads n l) (hv : ∀ i, Access.Reads n (v i)) (hx : ∀ i, Access.Reads n (x i)) :
    Access.Safe n (finalDiv c l v x) (fun _ _ => True) := by
  unfold finalDiv
  apply Access.Safe.bind (bilinear_safe _ _ hv (singleDigits_reads hl))
  intro k hk r hr
  have ht := wideConstant_reads c (fun i => Access.readsLater (hx i) hk)
  exact check_safe _ _ ⟨Access.minus hr.1 ht.1, Access.minus hr.2 ht.2⟩

theorem finalDiv_sound (env : Environment Host) (c : ℕ) {l : Lam} {v : Twelve} {x : WideX}
    {L s : ℕ} {V X : Fq} (hl : LamAt env l L) (hv : TAt env v V) (hx : WideAt env x s X)
    (hs : s ≤ 22) :
    soundJudge env (finalDiv c l v x) (fun _ => V*L=(c:Fq)*X) := by
  obtain ⟨a,ha,ba,ea⟩ := hv
  obtain ⟨w,hw,bw,ew⟩ := singleDigits_at hl
  have hprod : soundJudge env (bilinear 12 254 22 1 v (singleDigits l))
      (fun r => FoldSpec env r 115 (V*L)) := by
    unfold bilinear
    apply soundJudge.bind (form_sound env _ _ _ _ _ _ _ ha hw); intro lo hlo
    apply soundJudge.bind (form_sound env _ _ _ _ _ _ _ ha hw); intro hi hhi
    exact soundJudge.pure _ (folded_at ba bw ea ew hlo hhi)
  unfold finalDiv
  apply soundJudge.bind hprod; intro r hr
  apply soundJudge.weaken (check_sound env _ _ _ _ (residual_at c hr hx hs))
  exact fun _ h => sub_eq_zero.mp h

theorem finalDiv_complete (env : ProverEnvironment Host) (c : ℕ) {l : Lam} {v : Twelve} {x : WideX}
    {L s : ℕ} {V X : Fq} (hl : LamAt env.toEnvironment l L) (hv : TAt env.toEnvironment v V)
    (hx : WideAt env.toEnvironment x s X) (hs : s ≤ 22) (hz : V*L=(c:Fq)*X) :
    completeJudge env (finalDiv c l v x) (fun _ => True) := by
  obtain ⟨a,ha,ba,ea⟩ := hv
  obtain ⟨w,hw,bw,ew⟩ := singleDigits_at hl
  have hprod : completeJudge env (bilinear 12 254 22 1 v (singleDigits l))
      (fun r => FoldSpec env.toEnvironment r 115 (V*L)) := by
    unfold bilinear
    apply completeJudge.bind (form_complete env _ _ _ _ _ _ _ ha hw); intro lo hlo
    apply completeJudge.bind (form_complete env _ _ _ _ _ _ _ ha hw); intro hi hhi
    exact completeJudge.pure _ (folded_at ba bw ea ew hlo hhi)
  unfold finalDiv
  apply completeJudge.bind hprod; intro r hr
  exact check_complete env _ _ _ _ (residual_at c hr hx hs) (sub_eq_zero.mpr hz)

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Last
