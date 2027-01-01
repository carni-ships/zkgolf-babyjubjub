import Solution.BabyJubJubScalarMulFixedBaseBLS12381.PairSlope

/-! The prover computes the unscaled ordinate separately for the next slope hint.
    This expression never appears in a constraint unless this is the final row.
    Each slope constraint uses the independently checked scaled chord instead. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

private def rawForm (n : ℕ) (b : Fin n → Wire) :
    (m : ℕ) → (Fin m → Wire) → (Fin m → Fin n → ℕ) → Wire
  | 0, _, _ => constWire 0
  | m + 1, a, t => a 0 * dot n b (t 0) + rawForm n b m (fun i => a i.succ) (fun i => t i.succ)

private theorem rawForm_reads {k n m : ℕ} {b : Fin n → Wire} {a : Fin m → Wire}
    (t : Fin m → Fin n → ℕ) (ha : ∀ i, Access.Reads k (a i)) (hb : ∀ j, Access.Reads k (b j)) :
    Access.Reads k (rawForm n b m a t) := by
  induction m with
  | zero => exact Access.constReads k _
  | succ m ih =>
    unfold rawForm
    exact Access.plus (Access.times (ha 0) (dot_reads (t 0) hb)) (ih _ (fun i => ha i.succ))

private theorem rawForm_eval (env : Environment Host) {n m : ℕ} {b : Fin n → Wire} {a : Fin m → Wire}
    (t : Fin m → Fin n → ℕ) {v : Fin m → ℤ} {w : Fin n → ℤ}
    (ha : ∀ i, (a i).eval env = (v i : Host)) (hb : ∀ j, (b j).eval env = (w j : Host)) :
    (rawForm n b m a t).eval env = (weighted v w t : Host) := by
  induction m with
  | zero => simp [rawForm,weighted,constWire,circuit_norm]
  | succ m ih =>
    unfold rawForm
    simp only [circuit_norm, ha, dot_eval env n b _ w hb,ih _ (fun i => ha i.succ)]
    unfold weighted
    rw [Fin.sum_univ_succ]
    push_cast
    rfl

private def rawDelta (lam : Lam) (x y : WideX) : H2 :=
  (rawForm 254 (singleDigits lam) 8 (fun i => x i - y i) (lowWeight 33 1),
   rawForm 254 (singleDigits lam) 8 (fun i => x i - y i) (highWeight 33 1))

private theorem rawDelta_spec (env : Environment Host) {lam : Lam} {x y : WideX} {l r s : ℕ} {X Y : Fq}
    (hl : LamAt env lam l) (hx : WideAt env x r X) (hy : WideAt env y s Y)
    (hr : r + s ≤ 22) :
    TightSpec env (rawDelta lam x y) 401091735847043972775273738248354185589541867248185091691223449 ((X - Y) * l) := by
  obtain ⟨v, hva, hv, he⟩ := wide_difference hx hy hr
  obtain ⟨w, hwb, hw, rfl'⟩ := singleDigits_at hl
  have ht := deltaMass
  simp only [tableSum_eq] at ht
  exact ⟨_,_,rawForm_eval env (lowWeight 33 1) hva hwb,rawForm_eval env (highWeight 33 1) hva hwb,
    deltaBound hv hw _ ht.1, deltaBound hv hw _ ht.2, by rw [weighted_eq 33 1 v w,he,rfl']⟩

def shadowDelta (last : Bool) (lam : Lam) (x y : WideX) : Circuit Host H2 :=
  if last then wideDelta lam x y else pure (rawDelta lam x y)

instance shadowDeltaCost (last : Bool) (lam : Lam) (x y : WideX) :
    Cost.HasCost (shadowDelta last lam x y) ⟨if last then 16 else 0,if last then 16 else 0⟩ := by
  cases last <;> unfold shadowDelta <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance

instance shadowDeltaMeta (last : Bool) (lam : Lam) (x y : WideX) :
    Metadata.Facts (shadowDelta last lam x y) := by
  cases last <;> unfold shadowDelta <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance

theorem shadowDelta_checked {aff : Prop} (last : Bool) (lam : Lam) (x y : WideX)
    (hl : aff → LamAffine lam) (hx : aff → ∀ i, Affine (x i)) (hy : aff → ∀ i, Affine (y i)) :
    Shape.Checked aff (shadowDelta last lam x y) (fun v => last = true → H2Affine v) := by
  cases last
  · exact Shape.Checked.pure _ (fun _ h => by simp at h)
  · unfold shadowDelta wideDelta bilinear
    simp only [if_true]
    apply Shape.Checked.bind (form_checked _ _ _ _ _ (fun h i => (hx h i).sub (hy h i)) (fun h => singleDigits_affine (hl h)))
    intro l hl'
    apply Shape.Checked.bind (form_checked _ _ _ _ _ (fun h i => (hx h i).sub (hy h i)) (fun h => singleDigits_affine (hl h)))
    intro r hr
    exact Shape.Checked.pure _ (fun h _ => ⟨hl' h,hr h⟩)

theorem shadowDelta_safe {k : ℕ} (last : Bool) {lam : Lam} {x y : WideX}
    (hl : LamReads k lam) (hx : ∀ i, Access.Reads k (x i)) (hy : ∀ i, Access.Reads k (y i)) :
    Access.Safe k (shadowDelta last lam x y) H2Reads := by
  cases last
  · have ha : ∀ i, Access.Reads k (x i - y i) := fun i => Access.minus (hx i) (hy i)
    have hb := singleDigits_reads hl
    exact Access.Safe.pure _ fun _ hk => H2Reads_later
      ⟨rawForm_reads (lowWeight 33 1) ha hb,rawForm_reads (highWeight 33 1) ha hb⟩ hk
  · exact wideDelta_safe hl hx hy

theorem shadowDelta_sound (env : Environment Host) (last : Bool) {lam : Lam} {x y : WideX} {l r s : ℕ} {X Y : Fq}
    (hl : LamAt env lam l) (hx : WideAt env x r X) (hy : WideAt env y s Y)
    (hr : r + s ≤ 22) :
    soundJudge env (shadowDelta last lam x y) (fun c => TightSpec env c 401091735847043972775273738248354185589541867248185091691223449 ((X - Y) * l)) := by
  cases last
  · exact soundJudge.pure _ (rawDelta_spec env hl hx hy hr)
  · exact wideDelta_sound env hl hx hy hr

theorem shadowDelta_complete (env : ProverEnvironment Host) (last : Bool) {lam : Lam} {x y : WideX} {l r s : ℕ} {X Y : Fq}
    (hl : LamAt env.toEnvironment lam l) (hx : WideAt env.toEnvironment x r X) (hy : WideAt env.toEnvironment y s Y)
    (hr : r + s ≤ 22) :
    completeJudge env (shadowDelta last lam x y) (fun c => TightSpec env.toEnvironment c 401091735847043972775273738248354185589541867248185091691223449 ((X - Y) * l)) := by
  cases last
  · exact completeJudge.pure _ (rawDelta_spec env.toEnvironment hl hx hy hr)
  · exact wideDelta_complete env hl hx hy hr

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding
