import Solution.BabyJubJubScalarMulFixedBaseBLS12381.DeferredX

/-! Fold the final equations z*d + a = c*(x-u) modulo q.
The constant product c*(x-u) is affine in the limbs. -/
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

private def residue (c : ℕ) (i : Fin 8) : ℕ := (c * 2 ^ (33 * i.val)) % q
private def residueL (c : ℕ) (i : Fin 8) : ℕ := residue c i % 2 ^ 127
private def residueH (c : ℕ) (i : Fin 8) : ℕ := residue c i / 2 ^ 127

private theorem residue_eq (c : ℕ) (i : Fin 8) :
    (residueL c i : Fq) + 2 ^ 127 * (residueH c i : Fq) = (c : Fq) * 2 ^ (33 * i.val) := by
  have h : residueL c i + 2 ^ 127 * residueH c i = residue c i := Nat.mod_add_div _ _
  have hz := congrArg (fun z : ℕ => (z : Fq)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hz
  rw [hz, residue, ZMod.natCast_mod]
  push_cast
  rfl

def wideConstant (c : ℕ) (a : Fin 8 → Wire) : H2 :=
  (dot 8 a (residueL c), dot 8 a (residueH c))

theorem wideConstant_affine (c : ℕ) {a : Fin 8 → Wire} (ha : ∀ i, Affine (a i)) :
    H2Affine (wideConstant c a) :=
  ⟨dot_affine _ _ _ ha, dot_affine _ _ _ ha⟩

theorem wideConstant_reads {n : ℕ} (c : ℕ) {a : Fin 8 → Wire} (ha : ∀ i, Access.Reads n (a i)) :
    H2Reads n (wideConstant c a) :=
  ⟨dot_reads _ ha, dot_reads _ ha⟩

private theorem linear_bound (t : Fin 8 → ℕ) (ht : ∀ i, t i < 2 ^ 127)
    {v : Fin 8 → ℤ} (hv : ∀ i, |v i| < 5017514388237976600576) :
    |∑ i, (t i : ℤ) * v i| < 6829486688357932959223577806053789591277428535036313677594625 := by
  calc
    _ ≤ ∑ i, |(t i : ℤ) * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 8, (2 : ℤ) ^ 127 * 5017514388237976600576 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul (by exact_mod_cast (ht i).le) (hv i).le (abs_nonneg _) (by positivity)
    _ < _ := by norm_num

theorem wideConstant_at {env : Environment Host} (c : ℕ) {a : Fin 8 → Wire} {x : Fq}
    (ha : ∃ v : Fin 8 → ℤ, (∀ i, (a i).eval env = (v i : Host)) ∧
      (∀ i, |v i| < 5017514388237976600576) ∧ ((∑ i, (2 ^ (33 * i.val) : ℤ) * v i : ℤ) : Fq) = x) : TightSpec env (wideConstant c a) 6829486688357932959223577806053789591277428535036313677594625 (c * x) := by
  obtain ⟨v,hev,hv,rfl⟩ := ha
  have hL : ∀ i, residueL c i < 2 ^ 127 := fun _ => Nat.mod_lt _ (by decide)
  have hH : ∀ i, residueH c i < 2 ^ 127 := by
    intro i
    rw [residueH,Nat.div_lt_iff_lt_mul (by decide)]
    exact lt_trans (Nat.mod_lt _ (by decide : q > 0)) (by decide)
  refine ⟨_, _, dot_eval env _ _ _ _ hev, dot_eval env _ _ _ _ hev,
    linear_bound _ hL hv, linear_bound _ hH hv, ?_⟩
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (v i : Fq) * residue_eq c i

private def divResidual (r s t : H2) : H2 :=
  (r.1 + s.1 - t.1, r.2 + s.2 - t.2)

private theorem divResidual_affine {r s t : H2} (hr : H2Affine r) (hs : H2Affine s) (ht : H2Affine t) :
    H2Affine (divResidual r s t) :=
  ⟨(hr.1.add hs.1).sub ht.1,(hr.2.add hs.2).sub ht.2⟩

private theorem divResidual_reads {n : ℕ} {r s t : H2}
    (hr : H2Reads n r) (hs : H2Reads n s) (ht : H2Reads n t) :
    H2Reads n (divResidual r s t) :=
  ⟨Access.minus (Access.plus hr.1 hs.1) ht.1,Access.minus (Access.plus hr.2 hs.2) ht.2⟩

private theorem divResidual_at {env : Environment Host} {r s t : H2} {x y z : Fq}
    (hr : TightSpec env r 401091735847043972775273738248354185589541867248185091691223449 x) (hs : FoldSpec env s 5 y) (ht : TightSpec env t 6829486688357932959223577806053789591277428535036313677594625 z) :
    FoldSpec env (divResidual r s t) 81 (x+y-z) := by
  obtain ⟨rl,rh,hrl,hrh,hbrl,hbrh,rfl⟩ := hr
  obtain ⟨sl,sh,hsl,hsh,hbsl,hbsh,rfl⟩ := hs
  obtain ⟨tl,th,htl,hth,hbtl,hbth,rfl⟩ := ht
  refine ⟨rl + sl - tl, rh + sh - th, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [divResidual, circuit_norm, hrl, hsl, htl]; push_cast; rfl
  · simp only [divResidual, circuit_norm, hrh, hsh, hth]; push_cast; rfl
  · rw [abs_lt] at hbrl hbsl hbtl ⊢; omega
  · rw [abs_lt] at hbrh hbsh hbth ⊢; omega
  · push_cast; ring

def wideDiv (c : ℕ) (lam : Lam) (d x : WideX) (u a : Limb4) : Circuit Host Unit := do
  let r ← wideDelta lam d (digits (lit4 0))
  check 81 (by decide) (divResidual r (split4 a) (wideConstant c (fun i => x i - digits u i)))

instance wideDivCost (c : ℕ) (lam : Lam) (d x : WideX) (u a : Limb4) :
    Cost.HasCost (wideDiv c lam d x u a) ⟨180,182⟩ := by
  unfold wideDiv; infer_instance

instance wideDivMeta (c : ℕ) (lam : Lam) (d x : WideX) (u a : Limb4) :
    Metadata.Facts (wideDiv c lam d x u a) := by
  unfold wideDiv; infer_instance

theorem wideDiv_checked {aff : Prop} (c : ℕ) {lam : Lam} {d x : WideX} {u a : Limb4}
    (hl : aff → LamAffine lam) (hd : aff → ∀ i, Affine (d i)) (hx : aff → ∀ i, Affine (x i))
    (hu : aff → Limb4Affine u) (ha : aff → Limb4Affine a) :
    Shape.Checked aff (wideDiv c lam d x u a) (fun _ => True) := by
  unfold wideDiv
  apply Shape.Checked.bind (wideDelta_checked _ _ _ hl hd (fun _ => digits_affine (lit4_affine 0)))
  intro r hr
  exact check_checked _ _ _ (fun h => divResidual_affine (hr h) (split4_affine (ha h))
    (wideConstant_affine _ (fun i => (hx h i).sub (digits_affine (hu h) i))))

theorem wideDiv_safe {n : ℕ} (c : ℕ) {lam : Lam} {d x : WideX} {u a : Limb4}
    (hl : LamReads n lam) (hd : ∀ i, Access.Reads n (d i)) (hx : ∀ i, Access.Reads n (x i))
    (hu : Limb4Reads n u) (ha : Limb4Reads n a) :
    Access.Safe n (wideDiv c lam d x u a) (fun _ _ => True) := by
  unfold wideDiv
  apply Access.Safe.bind (wideDelta_safe hl hd (digits_reads (lit4_reads _ _)))
  intro j hj r hr
  exact check_safe _ _ (divResidual_reads hr (split4_reads (Limb4Reads_later ha hj))
    (wideConstant_reads _ (fun i => Access.minus (Access.readsLater (hx i) hj) (digits_reads (Limb4Reads_later hu hj) i))))

theorem wideDiv_sound (env : Environment Host) (c : ℕ) {lam : Lam} {d x : WideX} {u a : Limb4}
    {l vu va r s : ℕ} {vd vx : Fq} (hl : LamAt env lam l) (hd : WideAt env d r vd) (hx : WideAt env x s vx)
    (hu : Limb4At env u vu) (ha : Limb4At env a va) (hD : r ≤ 22) (hX : s ≤ 22) :
    soundJudge env (wideDiv c lam d x u a)
      (fun _ => (vd : Fq) * l + va = (c : Fq) * (vx - (vu : Fq))) := by
  unfold wideDiv
  apply soundJudge.bind (wideDelta_sound env hl hd (digits_at (lit4_at env 0 (by decide))) hD)
  intro r hr
  simp only [Nat.cast_zero,sub_zero] at hr
  apply soundJudge.weaken (check_sound env _ _ _ _ (divResidual_at hr (split4_at ha)
    (wideConstant_at c (wide_difference hx (digits_at hu) hX))))
  exact fun _ h => sub_eq_zero.mp h

theorem wideDiv_complete (env : ProverEnvironment Host) (c : ℕ) {lam : Lam} {d x : WideX} {u a : Limb4}
    {l vu va r s : ℕ} {vd vx : Fq} (hl : LamAt env.toEnvironment lam l) (hd : WideAt env.toEnvironment d r vd)
    (hx : WideAt env.toEnvironment x s vx) (hu : Limb4At env.toEnvironment u vu)
    (ha : Limb4At env.toEnvironment a va) (hD : r ≤ 22) (hX : s ≤ 22)
    (hz : (vd : Fq) * l + va = (c : Fq) * (vx - (vu : Fq))) :
    completeJudge env (wideDiv c lam d x u a) (fun _ => True) := by
  unfold wideDiv
  apply completeJudge.bind (wideDelta_complete env hl hd (digits_at (lit4_at env.toEnvironment 0 (by decide))) hD)
  intro r hr
  simp only [Nat.cast_zero,sub_zero] at hr
  exact check_complete env _ _ _ _ (divResidual_at hr (split4_at ha)
    (wideConstant_at c (wide_difference hx (digits_at hu) hX))) (sub_eq_zero.mpr hz)

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding
