import Solution.BabyJubJubScalarMulFixedBaseBLS12381.FineDigits

/-! Folding the Montgomery square equation avoids unpacking a 254-bit quotient. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

def lamDigits (x : Limb16) (i : Fin 16) : Wire :=
  (#v[x.l0, x.l1, x.l2, x.l3, x.l4, x.l5, x.l6, x.l7, x.l8, x.l9, x.l10, x.l11,
      x.l12, x.l13, x.l14, x.l15])[i]

theorem lamDigits_affine {x : Limb16} (h : Limb16Affine x) : ∀ i, Affine (lamDigits x i) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  intro i; fin_cases i <;> assumption

theorem lamDigits_reads {n : ℕ} {x : Limb16} (h : Limb16Reads n x) :
    ∀ i, Access.Reads n (lamDigits x i) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  intro i; fin_cases i <;> assumption

set_option maxHeartbeats 1000000 in
theorem lamDigits_at {env : Environment Host} {x : Limb16} {v : ℕ} (h : Limb16At env x v) :
    Parts env (lamDigits x) 16 (v : Fq) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,hv⟩ := h
  refine ⟨fun i => ((lamDigits x i).eval env).val, ?_, ?_, ?_⟩
  · intro i; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro i
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have h15' := h15.trans (by decide : 2 ^ 14 < 2 ^ 16)
    have hj : ((lamDigits x i).eval env).val < 2 ^ 16 := by fin_cases i <;> assumption
    exact_mod_cast hj
  · suffices he : (∑ i, (2 ^ (16 * i.val) : ℤ) * ((lamDigits x i).eval env).val : ℤ) = v by
      rw [he, Int.cast_natCast]
    rw [← hv]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.val_zero, Fin.val_succ]
    norm_num [lamDigits]
    <;> ring

def split4 (x : Limb4) : H2 :=
  (x.1 + constWire (2 ^ 66) * x.2.1, constWire 32 * x.2.2.1 + constWire (2 ^ 71) * x.2.2.2)

theorem split4_affine {x : Limb4} (h : Limb4Affine x) : H2Affine (split4 x) :=
  ⟨h.1.add (h.2.1.fconst_mul _), (h.2.2.1.fconst_mul _).add (h.2.2.2.fconst_mul _)⟩

theorem split4_reads {n : ℕ} {x : Limb4} (h : Limb4Reads n x) : H2Reads n (split4 x) :=
  ⟨Access.plus h.1 (Access.times (Access.constReads n _) h.2.1),
   Access.plus (Access.times (Access.constReads n _) h.2.2.1)
     (Access.times (Access.constReads n _) h.2.2.2)⟩

theorem split4_at {env : Environment Host} {x : Limb4} {v : ℕ} (h : Limb4At env x v) :
    FoldSpec env (split4 x) 5 (v : Fq) := by
  obtain ⟨h0,h1,h2,h3,hv⟩ := h
  let l : ℤ := (x.1.eval env).val + 2 ^ 66 * ((x.2.1.eval env).val : ℤ)
  let hi : ℤ := 32 * ((x.2.2.1.eval env).val : ℤ) + 2 ^ 71 * ((x.2.2.2.eval env).val : ℤ)
  refine ⟨l, hi, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [split4, constWire, Expression.eval, l]; push_cast; simp only [ZMod.natCast_zmod_val]
  · simp only [split4, constWire, Expression.eval, hi]; push_cast; simp only [ZMod.natCast_zmod_val]
  · rw [abs_lt]; unfold l; omega
  · rw [abs_lt]; unfold hi; omega
  · have he : l + 2 ^ 127 * hi = (v : ℤ) := by
      unfold l hi; rw [← hv]; push_cast; ring
    rw [he, Int.cast_natCast]


private def residual (r a b c : H2) : H2 :=
  (r.1 - a.1 - b.1 - c.1 - constWire 168698, r.2 - a.2 - b.2 - c.2)

private theorem residual_affine {r a b c : H2}
    (hr : H2Affine r) (ha : H2Affine a) (hb : H2Affine b) (hc : H2Affine c) :
    H2Affine (residual r a b c) :=
  ⟨(((hr.1.sub ha.1).sub hb.1).sub hc.1).sub (Affine.const _), ((hr.2.sub ha.2).sub hb.2).sub hc.2⟩

private theorem residual_reads {n : ℕ} {r a b c : H2}
    (hr : H2Reads n r) (ha : H2Reads n a) (hb : H2Reads n b) (hc : H2Reads n c) :
    H2Reads n (residual r a b c) :=
  ⟨Access.minus (Access.minus (Access.minus (Access.minus hr.1 ha.1) hb.1) hc.1) (Access.constReads n _),
   Access.minus (Access.minus (Access.minus hr.2 ha.2) hb.2) hc.2⟩

private theorem residual_at {env : Environment Host} {r a b c : H2} {x va vb vc : Fq}
    (hr : FoldSpec env r 28 x) (ha : FoldSpec env a 5 va) (hb : FoldSpec env b 5 vb)
    (hc : FoldSpec env c 5 vc) :
    FoldSpec env (residual r a b c) 29 (x - va - vb - vc - 168698) := by
  obtain ⟨rl,rh,hrl,hrh,hbrl,hbrh,rfl⟩ := hr
  obtain ⟨al,ah,hal,hah,hbal,hbah,rfl⟩ := ha
  obtain ⟨bl,bh,hbl,hbh,hbbl,hbbh,rfl⟩ := hb
  obtain ⟨cl,ch,hcl,hch,hbcl,hbch,rfl⟩ := hc
  refine ⟨rl - al - bl - cl - 168698, rh - ah - bh - ch, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [residual, constWire, circuit_norm, hrl, hal, hbl, hcl]; push_cast; rfl
  · simp only [residual, circuit_norm, hrh, hah, hbh, hch]; push_cast; rfl
  · rw [abs_lt] at hbrl hbal hbbl hbcl ⊢; omega
  · rw [abs_lt] at hbrh hbah hbbh hbch ⊢; omega
  · push_cast; ring

def squareCheck (lam : Lam) (xP xQ xN : Limb4) : Circuit Host Unit := do
  let sq ← bilinear 16 127 16 2 (lamDigits lam.1) (twoDigits lam)
  check 29 (by decide) (residual sq (split4 xP) (split4 xQ) (split4 xN))

instance squareCheckCost (lam : Lam) (xP xQ xN : Limb4) :
    Cost.HasCost (squareCheck lam xP xQ xN) ⟨92, 94⟩ := by
  unfold squareCheck; infer_instance

instance squareCheckMeta (lam : Lam) (xP xQ xN : Limb4) :
    Metadata.Facts (squareCheck lam xP xQ xN) := by
  unfold squareCheck; infer_instance

theorem squareCheck_checked {aff : Prop} (lam : Lam) (xP xQ xN : Limb4)
    (hl : aff → LamAffine lam) (hp : aff → Limb4Affine xP)
    (hq : aff → Limb4Affine xQ) (hn : aff → Limb4Affine xN) :
    Shape.Checked aff (squareCheck lam xP xQ xN) (fun _ => True) := by
  unfold squareCheck
  have ha := fun h => lamDigits_affine (hl h).1
  apply Shape.Checked.bind (bilinear_checked _ _ _ _ _ _ ha (fun h => twoDigits_affine (hl h)))
  intro r hr
  exact check_checked _ _ _ (fun h => residual_affine (hr h) (split4_affine (hp h))
    (split4_affine (hq h)) (split4_affine (hn h)))

theorem squareCheck_safe {k : ℕ} {lam : Lam} {xP xQ xN : Limb4}
    (hl : LamReads k lam) (hp : Limb4Reads k xP)
    (hq : Limb4Reads k xQ) (hn : Limb4Reads k xN) :
    Access.Safe k (squareCheck lam xP xQ xN) (fun _ _ => True) := by
  unfold squareCheck
  apply Access.Safe.bind (bilinear_safe _ _ (lamDigits_reads hl.1) (twoDigits_reads hl))
  intro k1 h1 r hr
  exact check_safe _ _ (residual_reads hr (split4_reads (Limb4Reads_later hp h1))
    (split4_reads (Limb4Reads_later hq h1)) (split4_reads (Limb4Reads_later hn h1)))

theorem squareCheck_sound (env : Environment Host) {lam : Lam} {xP xQ xN : Limb4}
    {l p q' n : ℕ} (hl : LamAt env lam l) (hp : Limb4At env xP p)
    (hq : Limb4At env xQ q') (hn : Limb4At env xN n) :
    soundJudge env (squareCheck lam xP xQ xN)
      (fun _ => (l : Fq) * l - p - q' - n - 168698 = 0) := by
  unfold squareCheck
  apply soundJudge.bind (bilinear_sound env _ _ _ _ _ _ _ _ (lamDigits_at hl.1) (twoDigits_at hl) 10 small16)
  intro r hr
  exact check_sound env _ _ _ _ (residual_at hr (split4_at hp) (split4_at hq) (split4_at hn))

theorem squareCheck_complete (env : ProverEnvironment Host) {lam : Lam} {xP xQ xN : Limb4}
    {l p q' n : ℕ} (hl : LamAt env.toEnvironment lam l) (hp : Limb4At env.toEnvironment xP p)
    (hq : Limb4At env.toEnvironment xQ q') (hn : Limb4At env.toEnvironment xN n)
    (hz : (l : Fq) * l - p - q' - n - 168698 = 0) :
    completeJudge env (squareCheck lam xP xQ xN) (fun _ => True) := by
  unfold squareCheck
  apply completeJudge.bind (bilinear_complete env _ _ _ _ _ _ _ _ (lamDigits_at hl.1) (twoDigits_at hl) 10 small16)
  intro r hr
  exact check_complete env _ _ _ _ (residual_at hr (split4_at hp) (split4_at hq) (split4_at hn)) hz

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding
