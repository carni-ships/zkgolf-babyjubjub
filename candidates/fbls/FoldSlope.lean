import Solution.BabyJubJubScalarMulFixedBaseBLS12381.FoldSquare

/-! A folded Montgomery slope check and the deferred ordinate increments. -/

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

def difference (x y : Limb4) (i : Fin 4) : Wire :=
  (#v[x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2])[i]

theorem difference_affine {x y : Limb4} (hx : Limb4Affine x) (hy : Limb4Affine y) :
    ∀ i, Affine (difference x y i) := by
  intro i
  fin_cases i
  · exact hx.1.sub hy.1
  · exact hx.2.1.sub hy.2.1
  · exact hx.2.2.1.sub hy.2.2.1
  · exact hx.2.2.2.sub hy.2.2.2

theorem difference_reads {k : ℕ} {x y : Limb4} (hx : Limb4Reads k x) (hy : Limb4Reads k y) :
    ∀ i, Access.Reads k (difference x y i) := by
  intro i
  fin_cases i
  · exact Access.minus hx.1 hy.1
  · exact Access.minus hx.2.1 hy.2.1
  · exact Access.minus hx.2.2.1 hy.2.2.1
  · exact Access.minus hx.2.2.2 hy.2.2.2

theorem difference_at {env : Environment Host} {x y : Limb4} {vx vy : ℕ}
    (hx : Limb4At env x vx) (hy : Limb4At env y vy) :
    Parts env (difference x y) 66 ((vx : Fq) - vy) := by
  obtain ⟨h0,h1,h2,h3,rfl⟩ := hx
  obtain ⟨g0,g1,g2,g3,rfl⟩ := hy
  let t (a : Limb4) (i : Fin 4) : ℤ :=
    (((#v[a.1,a.2.1,a.2.2.1,a.2.2.2])[i]).eval env).val
  refine ⟨fun i => t x i - t y i, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [t,difference,circuit_norm]
  · intro i
    have hm : 0 ≤ t x i ∧ t x i < 2 ^ 66 ∧ 0 ≤ t y i ∧ t y i < 2 ^ 66 := by
      fin_cases i
      · change 0 ≤ ((x.1.eval env).val : ℤ) ∧ ((x.1.eval env).val : ℤ) < 2 ^ 66 ∧ 0 ≤ ((y.1.eval env).val : ℤ) ∧ ((y.1.eval env).val : ℤ) < 2 ^ 66
        omega
      · change 0 ≤ ((x.2.1.eval env).val : ℤ) ∧ ((x.2.1.eval env).val : ℤ) < 2 ^ 66 ∧ 0 ≤ ((y.2.1.eval env).val : ℤ) ∧ ((y.2.1.eval env).val : ℤ) < 2 ^ 66
        omega
      · change 0 ≤ ((x.2.2.1.eval env).val : ℤ) ∧ ((x.2.2.1.eval env).val : ℤ) < 2 ^ 66 ∧ 0 ≤ ((y.2.2.1.eval env).val : ℤ) ∧ ((y.2.2.1.eval env).val : ℤ) < 2 ^ 66
        omega
      · change 0 ≤ ((x.2.2.2.eval env).val : ℤ) ∧ ((x.2.2.2.eval env).val : ℤ) < 2 ^ 66 ∧ 0 ≤ ((y.2.2.2.eval env).val : ℤ) ∧ ((y.2.2.2.eval env).val : ℤ) < 2 ^ 66
        omega
    change |t x i - t y i| < 2 ^ 66
    rw [abs_lt]; omega
  · simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.val_zero, Fin.val_succ]
    norm_num [t]
    <;> ring

def delta (lam : Lam) (x y : Limb4) : Circuit Host H2 :=
  bilinear 4 127 66 2 (difference x y) (twoDigits lam)

instance deltaCost (lam : Lam) (x y : Limb4) : Cost.HasCost (delta lam x y) ⟨8, 8⟩ := by
  unfold delta; infer_instance

instance deltaMeta (lam : Lam) (x y : Limb4) : Metadata.Facts (delta lam x y) := by
  unfold delta; infer_instance

theorem delta_checked {aff : Prop} (lam : Lam) (x y : Limb4)
    (hl : aff → LamAffine lam) (hx : aff → Limb4Affine x) (hy : aff → Limb4Affine y) :
    Shape.Checked aff (delta lam x y) H2Affine :=
  bilinear_checked _ _ _ _ _ _ (fun h => difference_affine (hx h) (hy h)) (fun h => twoDigits_affine (hl h))

theorem delta_safe {k : ℕ} {lam : Lam} {x y : Limb4}
    (hl : LamReads k lam) (hx : Limb4Reads k x) (hy : Limb4Reads k y) :
    Access.Safe k (delta lam x y) H2Reads :=
  bilinear_safe _ _ (difference_reads hx hy) (twoDigits_reads hl)

theorem delta_sound (env : Environment Host) {lam : Lam} {x y : Limb4} {l vx vy : ℕ}
    (hl : LamAt env lam l) (hx : Limb4At env x vx) (hy : Limb4At env y vy) :
    soundJudge env (delta lam x y) (fun c => FoldSpec env c 75 (((vx : Fq) - vy) * l)) :=
  bilinear_sound env _ _ _ _ _ _ _ _ (difference_at hx hy) (twoDigits_at hl) 7 small4

theorem delta_complete (env : ProverEnvironment Host) {lam : Lam} {x y : Limb4} {l vx vy : ℕ}
    (hl : LamAt env.toEnvironment lam l) (hx : Limb4At env.toEnvironment x vx)
    (hy : Limb4At env.toEnvironment y vy) :
    completeJudge env (delta lam x y) (fun c => FoldSpec env.toEnvironment c 75 (((vx : Fq) - vy) * l)) :=
  bilinear_complete env _ _ _ _ _ _ _ _ (difference_at hx hy) (twoDigits_at hl) 7 small4


/-- H2AtSigned coordinates use radix 2^132. Rescale the upper word to 2^127. -/
def align (y : H2) : H2 := (y.1, constWire 32 * y.2)

theorem align_affine {y : H2} (h : H2Affine y) : H2Affine (align y) :=
  ⟨h.1, h.2.fconst_mul _⟩

theorem align_reads {k : ℕ} {y : H2} (h : H2Reads k y) : H2Reads k (align y) :=
  ⟨h.1, Access.times (Access.constReads k _) h.2⟩

theorem align_at {env : Environment Host} {y : H2} {v : ℤ} (h : H2AtSigned env y v) :
    FoldSpec env (align y) 5 (v : Fq) := by
  obtain ⟨lo,hi,hlo,hhi,rfl,h0,h1⟩ := h
  refine ⟨lo, 32 * hi, h0, ?_, hlo, ?_, ?_⟩
  · simp only [align, circuit_norm, constWire, h1]; push_cast; rfl
  · rw [abs_lt] at hhi ⊢; omega
  · push_cast; ring

def ordinate (sign : Bool) (r y0 s t : H2) : H2 :=
  if sign then (r.1 + (y0.1 + s.1) - t.1, r.2 + (y0.2 + s.2) - t.2)
  else (r.1 - (y0.1 + s.1) - t.1, r.2 - (y0.2 + s.2) - t.2)

theorem ordinate_affine (sign : Bool) {r y0 s t : H2}
    (hr : H2Affine r) (hy : H2Affine y0) (hs : H2Affine s) (ht : H2Affine t) :
    H2Affine (ordinate sign r y0 s t) := by
  cases sign
  · exact ⟨(hr.1.sub (hy.1.add hs.1)).sub ht.1, (hr.2.sub (hy.2.add hs.2)).sub ht.2⟩
  · exact ⟨(hr.1.add (hy.1.add hs.1)).sub ht.1, (hr.2.add (hy.2.add hs.2)).sub ht.2⟩

theorem ordinate_reads {k : ℕ} (sign : Bool) {r y0 s t : H2}
    (hr : H2Reads k r) (hy : H2Reads k y0) (hs : H2Reads k s) (ht : H2Reads k t) :
    H2Reads k (ordinate sign r y0 s t) := by
  cases sign
  · exact ⟨Access.minus (Access.minus hr.1 (Access.plus hy.1 hs.1)) ht.1,
           Access.minus (Access.minus hr.2 (Access.plus hy.2 hs.2)) ht.2⟩
  · exact ⟨Access.minus (Access.plus hr.1 (Access.plus hy.1 hs.1)) ht.1,
           Access.minus (Access.plus hr.2 (Access.plus hy.2 hs.2)) ht.2⟩

def TightSpec (env : Environment Host) (val : H2) (b : ℤ) (x : Fq) : Prop :=
  ∃ l h : ℤ, val.1.eval env = (l : Host) ∧ val.2.eval env = (h : Host) ∧
    |l| < b ∧ |h| < b ∧ ((l + 2 ^ 127 * h : ℤ) : Fq) = x

theorem ordinate_at {env : Environment Host} (sign : Bool) {r y0 s t : H2} {vr vy vs vt : Fq}
    (hr : TightSpec env r 401091735847043972775273738248354185589541867248185091691223449 vr) (hy : FoldSpec env y0 5 vy)
    (hs : TightSpec env s 401091735847043972775295516319837125651203523223060724856756634 vs) (ht : FoldSpec env t 5 vt) :
    FoldSpec env (ordinate sign r y0 s t) 82
      (vr + ((if sign then (1 : ℤ) else -1 : ℤ) : Fq) * (vy + vs) - vt) := by
  obtain ⟨rl,rh,hrl,hrh,brl,brh,rfl⟩ := hr
  obtain ⟨yl,yh,hyl,hyh,byl,byh,rfl⟩ := hy
  obtain ⟨sl,sh,hsl,hsh,bsl,bsh,rfl⟩ := hs
  obtain ⟨tl,th,htl,hth,btl,bth,rfl⟩ := ht
  let sg : ℤ := if sign then 1 else -1
  refine ⟨rl + sg * (yl + sl) - tl, rh + sg * (yh + sh) - th, ?_, ?_, ?_, ?_, ?_⟩
  · cases sign <;> simp only [sg, ordinate, circuit_norm, hrl, hyl, hsl, htl, Bool.false_eq_true, if_false, if_true] <;> push_cast <;> ring
  · cases sign <;> simp only [sg, ordinate, circuit_norm, hrh, hyh, hsh, hth, Bool.false_eq_true, if_false, if_true] <;> push_cast <;> ring
  · rw [abs_lt] at brl byl bsl btl ⊢; cases sign <;> simp only [sg, Bool.false_eq_true, if_false, if_true] <;> omega
  · rw [abs_lt] at brh byh bsh bth ⊢; cases sign <;> simp only [sg, Bool.false_eq_true, if_false, if_true] <;> omega
  · unfold sg; push_cast; ring


theorem sum_at {env : Environment Host} {step : ℕ} {s0 s1 : Wire} {v v0 v1 : ℤ} (hstep : step ≤ 22)
    (h0 : s0.eval env = (v0 : Host)) (h1 : s1.eval env = (v1 : Host))
    (hb0 : |v0| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134) (hb1 : |v1| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134)
    (he : v = v0 + 2 ^ 127 * v1) :
    TightSpec env (s0,s1) 401091735847043972775295516319837125651203523223060724856756634 (v : Fq) :=
  ⟨v0, v1, h0, h1, by omega, by omega, by rw [he]⟩

def vCheck (y0 sum : H2) (v : Limb4) : Circuit Host Unit :=
  check 82 (by decide) (ordinate true (constWire 0, constWire 0) (align y0) sum (split4 v))

instance vCheckCost (y0 sum : H2) (v : Limb4) : Cost.HasCost (vCheck y0 sum v) ⟨166,168⟩ := by
  unfold vCheck; infer_instance

instance vCheckMeta (y0 sum : H2) (v : Limb4) : Metadata.Facts (vCheck y0 sum v) := by
  unfold vCheck; infer_instance

theorem vCheck_checked {aff : Prop} {y0 sum : H2} {v : Limb4} (hy : aff → H2Affine y0)
    (hs : aff → H2Affine sum) (hv : aff → Limb4Affine v) :
    Shape.Checked aff (vCheck y0 sum v) (fun _ => True) :=
  check_checked _ _ _ (fun h => ordinate_affine true ⟨Affine.const _, Affine.const _⟩
    (align_affine (hy h)) (hs h) (split4_affine (hv h)))

theorem vCheck_safe {k : ℕ} {y0 sum : H2} {v : Limb4} (hy : H2Reads k y0)
    (hs : H2Reads k sum) (hv : Limb4Reads k v) :
    Access.Safe k (vCheck y0 sum v) (fun _ _ => True) :=
  check_safe _ _ (ordinate_reads true ⟨Access.constReads k _, Access.constReads k _⟩
    (align_reads hy) hs (split4_reads hv))

private theorem vCheck_at {env : Environment Host} {y0 sum : H2} {v : Limb4} {y s : ℤ} {n : ℕ}
    (hy : H2AtSigned env y0 y) (hs : TightSpec env sum 401091735847043972775295516319837125651203523223060724856756634 (s : Fq)) (hv : Limb4At env v n) :
    FoldSpec env (ordinate true (constWire 0, constWire 0) (align y0) sum (split4 v)) 82
      ((y : Fq) + s - n) := by
  have hz : TightSpec env (constWire 0, constWire 0) 401091735847043972775273738248354185589541867248185091691223449 0 :=
    ⟨0,0,by simp [constWire,circuit_norm],by simp [constWire,circuit_norm],by norm_num,by norm_num,by simp⟩
  simpa only [if_true, Int.cast_one, one_mul, zero_add] using
    ordinate_at true hz (align_at hy) hs (split4_at hv)

theorem vCheck_sound (env : Environment Host) {y0 sum : H2} {v : Limb4} {y s : ℤ} {n : ℕ}
    (hy : H2AtSigned env y0 y) (hs : TightSpec env sum 401091735847043972775295516319837125651203523223060724856756634 (s : Fq)) (hv : Limb4At env v n) :
    soundJudge env (vCheck y0 sum v) (fun _ => (y : Fq) + s - n = 0) :=
  check_sound env _ _ _ _ (vCheck_at hy hs hv)

theorem vCheck_complete (env : ProverEnvironment Host) {y0 sum : H2} {v : Limb4} {y s : ℤ} {n : ℕ}
    (hy : H2AtSigned env.toEnvironment y0 y) (hs : TightSpec env.toEnvironment sum 401091735847043972775295516319837125651203523223060724856756634 (s : Fq))
    (hv : Limb4At env.toEnvironment v n) (hz : (y : Fq) + s - n = 0) :
    completeJudge env (vCheck y0 sum v) (fun _ => True) :=
  check_complete env _ _ _ _ (vCheck_at hy hs hv) hz

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding
