import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Shared


namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Paired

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
set_option maxHeartbeats 1600000


def scaled (s : Bool) (y : H2) : H2 :=
  (constWire (scale s) * y.1, constWire (if s then 1 else 2^50) * y.2)

theorem scaled_affine (s : Bool) {y : H2} (h : H2Affine y) : H2Affine (scaled s y) :=
  ⟨h.1.fconst_mul _,h.2.fconst_mul _⟩

theorem scaled_reads (s : Bool) {k : ℕ} {y : H2} (h : H2Reads k y) : H2Reads k (scaled s y) :=
  ⟨Access.times (Access.constReads k _) h.1,Access.times (Access.constReads k _) h.2⟩

theorem scaled_at {env : Environment Host} {y : H2} {v : ℤ} (h : H2AtSigned env y v) :
    At env true (scaled true y) (yLo true) (yHi true) (v : Fq) := by
  obtain ⟨l,h,bl,bh,rfl,el,eh⟩ := h
  refine ⟨(scale true : ℤ)*l,(1 : ℤ)*h,?_,?_,?_,?_,?_⟩
  · simp only [scaled, circuit_norm, if_true, constWire, el, Int.cast_mul,Int.cast_natCast]
  · simp only [scaled, circuit_norm,constWire,eh] <;> push_cast <;> rfl
  · rw [abs_lt] at bl ⊢; norm_num [scale,offset,yLo] at bl ⊢ <;> omega
  · rw [abs_lt] at bh ⊢; norm_num [yHi] at bh ⊢ <;> omega
  · norm_num [scale,offset,radix,R] <;> ring

theorem scaled_side {env : Environment Host} {y : H2} {v : ℤ} (h : H2AtSigned env y v) :
    SideAt env true (scaled true y) (v : Fq) := by
  obtain ⟨l,h,el,eh,bl,bh,e⟩ := scaled_at h
  exact ⟨l,h,el,eh, lt_of_lt_of_le bl (by decide),lt_of_lt_of_le bh (by decide),e⟩

/-! The scaled ordinate Z = 2^34 v is represented by the top limb
of the lifted abscissa and one signed residual. The canonical hint inputs
are obtained separately in the witness expressions. -/

abbrev LiftX := Limb4 × Wire
abbrev LiftY := H2 × H2

def LiftXAt (env : Environment Host) (x : LiftX) (v : ℕ) : Prop :=
  WideAt env (digits x.1) 0 (v : Fq) ∧ x.2.eval env = (v : Host) ∧ v < 2^254

def SmallYAt (env : Environment Host) (y : H2) (v : ℤ) : Prop :=
  ∃ t a : ℤ, |t| < 2^245 ∧ |a| < 2^66 ∧
    ((t + 2^188*a : ℤ) : Fq) = (2^34 : Fq) * v ∧
    y.1.eval env = (t : Host) ∧ y.2.eval env = (a : Host)

def LiftYAt (env : Environment Host) (y : LiftY) (v : ℤ) : Prop :=
  SmallYAt env y.1 v ∧ H2AtSigned env y.2 v

def LiftXReads (n : ℕ) (x : LiftX) := Limb4Reads n x.1 ∧ Access.Reads n x.2
def LiftYReads (n : ℕ) (y : LiftY) := H2Reads n y.1 ∧ H2Reads n y.2

abbrev lower : ℕ := (2^271 % q) % 2^83
abbrev upper : ℕ := (2^271 % q) / 2^83

def dense (s : Bool) (y : H2) : H2 :=
  if s then (y.1, constWire (2^22) * y.2)
  else (constWire lower * y.2, y.1 + constWire upper * y.2)

theorem dense_affine (s : Bool) {y : H2} (h : H2Affine y) : H2Affine (dense s y) := by
  cases s
  · exact ⟨h.2.fconst_mul _,h.1.add (h.2.fconst_mul _)⟩
  · exact ⟨h.1,h.2.fconst_mul _⟩

theorem dense_reads (s : Bool) {k : ℕ} {y : H2} (h : H2Reads k y) : H2Reads k (dense s y) := by
  cases s
  · exact ⟨Access.times (Access.constReads k _) h.2,Access.plus h.1 (Access.times (Access.constReads k _) h.2)⟩
  · exact ⟨h.1,Access.times (Access.constReads k _) h.2⟩

theorem dense_at (s : Bool) {env : Environment Host} {y : H2} {v : ℤ} (h : SmallYAt env y v) :
    At env s (dense s y) (yLo s) (yHi s) (v : Fq) := by
  obtain ⟨t,a,bt,ba,e,et,ea⟩ := h
  rw [abs_lt] at bt ba
  cases s
  · refine ⟨(lower:ℤ)*a,t + (upper:ℤ)*a,?_,?_,?_,?_,?_⟩
    · simp only [dense,Bool.false_eq_true,if_false,circuit_norm,constWire,ea,Int.cast_mul,Int.cast_natCast]
    · simp only [dense,Bool.false_eq_true,if_false,circuit_norm,constWire,et,ea,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    · rw [abs_lt]; norm_num [yLo,lower,q,Specs.BabyJubJub.q]; omega
    · rw [abs_lt]; norm_num [yHi,upper,q,Specs.BabyJubJub.q]; omega
    · have hc : (lower : Fq) + (radix false : Fq) * upper = (2:Fq)^83 * 2^188 := by decide +kernel
      have hs : (scale false : Fq) = (2 : Fq)^83 * 2^34 := by decide +kernel
      have hr : (radix false : Fq) = (2:Fq)^83 := by decide +kernel
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at e ⊢
      rw [hs]
      rw [hr] at hc ⊢
      linear_combination (a:Fq)*hc + 2^83*e
  · refine ⟨t,2^22*a,et,?_,?_,?_,?_⟩
    · simp only [dense,if_true,circuit_norm,constWire,ea]
      push_cast; rfl
    · rw [abs_lt]; norm_num [yLo]; omega
    · rw [abs_lt]; norm_num [yHi]; omega
    · have hc : (radix true : Fq) * 2^22 = (2:Fq)^188 := by decide +kernel
      have hs : (scale true : Fq) = (2 : Fq)^34 := by decide +kernel
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at e ⊢
      rw [hs]
      linear_combination (a:Fq)*hc + e


def empty : H2 := (constWire 0,constWire 0)
theorem empty_at (env : Environment Host) : RowAt env true empty 0 := by
  refine ⟨0,0,?_,?_,by decide,by decide,?_⟩ <;> simp [empty,circuit_norm,constWire]

theorem chord_at {env : Environment Host} {s : Bool} {d y : H2} {x : Fq} {v : ℤ}
    (hd : At env s d (loMass s*xCap) (hiMass s*xCap) x) (hy : SmallYAt env y v) :
    SideAt env s (d.1 - (dense s y).1,d.2 - (dense s y).2) (x-v) := by
  obtain ⟨l,h,el,eh,bl,bh,e⟩ := hd
  obtain ⟨m,n,em,en,bm,bn,f⟩ := dense_at s hy
  refine ⟨l-m,h-n,?_,?_,?_,?_,?_⟩
  · simp only [circuit_norm,el,em,Int.cast_sub]
  · simp only [circuit_norm,eh,en,Int.cast_sub]
  · unfold low; rw [abs_lt] at bl bm ⊢; omega
  · unfold high; rw [abs_lt] at bh bn ⊢; omega
  · rw [show l-m+(radix s : ℤ)*(h-n) = l + (radix s : ℤ)*h - (m+(radix s : ℤ)*n) by ring]
    rw [Int.cast_sub,e,f,mul_sub]


def chord (s : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (yQ : H2) : Circuit Host Side := do
  let d ← halfRows s evenI (evens xQ xP) (singleDigits lam)
  return ((d.1 - (dense s yQ).1,d.2 - (dense s yQ).2),singleDigits lam)

instance chordCost (s : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (yQ : H2) :
    Cost.HasCost (chord s lam xQ xP yQ) ⟨8,8⟩ := by unfold chord; infer_instance

instance chordMeta (s : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (yQ : H2) :
    Metadata.Facts (chord s lam xQ xP yQ) := by unfold chord; infer_instance

theorem chord_checked {aff : Prop} (s : Bool) {lam : Lam} {xQ : Limb4} {xP : WideX} {yQ : H2}
    (hl : aff → LamAffine lam) (hq : aff → Limb4Affine xQ) (hp : aff → ∀ i, Affine (xP i))
    (ht : aff → H2Affine yQ) : Shape.Checked aff (chord s lam xQ xP yQ) SideAffine := by
  unfold chord
  have ha : aff → ∀ i, Affine (evens xQ xP i) :=
    fun h i => (digits_affine (hq h) (evenI i)).sub (hp h (evenI i))
  apply Shape.Checked.bind (halfRows_checked s evenI ha (fun h => singleDigits_affine (hl h)))
  intro d hd
  exact Shape.Checked.pure _ fun h =>
    ⟨⟨(hd h).1.sub (dense_affine s (ht h)).1,(hd h).2.sub (dense_affine s (ht h)).2⟩,
      singleDigits_affine (hl h)⟩

theorem chord_safe {k : ℕ} (s : Bool) {lam : Lam} {xQ : Limb4} {xP : WideX} {yQ : H2}
    (hl : LamReads k lam) (hq : Limb4Reads k xQ) (hp : ∀ i, Access.Reads k (xP i))
    (ht : H2Reads k yQ) : Access.Safe k (chord s lam xQ xP yQ) SideReads := by
  unfold chord
  have ha : ∀ i, Access.Reads k (evens xQ xP i) :=
    fun i => Access.minus (digits_reads hq (evenI i)) (hp (evenI i))
  apply Access.Safe.bind (halfRows_safe s evenI ha (singleDigits_reads hl))
  intro k1 h1 d hd
  have hh := dense_reads s (H2Reads_later ht h1)
  exact Access.Safe.pure _ fun _ hk =>
    ⟨H2Reads_later (y := (d.1 - (dense s yQ).1,d.2 - (dense s yQ).2))
      ⟨Access.minus hd.1 hh.1,Access.minus hd.2 hh.2⟩ hk,
      fun i => Access.readsLater (singleDigits_reads hl i) (h1.trans hk)⟩

theorem partial_at {env : Environment Host} {s : Bool} {lam : Lam} {xQ : Limb4} {xP : WideX} {yQ d : H2}
    {l q' step : ℕ} {p : Fq} {t : ℤ}
    (hl : LamAt env lam l) (hq : WideAt env (digits xQ) 0 (q':Fq)) (hp : WideAt env xP step p)
    (hstep : step ≤ 22) (ht : SmallYAt env yQ t)
    (hd : HalfAt env s evenI (evens xQ xP) (singleDigits lam) d) :
    CachedAt env s xP ((d.1 - (dense s yQ).1,d.2 - (dense s yQ).2),singleDigits lam)
      (((q' : Fq) - p)*l-t) := by
  apply move_at (chord_at (recovered_at hl hq hp hstep hd) ht)
  · simp only [restored_lo,circuit_norm]; ring
  · simp only [restored_hi,circuit_norm]; ring

theorem chord_sound (env : Environment Host) (s : Bool)
    {lam : Lam} {xQ : Limb4} {xP : WideX} {yQ : H2} {l q' step : ℕ} {p : Fq} {t : ℤ}
    (hl : LamAt env lam l) (hq : WideAt env (digits xQ) 0 (q':Fq)) (hp : WideAt env xP step p)
    (hstep : step ≤ 22) (ht : SmallYAt env yQ t) :
    soundJudge env (chord s lam xQ xP yQ) (fun d => CachedAt env s xP d (((q' : Fq) - p)*l-t)) := by
  unfold chord
  apply soundJudge.bind (halfRows_sound env s evenI _ _)
  intro d hd
  exact soundJudge.pure _ (partial_at hl hq hp hstep ht hd)


theorem chord_complete (env : ProverEnvironment Host) (s : Bool)
    {lam : Lam} {xQ : Limb4} {xP : WideX} {yQ : H2} {l q' step : ℕ} {p : Fq} {t : ℤ}
    (hl : LamAt env.toEnvironment lam l) (hq : WideAt env.toEnvironment (digits xQ) 0 (q':Fq)) (hp : WideAt env.toEnvironment xP step p)
    (hstep : step ≤ 22) (ht : SmallYAt env.toEnvironment yQ t) :
    completeJudge env (chord s lam xQ xP yQ) (fun d => CachedAt env.toEnvironment s xP d (((q' : Fq) - p)*l-t)) := by
  unfold chord
  apply completeJudge.bind (halfRows_complete env s evenI _ _)
  intro d hd
  exact completeJudge.pure _ (partial_at hl hq hp hstep ht hd)


/-- No next chord is needed after the terminal window. -/
def nextSide (last s : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (yQ : H2) : Circuit Host Side :=
  if last then pure (embed empty) else chord s lam xQ xP yQ

instance nextSideCost (last s : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (yQ : H2) :
    Cost.HasCost (nextSide last s lam xQ xP yQ) ⟨if last then 0 else 8,if last then 0 else 8⟩ := by
  cases last <;> simp only [nextSide, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance nextSideMeta (last s : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (yQ : H2) :
    Metadata.Facts (nextSide last s lam xQ xP yQ) := by
  cases last <;> simp only [nextSide, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem nextSide_checked {aff : Prop} (last s : Bool) {lam : Lam} {xQ : Limb4} {xP : WideX} {yQ : H2}
    (hl : aff → LamAffine lam) (hq : aff → Limb4Affine xQ) (hp : aff → ∀ i, Affine (xP i))
    (ht : aff → H2Affine yQ) : Shape.Checked aff (nextSide last s lam xQ xP yQ) SideAffine := by
  cases last
  · exact (chord_checked s hl hq hp ht)
  · exact Shape.Checked.pure _ fun _ => embed_affine ⟨Affine.const _, Affine.const _⟩

theorem nextSide_safe {k : ℕ} (last s : Bool) {lam : Lam} {xQ : Limb4} {xP : WideX} {yQ : H2}
    (hl : LamReads k lam) (hq : Limb4Reads k xQ) (hp : ∀ i, Access.Reads k (xP i))
    (ht : H2Reads k yQ) : Access.Safe k (nextSide last s lam xQ xP yQ) SideReads := by
  cases last
  · exact (chord_safe s hl hq hp ht)
  · exact Access.Safe.pure _ fun _ _ => embed_reads ⟨Access.constReads _ _, Access.constReads _ _⟩

theorem nextSide_sound (env : Environment Host) (last s : Bool)
    {lam : Lam} {xQ : Limb4} {xP : WideX} {yQ : H2} {l q' step : ℕ} {p : Fq} {t : ℤ}
    (hl : LamAt env lam l) (hq : WideAt env (digits xQ) 0 (q':Fq)) (hp : WideAt env xP step p)
    (hstep : step ≤ 22) (ht : SmallYAt env yQ t) :
    soundJudge env (nextSide last s lam xQ xP yQ) (fun d => last = false → CachedAt env s xP d (((q' : Fq) - p)*l-t)) := by
  cases last
  · simpa only [nextSide, Bool.false_eq_true, ↓reduceIte, true_implies] using (chord_sound env s hl hq hp hstep ht)
  · exact soundJudge.pure _ (by simp)

theorem nextSide_complete (env : ProverEnvironment Host) (last s : Bool)
    {lam : Lam} {xQ : Limb4} {xP : WideX} {yQ : H2} {l q' step : ℕ} {p : Fq} {t : ℤ}
    (hl : LamAt env.toEnvironment lam l) (hq : WideAt env.toEnvironment (digits xQ) 0 (q':Fq))
    (hp : WideAt env.toEnvironment xP step p)
    (hstep : step ≤ 22) (ht : SmallYAt env.toEnvironment yQ t) :
    completeJudge env (nextSide last s lam xQ xP yQ)
      (fun d => last = false → CachedAt env.toEnvironment s xP d (((q' : Fq) - p)*l-t)) := by
  cases last
  · simpa only [nextSide, Bool.false_eq_true, ↓reduceIte, true_implies] using (chord_complete env s hl hq hp hstep ht)
  · exact completeJudge.pure _ (by simp)

def plus (v w : H2) : H2 := (v.1+w.1,v.2+w.2)

theorem plus_at {env : Environment Host} {s : Bool} {v w : H2} {x y : Fq}
    (hv : SideAt env s v x) (hw : SideAt env s w y) : RowAt env s (plus v w) (x+y) := by
  obtain ⟨l,h,el,eh,bl,bh,e⟩ := hv
  obtain ⟨m,n,em,en,bm,bn,f⟩ := hw
  refine ⟨l+m,h+n,?_,?_,?_,?_,?_⟩
  · simp only [plus,circuit_norm,el,em,Int.cast_add]
  · simp only [plus,circuit_norm,eh,en,Int.cast_add]
  · rw [abs_lt] at bl bm ⊢; omega
  · rw [abs_lt] at bh bn ⊢; omega
  · rw [show l+m+(radix s : ℤ)*(h+n) = l + (radix s : ℤ)*h + (m+(radix s : ℤ)*n) by ring]
    rw [Int.cast_add,e,f,mul_add]


def tie (s : Bool) (xP : WideX) (u v : Side) : Circuit Host H2 := do
  let d ← halfRows s oddI (odds xP) (bitsPlus u.2 v.2)
  return plus (plus u.1 v.1) d

instance tieCost (s : Bool) (xP : WideX) (u v : Side) :
    Cost.HasCost (tie s xP u v) ⟨8,8⟩ := by unfold tie; infer_instance

instance tieMeta (s : Bool) (xP : WideX) (u v : Side) :
    Metadata.Facts (tie s xP u v) := by unfold tie; infer_instance

theorem tie_checked {aff : Prop} (s : Bool) {xP : WideX} {u v : Side}
    (hp : aff → ∀ i, Affine (xP i)) (hu : aff → SideAffine u) (hv : aff → SideAffine v) :
    Shape.Checked aff (tie s xP u v) H2Affine := by
  unfold tie
  have ha : aff → ∀ i, Affine (odds xP i) :=
    fun h i => (Affine.const _).sub (hp h (oddI i))
  have hb : aff → ∀ i, Affine (bitsPlus u.2 v.2 i) :=
    fun h i => ((hu h).2 i).add ((hv h).2 i)
  apply Shape.Checked.bind (halfRows_checked s oddI ha hb)
  intro d hd
  exact Shape.Checked.pure _ fun h =>
    ⟨(((hu h).1.1).add (hv h).1.1).add (hd h).1,(((hu h).1.2).add (hv h).1.2).add (hd h).2⟩

theorem tie_safe {k : ℕ} (s : Bool) {xP : WideX} {u v : Side}
    (hp : ∀ i, Access.Reads k (xP i)) (hu : SideReads k u) (hv : SideReads k v) :
    Access.Safe k (tie s xP u v) H2Reads := by
  unfold tie
  have ha : ∀ i, Access.Reads k (odds xP i) :=
    fun i => Access.minus (Access.constReads _ _) (hp (oddI i))
  have hb : ∀ i, Access.Reads k (bitsPlus u.2 v.2 i) :=
    fun i => Access.plus (hu.2 i) (hv.2 i)
  apply Access.Safe.bind (halfRows_safe s oddI ha hb)
  intro k1 h1 d hd
  have hh : H2Reads k (plus u.1 v.1) := ⟨Access.plus hu.1.1 hv.1.1,Access.plus hu.1.2 hv.1.2⟩
  exact Access.Safe.pure _ fun _ hk =>
    ⟨Access.plus (Access.readsLater hh.1 (h1.trans hk)) (Access.readsLater hd.1 hk),
     Access.plus (Access.readsLater hh.2 (h1.trans hk)) (Access.readsLater hd.2 hk)⟩

theorem tied_at {env : Environment Host} {s : Bool} {xP : WideX} {u v : Side} {x y : Fq} {d : H2}
    (hu : CachedAt env s xP u x) (hv : CachedAt env s xP v y)
    (hd : HalfAt env s oddI (odds xP) (bitsPlus u.2 v.2) d) :
    RowAt env s (plus (plus u.1 v.1) d) (x+y) := by
  apply move_at (plus_at hu hv)
  · simp only [plus,circuit_norm,restored_lo,hd.1,weighted4_add]; abel
  · simp only [plus,circuit_norm,restored_hi,hd.2,weighted4_add]; abel

theorem tie_sound (env : Environment Host) {s : Bool} {xP : WideX} {u v : Side} {x y : Fq}
    (hu : CachedAt env s xP u x) (hv : CachedAt env s xP v y) :
    soundJudge env (tie s xP u v) (fun d => RowAt env s d (x+y)) := by
  unfold tie
  apply soundJudge.bind (halfRows_sound env s oddI _ _)
  intro d hd
  exact soundJudge.pure _ (tied_at hu hv hd)


theorem tie_complete (env : ProverEnvironment Host) {s : Bool} {xP : WideX} {u v : Side} {x y : Fq}
    (hu : CachedAt env.toEnvironment s xP u x) (hv : CachedAt env.toEnvironment s xP v y) :
    completeJudge env (tie s xP u v) (fun d => RowAt env.toEnvironment s d (x+y)) := by
  unfold tie
  apply completeJudge.bind (halfRows_complete env s oddI _ _)
  intro d hd
  exact completeJudge.pure _ (tied_at hu hv hd)


def slope (s : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (side : Side) (yQ pending : H2) : Circuit Host H2 := do
  let d ← chord s lam xQ xP yQ
  let row ← tie s xP d side
  if s then return row
  else
    joint pending row
    return empty

instance slopeCost (s : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (side : Side) (yQ pending : H2) :
    Cost.HasCost (slope s lam xQ xP side yQ pending) ⟨if s then 16 else 263,if s then 16 else 266⟩ := by
  cases s <;> unfold slope <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance

instance slopeMeta (s : Bool) (lam : Lam) (xQ : Limb4) (xP : WideX) (side : Side) (yQ pending : H2) :
    Metadata.Facts (slope s lam xQ xP side yQ pending) := by
  cases s <;> unfold slope <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance


theorem slope_checked {aff : Prop} (s : Bool) {lam : Lam} {xQ : Limb4} {xP : WideX} {side : Side} {yQ pending : H2}
    (hl : aff → LamAffine lam) (hq : aff → Limb4Affine xQ) (hp : aff → ∀ i, Affine (xP i))
    (hs : aff → SideAffine side) (ht : aff → H2Affine yQ) (hv : aff → H2Affine pending) :
    Shape.Checked aff (slope s lam xQ xP side yQ pending) H2Affine := by
  unfold slope
  apply Shape.Checked.bind (chord_checked s hl hq hp ht)
  intro d hd
  apply Shape.Checked.bind (tie_checked s hp hd hs)
  intro row hh
  split
  · exact Shape.Checked.pure _ hh
  · apply Shape.Checked.bind (joint_checked _ _ hv hh)
    intro _ _
    exact Shape.Checked.pure _ fun _ => ⟨Affine.const _,Affine.const _⟩

theorem slope_safe {k : ℕ} (s : Bool) {lam : Lam} {xQ : Limb4} {xP : WideX} {side : Side} {yQ pending : H2}
    (hl : LamReads k lam) (hq : Limb4Reads k xQ) (hp : ∀ i, Access.Reads k (xP i))
    (hs : SideReads k side) (ht : H2Reads k yQ) (hv : H2Reads k pending) :
    Access.Safe k (slope s lam xQ xP side yQ pending) H2Reads := by
  unfold slope
  apply Access.Safe.bind (chord_safe s hl hq hp ht)
  intro k1 hk1 d hd
  apply Access.Safe.bind (tie_safe s (fun i => Access.readsLater (hp i) hk1) hd (SideReads_later hs hk1))
  intro k2 hk2 row hh
  split
  · exact Access.Safe.pure _ (fun _ h => H2Reads_later hh h)
  · apply Access.Safe.bind (joint_safe (H2Reads_later hv (hk1.trans hk2)) hh)
    intro _ _ _ _
    exact Access.Safe.pure _ fun _ _ => ⟨Access.constReads _ _, Access.constReads _ _⟩

theorem slope_sound (env : Environment Host) (s : Bool)
    {lam : Lam} {xQ : Limb4} {xP : WideX} {side : Side} {yQ pending : H2}
    {l q' step : ℕ} {p y e : Fq} {t : ℤ}
    (hl : LamAt env lam l) (hq : WideAt env (digits xQ) 0 (q':Fq)) (hp : WideAt env xP step p)
    (hstep : step ≤ 22) (hy : CachedAt env s xP side y) (ht : SmallYAt env yQ t)
    (hv : RowAt env true pending e) (he : s = true → e = 0) :
    soundJudge env (slope s lam xQ xP side yQ pending)
      (fun v => ∃ f, RowAt env true v f ∧ (s = false → f = 0) ∧
        (f = 0 → e = 0 ∧ ((q' : Fq)-p)*l+y-t = 0)) := by
  unfold slope
  apply soundJudge.bind (chord_sound env s hl hq hp hstep ht)
  intro d hd
  apply soundJudge.bind (tie_sound env hd hy)
  intro row h
  rw [sub_add_eq_add_sub] at h
  cases s
  · simp only [Bool.false_eq_true,if_false]
    apply soundJudge.bind (joint_sound env _ _ _ _ hv h)
    intro _ hv'
    exact soundJudge.pure _ ⟨0, empty_at env, fun _ => rfl, fun _ => hv'⟩
  · simp only [if_true]
    exact soundJudge.pure _ ⟨_, h, by simp, fun h0 => ⟨he rfl,h0⟩⟩

theorem slope_complete (env : ProverEnvironment Host) (s : Bool)
    {lam : Lam} {xQ : Limb4} {xP : WideX} {side : Side} {yQ pending : H2}
    {l q' step : ℕ} {p y : Fq} {t : ℤ}
    (hl : LamAt env.toEnvironment lam l) (hq : WideAt env.toEnvironment (digits xQ) 0 (q':Fq))
    (hp : WideAt env.toEnvironment xP step p)
    (hstep : step ≤ 22) (hy : CachedAt env.toEnvironment s xP side y) (ht : SmallYAt env.toEnvironment yQ t)
    (hv : RowAt env.toEnvironment true pending 0) (he : ((q' : Fq)-p)*l+y-t = 0) :
    completeJudge env (slope s lam xQ xP side yQ pending)
      (fun v => RowAt env.toEnvironment true v 0) := by
  unfold slope
  apply completeJudge.bind (chord_complete env s hl hq hp hstep ht)
  intro d hd
  apply completeJudge.bind (tie_complete env hd hy)
  intro row h
  rw [sub_add_eq_add_sub,he] at h
  cases s
  · simp only [Bool.false_eq_true,if_false]
    apply completeJudge.bind (joint_complete env _ _ hv h)
    intro _ _
    exact completeJudge.pure _ (empty_at env.toEnvironment)
  · simp only [if_true]
    exact completeJudge.pure _ h

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Paired
