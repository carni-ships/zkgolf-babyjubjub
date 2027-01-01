import Solution.BabyJubJubScalarMulFixedBaseBLS12381.PairDelta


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


/- A selected point has four radix-2^66 digits, hence zero odd
   digits in radix 2^33. Both chords at a common accumulator have the
   same odd multiplicands. Accumulate their slope bits before multiplying. -/
abbrev SBits := Fin 254 → Wire
abbrev Side := H2 × SBits
def SideAffine (a : Side) := H2Affine a.1 ∧ ∀ i, Affine (a.2 i)
def SideReads (k : ℕ) (a : Side) := H2Reads k a.1 ∧ ∀ i, Access.Reads k (a.2 i)

theorem SideReads_later {n k : ℕ} {a : Side} (h : SideReads n a) (hk : n ≤ k) :
    SideReads k a :=
  ⟨H2Reads_later h.1 hk, fun i => Access.readsLater (h.2 i) hk⟩

def evenI (i : Fin 4) : Fin 8 := ⟨2*i.val,by omega⟩
def oddI (i : Fin 4) : Fin 8 := ⟨2*i.val+1,by omega⟩
def evens (x : Limb4) (p : WideX) (i : Fin 4) : Wire := digits x (evenI i) - p (evenI i)
def odds (p : WideX) (i : Fin 4) : Wire := constWire 0 - p (oddI i)

private theorem digits_odd (x : Limb4) (i : Fin 4) : digits x (oddI i) = constWire 0 := by
  fin_cases i <;> rfl

def bitsPlus (b c : SBits) : SBits := fun i => b i + c i

def weighted4 (env : Environment Host) (ix : Fin 4 → Fin 8) (a : Fin 4 → Wire)
    (b : SBits) (t : Fin 8 → Fin 254 → ℤ) : Host :=
  ∑ i, (a i).eval env * ∑ j, (t (ix i) j : Host) * (b j).eval env

theorem weighted4_add (env : Environment Host) (ix : Fin 4 → Fin 8) (a : Fin 4 → Wire)
    (b c : SBits) (t : Fin 8 → Fin 254 → ℤ) :
    weighted4 env ix a (bitsPlus b c) t = weighted4 env ix a b t + weighted4 env ix a c t := by
  simp only [weighted4,bitsPlus,circuit_norm,mul_add,Finset.sum_add_distrib]

private theorem parts8 (f : Fin 8 → Host) :
    (∑ i, f (evenI i)) + (∑ i, f (oddI i)) = ∑ i, f i := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change f 0 + (f 2 + (f 4 + f 6)) + (f 1 + (f 3 + (f 5 + f 7))) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7))))))
  abel

private theorem sum_eq {env : Environment Host} {x : Limb4} {p : WideX} {b : SBits}
    {v : Fin 8 → ℤ} {w : Fin 254 → ℤ}
    (ha : ∀ i, (digits x i - p i).eval env = (v i : Host))
    (hb : ∀ j, (b j).eval env = (w j : Host)) (t : Fin 8 → Fin 254 → ℤ) :
    weighted4 env evenI (evens x p) b t + weighted4 env oddI (odds p) b t =
      (sweighted v w t : Host) := by
  have ho : ∀ i, (odds p i).eval env = (v (oddI i) : Host) := by
    intro i; simpa only [odds,digits_odd] using ha (oddI i)
  simp only [weighted4,evens,ha,ho,hb,sweighted,Int.cast_sum,Int.cast_mul]
  exact parts8 (fun i => (v i : Host) * ∑ j, (t i j : Host) * (w j : Host))

def HalfAt (env : Environment Host) (s : Bool) (ix : Fin 4 → Fin 8) (a : Fin 4 → Wire)
    (b : SBits) (z : H2) :=
  z.1.eval env = weighted4 env ix a b (wtLo s) ∧ z.2.eval env = weighted4 env ix a b (wtHi s)

def halfRows (s : Bool) (ix : Fin 4 → Fin 8) (a : Fin 4 → Wire) (b : SBits) : Circuit Host H2 := do
  let l ← sform 254 b 4 a (fun i => wtLo s (ix i))
  let h ← sform 254 b 4 a (fun i => wtHi s (ix i))
  return (l,h)

instance halfRowsCost (s : Bool) (ix : Fin 4 → Fin 8) (a : Fin 4 → Wire) (b : SBits) :
    Cost.HasCost (halfRows s ix a b) ⟨8,8⟩ := by
  unfold halfRows
  exact ⟨CostIs.bind (sformCost _ _ _ _ _).count fun l =>
    CostIs.bind (sformCost _ _ _ _ _).count fun h => CostIs.pure (l,h)⟩

instance halfRowsMeta (s : Bool) (ix : Fin 4 → Fin 8) (a : Fin 4 → Wire) (b : SBits) :
    Metadata.Facts (halfRows s ix a b) := by unfold halfRows; infer_instance

theorem halfRows_checked {aff : Prop} (s : Bool) (ix : Fin 4 → Fin 8) {a : Fin 4 → Wire} {b : SBits}
    (ha : aff → ∀ i, Affine (a i)) (hb : aff → ∀ j, Affine (b j)) :
    Shape.Checked aff (halfRows s ix a b) H2Affine := by
  unfold halfRows
  apply Shape.Checked.bind (sform_checked _ _ _ _ _ ha hb); intro l hl
  apply Shape.Checked.bind (sform_checked _ _ _ _ _ ha hb); intro h hh
  exact Shape.Checked.pure _ fun z => ⟨hl z, hh z⟩

theorem halfRows_safe {k : ℕ} (s : Bool) (ix : Fin 4 → Fin 8) {a : Fin 4 → Wire} {b : SBits}
    (ha : ∀ i, Access.Reads k (a i)) (hb : ∀ j, Access.Reads k (b j)) :
    Access.Safe k (halfRows s ix a b) H2Reads := by
  unfold halfRows
  apply Access.Safe.bind (sform_safe _ ha hb); intro k1 h1 l hl'
  apply Access.Safe.bind (sform_safe _ (fun i => Access.readsLater (ha i) h1)
    (fun j => Access.readsLater (hb j) h1)); intro k2 h2 h hh
  exact Access.Safe.pure _ fun _ hk => ⟨Access.readsLater hl' (h2.trans hk), Access.readsLater hh hk⟩

private theorem eval_nat (env : Environment Host) {m : ℕ} (u : Fin m → Wire) :
    ∀ i, (u i).eval env = (((((u i).eval env).val : ℕ) : ℤ) : Host) := by
  intro i; simp

private theorem halfRows_at {s : Bool} {env : Environment Host} {ix : Fin 4 → Fin 8}
    {a : Fin 4 → Wire} {b : SBits} {l h : Wire}
    (hl : l.eval env = (sweighted (fun i => ((a i).eval env).val) (fun j => ((b j).eval env).val)
      (fun i => wtLo s (ix i)) : Host))
    (hh : h.eval env = (sweighted (fun i => ((a i).eval env).val) (fun j => ((b j).eval env).val)
      (fun i => wtHi s (ix i)) : Host)) :
    HalfAt env s ix a b (l,h) := by
  simp only [HalfAt,hl,hh,sweighted,weighted4,Int.cast_sum,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,and_self]

theorem halfRows_sound (env : Environment Host) (s : Bool) (ix : Fin 4 → Fin 8)
    (a : Fin 4 → Wire) (b : SBits) :
    soundJudge env (halfRows s ix a b) (HalfAt env s ix a b) := by
  unfold halfRows
  apply soundJudge.bind (sform_sound env _ _ _ _ _ _ _ (eval_nat env a) (eval_nat env b)); intro l hl
  apply soundJudge.bind (sform_sound env _ _ _ _ _ _ _ (eval_nat env a) (eval_nat env b)); intro h hh
  exact soundJudge.pure _ (halfRows_at hl hh)

theorem halfRows_complete (env : ProverEnvironment Host) (s : Bool) (ix : Fin 4 → Fin 8)
    (a : Fin 4 → Wire) (b : SBits) :
    completeJudge env (halfRows s ix a b) (HalfAt env.toEnvironment s ix a b) := by
  unfold halfRows
  apply completeJudge.bind (sform_complete env _ _ _ _ _ _ _ (eval_nat env.toEnvironment a) (eval_nat env.toEnvironment b)); intro l hl
  apply completeJudge.bind (sform_complete env _ _ _ _ _ _ _ (eval_nat env.toEnvironment a) (eval_nat env.toEnvironment b)); intro h hh
  exact completeJudge.pure _ (halfRows_at hl hh)


/-- Semantic value including the pending odd products. This expression only
    appears in the invariant. The circuit stores affine wires and slope bits. -/
def restored (env : Environment Host) (s : Bool) (p : WideX) (z : Side) : H2 :=
  (constWire (z.1.1.eval env + weighted4 env oddI (odds p) z.2 (wtLo s)).val,
   constWire (z.1.2.eval env + weighted4 env oddI (odds p) z.2 (wtHi s)).val)

theorem restored_lo (env : Environment Host) (s : Bool) (p : WideX) (z : Side) :
    (restored env s p z).1.eval env = z.1.1.eval env + weighted4 env oddI (odds p) z.2 (wtLo s) := by
  simp only [restored,circuit_norm,constWire,ZMod.natCast_zmod_val]
theorem restored_hi (env : Environment Host) (s : Bool) (p : WideX) (z : Side) :
    (restored env s p z).2.eval env = z.1.2.eval env + weighted4 env oddI (odds p) z.2 (wtHi s) := by
  simp only [restored,circuit_norm,constWire,ZMod.natCast_zmod_val]

def CachedAt (env : Environment Host) (s : Bool) (p : WideX) (z : Side) (x : Fq) :=
  SideAt env s (restored env s p z) x

theorem move_at {env : Environment Host} {s : Bool} {v w : H2} {a b : ℤ} {x : Fq}
    (h : At env s v a b x) (hl : w.1.eval env = v.1.eval env) (hh : w.2.eval env = v.2.eval env) :
    At env s w a b x := by
  obtain ⟨l,r,el,er,h⟩ := h
  exact ⟨l,r,hl.trans el,hh.trans er,h⟩

def embed (v : H2) : Side := (v, fun _ => constWire 0)
theorem embed_affine {v : H2} (hv : H2Affine v) : SideAffine (embed v) :=
  ⟨hv, fun _ => Affine.const _⟩
theorem embed_reads {k : ℕ} {v : H2} (hv : H2Reads k v) : SideReads k (embed v) :=
  ⟨hv, fun _ => Access.constReads _ _⟩
theorem embed_at {env : Environment Host} {s : Bool} {v : H2} {x : Fq} (p : WideX)
    (h : SideAt env s v x) : CachedAt env s p (embed v) x := by
  apply move_at h
  · rw [restored_lo]; simp [embed,weighted4,constWire,circuit_norm]
  · rw [restored_hi]; simp [embed,weighted4,constWire,circuit_norm]

theorem recovered_at {env : Environment Host} {s : Bool} {lam : Lam} {x : Limb4} {p : WideX}
    {l q' step : ℕ} {P : Fq} {d : H2}
    (hl : LamAt env lam l) (hx : WideAt env (digits x) 0 (q' : Fq)) (hp : WideAt env p step P)
    (hr : step ≤ 22) (hd : HalfAt env s evenI (evens x p) (singleDigits lam) d) :
    At env s (restored env s p (d,singleDigits lam)) (loMass s*xCap) (hiMass s*xCap)
      (((q' : Fq)-P)*l) := by
  obtain ⟨v, hva, hv, he⟩ := wide_difference hx hp (by omega)
  obtain ⟨w, hwb, hwb01, rfl'⟩ := singleDigits_bits hl
  have hw : ∀ j, |w j| < 2 ^ 1 := fun j => by have := hwb01 j; rw [abs_lt]; omega
  refine ⟨sweighted v w (wtLo s),sweighted v w (wtHi s),?_,?_,boundLo s hv hwb01,
    bound hv hw (wtHi s) (wtHi_sum s) (by cases s <;> decide), by rw [value_eq s v w,he,rfl']⟩
  · rw [restored_lo,hd.1]; exact sum_eq hva hwb _
  · rw [restored_hi,hd.2]; exact sum_eq hva hwb _

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Paired

