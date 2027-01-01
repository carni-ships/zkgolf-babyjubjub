import Solution.BabyJubJubScalarMulFixedBaseGF2.SignedResidues
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsComplete

/-!
# Pre-Converted RNS Init & Addition Step (`GF2MontRnsPre`)

Provides `montRnsInitPre` and `montAddStepRnsPre`, which accept pre-computed
`x2Rns, y2Rns : RnsVal` (e.g. from `selectConstTableRns` / `muxRns`),
eliminating `toRns x2` and `toRns y2` (`~9,760` allocs + `~9,760` constraints per step).
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsPre

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve

set_option maxRecDepth 8192
set_option exponentiation.threshold 600

attribute [local irreducible] toRns rnsSub rnsMulSub rnsAssertQuadLinZero
  assertLtQ modSubQ witnessPair509 witnessPair514 montAddStepXY
  toRnsCost toRnsElab rnsSubCost rnsSubElab rnsMulSubCost rnsMulSubElab
  rnsAssertQuadLinZeroCost rnsAssertQuadLinZeroElab

private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

/-! ## 1. `montRnsInitPre` (0 allocs, 0 constraints) -/

def montRnsInitPre (x0 y0 : Word 254) (x0Rns y0Rns : RnsVal) : Circuit K MontRnsState :=
  pure ⟨x0, x0Rns, y0Rns, y0, constWord 259 qOff⟩

theorem montRnsInitPre_cost (x0 y0 : Word 254) (x0Rns y0Rns : RnsVal) :
    CostIs (montRnsInitPre x0 y0 x0Rns y0Rns) Count.zero :=
  CostIs.pure _

theorem montRnsInitPre_elab (x0 y0 : Word 254) (x0Rns y0Rns : RnsVal) :
    ElabSpec (montRnsInitPre x0 y0 x0Rns y0Rns) 0 :=
  ElabSpec.pure _

theorem montRnsInitPre_checked {aff : Prop} (x0 y0 : Word 254) (x0Rns y0Rns : RnsVal)
    (hx0 : aff → GF2Core.AffineW x0) (hy0 : aff → GF2Core.AffineW y0)
    (hx0r : aff → RnsAffine x0Rns) (hy0r : aff → RnsAffine y0Rns) :
    Checked aff (montRnsInitPre x0 y0 x0Rns y0Rns) MontRnsState.Affine :=
  Checked.pure _ fun h => ⟨hx0 h, hx0r h, hy0r h, hy0 h, affine_constWord 259 qOff⟩

theorem montRnsInitPre_safe {m : ℕ} (x0 y0 : Word 254) (x0Rns y0Rns : RnsVal)
    (hx0 : ReadsW m x0) (hy0 : ReadsW m y0) (hx0r : RnsReads m x0Rns) (hy0r : RnsReads m y0Rns) :
    Safe m (montRnsInitPre x0 y0 x0Rns y0Rns) (fun m' st => st.Reads m') :=
  Safe.pure _ fun _ hm =>
    ⟨GF2MontRns.readsW_mono hx0 hm, rnsReads_mono hm hx0r, rnsReads_mono hm hy0r,
     GF2MontRns.readsW_mono hy0 hm, fun i hi => by simp only [constWord, Vector.getElem_ofFn, constBit]; split_ifs <;> exact Reads.const _ _⟩

theorem montRnsInitPre_sound (env : Environment K) (x0 y0 : Word 254) (x0Rns y0Rns : RnsVal) (P : MontPoint)
    (hx0Q : wordVal env x0 < q)
    (hx0r : RnsRepresents env x0Rns (wordVal env x0 : ℤ))
    (hy0r : RnsRepresents env y0Rns (wordVal env y0 : ℤ))
    (hP : (⟨(wordVal env x0 : Fq), (wordVal env y0 : Fq)⟩ : MontPoint) = P) :
    soundJudge env (montRnsInitPre x0 y0 x0Rns y0Rns)
      (fun st => st.SoundInv env 0 P ∧ wordVal env st.x < q) :=
  soundJudge.pure _ ⟨⟨(wordVal env y0 : ℤ), hx0r, hy0r, by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hlt : (wordVal env y0 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env y0
    simp only [Nat.cast_zero, zero_mul, zero_add]
    exact le_of_lt hlt, by simpa only [Int.cast_natCast] using hP⟩, hx0Q⟩

theorem montRnsInitPre_complete (env : ProverEnvironment K) (x0 y0 : Word 254) (x0Rns y0Rns : RnsVal) (P : MontPoint)
    (hx0 : wordVal env.toEnvironment x0 < q) (hy0 : wordVal env.toEnvironment y0 < q)
    (hx0r : RnsRepresents env.toEnvironment x0Rns (wordVal env.toEnvironment x0 : ℤ))
    (hy0r : RnsRepresents env.toEnvironment y0Rns (wordVal env.toEnvironment y0 : ℤ))
    (hP : (⟨(wordVal env.toEnvironment x0 : Fq), (wordVal env.toEnvironment y0 : Fq)⟩ : MontPoint) = P) :
    completeJudge env (montRnsInitPre x0 y0 x0Rns y0Rns) (fun st => st.CompleteInv env.toEnvironment 0 P) :=
  completeJudge.pure _ (by
    have hqOff_lt : qOff < 2 ^ 259 := by
      rw [qOff]; exact Nat.pow_lt_pow_right (by decide) (by decide)
    have hqw : wordVal env.toEnvironment (constWord 259 qOff) = qOff := by
      rw [wordVal_constWord, Nat.mod_eq_of_lt hqOff_lt]
    refine ⟨hx0, hy0, ?_, hx0r, ?_, hP⟩
    · rw [hqw]; simp only [sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
    · rw [hqw]; simpa only [sub_self, zero_mul, add_zero] using hy0r)

/-! ## 2. `montAddStepLamPre` & `montAddStepRnsPre` -/

def montAddStepLamPre (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let dx1 ← rnsSub x2Rns st.xRns
  let (lam, k1Off) ← witnessPair514 (divModQDeferredIR st.x st.yWit st.qWit x2 y2)
  let lamRns ← toRns lam
  let k1Rns ← toRns k1Off
  rnsAssertQuadLinZero (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))
  pure (lam, lamRns)

def montAddStepLamPreCost : Count :=
  rnsSubCost + ⟨513, 0⟩ + toRnsCost 254 + toRnsCost 259 +
  rnsAssertQuadLinZeroCost .mul 1 1 q ((qOff : ℤ) * (q : ℤ))

def montAddStepLamPreElab : ℕ :=
  rnsSubElab + 513 + toRnsElab 254 + toRnsElab 259 +
  rnsAssertQuadLinZeroElab .mul 1 1 q ((qOff : ℤ) * (q : ℤ))

theorem montAddStepLamPre_cost (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal) :
    CostIs (montAddStepLamPre st x2 y2 x2Rns y2Rns) montAddStepLamPreCost :=
  costIs_eq
    (CostIs.bind (rnsSub_cost x2Rns st.xRns) fun dx1 =>
     CostIs.bind (witnessPair514_cost _) fun lk1 =>
     CostIs.bind (toRns_cost lk1.1) fun lamRns =>
     CostIs.bind (toRns_cost lk1.2) fun k1Rns =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroCost .mul 1 1 q ((qOff : ℤ) * (q : ℤ)))
       (rnsAssertQuadLinZero_cost (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))) rfl) fun _ =>
     CostIs.pure _)
    (by simp only [montAddStepLamPreCost, count_add_zero, count_add_assoc])

theorem montAddStepLamPre_elab (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal) :
    ElabSpec (montAddStepLamPre st x2 y2 x2Rns y2Rns) montAddStepLamPreElab :=
  ElabSpec.eq
    (ElabSpec.bind (rnsSub_elab x2Rns st.xRns) fun dx1 =>
     ElabSpec.bind (witnessPair514_elab _) fun lk1 =>
     ElabSpec.bind (toRns_elab lk1.1) fun lamRns =>
     ElabSpec.bind (toRns_elab lk1.2) fun k1Rns =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroElab .mul 1 1 q ((qOff : ℤ) * (q : ℤ)))
       (rnsAssertQuadLinZero_elab (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))) rfl) fun _ =>
     ElabSpec.pure _)
    (by simp only [montAddStepLamPreElab, Nat.add_zero, Nat.add_assoc])

theorem montAddStepLamPre_checked {aff : Prop} (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepLamPre st x2 y2 x2Rns y2Rns) (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (rnsSub_checked hx2r (fun h => (hst h).2.1)) fun dx1 hdx1 =>
  Checked.bind (witnessPair514_checked _ (isIR_divModQDeferredIR st.x st.yWit st.qWit x2 y2)) fun lk1 hlk1 =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).1)) fun lamRns hlamr =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).2)) fun k1Rns hk1r =>
  Checked.bind (rnsAssertQuadLinZero_checked (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))
    (fun h => ⟨hlamr h, hdx1 h⟩)
    (fun h x hx => by simp at hx; subst hx; exact (hst h).2.2.1)
    (fun h x hx => by simp at hx; subst hx; exact hy2r h) hk1r) fun _ _ =>
  Checked.pure _ fun h => ⟨(hlk1 h).1, hlamr h⟩

theorem montAddStepLamPre_safe {m : ℕ} (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hy2 : ReadsW m y2) (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns) :
    Safe m (montAddStepLamPre st x2 y2 x2Rns y2Rns) (fun m' r => ReadsW m' r.1 ∧ RnsReads m' r.2) :=
  Safe.bind (rnsSub_safe hx2r hst.2.1) fun _ hm1 dx1 hdx1 =>
  Safe.bind (witnessPair514_safe _ fun k hk _ _ hag =>
    eval_divModQDeferredIR_congr st.x st.yWit st.qWit x2 y2
      (fun i hi => (hst.1 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hst.2.2.2.1 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hst.2.2.2.2 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hx2 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hy2 i hi).mono (le_trans hm1 hk) _ _ hag)) fun _ hm2 lk1 hlk1 =>
  have h12 := le_trans hm1 hm2
  Safe.bind (toRns_safe hlk1.1) fun _ hm3 lamRns hlamr =>
  Safe.bind (toRns_safe (GF2MontRns.readsW_mono hlk1.2 hm3)) fun _ hm4 k1Rns hk1r =>
  have h24 := le_trans hm3 hm4
  have h14 := le_trans h12 h24
  Safe.bind (rnsAssertQuadLinZero_safe (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ))
    ⟨rnsReads_mono hm4 hlamr, rnsReads_mono (le_trans hm2 h24) hdx1⟩
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h14 hst.2.2.1)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h14 hy2r)
    hk1r) fun _ hm5 _ _ =>
  Safe.pure _ fun _ hm6 =>
    have h26 := le_trans (le_trans h24 hm5) hm6
    ⟨GF2MontRns.readsW_mono hlk1.1 h26,
     rnsReads_mono (le_trans (le_trans hm4 hm5) hm6) hlamr⟩

theorem montAddStepLamPre_sound (env : Environment K) (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ)) (step : ℕ) (hstep : step ≤ 10)
    (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal) (Y : ℤ)
    (hx1R : RnsRepresents env st.xRns (wordVal env st.x))
    (hYR : RnsRepresents env st.yRns Y)
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : RnsRepresents env y2Rns (wordVal env y2))
    (hYabs : |Y| ≤ (step : ℤ) * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ)) :
    soundJudge env (montAddStepLamPre st x2 y2 x2Rns y2Rns) (fun r =>
      RnsRepresents env r.2 (wordVal env r.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env r.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ)) +
        Y - (wordVal env y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  unfold montAddStepLamPre
  refine soundJudge.bind (rnsSub_sound env hx2r hx1R) fun dx1 hdx1 => ?_
  refine soundJudge.bind (witnessPair514_sound env _) fun lk1 _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254 lk1.1) fun lamRns hlamr => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_259 lk1.2) fun k1Rns hk1r => ?_
  have habs1 : 2 * |((wordVal env lk1.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ))) +
      ([Y] : List ℤ).sum - ([(wordVal env y2 : ℤ)] : List ℤ).sum - (q : ℤ) * (wordVal env lk1.2 : ℤ) +
      ((qOff : ℤ) * (q : ℤ))| < (rnsLimit : ℤ) := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    exact eq1_abs_bound hlim hstep (wordVal_lt env lk1.1) (wordVal_lt env st.x)
      (wordVal_lt env x2) (wordVal_lt env y2) (wordVal_lt env lk1.2) hYabs
  refine soundJudge.bind (rnsAssertQuadLinZero_sound env (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns
    q ((qOff : ℤ) * (q : ℤ))
    ((wordVal env lk1.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ)))
    (wordVal env lk1.2 : ℤ) [Y] [(wordVal env y2 : ℤ)]
    ⟨_, _, hlamr, hdx1, rfl⟩
    (List.Forall₂.cons hYR List.Forall₂.nil)
    (List.Forall₂.cons hy2r List.Forall₂.nil) hk1r habs1) fun _ heq1 => ?_
  refine soundJudge.pure _ ⟨hlamr, wordVal env lk1.2, ?_⟩
  simp only [List.sum_cons, List.sum_nil, add_zero] at heq1
  exact heq1

private theorem eval_divModQDeferredIR_raw (x1 y1 : Word 254) (q1 : Word 259) (x2 y2 : Word 254)
    (env : ProverEnvironment K) :
    (divModQDeferredIR x1 y1 q1 x2 y2).eval env =
      pairBits514Vec
        (divModQDeferredRaw (wordVal env.toEnvironment x1) (wordVal env.toEnvironment y1)
          (wordVal env.toEnvironment q1) (wordVal env.toEnvironment x2) (wordVal env.toEnvironment y2)).1
        (divModQDeferredRaw (wordVal env.toEnvironment x1) (wordVal env.toEnvironment y1)
          (wordVal env.toEnvironment q1) (wordVal env.toEnvironment x2) (wordVal env.toEnvironment y2)).2 := by
  rw [eval_divModQDeferredIR]; unfold divModQDeferredValue; rfl

private theorem list_sum_one (a : ℤ) : ([a] : List ℤ).sum = a := by
  rw [List.sum_cons, List.sum_nil, add_zero]

theorem montAddStepLamPre_complete (env : ProverEnvironment K)
    (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal)
    (hx1 : wordVal env.toEnvironment st.x < q)
    (hy1 : wordVal env.toEnvironment st.yWit < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hy2 : wordVal env.toEnvironment y2 < q)
    (hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq))
    (hq1_lo : 2 * q ≤ wordVal env.toEnvironment st.qWit)
    (hq1_hi : wordVal env.toEnvironment st.qWit + 2 * q < 2 ^ 259)
    (hx1R : RnsRepresents env.toEnvironment st.xRns (wordVal env.toEnvironment st.x))
    (hYR : RnsRepresents env.toEnvironment st.yRns
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)))
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : RnsRepresents env.toEnvironment y2Rns (wordVal env.toEnvironment y2)) :
    completeJudge env (montAddStepLamPre st x2 y2 x2Rns y2Rns) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env.toEnvironment r.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
        ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) -
        (wordVal env.toEnvironment y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  unfold montAddStepLamPre
  refine completeJudge.bind (rnsSub_complete env hx2r hx1R) fun dx1 hdx1 => ?_
  have hdiv := divModQDeferredRaw_spec hx1 hy1 hx2 hy2 hneX hq1_lo hq1_hi
  have hdivEval := eval_divModQDeferredIR_raw st.x st.yWit st.qWit x2 y2 env
  rcases hdivEq : divModQDeferredRaw (wordVal env.toEnvironment st.x) (wordVal env.toEnvironment st.yWit)
      (wordVal env.toEnvironment st.qWit) (wordVal env.toEnvironment x2) (wordVal env.toEnvironment y2) with ⟨vlam, vk1⟩
  rw [hdivEq] at hdiv hdivEval
  dsimp only at hdiv hdivEval
  refine completeJudge.bind (witnessPair514_complete env _
    (lt_trans hdiv.1 q_lt_2_254) hdiv.2.1 hdivEval)
    fun lk1 hlk1 => ?_
  have hlamLt : wordVal env.toEnvironment lk1.1 < q := by rw [hlk1.1]; exact hdiv.1
  have heq1 : (wordVal env.toEnvironment lk1.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) -
      (wordVal env.toEnvironment y2 : ℤ) - (q : ℤ) * (wordVal env.toEnvironment lk1.2 : ℤ) +
      (qOff : ℤ) * (q : ℤ) = 0 := by
    rw [hlk1.1, hlk1.2]; exact hdiv.2.2
  refine completeJudge.bind (toRns_complete env pow2W_le_254 lk1.1) fun lamRns hlamr => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_259 lk1.2) fun k1Rns hk1r => ?_
  refine completeJudge.bind (rnsAssertQuadLinZero_complete env (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns
    q ((qOff : ℤ) * (q : ℤ))
    ((wordVal env.toEnvironment lk1.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)))
    (wordVal env.toEnvironment lk1.2 : ℤ)
    [(wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)]
    [(wordVal env.toEnvironment y2 : ℤ)]
    ⟨_, _, hlamr, hdx1, rfl⟩
    (List.Forall₂.cons hYR List.Forall₂.nil)
    (List.Forall₂.cons hy2r List.Forall₂.nil) hk1r (by rw [list_sum_one, list_sum_one]; exact heq1)) fun _ _ => ?_
  exact completeJudge.pure _ ⟨hlamLt, hlamr, wordVal env.toEnvironment lk1.2, heq1⟩

attribute [local irreducible] montAddStepLamPre

def montAddStepRnsPre (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal) :
    Circuit K MontRnsState := do
  let r ← montAddStepLamPre st x2 y2 x2Rns y2Rns
  montAddStepXY st x2 x2Rns r.1 r.2

def montAddStepRnsPreCost : Count := montAddStepLamPreCost + montAddStepXYCost
def montAddStepRnsPreElab : ℕ := montAddStepLamPreElab + montAddStepXYElab

theorem montAddStepRnsPre_cost (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal) :
    CostIs (montAddStepRnsPre st x2 y2 x2Rns y2Rns) montAddStepRnsPreCost :=
  CostIs.bind (montAddStepLamPre_cost st x2 y2 x2Rns y2Rns) fun r =>
  montAddStepXY_cost st x2 x2Rns r.1 r.2

theorem montAddStepRnsPre_elab (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal) :
    ElabSpec (montAddStepRnsPre st x2 y2 x2Rns y2Rns) montAddStepRnsPreElab :=
  ElabSpec.bind (montAddStepLamPre_elab st x2 y2 x2Rns y2Rns) fun r =>
  montAddStepXY_elab st x2 x2Rns r.1 r.2

theorem montAddStepRnsPre_checked {aff : Prop} (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepRnsPre st x2 y2 x2Rns y2Rns) MontRnsState.Affine :=
  Checked.bind (montAddStepLamPre_checked st x2 y2 x2Rns y2Rns hst hx2r hy2r) fun r hr =>
  montAddStepXY_checked st x2 x2Rns r.1 r.2 hst hx2r (fun h => (hr h).2)

theorem montAddStepRnsPre_safe {m : ℕ} (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hy2 : ReadsW m y2) (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns) :
    Safe m (montAddStepRnsPre st x2 y2 x2Rns y2Rns) (fun m' st' => st'.Reads m') :=
  Safe.bind (montAddStepLamPre_safe st x2 y2 x2Rns y2Rns hst hx2 hy2 hx2r hy2r) fun _ hm1 r hr =>
  montAddStepXY_safe st x2 x2Rns r.1 r.2
    (MontRnsState.Reads.mono hst hm1)
    (GF2MontRns.readsW_mono hx2 hm1)
    (rnsReads_mono hm1 hx2r)
    hr.1 hr.2

theorem montAddStepRnsPre_sound (env : Environment K) (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ)) (step : ℕ) (hstep : step ≤ 10)
    (P : MontPoint) (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.SoundInv env step P)
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : RnsRepresents env y2Rns (wordVal env y2))
    (hne : P.u ≠ (wordVal env x2 : Fq)) :
    soundJudge env (montAddStepRnsPre st x2 y2 x2Rns y2Rns) (fun st' =>
      st'.SoundInv env (step + 1) (montAdd P ⟨(wordVal env x2 : Fq), (wordVal env y2 : Fq)⟩)) := by
  rcases hst with ⟨Y, hx1R, hYR, hYabs, hP⟩
  unfold montAddStepRnsPre
  refine soundJudge.bind (montAddStepLamPre_sound env hlim step hstep st x2 y2 x2Rns y2Rns Y hx1R hYR hx2r hy2r hYabs) fun r hr => ?_
  rcases hr with ⟨hlamr, k1Off, heq1⟩
  exact montAddStepXY_sound env step P st x2 y2 x2Rns r.1 r.2 Y k1Off hx1R hYR hx2r hlamr hYabs hP hne heq1

private theorem q1_bounds_of_step {vq1 step : ℕ} (hstep : step ≤ 10)
    (habs : |(vq1 : ℤ) - (qOff : ℤ)| ≤ (step : ℤ) * (q : ℤ)) :
    2 * q ≤ vq1 ∧ vq1 + 2 * q < 2 ^ 259 := by
  have h259 : 12 * q < qOff := by rw [qOff]; decide
  have h260 : 2 * qOff = 2 ^ 259 := by rw [qOff, ← pow_succ']
  rw [abs_le] at habs
  have hstepZ : (step : ℤ) * (q : ℤ) ≤ 10 * (q : ℤ) := by
    have : (step : ℤ) ≤ 10 := by exact_mod_cast hstep
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg q)
  have h259Z : 12 * (q : ℤ) < (qOff : ℤ) := by exact_mod_cast h259
  have hlo_gen : ∀ v o s qq : ℤ, -(s * qq) ≤ v - o → s * qq ≤ 10 * qq → 12 * qq < o → 2 * qq ≤ v := by
    intro v o s qq h1 h2 h3; linarith
  have hhi_gen : ∀ v o s qq : ℤ, v - o ≤ s * qq → s * qq ≤ 10 * qq → 12 * qq < o → v + 2 * qq < 2 * o := by
    intro v o s qq h1 h2 h3; linarith
  have hloZ : 2 * (q : ℤ) ≤ (vq1 : ℤ) := hlo_gen _ _ _ _ habs.1 hstepZ h259Z
  have hhiZ : (vq1 : ℤ) + 2 * (q : ℤ) < 2 * (qOff : ℤ) := hhi_gen _ _ _ _ habs.2 hstepZ h259Z
  refine ⟨by exact_mod_cast hloZ, ?_⟩
  rw [← h260]
  exact_mod_cast hhiZ

theorem montAddStepRnsPre_complete (env : ProverEnvironment K) (step : ℕ) (hstep : step ≤ 10)
    (P : MontPoint) (st : MontRnsState) (x2 y2 : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.CompleteInv env.toEnvironment step P)
    (hx2 : wordVal env.toEnvironment x2 < q) (hy2 : wordVal env.toEnvironment y2 < q)
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : RnsRepresents env.toEnvironment y2Rns (wordVal env.toEnvironment y2))
    (hne : P.u ≠ (wordVal env.toEnvironment x2 : Fq)) :
    completeJudge env (montAddStepRnsPre st x2 y2 x2Rns y2Rns) (fun st' =>
      st'.CompleteInv env.toEnvironment (step + 1)
        (montAdd P ⟨(wordVal env.toEnvironment x2 : Fq), (wordVal env.toEnvironment y2 : Fq)⟩)) := by
  rcases hst with ⟨hx1, hy1, hq1abs, hx1R, hYR, hP⟩
  have ⟨hq1_lo, hq1_hi⟩ := q1_bounds_of_step hstep hq1abs
  have hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq) := by
    have hu := congrArg MontPoint.u hP
    change (wordVal env.toEnvironment st.x : Fq) = P.u at hu
    rw [hu]; exact hne
  unfold montAddStepRnsPre
  refine completeJudge.bind (montAddStepLamPre_complete env st x2 y2 x2Rns y2Rns
    hx1 hy1 hx2 hy2 hneX hq1_lo hq1_hi hx1R hYR hx2r hy2r) fun r hr => ?_
  rcases hr with ⟨hlamLt, hlamr, k1Off, heq1⟩
  exact montAddStepXY_complete env step P st x2 y2 x2Rns r.1 r.2 k1Off
    hx1 hy1 hx2 hlamLt hq1abs hq1_lo hq1_hi hx1R hYR hx2r hlamr hneX hP heq1


/-! ## 3. `montAddStepLamSignedPre` & `montAddStepRnsSignedPre` (no `muxWord` on `y2`) -/


theorem cancelBias (a b c d : ℤ) :
    a - (b + (SignedResidues.B : ℤ)) - c + (d + (SignedResidues.B : ℤ)) = a - b - c + d := by
  ring

def montAddStepLamSignedPre (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let dx1 ← rnsSub x2Rns st.xRns
  let (lam, k1Off) ← witnessPair514 (divModQDeferredSignedIR st.x st.yWit st.qWit x2 sign v negV)
  let lamRns ← toRns lam
  let k1Rns ← toRns k1Off
  rnsAssertQuadLinZero (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B)
  pure (lam, lamRns)

def montAddStepLamSignedPreCost : Count :=
  rnsSubCost + ⟨513, 0⟩ + toRnsCost 254 + toRnsCost 259 +
  rnsAssertQuadLinZeroCost .mul 1 1 q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B)

def montAddStepLamSignedPreElab : ℕ :=
  rnsSubElab + 513 + toRnsElab 254 + toRnsElab 259 +
  rnsAssertQuadLinZeroElab .mul 1 1 q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B)

def montAddStepRnsSignedPreCost : Count := montAddStepLamSignedPreCost + montAddStepXYCost
def montAddStepRnsSignedPreElab : ℕ := montAddStepLamSignedPreElab + montAddStepXYElab

theorem montAddStepLamSignedPre_cost (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    CostIs (montAddStepLamSignedPre st x2 sign v negV x2Rns y2Rns) montAddStepLamSignedPreCost :=
  costIs_eq
    (CostIs.bind (rnsSub_cost x2Rns st.xRns) fun dx1 =>
     CostIs.bind (witnessPair514_cost _) fun lk1 =>
     CostIs.bind (toRns_cost lk1.1) fun lamRns =>
     CostIs.bind (toRns_cost lk1.2) fun k1Rns =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroCost .mul 1 1 q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B))
       (rnsAssertQuadLinZero_cost (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B)) rfl) fun _ =>
     CostIs.pure _)
    (by simp only [montAddStepLamSignedPreCost, count_add_zero, count_add_assoc])

theorem montAddStepLamSignedPre_elab (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    ElabSpec (montAddStepLamSignedPre st x2 sign v negV x2Rns y2Rns) montAddStepLamSignedPreElab :=
  ElabSpec.eq
    (ElabSpec.bind (rnsSub_elab x2Rns st.xRns) fun dx1 =>
     ElabSpec.bind (witnessPair514_elab _) fun lk1 =>
     ElabSpec.bind (toRns_elab lk1.1) fun lamRns =>
     ElabSpec.bind (toRns_elab lk1.2) fun k1Rns =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroElab .mul 1 1 q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B))
       (rnsAssertQuadLinZero_elab (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B)) rfl) fun _ =>
     ElabSpec.pure _)
    (by simp only [montAddStepLamSignedPreElab, Nat.add_zero, Nat.add_assoc])

theorem montAddStepLamSignedPre_checked {aff : Prop} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepLamSignedPre st x2 sign v negV x2Rns y2Rns)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (rnsSub_checked hx2r (fun h => (hst h).2.1)) fun dx1 hdx1 =>
  Checked.bind (witnessPair514_checked _ (isIR_divModQDeferredSignedIR st.x st.yWit st.qWit x2 sign v negV)) fun lk1 hlk1 =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).1)) fun lamRns hlamr =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).2)) fun k1Rns hk1r =>
  Checked.bind (rnsAssertQuadLinZero_checked (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B)
    (fun h => ⟨hlamr h, hdx1 h⟩)
    (fun h x hx => by simp at hx; subst hx; exact (hst h).2.2.1)
    (fun h x hx => by simp at hx; subst hx; exact hy2r h) hk1r) fun _ _ =>
  Checked.pure _ fun h => ⟨(hlk1 h).1, hlamr h⟩

theorem montAddStepLamSignedPre_safe {m : ℕ} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hs : Reads m sign) (hv : ReadsW m v) (hnegV : ReadsW m negV)
    (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns) :
    Safe m (montAddStepLamSignedPre st x2 sign v negV x2Rns y2Rns)
      (fun m' r => ReadsW m' r.1 ∧ RnsReads m' r.2) :=
  Safe.bind (rnsSub_safe hx2r hst.2.1) fun _ hm1 dx1 hdx1 =>
  Safe.bind (witnessPair514_safe _ fun k hk _ _ hag =>
    eval_divModQDeferredSignedIR_congr st.x st.yWit st.qWit x2 sign v negV
      (fun i hi => (hst.1 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hst.2.2.2.1 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hst.2.2.2.2 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hx2 i hi).mono (le_trans hm1 hk) _ _ hag)
      ((hs.mono (le_trans hm1 hk)) _ _ hag)
      (fun i hi => (hv i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hnegV i hi).mono (le_trans hm1 hk) _ _ hag)) fun _ hm2 lk1 hlk1 =>
  have h12 := le_trans hm1 hm2
  Safe.bind (toRns_safe hlk1.1) fun _ hm3 lamRns hlamr =>
  Safe.bind (toRns_safe (GF2MontRns.readsW_mono hlk1.2 hm3)) fun _ hm4 k1Rns hk1r =>
  have h24 := le_trans hm3 hm4
  have h14 := le_trans h12 h24
  Safe.bind (rnsAssertQuadLinZero_safe (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B)
    ⟨rnsReads_mono hm4 hlamr, rnsReads_mono (le_trans hm2 h24) hdx1⟩
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h14 hst.2.2.1)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h14 hy2r)
    hk1r) fun _ hm5 _ _ =>
  Safe.pure _ fun _ hm6 =>
    have h26 := le_trans (le_trans h24 hm5) hm6
    ⟨GF2MontRns.readsW_mono hlk1.1 h26,
     rnsReads_mono (le_trans (le_trans hm4 hm5) hm6) hlamr⟩

theorem montAddStepLamSignedPre_sound (env : Environment K) (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ)) (step : ℕ) (hstep : step ≤ 10)
    (st : MontRnsState) (x2 y2 : Word 254) (sign : Wire) (v negV : Word 254) (x2Rns y2Rns : RnsVal) (Y : ℤ)
    (hx1R : RnsRepresents env st.xRns (wordVal env st.x))
    (hYR : RnsRepresents env st.yRns Y)
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : SignedResidues.Represents env y2Rns (wordVal env y2))
    (hYabs : |Y| ≤ (step : ℤ) * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ)) :
    soundJudge env (montAddStepLamSignedPre st x2 sign v negV x2Rns y2Rns) (fun r =>
      RnsRepresents env r.2 (wordVal env r.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env r.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ)) +
        Y - (wordVal env y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  unfold montAddStepLamSignedPre
  refine soundJudge.bind (rnsSub_sound env hx2r hx1R) fun dx1 hdx1 => ?_
  refine soundJudge.bind (witnessPair514_sound env _) fun lk1 _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254 lk1.1) fun lamRns hlamr => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_259 lk1.2) fun k1Rns hk1r => ?_
  have habs1 : 2 * |((wordVal env lk1.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ))) +
      ([Y] : List ℤ).sum - ([(wordVal env y2 : ℤ)] : List ℤ).sum - (q : ℤ) * (wordVal env lk1.2 : ℤ) +
      ((qOff : ℤ) * (q : ℤ))| < (rnsLimit : ℤ) := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    exact eq1_abs_bound hlim hstep (wordVal_lt env lk1.1) (wordVal_lt env st.x)
      (wordVal_lt env x2) (wordVal_lt env y2) (wordVal_lt env lk1.2) hYabs
  refine soundJudge.bind (rnsAssertQuadLinZero_sound env (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns
    q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B)
    ((wordVal env lk1.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ)))
    (wordVal env lk1.2 : ℤ) [Y] [(wordVal env y2 : ℤ) + SignedResidues.B]
    ⟨_, _, hlamr, hdx1, rfl⟩
    (List.Forall₂.cons hYR List.Forall₂.nil)
    (List.Forall₂.cons hy2r List.Forall₂.nil) hk1r (by
      simp only [List.sum_cons, List.sum_nil, add_zero, cancelBias] at habs1 ⊢
      exact habs1)) fun _ heq1 => ?_
  refine soundJudge.pure _ ⟨hlamr, wordVal env lk1.2, ?_⟩
  simp only [List.sum_cons, List.sum_nil, add_zero, cancelBias] at heq1
  exact heq1

private theorem eval_divModQDeferredSignedIR_raw (x1 y1 : Word 254) (q1 : Word 259) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) (env : ProverEnvironment K) :
    let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
    (divModQDeferredSignedIR x1 y1 q1 x2 sign v negV).eval env =
      pairBits514Vec
        (divModQDeferredRaw (wordVal env.toEnvironment x1) (wordVal env.toEnvironment y1)
          (wordVal env.toEnvironment q1) (wordVal env.toEnvironment x2) vy2).1
        (divModQDeferredRaw (wordVal env.toEnvironment x1) (wordVal env.toEnvironment y1)
          (wordVal env.toEnvironment q1) (wordVal env.toEnvironment x2) vy2).2 := by
  rw [eval_divModQDeferredSignedIR]; unfold divModQDeferredSignedValue; rfl

theorem montAddStepLamSignedPre_complete (env : ProverEnvironment K)
    (st : MontRnsState) (x2 : Word 254) (sign : Wire) (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hx1 : wordVal env.toEnvironment st.x < q)
    (hy1 : wordVal env.toEnvironment st.yWit < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hv : wordVal env.toEnvironment v < q)
    (hnegV : wordVal env.toEnvironment negV < q)
    (hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq))
    (hq1_lo : 2 * q ≤ wordVal env.toEnvironment st.qWit)
    (hq1_hi : wordVal env.toEnvironment st.qWit + 2 * q < 2 ^ 259)
    (hx1R : RnsRepresents env.toEnvironment st.xRns (wordVal env.toEnvironment st.x))
    (hYR : RnsRepresents env.toEnvironment st.yRns
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)))
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : SignedResidues.Represents env.toEnvironment y2Rns
      (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ))) :
    completeJudge env (montAddStepLamSignedPre st x2 sign v negV x2Rns y2Rns) (fun r =>
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
      wordVal env.toEnvironment r.1 < q ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env.toEnvironment r.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
        ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) -
        (vy2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  unfold montAddStepLamSignedPre
  refine completeJudge.bind (rnsSub_complete env hx2r hx1R) fun dx1 hdx1 => ?_
  set vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
  have hvy2 : vy2 < q := by dsimp [vy2]; split_ifs; exact hnegV; exact hv
  have hdiv := divModQDeferredRaw_spec hx1 hy1 hx2 hvy2 hneX hq1_lo hq1_hi
  have hdivEval := eval_divModQDeferredSignedIR_raw st.x st.yWit st.qWit x2 sign v negV env
  dsimp only at hdivEval
  rcases hdivEq : divModQDeferredRaw (wordVal env.toEnvironment st.x) (wordVal env.toEnvironment st.yWit)
      (wordVal env.toEnvironment st.qWit) (wordVal env.toEnvironment x2) vy2 with ⟨vlam, vk1⟩
  rw [hdivEq] at hdiv hdivEval
  dsimp only at hdiv hdivEval
  refine completeJudge.bind (witnessPair514_complete env _
    (lt_trans hdiv.1 q_lt_2_254) hdiv.2.1 hdivEval)
    fun lk1 hlk1 => ?_
  have hlamLt : wordVal env.toEnvironment lk1.1 < q := by rw [hlk1.1]; exact hdiv.1
  have heq1 : (wordVal env.toEnvironment lk1.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) -
      (vy2 : ℤ) - (q : ℤ) * (wordVal env.toEnvironment lk1.2 : ℤ) +
      (qOff : ℤ) * (q : ℤ) = 0 := by
    rw [hlk1.1, hlk1.2]; exact hdiv.2.2
  refine completeJudge.bind (toRns_complete env pow2W_le_254 lk1.1) fun lamRns hlamr => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_259 lk1.2) fun k1Rns hk1r => ?_
  refine completeJudge.bind (rnsAssertQuadLinZero_complete env (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns
    q ((qOff : ℤ) * (q : ℤ) + SignedResidues.B)
    ((wordVal env.toEnvironment lk1.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)))
    (wordVal env.toEnvironment lk1.2 : ℤ)
    [((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ))]
    [(vy2 : ℤ) + SignedResidues.B]
    ⟨_, _, hlamr, hdx1, rfl⟩
    (List.Forall₂.cons hYR List.Forall₂.nil)
    (List.Forall₂.cons (by dsimp [vy2]; split_ifs with h0; simpa only [SignedResidues.Represents, h0, ↓reduceIte] using hy2r; simpa only [SignedResidues.Represents, h0, ↓reduceIte] using hy2r) List.Forall₂.nil) hk1r (by
      rw [list_sum_one, list_sum_one, cancelBias]; exact heq1)) fun _ _ => ?_
  exact completeJudge.pure _ ⟨hlamLt, hlamr, wordVal env.toEnvironment lk1.2, heq1⟩

def montAddStepRnsSignedPre (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) : Circuit K MontRnsState := do
  let (lam, lamRns) ← montAddStepLamSignedPre st x2 sign v negV x2Rns y2Rns
  montAddStepXY st x2 x2Rns lam lamRns

theorem montAddStepRnsSignedPre_cost (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    CostIs (montAddStepRnsSignedPre st x2 sign v negV x2Rns y2Rns) montAddStepRnsSignedPreCost :=
  CostIs.bind (montAddStepLamSignedPre_cost st x2 sign v negV x2Rns y2Rns) fun r =>
  montAddStepXY_cost st x2 x2Rns r.1 r.2

theorem montAddStepRnsSignedPre_elab (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    ElabSpec (montAddStepRnsSignedPre st x2 sign v negV x2Rns y2Rns) montAddStepRnsSignedPreElab :=
  ElabSpec.bind (montAddStepLamSignedPre_elab st x2 sign v negV x2Rns y2Rns) fun r =>
  montAddStepXY_elab st x2 x2Rns r.1 r.2

theorem montAddStepRnsSignedPre_checked {aff : Prop} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepRnsSignedPre st x2 sign v negV x2Rns y2Rns) MontRnsState.Affine :=
  Checked.bind (montAddStepLamSignedPre_checked st x2 sign v negV x2Rns y2Rns hst hx2r hy2r) fun r hr =>
  montAddStepXY_checked st x2 x2Rns r.1 r.2 hst hx2r (fun h => (hr h).2)

theorem montAddStepRnsSignedPre_safe {m : ℕ} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hs : Reads m sign) (hv : ReadsW m v) (hnegV : ReadsW m negV)
    (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns) :
    Safe m (montAddStepRnsSignedPre st x2 sign v negV x2Rns y2Rns) (fun m' st' => st'.Reads m') :=
  Safe.bind (montAddStepLamSignedPre_safe st x2 sign v negV x2Rns y2Rns hst hx2 hs hv hnegV hx2r hy2r) fun _ hm1 r hr =>
  montAddStepXY_safe st x2 x2Rns r.1 r.2
    (MontRnsState.Reads.mono hst hm1)
    (GF2MontRns.readsW_mono hx2 hm1)
    (rnsReads_mono hm1 hx2r)
    hr.1 hr.2

theorem montAddStepRnsSignedPre_sound (env : Environment K) (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ)) (step : ℕ) (hstep : step ≤ 10)
    (P : MontPoint) (st : MontRnsState) (x2 : Word 254) (sign : Wire) (v negV : Word 254)
    (x2Rns y2Rns : RnsVal)
    (hst : st.SoundInv env step P)
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : SignedResidues.Represents env y2Rns
      (if (sign.eval env).val = 0 then (wordVal env negV : ℤ) else (wordVal env v : ℤ)))
    (hne : P.u ≠ (wordVal env x2 : Fq)) :
    soundJudge env (montAddStepRnsSignedPre st x2 sign v negV x2Rns y2Rns) (fun st' =>
      let vy2 := if (sign.eval env).val = 0 then wordVal env negV else wordVal env v
      st'.SoundInv env (step + 1) (montAdd P ⟨(wordVal env x2 : Fq), (vy2 : Fq)⟩)) := by
  rcases hst with ⟨Y, hx1R, hYR, hYabs, hP⟩
  unfold montAddStepRnsSignedPre
  by_cases hs : (sign.eval env).val = 0
  · have hy2r' : SignedResidues.Represents env y2Rns (wordVal env negV) := by rw [if_pos hs] at hy2r; exact hy2r
    refine soundJudge.bind (montAddStepLamSignedPre_sound env hlim step hstep st x2 negV sign v negV x2Rns y2Rns Y hx1R hYR hx2r hy2r' hYabs) fun r hr => ?_
    rcases hr with ⟨hlamr, k1Off, heq1⟩
    have hxy := montAddStepXY_sound env step P st x2 negV x2Rns r.1 r.2 Y k1Off hx1R hYR hx2r hlamr hYabs hP hne heq1
    exact soundJudge.weaken hxy fun st' hst' => by dsimp only; rw [if_pos hs]; exact hst'
  · have hy2r' : SignedResidues.Represents env y2Rns (wordVal env v) := by rw [if_neg hs] at hy2r; exact hy2r
    refine soundJudge.bind (montAddStepLamSignedPre_sound env hlim step hstep st x2 v sign v negV x2Rns y2Rns Y hx1R hYR hx2r hy2r' hYabs) fun r hr => ?_
    rcases hr with ⟨hlamr, k1Off, heq1⟩
    have hxy := montAddStepXY_sound env step P st x2 v x2Rns r.1 r.2 Y k1Off hx1R hYR hx2r hlamr hYabs hP hne heq1
    exact soundJudge.weaken hxy fun st' hst' => by dsimp only; rw [if_neg hs]; exact hst'

theorem montAddStepRnsSignedPre_complete (env : ProverEnvironment K) (step : ℕ) (hstep : step ≤ 10)
    (P : MontPoint) (st : MontRnsState) (x2 : Word 254) (sign : Wire) (v negV : Word 254)
    (x2Rns y2Rns : RnsVal)
    (hst : st.CompleteInv env.toEnvironment step P)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hv : wordVal env.toEnvironment v < q)
    (hnegV : wordVal env.toEnvironment negV < q)
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : SignedResidues.Represents env.toEnvironment y2Rns
      (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ)))
    (hne : P.u ≠ (wordVal env.toEnvironment x2 : Fq)) :
    completeJudge env (montAddStepRnsSignedPre st x2 sign v negV x2Rns y2Rns) (fun st' =>
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
      st'.CompleteInv env.toEnvironment (step + 1)
        (montAdd P ⟨(wordVal env.toEnvironment x2 : Fq), (vy2 : Fq)⟩)) := by
  rcases hst with ⟨hx1, hy1, hq1abs, hx1R, hYR, hP⟩
  have ⟨hq1_lo, hq1_hi⟩ := q1_bounds_of_step hstep hq1abs
  have hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq) := by
    have hu := congrArg MontPoint.u hP
    change (wordVal env.toEnvironment st.x : Fq) = P.u at hu
    rw [hu]; exact hne
  unfold montAddStepRnsSignedPre
  refine completeJudge.bind (montAddStepLamSignedPre_complete env st x2 sign v negV x2Rns y2Rns
    hx1 hy1 hx2 hv hnegV hneX hq1_lo hq1_hi hx1R hYR hx2r hy2r) fun r hr => ?_
  rcases hr with ⟨hlamLt, hlamr, k1Off, heq1⟩
  by_cases hs : (sign.eval env.toEnvironment).val = 0
  · simp only [hs, ↓reduceIte] at heq1 ⊢
    exact montAddStepXY_complete env step P st x2 negV x2Rns r.1 r.2 k1Off
      hx1 hy1 hx2 hlamLt hq1abs hq1_lo hq1_hi hx1R hYR hx2r hlamr hneX hP heq1
  · simp only [hs, ↓reduceIte] at heq1 ⊢
    exact montAddStepXY_complete env step P st x2 v x2Rns r.1 r.2 k1Off
      hx1 hy1 hx2 hlamLt hq1abs hq1_lo hq1_hi hx1R hYR hx2r hlamr hneX hP heq1


/-! ## 4. Per-step `pw = 34` truncation (`step ≤ 7`) for `montAddStepRnsSignedPre` -/

set_option exponentiation.threshold 600 in
private theorem rnsLimitTrunc34_gt : 425 * 2 ^ 508 < 10 * rnsLimitTrunc 34 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

private theorem qOff_mul_q_lt_121 : 10 * (qOff * q) < 121 * 2 ^ 508 := by
  unfold qOff q; decide

section CompactKPreSection
open GF2RnsOps
private theorem compact_affine_append_pre {m n : ℕ} {a : Word m} {b : Word n}
    (ha : GF2Core.AffineW a) (hb : GF2Core.AffineW b) : GF2Core.AffineW (a ++ b) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_append_left h]; exact ha i h
  · rw [Vector.getElem_append_right hi (by omega)]; exact hb (i - m) (by omega)

private theorem compact_reads_append_pre {k m n : ℕ} {a : Word m} {b : Word n}
    (ha : ReadsW k a) (hb : ReadsW k b) : ReadsW k (a ++ b) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_append_left h]; exact ha i h
  · rw [Vector.getElem_append_right hi (by omega)]; exact hb (i - m) (by omega)

def compactKPre (k : Word 259) : Word 256 :=
  sliceWord 0 255 k ++ notWord (sliceWord 255 1 k)

theorem compactKPre_affine {k : Word 259} (h : GF2Core.AffineW k) :
    GF2Core.AffineW (compactKPre k) :=
  compact_affine_append_pre (affine_sliceWord 0 255 h) (affine_notWord (affine_sliceWord 255 1 h))

theorem compactKPre_reads {n : ℕ} {k : Word 259} (h : ReadsW n k) :
    ReadsW n (compactKPre k) :=
  compact_reads_append_pre (reads_sliceWord 0 255 h) (reads_notWord (reads_sliceWord 255 1 h))

private theorem compactKPre_arith {x l h h' : ℕ} (hl : l < 2 ^ 255) (hc : h' + h + 1 = 2 ^ 1)
    (hm : ((l + 2^255*h : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (2 ^ 256 : ℤ)])
    (hx : |(x : ℤ) - (qOff : ℤ)| < 2 ^ 255) :
    ((l + 2^255*h' : ℕ) : ℤ) = (x : ℤ) - (qOff : ℤ) + 2 ^ 255 := by
  unfold qOff at *
  unfold Int.ModEq at hm
  rw [abs_lt] at hx
  omega

theorem compactKPre_val (env : Environment K) (k : Word 259)
    (hx : |(wordVal env k : ℤ) - (qOff : ℤ)| < 2 ^ 255) :
    (wordVal env (compactKPre k) : ℤ) = (wordVal env k : ℤ) - (qOff : ℤ) + 2 ^ 255 := by
  have hs : (sliceWord 0 255 k ++ sliceWord 255 1 k : Word 256) = sliceWord 0 256 k := by
    ext i hi
    by_cases h : i < 255
    · rw [Vector.getElem_append_left h]; simp [sliceWord, show i < 259 by omega]
    · rw [Vector.getElem_append_right hi (by omega)]
      have he : i = 255 := by omega
      subst i
      simp [sliceWord]
  have hm := wordVal_sliceWord_zero env 256 k (by decide)
  rw [← hs, wordVal_append] at hm
  unfold compactKPre
  rw [wordVal_append]
  exact compactKPre_arith (wordVal_lt env _) (wordVal_notWord env _) hm hx
end CompactKPreSection

set_option exponentiation.threshold 600 in
private theorem compactKPre_fit_step0 {lam x1 x2 y1 y2 k1 q1 : ℕ}
    (hlam : lam < q) (hx1 : x1 < q) (hx2 : x2 < q) (hy1 : y1 < q) (hy2 : y2 < q)
    (hq1 : (q1 : ℤ) = (qOff : ℤ))
    (heq : (lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) +
      ((y1 : ℤ) + ((q1 : ℤ) - (qOff : ℤ)) * (q : ℤ)) - (y2 : ℤ) -
      (q : ℤ) * (k1 : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) :
    |(k1 : ℤ) - (qOff : ℤ)| < 2 ^ 255 := by
  have h1 : (lam : ℤ) * (x2 : ℤ) < (q : ℤ) * (q : ℤ) := by exact_mod_cast Nat.mul_lt_mul'' hlam hx2
  have h2 : (lam : ℤ) * (x1 : ℤ) < (q : ℤ) * (q : ℤ) := by exact_mod_cast Nat.mul_lt_mul'' hlam hx1
  rw [mul_sub, hq1] at heq
  rw [abs_lt]
  have h1' : (lam : ℤ) * (x2 : ℤ) < 2 ^ 508 := by
    have : (q : ℤ) < 2 ^ 254 := by exact_mod_cast (show q < 2 ^ 254 by decide)
    nlinarith [Int.natCast_nonneg lam, Int.natCast_nonneg x2]
  have h2' : (lam : ℤ) * (x1 : ℤ) < 2 ^ 508 := by
    have : (q : ℤ) < 2 ^ 254 := by exact_mod_cast (show q < 2 ^ 254 by decide)
    nlinarith [Int.natCast_nonneg lam, Int.natCast_nonneg x1]
  have hq_lo : (2 ^ 253 : ℤ) < q := by unfold q; decide
  have hx1' : (x1 : ℤ) < 2 ^ 254 := by exact_mod_cast lt_trans hx1 (by decide : q < 2 ^ 254)
  have hx2' : (x2 : ℤ) < 2 ^ 254 := by exact_mod_cast lt_trans hx2 (by decide : q < 2 ^ 254)
  have hy1' : (y1 : ℤ) < 2 ^ 254 := by exact_mod_cast lt_trans hy1 (by decide : q < 2 ^ 254)
  have hy2' : (y2 : ℤ) < 2 ^ 254 := by exact_mod_cast lt_trans hy2 (by decide : q < 2 ^ 254)
  have hprod : (q : ℤ) * ((k1 : ℤ) - (qOff : ℤ)) = (lam : ℤ) * (x2 : ℤ) - (lam : ℤ) * (x1 : ℤ) + (y1 : ℤ) - (y2 : ℤ) := by linarith
  have hq255 : (2 ^ 255 : ℤ) * (q : ℤ) > 2 ^ 508 + 2 ^ 254 := by unfold q; decide
  constructor <;> nlinarith

set_option exponentiation.threshold 600 in
private theorem eq1_bound30_lim : (52 * 2 ^ 504 + 2 ^ 256 : ℤ) < (rnsLimitTrunc 30 : ℤ) := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

set_option exponentiation.threshold 600 in
private theorem eq1_abs_bound_compact_p30 {lam x1 x2 y2 kBase : ℕ} {Y : ℤ}
    (hlam : lam < 2 ^ 254) (hx1 : x1 < q) (hx2 : x2 < q) (hy2 : y2 < 2 ^ 254)
    (hk : kBase < 2 ^ 255) (hY : |Y| ≤ (2 ^ 254 : ℤ)) :
    2 * |(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y - (y2 : ℤ) - (q : ℤ) * (kBase : ℤ) +
      (2 ^ 254 : ℤ) * (q : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
  have hqZ : (q : ℤ) < (13 * 2 ^ 250 : ℤ) := by unfold q; norm_num
  have hqpos : (0 : ℤ) < (q : ℤ) := by unfold q; norm_num
  have hx1Z : (x1 : ℤ) < (q : ℤ) := by exact_mod_cast hx1
  have hx2Z : (x2 : ℤ) < (q : ℤ) := by exact_mod_cast hx2
  have hdx : |(x2 : ℤ) - (x1 : ℤ)| < (q : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have hpl : |(lam : ℤ)| < (2 ^ 254 : ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hlam
  have hprod : |(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ))| < (2 ^ 254 : ℤ) * (q : ℤ) := by
    rw [abs_mul]
    exact mul_lt_mul'' hpl hdx (abs_nonneg _) (abs_nonneg _)
  have hy2Z : |(y2 : ℤ)| < (2 ^ 254 : ℤ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hy2
  have hYy2 : |Y - (y2 : ℤ)| < (2 ^ 255 : ℤ) := by
    have htri := abs_sub Y (y2 : ℤ)
    linarith
  have hkZ : (kBase : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk
  have hkd : |(kBase : ℤ) - (2 ^ 254 : ℤ)| ≤ (2 ^ 254 : ℤ) := by
    rw [abs_le]; constructor <;> omega
  have hK : |(q : ℤ) * ((kBase : ℤ) - (2 ^ 254 : ℤ))| ≤
      (13 * 2 ^ 250 : ℤ) * (2 ^ 254 : ℤ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (q : ℤ))]
    have h1 : (q : ℤ) * |(kBase : ℤ) - (2 ^ 254 : ℤ)| ≤ (q : ℤ) * (2 ^ 254 : ℤ) :=
      mul_le_mul_of_nonneg_left hkd (by positivity)
    have h2 : (q : ℤ) * (2 ^ 254 : ℤ) ≤
        (13 * 2 ^ 250 : ℤ) * (2 ^ 254 : ℤ) :=
      mul_le_mul_of_nonneg_right (le_of_lt hqZ) (by positivity)
    linarith
  have hU : |(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + (Y - (y2 : ℤ))| <
      (2 ^ 254 : ℤ) * (q : ℤ) + (2 ^ 255 : ℤ) := by
    have htri := abs_add_le ((lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ))) (Y - (y2 : ℤ))
    linarith
  have hre : (lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y - (y2 : ℤ) -
      (q : ℤ) * (kBase : ℤ) + (2 ^ 254 : ℤ) * (q : ℤ) =
      ((lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + (Y - (y2 : ℤ))) -
      ((q : ℤ) * ((kBase : ℤ) - (2 ^ 254 : ℤ))) := by ring
  have hE : |(lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y - (y2 : ℤ) -
      (q : ℤ) * (kBase : ℤ) + (2 ^ 254 : ℤ) * (q : ℤ)| < 26 * 2 ^ 504 + 2 ^ 255 := by
    rw [hre]
    have htri := abs_sub ((lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + (Y - (y2 : ℤ)))
      ((q : ℤ) * ((kBase : ℤ) - (2 ^ 254 : ℤ)))
    have hq254 : (2 ^ 254 : ℤ) * (q : ℤ) < 13 * 2 ^ 504 := by
      have h := mul_lt_mul_of_pos_left hqZ (by norm_num : (0 : ℤ) < (2 ^ 254 : ℤ))
      have hp : (2 ^ 254 : ℤ) * (13 * 2 ^ 250 : ℤ) = 13 * 2 ^ 504 := by
        have hpow : (2 ^ 254 : ℤ) * (2 ^ 250 : ℤ) = 2 ^ 504 := by rw [← pow_add]
        calc (2 ^ 254 : ℤ) * (13 * 2 ^ 250 : ℤ)
            = 13 * ((2 ^ 254 : ℤ) * (2 ^ 250 : ℤ)) := by ring
          _ = 13 * 2 ^ 504 := by rw [hpow]
      linarith
    have hK13 : (13 * 2 ^ 250 : ℤ) * (2 ^ 254 : ℤ) = 13 * 2 ^ 504 := by
      have hpow : (2 ^ 250 : ℤ) * (2 ^ 254 : ℤ) = 2 ^ 504 := by rw [← pow_add]
      calc (13 * 2 ^ 250 : ℤ) * (2 ^ 254 : ℤ)
          = 13 * ((2 ^ 250 : ℤ) * (2 ^ 254 : ℤ)) := by ring
        _ = 13 * 2 ^ 504 := by rw [hpow]
    linarith
  linarith [hE, eq1_bound30_lim]

def montAddStepLamSignedPreP30 (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let dx1 ← rnsSub x2Rns st.xRns
  let (lam, kBase) ← witnessPair509 (divModQDeferredSignedP30IR st.x st.yWit x2 sign v negV)
  let lamRns ← toRns lam
  let k1Rns ← toRns kBase
  rnsAssertQuadLinZeroP2 (pw := 30) (by decide) (by simp [pow2W]) (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)
  pure (lam, lamRns)

def montAddStepLamPreP30Cost : Count :=
  rnsSubCost + ⟨509, 0⟩ + toRnsCost 254 + toRnsCost 255 +
  rnsAssertQuadLinZeroP2Cost 30 .mul 1 1 q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)

def montAddStepLamPreP30Elab : ℕ :=
  rnsSubElab + 509 + toRnsElab 254 + toRnsElab 255 +
  rnsAssertQuadLinZeroP2Elab 30 .mul 1 1 q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)

theorem montAddStepLamSignedPreP30_cost (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    CostIs (montAddStepLamSignedPreP30 st x2 sign v negV x2Rns y2Rns) montAddStepLamPreP30Cost :=
  costIs_eq
    (CostIs.bind (rnsSub_cost x2Rns st.xRns) fun dx1 =>
     CostIs.bind (witnessPair509_cost _) fun lk1 =>
     CostIs.bind (toRns_cost lk1.1) fun lamRns =>
     CostIs.bind (toRns_cost lk1.2) fun k1Rns =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 30 .mul 1 1 q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B))
       (rnsAssertQuadLinZeroP2_cost (pw := 30) (by decide) (by simp [pow2W]) (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)) rfl) fun _ =>
     CostIs.pure _)
    (by simp only [montAddStepLamPreP30Cost, count_add_zero, count_add_assoc])

theorem montAddStepLamSignedPreP30_elab (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    ElabSpec (montAddStepLamSignedPreP30 st x2 sign v negV x2Rns y2Rns) montAddStepLamPreP30Elab :=
  ElabSpec.eq
    (ElabSpec.bind (rnsSub_elab x2Rns st.xRns) fun dx1 =>
     ElabSpec.bind (witnessPair509_elab _) fun lk1 =>
     ElabSpec.bind (toRns_elab lk1.1) fun lamRns =>
     ElabSpec.bind (toRns_elab lk1.2) fun k1Rns =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 30 .mul 1 1 q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B))
       (rnsAssertQuadLinZeroP2_elab (pw := 30) (by decide) (by simp [pow2W]) (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)) rfl) fun _ =>
     ElabSpec.pure _)
    (by simp only [montAddStepLamPreP30Elab, Nat.add_zero, Nat.add_assoc])

theorem montAddStepLamSignedPreP30_checked {aff : Prop} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepLamSignedPreP30 st x2 sign v negV x2Rns y2Rns)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (rnsSub_checked hx2r (fun h => (hst h).2.1)) fun dx1 hdx1 =>
  Checked.bind (witnessPair509_checked _ (isIR_divModQDeferredSignedP30IR st.x st.yWit x2 sign v negV)) fun lk1 hlk1 =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).1)) fun lamRns hlamr =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).2)) fun k1Rns hk1r =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 30) (by decide) (by simp [pow2W]) (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)
    (fun h => ⟨hlamr h, hdx1 h⟩)
    (fun h x hx => by simp at hx; subst hx; exact (hst h).2.2.1)
    (fun h x hx => by simp at hx; subst hx; exact hy2r h) hk1r) fun _ _ =>
  Checked.pure _ fun h => ⟨(hlk1 h).1, hlamr h⟩

theorem montAddStepLamSignedPreP30_safe {m : ℕ} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hs : Reads m sign) (hv : ReadsW m v) (hnegV : ReadsW m negV)
    (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns) :
    Safe m (montAddStepLamSignedPreP30 st x2 sign v negV x2Rns y2Rns)
      (fun m' r => ReadsW m' r.1 ∧ RnsReads m' r.2) :=
  Safe.bind (rnsSub_safe hx2r hst.2.1) fun _ hm1 dx1 hdx1 =>
  Safe.bind (witnessPair509_safe _ fun k hk _ _ hag =>
    eval_divModQDeferredSignedP30IR_congr st.x st.yWit x2 sign v negV
      (fun i hi => (hst.1 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hst.2.2.2.1 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hx2 i hi).mono (le_trans hm1 hk) _ _ hag)
      ((hs.mono (le_trans hm1 hk)) _ _ hag)
      (fun i hi => (hv i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hnegV i hi).mono (le_trans hm1 hk) _ _ hag)) fun _ hm2 lk1 hlk1 =>
  have h12 := le_trans hm1 hm2
  Safe.bind (toRns_safe hlk1.1) fun _ hm3 lamRns hlamr =>
  Safe.bind (toRns_safe (GF2MontRns.readsW_mono hlk1.2 hm3)) fun _ hm4 k1Rns hk1r =>
  have h24 := le_trans hm3 hm4
  have h14 := le_trans h12 h24
  Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 30) (by decide) (by simp [pow2W]) (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)
    ⟨rnsReads_mono hm4 hlamr, rnsReads_mono (le_trans hm2 h24) hdx1⟩
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h14 hst.2.2.1)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono h14 hy2r)
    hk1r) fun _ hm5 _ _ =>
  Safe.pure _ fun _ hm6 =>
    have h26 := le_trans (le_trans h24 hm5) hm6
    ⟨GF2MontRns.readsW_mono hlk1.1 h26,
     rnsReads_mono (le_trans (le_trans hm4 hm5) hm6) hlamr⟩

theorem montAddStepLamSignedPreP30_sound (env : Environment K) (step : ℕ) (hstep : step = 0)
    (st : MontRnsState) (x2 y2 : Word 254) (sign : Wire) (v negV : Word 254) (x2Rns y2Rns : RnsVal) (Y : ℤ)
    (hx1Q : wordVal env st.x < q) (hx2Q : wordVal env x2 < q)
    (hx1R : RnsRepresents env st.xRns (wordVal env st.x))
    (hYR : RnsRepresents env st.yRns Y)
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : SignedResidues.Represents env y2Rns (wordVal env y2))
    (hYabs : |Y| ≤ (step : ℤ) * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ)) :
    soundJudge env (montAddStepLamSignedPreP30 st x2 sign v negV x2Rns y2Rns) (fun r =>
      RnsRepresents env r.2 (wordVal env r.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env r.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ)) +
        Y - (wordVal env y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  subst hstep
  simp only [Nat.cast_zero, zero_mul, zero_add] at hYabs
  unfold montAddStepLamSignedPreP30
  refine soundJudge.bind (rnsSub_sound env hx2r hx1R) fun dx1 hdx1 => ?_
  refine soundJudge.bind (witnessPair509_sound env _) fun lk1 _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254 lk1.1) fun lamRns hlamr => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_255 lk1.2) fun k1Rns hk1r => ?_
  have h0 := eq1_abs_bound_compact_p30 (lam := wordVal env lk1.1) (x1 := wordVal env st.x)
    (x2 := wordVal env x2) (y2 := wordVal env y2) (kBase := wordVal env lk1.2)
    (Y := Y) (wordVal_lt env lk1.1) hx1Q hx2Q (wordVal_lt env y2)
    (wordVal_lt env lk1.2) hYabs
  refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 30) (by decide) (by simp [pow2W]) (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns
    q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)
    ((wordVal env lk1.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ)))
    (wordVal env lk1.2 : ℤ) [Y] [(wordVal env y2 : ℤ) + SignedResidues.B]
    ⟨_, _, hlamr, hdx1, rfl⟩
    (List.Forall₂.cons hYR List.Forall₂.nil)
    (List.Forall₂.cons hy2r List.Forall₂.nil) hk1r (by
      simp only [List.sum_cons, List.sum_nil, add_zero, cancelBias]
      simpa only [List.sum_cons, List.sum_nil, add_zero] using h0)) fun _ heq1 => ?_
  refine soundJudge.pure _ ⟨hlamr, wordVal env lk1.2 + (qOff - 2 ^ 254), ?_⟩
  simp only [List.sum_cons, List.sum_nil, add_zero, cancelBias] at heq1
  have hqoff_ge : 2 ^ 254 ≤ qOff := by unfold qOff; decide
  rw [Nat.cast_add, Nat.cast_sub hqoff_ge]
  have hcast : ((2 ^ 254 : ℕ) : ℤ) = (2 ^ 254 : ℤ) := by norm_num
  rw [hcast]
  linear_combination heq1

theorem montAddStepLamSignedPreP30_complete (env : ProverEnvironment K)
    (st : MontRnsState) (x2 : Word 254) (sign : Wire) (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hx1 : wordVal env.toEnvironment st.x < q)
    (hy1 : wordVal env.toEnvironment st.yWit < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hv : wordVal env.toEnvironment v < q)
    (hnegV : wordVal env.toEnvironment negV < q)
    (hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq))
    (hq1_eq : (wordVal env.toEnvironment st.qWit : ℤ) = (qOff : ℤ))
    (hq1_lo : 2 * q ≤ wordVal env.toEnvironment st.qWit)
    (hq1_hi : wordVal env.toEnvironment st.qWit + 2 * q < 2 ^ 259)
    (hx1R : RnsRepresents env.toEnvironment st.xRns (wordVal env.toEnvironment st.x))
    (hYR : RnsRepresents env.toEnvironment st.yRns
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)))
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : SignedResidues.Represents env.toEnvironment y2Rns
      (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ))) :
    completeJudge env (montAddStepLamSignedPreP30 st x2 sign v negV x2Rns y2Rns) (fun r =>
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
      wordVal env.toEnvironment r.1 < q ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env.toEnvironment r.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
        ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) -
        (vy2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  unfold montAddStepLamSignedPreP30
  refine completeJudge.bind (rnsSub_complete env hx2r hx1R) fun dx1 hdx1 => ?_
  set vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
  have hvy2 : vy2 < q := by dsimp [vy2]; split_ifs; exact hnegV; exact hv
  have hraw := divModQDeferredSignedP30Raw_spec hx1 hy1 hx2 hvy2 hneX
  have hEval := eval_divModQDeferredSignedP30IR st.x st.yWit x2 sign v negV env
  rcases hrawEq : divModQDeferredSignedP30Raw (wordVal env.toEnvironment st.x)
      (wordVal env.toEnvironment st.yWit) (wordVal env.toEnvironment x2) vy2 with ⟨vlam, vkBase⟩
  rw [hrawEq] at hraw
  dsimp only at hraw
  have hEval' : (divModQDeferredSignedP30IR st.x st.yWit x2 sign v negV).eval env =
      pairBitsVec vlam vkBase := by
    rw [hEval]
    simp only [divModQDeferredSignedP30Value]
    rw [hrawEq]
  refine completeJudge.bind (witnessPair509_complete env _ (lt_trans hraw.1 q_lt_2_254) hraw.2.1 hEval')
    fun lk1 hlk1 => ?_
  have hlamLt : wordVal env.toEnvironment lk1.1 < q := by rw [hlk1.1]; exact hraw.1
  have hkVal : wordVal env.toEnvironment lk1.2 = vkBase := hlk1.2
  have hzero : (wordVal env.toEnvironment lk1.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) -
      (vy2 : ℤ) - (q : ℤ) * (wordVal env.toEnvironment lk1.2 : ℤ) +
      (baseOff : ℤ) * (q : ℤ) = 0 := by
    rw [hlk1.1, hkVal]
    simpa only [hq1_eq, sub_self, zero_mul, add_zero] using hraw.2.2
  have hbase : ((baseOff : ℕ) : ℤ) = (2 ^ 254 : ℤ) := by unfold baseOff; norm_num
  rw [hbase] at hzero
  refine completeJudge.bind (toRns_complete env pow2W_le_254 lk1.1) fun lamRns hlamr => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_255 lk1.2) fun k1Rns hk1r => ?_
  refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 30) (by decide) (by simp [pow2W]) (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns
    q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)
    ((wordVal env.toEnvironment lk1.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)))
    (wordVal env.toEnvironment lk1.2 : ℤ)
    [((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ))]
    [(vy2 : ℤ) + SignedResidues.B]
    ⟨_, _, hlamr, hdx1, rfl⟩
    (List.Forall₂.cons hYR List.Forall₂.nil)
    (List.Forall₂.cons (by dsimp [vy2]; split_ifs with h0; simpa only [SignedResidues.Represents, h0, ↓reduceIte] using hy2r; simpa only [SignedResidues.Represents, h0, ↓reduceIte] using hy2r) List.Forall₂.nil) hk1r (by
      rw [list_sum_one, list_sum_one, cancelBias]; exact hzero)) fun _ _ => ?_
  refine completeJudge.pure _ ⟨hlamLt, hlamr, wordVal env.toEnvironment lk1.2 + (qOff - 2 ^ 254), ?_⟩
  have hqoff_ge : 2 ^ 254 ≤ qOff := by unfold qOff; decide
  rw [Nat.cast_add, Nat.cast_sub hqoff_ge]
  have hcast : ((2 ^ 254 : ℕ) : ℤ) = (2 ^ 254 : ℤ) := by norm_num
  rw [hcast]
  linear_combination hzero

def montAddStepRnsSignedPreP30 (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) : Circuit K MontRnsState := do
  let (lam, lamRns) ← montAddStepLamSignedPreP30 st x2 sign v negV x2Rns y2Rns
  montAddStepXY st x2 x2Rns lam lamRns

def montAddStepRnsPreP30Cost : Count := montAddStepLamPreP30Cost + montAddStepXYCost
def montAddStepRnsPreP30Elab : ℕ := montAddStepLamPreP30Elab + montAddStepXYElab

theorem montAddStepRnsSignedPreP30_cost (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    CostIs (montAddStepRnsSignedPreP30 st x2 sign v negV x2Rns y2Rns) montAddStepRnsPreP30Cost :=
  CostIs.bind (montAddStepLamSignedPreP30_cost st x2 sign v negV x2Rns y2Rns) fun r =>
  montAddStepXY_cost st x2 x2Rns r.1 r.2

theorem montAddStepRnsSignedPreP30_elab (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal) :
    ElabSpec (montAddStepRnsSignedPreP30 st x2 sign v negV x2Rns y2Rns) montAddStepRnsPreP30Elab :=
  ElabSpec.bind (montAddStepLamSignedPreP30_elab st x2 sign v negV x2Rns y2Rns) fun r =>
  montAddStepXY_elab st x2 x2Rns r.1 r.2

theorem montAddStepRnsSignedPreP30_checked {aff : Prop} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : aff → st.Affine) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepRnsSignedPreP30 st x2 sign v negV x2Rns y2Rns) MontRnsState.Affine :=
  Checked.bind (montAddStepLamSignedPreP30_checked st x2 sign v negV x2Rns y2Rns hst hx2r hy2r) fun r hr =>
  montAddStepXY_checked st x2 x2Rns r.1 r.2 hst hx2r (fun h => (hr h).2)

theorem montAddStepRnsSignedPreP30_safe {m : ℕ} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : RnsVal)
    (hst : st.Reads m) (hx2 : ReadsW m x2) (hs : Reads m sign) (hv : ReadsW m v) (hnegV : ReadsW m negV)
    (hx2r : RnsReads m x2Rns) (hy2r : RnsReads m y2Rns) :
    Safe m (montAddStepRnsSignedPreP30 st x2 sign v negV x2Rns y2Rns) (fun m' st' => st'.Reads m') :=
  Safe.bind (montAddStepLamSignedPreP30_safe st x2 sign v negV x2Rns y2Rns hst hx2 hs hv hnegV hx2r hy2r) fun _ hm1 r hr =>
  montAddStepXY_safe st x2 x2Rns r.1 r.2
    (MontRnsState.Reads.mono hst hm1)
    (GF2MontRns.readsW_mono hx2 hm1)
    (rnsReads_mono hm1 hx2r)
    hr.1 hr.2

theorem montAddStepRnsSignedPreP30_sound (env : Environment K) (step : ℕ) (hstep : step = 0)
    (P : MontPoint) (st : MontRnsState) (x2 : Word 254) (sign : Wire) (v negV : Word 254)
    (x2Rns y2Rns : RnsVal)
    (hst : st.SoundInv env step P)
    (hx1Q : wordVal env st.x < q) (hx2Q : wordVal env x2 < q)
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hy2r : SignedResidues.Represents env y2Rns
      (if (sign.eval env).val = 0 then (wordVal env negV : ℤ) else (wordVal env v : ℤ)))
    (hne : P.u ≠ (wordVal env x2 : Fq)) :
    soundJudge env (montAddStepRnsSignedPreP30 st x2 sign v negV x2Rns y2Rns) (fun st' =>
      let vy2 := if (sign.eval env).val = 0 then wordVal env negV else wordVal env v
      st'.SoundInv env (step + 1) (montAdd P ⟨(wordVal env x2 : Fq), (vy2 : Fq)⟩)) := by
  rcases hst with ⟨Y, hx1R, hYR, hYabs, hP⟩
  unfold montAddStepRnsSignedPreP30
  by_cases hs : (sign.eval env).val = 0
  · have hy2r' : SignedResidues.Represents env y2Rns (wordVal env negV) := by rw [if_pos hs] at hy2r; exact hy2r
    refine soundJudge.bind (montAddStepLamSignedPreP30_sound env step hstep st x2 negV sign v negV x2Rns y2Rns Y hx1Q hx2Q hx1R hYR hx2r hy2r' hYabs) fun r hr => ?_
    rcases hr with ⟨hlamr, k1Off, heq1⟩
    have hxy := montAddStepXY_sound env step P st x2 negV x2Rns r.1 r.2 Y k1Off hx1R hYR hx2r hlamr hYabs hP hne heq1
    exact soundJudge.weaken hxy fun st' hst' => by dsimp only; rw [if_pos hs]; exact hst'
  · have hy2r' : SignedResidues.Represents env y2Rns (wordVal env v) := by rw [if_neg hs] at hy2r; exact hy2r
    refine soundJudge.bind (montAddStepLamSignedPreP30_sound env step hstep st x2 v sign v negV x2Rns y2Rns Y hx1Q hx2Q hx1R hYR hx2r hy2r' hYabs) fun r hr => ?_
    rcases hr with ⟨hlamr, k1Off, heq1⟩
    have hxy := montAddStepXY_sound env step P st x2 v x2Rns r.1 r.2 Y k1Off hx1R hYR hx2r hlamr hYabs hP hne heq1
    exact soundJudge.weaken hxy fun st' hst' => by dsimp only; rw [if_neg hs]; exact hst'

theorem montAddStepRnsSignedPreP30_complete (env : ProverEnvironment K) (step : ℕ) (hstep : step = 0)
    (P : MontPoint) (st : MontRnsState) (x2 : Word 254) (sign : Wire) (v negV : Word 254)
    (x2Rns y2Rns : RnsVal)
    (hst : st.CompleteInv env.toEnvironment step P)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hv : wordVal env.toEnvironment v < q)
    (hnegV : wordVal env.toEnvironment negV < q)
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hy2r : SignedResidues.Represents env.toEnvironment y2Rns
      (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment negV : ℤ) else (wordVal env.toEnvironment v : ℤ)))
    (hne : P.u ≠ (wordVal env.toEnvironment x2 : Fq)) :
    completeJudge env (montAddStepRnsSignedPreP30 st x2 sign v negV x2Rns y2Rns) (fun st' =>
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
      st'.CompleteInv env.toEnvironment (step + 1)
        (montAdd P ⟨(wordVal env.toEnvironment x2 : Fq), (vy2 : Fq)⟩)) := by
  rcases hst with ⟨hx1, hy1, hq1abs, hx1R, hYR, hP⟩
  have hq1_eq : (wordVal env.toEnvironment st.qWit : ℤ) = (qOff : ℤ) := by
    subst hstep; simp only [Nat.cast_zero, zero_mul] at hq1abs; rw [abs_le] at hq1abs; omega
  have ⟨hq1_lo, hq1_hi⟩ := q1_bounds_of_step (by omega : step ≤ 10) hq1abs
  have hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq) := by
    have hu := congrArg MontPoint.u hP
    change (wordVal env.toEnvironment st.x : Fq) = P.u at hu
    rw [hu]; exact hne
  unfold montAddStepRnsSignedPreP30
  refine completeJudge.bind (montAddStepLamSignedPreP30_complete env st x2 sign v negV x2Rns y2Rns
    hx1 hy1 hx2 hv hnegV hneX hq1_eq hq1_lo hq1_hi hx1R hYR hx2r hy2r) fun r hr => ?_
  rcases hr with ⟨hlamLt, hlamr, k1Off, heq1⟩
  by_cases hs : (sign.eval env.toEnvironment).val = 0
  · simp only [hs, ↓reduceIte] at heq1 ⊢
    exact montAddStepXY_complete env step P st x2 negV x2Rns r.1 r.2 k1Off
      hx1 hy1 hx2 hlamLt hq1abs hq1_lo hq1_hi hx1R hYR hx2r hlamr hneX hP heq1
  · simp only [hs, ↓reduceIte] at heq1 ⊢
    exact montAddStepXY_complete env step P st x2 v x2Rns r.1 r.2 k1Off
      hx1 hy1 hx2 hlamLt hq1abs hq1_lo hq1_hi hx1R hYR hx2r hlamr hneX hP heq1

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsPre
