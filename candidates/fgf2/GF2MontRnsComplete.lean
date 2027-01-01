import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsSound

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns

set_option maxRecDepth 8192

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve

attribute [local irreducible] toRns rnsSub rnsMulSub rnsAssertQuadLinZero
  assertLtQ modSubQ witnessPair509 witnessPair514

private theorem q1_bounds_of_step {vq1 step : ℕ} (hstep : step ≤ 17)
    (habs : |(vq1 : ℤ) - (qOff : ℤ)| ≤ (step : ℤ) * (q : ℤ)) :
    2 * q ≤ vq1 ∧ vq1 + 2 * q < 2 ^ 259 := by
  have h259 : 19 * q < qOff := by rw [qOff]; decide
  have h260 : 2 * qOff = 2 ^ 259 := by rw [qOff, ← pow_succ']
  rw [abs_le] at habs
  have hstepZ : (step : ℤ) * (q : ℤ) ≤ 17 * (q : ℤ) := by
    have : (step : ℤ) ≤ 17 := by exact_mod_cast hstep
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg q)
  have h259Z : 19 * (q : ℤ) < (qOff : ℤ) := by exact_mod_cast h259
  have hlo_gen : ∀ v o s qq : ℤ, -(s * qq) ≤ v - o → s * qq ≤ 17 * qq → 19 * qq < o → 2 * qq ≤ v := by
    intro v o s qq h1 h2 h3; linarith
  have hhi_gen : ∀ v o s qq : ℤ, v - o ≤ s * qq → s * qq ≤ 17 * qq → 19 * qq < o → v + 2 * qq < 2 * o := by
    intro v o s qq h1 h2 h3; linarith
  have hloZ : 2 * (q : ℤ) ≤ (vq1 : ℤ) := hlo_gen _ _ _ _ habs.1 hstepZ h259Z
  have hhiZ : (vq1 : ℤ) + 2 * (q : ℤ) < 2 * (qOff : ℤ) := hhi_gen _ _ _ _ habs.2 hstepZ h259Z
  refine ⟨by exact_mod_cast hloZ, ?_⟩
  rw [← h260]
  exact_mod_cast hhiZ

private theorem eval_divModQDeferredIR_raw (x1 y1 : Word 254) (q1 : Word 259) (x2 y2 : Word 254)
    (env : ProverEnvironment K) :
    (divModQDeferredIR x1 y1 q1 x2 y2).eval env =
      pairBits514Vec
        (divModQDeferredRaw (wordVal env.toEnvironment x1) (wordVal env.toEnvironment y1)
          (wordVal env.toEnvironment q1) (wordVal env.toEnvironment x2) (wordVal env.toEnvironment y2)).1
        (divModQDeferredRaw (wordVal env.toEnvironment x1) (wordVal env.toEnvironment y1)
          (wordVal env.toEnvironment q1) (wordVal env.toEnvironment x2) (wordVal env.toEnvironment y2)).2 := by
  rw [eval_divModQDeferredIR]; unfold divModQDeferredValue; rfl

private theorem eval_montX3IR_raw (lam x1 x2 : Word 254) (env : ProverEnvironment K) :
    (montX3IR lam x1 x2).eval env =
      pairBitsVec
        (montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).1
        (montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).2 := by
  rw [eval_montX3IR]; simp only [montX3Value, montX3Raw]

private theorem eval_montY3DeferredIR_raw (lam x1 x3 y1 : Word 254) (q1 : Word 259)
    (env : ProverEnvironment K) :
    (montY3DeferredIR lam x1 x3 y1 q1).eval env =
      pairBits514Vec
        (montY3DeferredRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1)
          (wordVal env.toEnvironment x3) (wordVal env.toEnvironment y1) (wordVal env.toEnvironment q1)).1
        (montY3DeferredRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1)
          (wordVal env.toEnvironment x3) (wordVal env.toEnvironment y1) (wordVal env.toEnvironment q1)).2 := by
  rw [eval_montY3DeferredIR]; unfold montY3DeferredValue; rfl

private theorem list_sum_one (a : ℤ) : ([a] : List ℤ).sum = a := by
  rw [List.sum_cons, List.sum_nil, add_zero]

private theorem list_sum_three (a b c : ℤ) : ([a, b, c] : List ℤ).sum = a + (b + c) := by
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil, add_zero]

private theorem int_cast_deferred_y (y w : ℕ) :
    (((y : ℤ) + ((w : ℤ) - (qOff : ℤ)) * (q : ℤ) : ℤ) : Fq) = (y : Fq) := by
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  rw [Int.cast_add, Int.cast_mul, hq0, mul_zero, add_zero, Int.cast_natCast]

theorem montAddStepLam_complete (env : ProverEnvironment K)
    (st : MontRnsState) (x2 y2 : Word 254)
    (hx1 : wordVal env.toEnvironment st.x < q)
    (hy1 : wordVal env.toEnvironment st.yWit < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hy2 : wordVal env.toEnvironment y2 < q)
    (hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq))
    (hq1_lo : 2 * q ≤ wordVal env.toEnvironment st.qWit)
    (hq1_hi : wordVal env.toEnvironment st.qWit + 2 * q < 2 ^ 259)
    (hx1R : RnsRepresents env.toEnvironment st.xRns (wordVal env.toEnvironment st.x))
    (hYR : RnsRepresents env.toEnvironment st.yRns
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ))) :
    completeJudge env (montAddStepLam st x2 y2) (fun r =>
      wordVal env.toEnvironment r.2.1 < q ∧
      RnsRepresents env.toEnvironment r.1 (wordVal env.toEnvironment x2) ∧
      RnsRepresents env.toEnvironment r.2.2 (wordVal env.toEnvironment r.2.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env.toEnvironment r.2.1 : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
        ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) -
        (wordVal env.toEnvironment y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  unfold montAddStepLam
  refine completeJudge.bind (toRns_complete env pow2W_le_254 x2) fun x2Rns hx2r => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_254 y2) fun y2Rns hy2r => ?_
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
  exact completeJudge.pure _ ⟨hlamLt, hx2r, hlamr, wordVal env.toEnvironment lk1.2, heq1⟩

theorem montAddStepXY_complete (env : ProverEnvironment K) (step : ℕ)
    (P : MontPoint) (st : MontRnsState) (x2 y2 : Word 254) (x2Rns : RnsVal)
    (lam : Word 254) (lamRns : RnsVal) (k1Off : ℕ)
    (hx1 : wordVal env.toEnvironment st.x < q)
    (hy1 : wordVal env.toEnvironment st.yWit < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hlamLt : wordVal env.toEnvironment lam < q)
    (hq1abs : |(wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)| ≤ (step : ℤ) * (q : ℤ))
    (hq1_lo : 2 * q ≤ wordVal env.toEnvironment st.qWit)
    (hq1_hi : wordVal env.toEnvironment st.qWit + 2 * q < 2 ^ 259)
    (hx1R : RnsRepresents env.toEnvironment st.xRns (wordVal env.toEnvironment st.x))
    (hYR : RnsRepresents env.toEnvironment st.yRns
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)))
    (hx2r : RnsRepresents env.toEnvironment x2Rns (wordVal env.toEnvironment x2))
    (hlamr : RnsRepresents env.toEnvironment lamRns (wordVal env.toEnvironment lam))
    (hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq))
    (hP : (⟨(wordVal env.toEnvironment st.x : Fq), (wordVal env.toEnvironment st.yWit : Fq)⟩ : MontPoint) = P)
    (heq1 : (wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment x2 : ℤ) - (wordVal env.toEnvironment st.x : ℤ)) +
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) -
      (wordVal env.toEnvironment y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) :
    completeJudge env (montAddStepXY st x2 x2Rns lam lamRns) (fun st' =>
      st'.CompleteInv env.toEnvironment (step + 1)
        (montAdd P ⟨(wordVal env.toEnvironment x2 : Fq), (wordVal env.toEnvironment y2 : Fq)⟩)) := by
  unfold montAddStepXY
  have hx3spec := montX3Raw_spec hlamLt hx1 hx2
  have hx3eval := eval_montX3IR_raw lam st.x x2 env
  rcases hx3eq : montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment st.x) (wordVal env.toEnvironment x2) with ⟨vx3, vk2⟩
  rw [hx3eq] at hx3spec hx3eval
  dsimp only at hx3spec hx3eval
  refine completeJudge.bind (witnessPair509_complete env _
    (lt_trans hx3spec.1 q_lt_2_254) hx3spec.2.1 hx3eval) fun xk2 hxk2 => ?_
  have hx3Lt : wordVal env.toEnvironment xk2.1 < q := by rw [hxk2.1]; exact hx3spec.1
  have heq2 : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      (wordVal env.toEnvironment st.x : ℤ) - (wordVal env.toEnvironment x2 : ℤ) -
      (wordVal env.toEnvironment xk2.1 : ℤ) - (q : ℤ) * (wordVal env.toEnvironment xk2.2 : ℤ) +
      (4 * (q : ℤ) - (montANat : ℤ)) = 0 := by
    have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q =
        wordVal env.toEnvironment xk2.2 * q + wordVal env.toEnvironment xk2.1 +
        wordVal env.toEnvironment st.x + wordVal env.toEnvironment x2 + montANat := by
      rw [hxk2.1, hxk2.2]; exact hx3spec.2.2
    have hgen : ∀ a b c d e f g : ℕ, a * a + 4 * f = e * f + d + b + c + g →
        (a : ℤ) * a - b - c - d - f * e + (4 * f - g) = 0 := by
      intro a b c d e f g h; zify at h; linarith only [h]
    exact hgen _ _ _ _ _ _ _ hnat
  refine completeJudge.bind (toRns_complete env pow2W_le_254 xk2.1) fun x3Rns hx3r => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_255 xk2.2) fun k2Rns hk2r => ?_
  refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 31) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [st.xRns, x2Rns, x3Rns] k2Rns
    q (4 * (q : ℤ) - (montANat : ℤ))
    ((wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ))
    (wordVal env.toEnvironment xk2.2 : ℤ) []
    [(wordVal env.toEnvironment st.x : ℤ), (wordVal env.toEnvironment x2 : ℤ), (wordVal env.toEnvironment xk2.1 : ℤ)]
    ⟨_, hlamr, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hx1R (List.Forall₂.cons hx2r (List.Forall₂.cons hx3r List.Forall₂.nil)))
    hk2r (by
      rw [List.sum_nil, add_zero, list_sum_three]
      have hsub : ∀ a b c d e f : ℤ, a - b - c - d - e + f = 0 → a - (b + (c + d)) - e + f = 0 := by
        intro a b c d e f h; linarith only [h]
      exact hsub _ _ _ _ _ _ heq2)) fun _ _ => ?_
  refine completeJudge.bind (rnsSub_complete env hx1R hx3r) fun dx2 hdx2 => ?_
  refine completeJudge.bind (rnsMulSub_complete env hlamr hdx2 hYR) fun yNewRns hyNew => ?_
  have hy3spec := montY3DeferredRaw_spec hlamLt hx1 hx3Lt hy1 hq1_lo hq1_hi
  have hy3eval := eval_montY3DeferredIR_raw lam st.x xk2.1 st.yWit st.qWit env
  rcases hy3eq : montY3DeferredRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment st.x)
      (wordVal env.toEnvironment xk2.1) (wordVal env.toEnvironment st.yWit) (wordVal env.toEnvironment st.qWit) with ⟨vy3, vqNext⟩
  rw [hy3eq] at hy3spec hy3eval
  dsimp only at hy3spec hy3eval
  refine completeJudge.bind (witnessPair514_complete env _
    (lt_trans hy3spec.1 q_lt_2_254) hy3spec.2.1 hy3eval) fun yq hyq => ?_
  refine completeJudge.pure _ ?_
  have hy3Lt : wordVal env.toEnvironment yq.1 < q := by rw [hyq.1]; exact hy3spec.1
  have hYnewEq : (wordVal env.toEnvironment yq.1 : ℤ) +
      ((wordVal env.toEnvironment yq.2 : ℤ) - (qOff : ℤ)) * (q : ℤ) =
      (wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment st.x : ℤ) - (wordVal env.toEnvironment xk2.1 : ℤ)) -
      ((wordVal env.toEnvironment st.yWit : ℤ) + ((wordVal env.toEnvironment st.qWit : ℤ) - (qOff : ℤ)) * (q : ℤ)) := by
    rw [hyq.1, hyq.2]; exact hy3spec.2.2.1
  have hqNextAbs : |(wordVal env.toEnvironment yq.2 : ℤ) - (qOff : ℤ)| ≤ ((step + 1 : ℕ) : ℤ) * (q : ℤ) := by
    rw [hyq.2, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have htr : ∀ a b c d : ℤ, a ≤ b + d → b ≤ c → a ≤ c + d :=
      fun _ _ _ _ h1 h2 => le_trans h1 (Int.add_le_add_right h2 _)
    exact htr _ _ _ _ hy3spec.2.2.2 hq1abs
  have hPnew : (⟨(wordVal env.toEnvironment xk2.1 : Fq), (wordVal env.toEnvironment yq.1 : Fq)⟩ : MontPoint) =
      montAdd P ⟨(wordVal env.toEnvironment x2 : Fq), (wordVal env.toEnvironment y2 : Fq)⟩ := by
    have hm := montAdd_algebra_Z hneX heq1 heq2 hYnewEq
    rw [int_cast_deferred_y, int_cast_deferred_y] at hm
    rw [← hP]; exact hm
  have hyNew' : RnsRepresents env.toEnvironment yNewRns
      ((wordVal env.toEnvironment yq.1 : ℤ) + ((wordVal env.toEnvironment yq.2 : ℤ) - (qOff : ℤ)) * (q : ℤ)) := by
    rw [hYnewEq]; exact hyNew
  exact ⟨hx3Lt, hy3Lt, hqNextAbs, hx3r, hyNew', hPnew⟩

attribute [local irreducible] montAddStepLam montAddStepXY

theorem montAddStepRns_complete (env : ProverEnvironment K) (step : ℕ) (hstep : step ≤ 17)
    (P : MontPoint) (st : MontRnsState) (x2 y2 : Word 254)
    (hst : st.CompleteInv env.toEnvironment step P)
    (hx2 : wordVal env.toEnvironment x2 < q) (hy2 : wordVal env.toEnvironment y2 < q)
    (hne : P.u ≠ (wordVal env.toEnvironment x2 : Fq)) :
    completeJudge env (montAddStepRns st x2 y2) (fun st' =>
      st'.CompleteInv env.toEnvironment (step + 1)
        (montAdd P ⟨(wordVal env.toEnvironment x2 : Fq), (wordVal env.toEnvironment y2 : Fq)⟩)) := by
  rcases hst with ⟨hx1, hy1, hq1abs, hx1R, hYR, hP⟩
  have hneX : (wordVal env.toEnvironment st.x : Fq) ≠ (wordVal env.toEnvironment x2 : Fq) := by
    rw [← hP] at hne; exact hne
  have ⟨hq1_lo, hq1_hi⟩ := q1_bounds_of_step hstep hq1abs
  unfold montAddStepRns
  refine completeJudge.bind (montAddStepLam_complete env st x2 y2 hx1 hy1 hx2 hy2 hneX hq1_lo hq1_hi hx1R hYR) fun r hr => ?_
  rcases hr with ⟨hlamLt, hx2r, hlamr, k1Off, heq1⟩
  exact montAddStepXY_complete env step P st x2 y2 r.1 r.2.1 r.2.2 k1Off
    hx1 hy1 hx2 hlamLt hq1abs hq1_lo hq1_hi hx1R hYR hx2r hlamr hneX hP heq1

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns
