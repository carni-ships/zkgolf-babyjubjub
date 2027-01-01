import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns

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

theorem montAdd_algebra_Z {x1 x2 x3 lam y2 k1Off k2 : ℕ} {Y1 Y2 : ℤ}
    (hne : (x1 : Fq) ≠ (x2 : Fq))
    (heq1 : (lam : ℤ) * ((x2 : ℤ) - (x1 : ℤ)) + Y1 - (y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0)
    (heq2 : (lam : ℤ) * (lam : ℤ) - (x1 : ℤ) - (x2 : ℤ) - (x3 : ℤ) - (q : ℤ) * (k2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ)) = 0)
    (hY2 : Y2 = (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) - Y1) :
    (⟨(x3 : Fq), (Y2 : Fq)⟩ : MontPoint) = montAdd ⟨(x1 : Fq), (Y1 : Fq)⟩ ⟨(x2 : Fq), (y2 : Fq)⟩ := by
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have h1 : (lam : Fq) * ((x2 : Fq) - (x1 : Fq)) = (y2 : Fq) - (Y1 : Fq) := by
    have h := congrArg (Int.cast : ℤ → Fq) heq1
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_zero, hq0,
      zero_mul, mul_zero, sub_zero, add_zero] at h
    linear_combination h
  have hdxNe : (x2 : Fq) - (x1 : Fq) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hlam : (lam : Fq) = ((y2 : Fq) - (Y1 : Fq)) / ((x2 : Fq) - (x1 : Fq)) :=
    eq_div_of_mul_eq hdxNe h1
  have h2 : (x3 : Fq) = (lam : Fq) * (lam : Fq) - A_mont - (x1 : Fq) - (x2 : Fq) := by
    have h := congrArg (Int.cast : ℤ → Fq) heq2
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_zero, hq0, zero_mul, mul_zero, sub_zero] at h
    rw [montANat_eq] at h
    linear_combination -h
  have h3 : (Y2 : Fq) = (lam : Fq) * ((x1 : Fq) - (x3 : Fq)) - (Y1 : Fq) := by
    have h := congrArg (Int.cast : ℤ → Fq) hY2
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h
    exact h
  simp only [montAdd, hlam, h2, h3, sq]

theorem montAddStepLam_sound (env : Environment K) (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ)) (step : ℕ) (hstep : step ≤ 10)
    (st : MontRnsState) (x2 y2 : Word 254) (Y : ℤ)
    (hx1R : RnsRepresents env st.xRns (wordVal env st.x))
    (hYR : RnsRepresents env st.yRns Y)
    (hYabs : |Y| ≤ (step : ℤ) * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ)) :
    soundJudge env (montAddStepLam st x2 y2) (fun r =>
      RnsRepresents env r.1 (wordVal env x2) ∧
      RnsRepresents env r.2.2 (wordVal env r.2.1) ∧
      ∃ k1Off : ℕ,
        (wordVal env r.2.1 : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ)) +
        Y - (wordVal env y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) := by
  unfold montAddStepLam
  refine soundJudge.bind (toRns_sound env pow2W_le_254 x2) fun x2Rns hx2r => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254 y2) fun y2Rns hy2r => ?_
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
  refine soundJudge.pure _ ⟨hx2r, hlamr, wordVal env lk1.2, ?_⟩
  simp only [List.sum_cons, List.sum_nil, add_zero] at heq1
  exact heq1

theorem montAddStepXY_sound (env : Environment K) (step : ℕ)
    (P : MontPoint) (st : MontRnsState) (x2 y2 : Word 254) (x2Rns : RnsVal)
    (lam : Word 254) (lamRns : RnsVal) (Y : ℤ) (k1Off : ℕ)
    (hx1R : RnsRepresents env st.xRns (wordVal env st.x))
    (hYR : RnsRepresents env st.yRns Y)
    (hx2r : RnsRepresents env x2Rns (wordVal env x2))
    (hlamr : RnsRepresents env lamRns (wordVal env lam))
    (hYabs : |Y| ≤ (step : ℤ) * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ))
    (hP : (⟨(wordVal env st.x : Fq), (Y : Fq)⟩ : MontPoint) = P)
    (hne : P.u ≠ (wordVal env x2 : Fq))
    (heq1 : (wordVal env lam : ℤ) * ((wordVal env x2 : ℤ) - (wordVal env st.x : ℤ)) +
      Y - (wordVal env y2 : ℤ) - (q : ℤ) * (k1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0) :
    soundJudge env (montAddStepXY st x2 x2Rns lam lamRns) (fun st' =>
      st'.SoundInv env (step + 1) (montAdd P ⟨(wordVal env x2 : Fq), (wordVal env y2 : Fq)⟩)) := by
  unfold montAddStepXY
  refine soundJudge.bind (witnessPair509_sound env _) fun xk2 _ => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_254 xk2.1) fun x3Rns hx3r => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_255 xk2.2) fun k2Rns hk2r => ?_
  have habs2 : 2 * |((wordVal env lam : ℤ) * (wordVal env lam : ℤ)) +
      ([] : List ℤ).sum - ([(wordVal env st.x : ℤ), (wordVal env x2 : ℤ), (wordVal env xk2.1 : ℤ)] : List ℤ).sum -
      (q : ℤ) * (wordVal env xk2.2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ))| < (rnsLimitTrunc 31 : ℤ) := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have hre : (wordVal env lam : ℤ) * (wordVal env lam : ℤ) -
        ((wordVal env st.x : ℤ) + ((wordVal env x2 : ℤ) + (wordVal env xk2.1 : ℤ))) -
        (q : ℤ) * (wordVal env xk2.2 : ℤ) + (4 * (q : ℤ) - (montANat : ℤ)) =
        (wordVal env lam : ℤ) * (wordVal env lam : ℤ) - (wordVal env st.x : ℤ) -
        (wordVal env x2 : ℤ) - (wordVal env xk2.1 : ℤ) - (q : ℤ) * (wordVal env xk2.2 : ℤ) +
        (4 * (q : ℤ) - (montANat : ℤ)) := by ring
    rw [hre]
    exact eq2_abs_bound_28 (wordVal_lt env lam) (wordVal_lt env st.x)
      (wordVal_lt env x2) (wordVal_lt env xk2.1) (wordVal_lt env xk2.2)
  refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 31) (by decide) (by simp [pow2W]) (.sqr lamRns) [] [st.xRns, x2Rns, x3Rns] k2Rns
    q (4 * (q : ℤ) - (montANat : ℤ))
    ((wordVal env lam : ℤ) * (wordVal env lam : ℤ))
    (wordVal env xk2.2 : ℤ) [] [(wordVal env st.x : ℤ), (wordVal env x2 : ℤ), (wordVal env xk2.1 : ℤ)]
    ⟨_, hlamr, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hx1R (List.Forall₂.cons hx2r (List.Forall₂.cons hx3r List.Forall₂.nil)))
    hk2r habs2) fun _ heq2 => ?_
  refine soundJudge.bind (rnsSub_sound env hx1R hx3r) fun dx2 hdx2 => ?_
  refine soundJudge.bind (rnsMulSub_sound env hlamr hdx2 hYR) fun yNewRns hyNew => ?_
  refine soundJudge.bind (witnessPair514_sound env _) fun yq _ => ?_
  refine soundJudge.pure _ ?_
  set Ynew : ℤ := (wordVal env lam : ℤ) * ((wordVal env st.x : ℤ) - (wordVal env xk2.1 : ℤ)) - Y
  refine ⟨Ynew, hx3r, hyNew, ?_, ?_⟩
  · have hm := abs_mul_word254_diff_lt (wordVal_lt env lam) (wordVal_lt env st.x) (wordVal_lt env xk2.1)
    have htri : |Ynew| ≤ |(wordVal env lam : ℤ) * ((wordVal env st.x : ℤ) - (wordVal env xk2.1 : ℤ))| + |Y| := by
      have h := abs_add_le ((wordVal env lam : ℤ) * ((wordVal env st.x : ℤ) - (wordVal env xk2.1 : ℤ))) (-Y)
      rw [abs_neg, ← sub_eq_add_neg] at h
      exact h
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hsum := Int.add_le_add (le_of_lt hm) hYabs
    have hre : (2 ^ 508 : ℤ) + ((step : ℤ) * (2 ^ 508 : ℤ) + (2 ^ 254 : ℤ)) =
        ((step : ℤ) * (2 ^ 508 : ℤ) + (2 ^ 508 : ℤ)) + (2 ^ 254 : ℤ) := by
      rw [← add_assoc, add_comm (2 ^ 508 : ℤ)]
    rw [hre] at hsum; exact le_trans htri hsum
  · rw [← hP] at hne ⊢
    simp only [List.sum_cons, List.sum_nil, add_zero] at heq2
    have heq2' : (wordVal env lam : ℤ) * (wordVal env lam : ℤ) - (wordVal env st.x : ℤ) -
        (wordVal env x2 : ℤ) - (wordVal env xk2.1 : ℤ) - (q : ℤ) * (wordVal env xk2.2 : ℤ) +
        (4 * (q : ℤ) - (montANat : ℤ)) = 0 := by
      rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub] at heq2; exact heq2
    exact montAdd_algebra_Z hne heq1 heq2' rfl

attribute [local irreducible] montAddStepLam montAddStepXY

theorem montAddStepRns_sound (env : Environment K) (hlim : (54 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ)) (step : ℕ) (hstep : step ≤ 10)
    (P : MontPoint) (st : MontRnsState) (x2 y2 : Word 254)
    (hst : st.SoundInv env step P)
    (hne : P.u ≠ (wordVal env x2 : Fq)) :
    soundJudge env (montAddStepRns st x2 y2) (fun st' =>
      st'.SoundInv env (step + 1) (montAdd P ⟨(wordVal env x2 : Fq), (wordVal env y2 : Fq)⟩)) := by
  rcases hst with ⟨Y, hx1R, hYR, hYabs, hP⟩
  unfold montAddStepRns
  refine soundJudge.bind (montAddStepLam_sound env hlim step hstep st x2 y2 Y hx1R hYR hYabs) fun r hr => ?_
  rcases hr with ⟨hx2r, hlamr, k1Off, heq1⟩
  exact montAddStepXY_sound env step P st x2 y2 r.1 r.2.1 r.2.2 Y k1Off hx1R hYR hx2r hlamr hYabs hP hne heq1

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns
