import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortCurveDirect

namespace Solution.BabyJubJubScalarMulGF2.Short.Direct
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq OnCurve)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.Short

private theorem count_assoc_in (a b c : Count) : (a+b)+c = a+(b+c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]


private theorem q_lt_49_248_Z_in : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := by
  have : q < 49 * 2 ^ 248 := by decide
  exact_mod_cast this

set_option exponentiation.threshold 600 in
private theorem rnsLimitTrunc29_gt_100_in : 100 * 2 ^ 502 < rnsLimitTrunc 29 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

set_option exponentiation.threshold 600 in
private theorem sqrModEq_abs_bound29_in {a c k : ℕ}
    (ha : a < q) (hc : c < 2 ^ 254) (hk : k < 2 ^ 254) :
    2 * |(a : ℤ) * (a : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLimitTrunc 29 : ℤ) := by
  set E : ℤ := (a : ℤ) * (a : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)
  have haZ : (a : ℤ) < (q : ℤ) := by exact_mod_cast ha
  have hcZ : (c : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hc
  have hkZ : (k : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hk
  have haa : (a : ℤ) * (a : ℤ) < (q : ℤ) * (q : ℤ) :=
    mul_lt_mul'' haZ haZ (by positivity) (by positivity)
  have hqq2 : (q : ℤ) * (q : ℤ) < 50 * (2 ^ 502 : ℤ) := by
    have h : q * q < 50 * 2 ^ 502 := by decide
    exact_mod_cast h
  have hqk : (q : ℤ) * (k : ℤ) < (q : ℤ) * (2 ^ 254 : ℤ) :=
    mul_lt_mul_of_pos_left hkZ (by exact_mod_cast q_pos)
  have hq254 : (q : ℤ) * (2 ^ 254 : ℤ) < 49 * (2 ^ 502 : ℤ) := by
    have h : q * 2 ^ 254 < 49 * 2 ^ 502 := by decide
    exact_mod_cast h
  have hc0 : 0 ≤ (c : ℤ) := by positivity
  have hqk0 : 0 ≤ (q : ℤ) * (k : ℤ) := by positivity
  have haa0 : 0 ≤ (a : ℤ) * (a : ℤ) := by positivity
  have hupper : E < 50 * (2 ^ 502 : ℤ) := by
    dsimp [E]; linarith [haa, hc0, hqk0, hqq2]
  have h3 : (2 : ℤ) ^ 254 < 2 ^ 502 := by
    have h : (2 : ℕ) ^ 254 < 2 ^ 502 := by decide
    exact_mod_cast h
  have hlower : -E < 50 * (2 ^ 502 : ℤ) := by
    have hlow : -E = (c : ℤ) + (q : ℤ) * (k : ℤ) - (a : ℤ) * (a : ℤ) := by dsimp [E]; ring
    rw [hlow]
    linarith [hcZ, hqk, hq254, h3]
  have habs : |E| < 50 * (2 ^ 502 : ℤ) := by
    rw [abs_lt]
    exact ⟨by linarith [hlower], by linarith [hupper]⟩
  have h2 : 2 * |E| < 100 * (2 ^ 502 : ℤ) := by linarith
  have hL : 100 * (2 ^ 502 : ℤ) < (rnsLimitTrunc 29 : ℤ) := by exact_mod_cast rnsLimitTrunc29_gt_100_in
  linarith

/-- `curveSqrRns` that also returns the RNS representation of its input. -/
def curveSqrRnsIn (a : Word 254) : Circuit K (Word 254 × RnsVal × RnsVal) := do
  let p ← witnessPair508 (mulModQIR508 a a)
  let aR ← toRns a
  let cR ← toRns p.1
  let kR ← toRns p.2
  rnsAssertQuadLinZeroP2 (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0
  pure (p.1, cR, aR)

theorem curveSqrRnsIn_cost (a : Word 254) : CostIs (curveSqrRnsIn a) curveSqrRnsCost :=
  costIs_eq (CostIs.bind (witnessPair508_cost _) fun p =>
    CostIs.bind (toRns_cost a) fun aR =>
    CostIs.bind (toRns_cost p.1) fun cR =>
    CostIs.bind (toRns_cost p.2) fun kR =>
    CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 29 .sqr 0 1 q 0)
      (rnsAssertQuadLinZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0) rfl) fun _ =>
    CostIs.pure _)
    (by simp only [curveSqrRnsCost, count_assoc_in, count_add_zero])

theorem curveSqrRnsIn_elab (a : Word 254) : ElabSpec (curveSqrRnsIn a) curveSqrRnsElab :=
  ElabSpec.eq (ElabSpec.bind (witnessPair508_elab _) fun p =>
    ElabSpec.bind (toRns_elab a) fun aR =>
    ElabSpec.bind (toRns_elab p.1) fun cR =>
    ElabSpec.bind (toRns_elab p.2) fun kR =>
    ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 29 .sqr 0 1 q 0)
      (rnsAssertQuadLinZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0) rfl) fun _ =>
    ElabSpec.pure _)
    (by simp only [curveSqrRnsElab]; omega)

theorem curveSqrRnsIn_checked {aff : Prop} (a : Word 254)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (curveSqrRnsIn a) (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2.1 ∧ RnsAffine r.2.2) :=
  Checked.bind (witnessPair508_checked _ (isIR_mulModQIR508 a a)) fun p hp =>
  Checked.bind (toRns_checked ha) fun aR haR =>
  Checked.bind (toRns_checked (fun h => (hp h).1)) fun cR hcR =>
  Checked.bind (toRns_checked (fun h => (hp h).2)) fun kR hkR =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0
    (fun h => haR h) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp at hx; subst hx; exact hcR h) hkR) fun _ _ =>
  Checked.pure _ fun h => ⟨(hp h).1, hcR h, haR h⟩

theorem curveSqrRnsIn_safe {m : ℕ} (a : Word 254) (ha : ReadsW m a) :
    Safe m (curveSqrRnsIn a) (fun m' r => ReadsW m' r.1 ∧ RnsReads m' r.2.1 ∧ RnsReads m' r.2.2) := by
  refine Safe.bind (witnessPair508_safe (mulModQIR508 a a) (fun _ hk _ _ hag =>
    eval_mulModQIR508_congr a a (fun i hi => (ha i hi).mono hk _ _ hag)
      (fun i hi => (ha i hi).mono hk _ _ hag))) fun m1 hm1 p hp => ?_
  refine Safe.bind (toRns_safe (readsW_mono ha hm1)) fun m2 hm2 aR haR => ?_
  refine Safe.bind (toRns_safe (readsW_mono hp.1 hm2)) fun m3 hm3 cR hcR => ?_
  refine Safe.bind (toRns_safe (readsW_mono hp.2 (le_trans hm2 hm3))) fun m4 hm4 kR hkR => ?_
  refine Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0
    (rnsReads_mono (le_trans hm3 hm4) haR)
    (fun _ hx => by simp at hx)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono hm4 hcR) hkR) fun m5 hm5 _ _ => ?_
  exact Safe.pure (p.1, cR, aR) fun _ hm6 =>
    ⟨readsW_mono hp.1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6)))),
     rnsReads_mono (le_trans hm4 (le_trans hm5 hm6)) hcR,
     rnsReads_mono (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6))) haR⟩

theorem curveSqrRnsIn_sound (env : Environment K) (a : Word 254)
    (ha : wordVal env a < q) :
    soundJudge env (curveSqrRnsIn a) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env a : Fq) * (wordVal env a : Fq) ∧
      RnsRepresents env r.2.1 (wordVal env r.1) ∧
      RnsRepresents env r.2.2 (wordVal env a)) := by
  unfold curveSqrRnsIn
  refine soundJudge.bind (witnessPair508_sound env _) fun p _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) a) fun aR haR => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) p.1) fun cR hcR => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) p.2) fun kR hkR => ?_
  have habs : 2 * |((wordVal env a : ℤ) * (wordVal env a : ℤ)) + ([] : List ℤ).sum -
      ([(wordVal env p.1 : ℤ)] : List ℤ).sum - (q : ℤ) * (wordVal env p.2 : ℤ) + 0| < (rnsLimitTrunc 29 : ℤ) := by
    simp only [List.sum_nil, List.sum_cons, add_zero]
    exact sqrModEq_abs_bound29_in ha (wordVal_lt env p.1) (wordVal_lt env p.2)
  refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0
    ((wordVal env a : ℤ) * (wordVal env a : ℤ)) (wordVal env p.2 : ℤ) [] [(wordVal env p.1 : ℤ)]
    ⟨_, haR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR habs) fun _ heq => ?_
  refine soundJudge.pure _ ⟨?_, hcR, haR⟩
  have hZ : (wordVal env a : ℤ) * (wordVal env a : ℤ) =
      (wordVal env p.2 : ℤ) * (q : ℤ) + (wordVal env p.1 : ℤ) := by
    simp only [List.sum_nil, List.sum_cons, add_zero] at heq
    linarith only [heq]
  exact (zmod_eq_of_nat_mul_eq (by exact_mod_cast hZ)).symm

theorem curveSqrRnsIn_complete (env : ProverEnvironment K) (a : Word 254)
    (ha : wordVal env.toEnvironment a < q) :
    completeJudge env (curveSqrRnsIn a) (fun r => wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) = (wordVal env.toEnvironment a : Fq) * (wordVal env.toEnvironment a : Fq) ∧
      RnsRepresents env.toEnvironment r.2.1 (wordVal env.toEnvironment r.1) ∧
      RnsRepresents env.toEnvironment r.2.2 (wordVal env.toEnvironment a)) := by
  have hspec := mulModQRaw_spec' ha ha
  refine completeJudge.bind (witnessPair508_complete env (mulModQIR508 a a)
    (lt_trans hspec.1 q_lt_2_254) (mulModQRaw_quotient_lt254 ha ha) (eval_mulModQIR508_raw a a env)) fun p hp => ?_
  have hlt : wordVal env.toEnvironment p.1 < q := by rw [hp.1]; exact hspec.1
  have heq : wordVal env.toEnvironment a * wordVal env.toEnvironment a =
      wordVal env.toEnvironment p.2 * q + wordVal env.toEnvironment p.1 := by
    rw [hp.1, hp.2]; exact hspec.2.2
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) a) fun aR haR => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) p.1) fun cR hcR => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) p.2) fun kR hkR => ?_
  have hZ : (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment a : ℤ) =
      (wordVal env.toEnvironment p.2 : ℤ) * (q : ℤ) + (wordVal env.toEnvironment p.1 : ℤ) := by
    exact_mod_cast heq
  refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0
    ((wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment a : ℤ))
    (wordVal env.toEnvironment p.2 : ℤ) [] [(wordVal env.toEnvironment p.1 : ℤ)]
    ⟨_, haR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR
    (by simp only [List.sum_nil, List.sum_cons, add_zero]; linarith only [hZ])) fun _ _ => ?_
  exact completeJudge.pure _ ⟨hlt, (zmod_eq_of_nat_mul_eq heq).symm, hcR, haR⟩


end Solution.BabyJubJubScalarMulGF2.Short.Direct
