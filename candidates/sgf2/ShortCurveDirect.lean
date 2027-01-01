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
import Solution.BabyJubJubScalarMulGF2.ShortCurveDirectRelation
namespace Solution.BabyJubJubScalarMulGF2.Short.Direct
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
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
private theorem count_assoc (a b c : Count) : (a+b)+c = a+(b+c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

private theorem mulModEq_abs_bound' {a b c k : ℕ} (ha : a < 2^254) (hb : b < 2^254)
    (hc : c < 2^254) (hk : k < 2^254) :
    2 * |(a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLimit : ℤ) := by
  have ha' : (a : ℤ) < 2^254 := by exact_mod_cast ha
  have hb' : (b : ℤ) < 2^254 := by exact_mod_cast hb
  have hc' : (c : ℤ) < 2^254 := by exact_mod_cast hc
  have hk' : (k : ℤ) < 2^254 := by exact_mod_cast hk
  have hq : (q : ℤ) < 2^254 := by exact_mod_cast q_lt_2_254
  have hab : (a : ℤ) * (b : ℤ) < (2^508 : ℤ) := by
    calc (a : ℤ) * (b : ℤ) < (2^254 : ℤ) * (2^254 : ℤ) := mul_lt_mul'' ha' hb' (by positivity) (by positivity)
      _ = (2^508 : ℤ) := by rw [← pow_add]
  have hqk : (q : ℤ) * (k : ℤ) < (2^508 : ℤ) := by
    calc (q : ℤ) * (k : ℤ) < (2^254 : ℤ) * (2^254 : ℤ) := mul_lt_mul'' hq hk' (by positivity) (by positivity)
      _ = (2^508 : ℤ) := by rw [← pow_add]
  have hab0 : (0 : ℤ) ≤ (a : ℤ) * (b : ℤ) := by positivity
  have hqk0 : (0 : ℤ) ≤ (q : ℤ) * (k : ℤ) := by positivity
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := by positivity
  have hpow : (2^254 : ℤ) < 2^508 := by
    exact_mod_cast (Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 254 < 508))
  have hpow2 : -(2 * (2^508 : ℤ)) < -(2^254 : ℤ) - (2^508 : ℤ) := by
    have h := add_lt_add_right hpow (2^508 : ℤ)
    have h' : (2^254 : ℤ) + 2^508 < 2 * 2^508 := by
      calc (2^254 : ℤ) + 2^508 < 2^508 + 2^508 := h
        _ = 2 * 2^508 := by ring
    have := neg_lt_neg h'
    simpa [neg_add, add_comm] using this
  have hlow : -(2 * (2^508 : ℤ)) < (a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ) := by
    have hc_neg : -(2^254 : ℤ) < -(c : ℤ) := neg_lt_neg hc'
    have hqk_neg : -(2^508 : ℤ) < -((q : ℤ) * (k : ℤ)) := neg_lt_neg hqk
    have h1 : -(2^254 : ℤ) < (a : ℤ) * (b : ℤ) - (c : ℤ) := by
      have := add_lt_add_of_le_of_lt hab0 hc_neg
      simpa [sub_eq_add_neg] using this
    have h2 : -(2^254 : ℤ) - (2^508 : ℤ) < (a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ) := by
      have := add_lt_add h1 hqk_neg
      simpa [sub_eq_add_neg, add_assoc] using this
    exact lt_trans hpow2 h2
  have hhigh : (a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ) < 2 * (2^508 : ℤ) := by
    have h1 : (a : ℤ) * (b : ℤ) - (c : ℤ) < (2^508 : ℤ) := by
      have := add_lt_add_of_lt_of_le hab (neg_nonpos.mpr hc0)
      simpa [sub_eq_add_neg] using this
    have h2 : (a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ) ≤ (a : ℤ) * (b : ℤ) - (c : ℤ) :=
      sub_le_self _ hqk0
    have h3 : (2^508 : ℤ) < 2 * (2^508 : ℤ) := by
      have hpos : (0 : ℤ) < 2^508 := by positivity
      calc (2^508 : ℤ) < 2^508 + 2^508 := lt_add_of_pos_right _ hpos
        _ = 2 * 2^508 := by ring
    exact lt_of_le_of_lt h2 (lt_trans h1 h3)
  have h1 : |(a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)| < 2 * (2^508 : ℤ) :=
    abs_lt.mpr ⟨hlow, hhigh⟩
  have hgt : (13 * 2^508 : ℤ) < (rnsLimit : ℤ) := by exact_mod_cast rnsLimit_gt
  have hpos : (0 : ℤ) < 2^508 := by positivity
  have h2 : 2 * |(a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)| < 4 * (2^508 : ℤ) := by
    calc 2 * |(a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)|
        < 2 * (2 * (2^508 : ℤ)) := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℤ) < 2)
      _ = 4 * (2^508 : ℤ) := by ring
  have h4 : (4 * 2^508 : ℤ) < (13 * 2^508 : ℤ) :=
    mul_lt_mul_of_pos_right (by norm_num : (4 : ℤ) < 13) hpos
  exact lt_trans h2 (lt_trans h4 hgt)

private theorem q_lt_49_248_Z : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := by
  have : q < 49 * 2 ^ 248 := by decide
  exact_mod_cast this



def curveMulRns (a b : Word 254) : Circuit K (Word 254 × RnsVal) := do
  let p ← witnessPair508 (mulModQIR508 a b)
  let aR ← toRns a
  let bR ← toRns b
  let cR ← toRns p.1
  let kR ← toRns p.2
  rnsAssertQuadLinZeroP2 (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0
  pure (p.1, cR)

def curveSqrRns (a : Word 254) : Circuit K (Word 254 × RnsVal) := do
  let p ← witnessPair508 (mulModQIR508 a a)
  let aR ← toRns a
  let cR ← toRns p.1
  let kR ← toRns p.2
  rnsAssertQuadLinZeroP2 (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0
  pure (p.1, cR)

def curveMulRnsCost : Count := ⟨508, 0⟩ + toRnsCost 254 + toRnsCost 254 + toRnsCost 254 + toRnsCost 254 +
  rnsAssertQuadLinZeroP2Cost 30 .mul 0 1 q 0
def curveSqrRnsCost : Count := ⟨508, 0⟩ + toRnsCost 254 + toRnsCost 254 + toRnsCost 254 +
  rnsAssertQuadLinZeroP2Cost 29 .sqr 0 1 q 0
def curveMulRnsElab : ℕ := 508 + toRnsElab 254 + toRnsElab 254 + toRnsElab 254 + toRnsElab 254 +
  rnsAssertQuadLinZeroP2Elab 30 .mul 0 1 q 0
def curveSqrRnsElab : ℕ := 508 + toRnsElab 254 + toRnsElab 254 + toRnsElab 254 +
  rnsAssertQuadLinZeroP2Elab 29 .sqr 0 1 q 0

theorem curveMulRns_cost (a b : Word 254) : CostIs (curveMulRns a b) curveMulRnsCost :=
  costIs_eq (CostIs.bind (witnessPair508_cost _) fun p =>
    CostIs.bind (toRns_cost a) fun aR =>
    CostIs.bind (toRns_cost b) fun bR =>
    CostIs.bind (toRns_cost p.1) fun cR =>
    CostIs.bind (toRns_cost p.2) fun kR =>
    CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 30 .mul 0 1 q 0)
      (rnsAssertQuadLinZeroP2_cost (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0) rfl) fun _ =>
    CostIs.pure (p.1, cR))
    (by simp only [curveMulRnsCost, count_assoc, count_add_zero])

theorem curveSqrRns_cost (a : Word 254) : CostIs (curveSqrRns a) curveSqrRnsCost :=
  costIs_eq (CostIs.bind (witnessPair508_cost _) fun p =>
    CostIs.bind (toRns_cost a) fun aR =>
    CostIs.bind (toRns_cost p.1) fun cR =>
    CostIs.bind (toRns_cost p.2) fun kR =>
    CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 29 .sqr 0 1 q 0)
      (rnsAssertQuadLinZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0) rfl) fun _ =>
    CostIs.pure (p.1, cR))
    (by simp only [curveSqrRnsCost, count_assoc, count_add_zero])

theorem curveMulRns_elab (a b : Word 254) : ElabSpec (curveMulRns a b) curveMulRnsElab :=
  ElabSpec.eq (ElabSpec.bind (witnessPair508_elab _) fun p =>
    ElabSpec.bind (toRns_elab a) fun aR =>
    ElabSpec.bind (toRns_elab b) fun bR =>
    ElabSpec.bind (toRns_elab p.1) fun cR =>
    ElabSpec.bind (toRns_elab p.2) fun kR =>
    ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 30 .mul 0 1 q 0)
      (rnsAssertQuadLinZeroP2_elab (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0) rfl) fun _ =>
    ElabSpec.pure _)
    (by simp only [curveMulRnsElab]; omega)

theorem curveSqrRns_elab (a : Word 254) : ElabSpec (curveSqrRns a) curveSqrRnsElab :=
  ElabSpec.eq (ElabSpec.bind (witnessPair508_elab _) fun p =>
    ElabSpec.bind (toRns_elab a) fun aR =>
    ElabSpec.bind (toRns_elab p.1) fun cR =>
    ElabSpec.bind (toRns_elab p.2) fun kR =>
    ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 29 .sqr 0 1 q 0)
      (rnsAssertQuadLinZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0) rfl) fun _ =>
    ElabSpec.pure _)
    (by simp only [curveSqrRnsElab]; omega)

theorem curveMulRns_checked {aff : Prop} (a b : Word 254)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (curveMulRns a b) (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (witnessPair508_checked _ (isIR_mulModQIR508 a b)) fun p hp =>
  Checked.bind (toRns_checked ha) fun aR haR =>
  Checked.bind (toRns_checked hb) fun bR hbR =>
  Checked.bind (toRns_checked (fun h => (hp h).1)) fun cR hcR =>
  Checked.bind (toRns_checked (fun h => (hp h).2)) fun kR hkR =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0
    (fun h => ⟨haR h, hbR h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp at hx; subst hx; exact hcR h) hkR) fun _ _ =>
  Checked.pure (p.1, cR) fun h => ⟨(hp h).1, hcR h⟩

theorem curveSqrRns_checked {aff : Prop} (a : Word 254)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (curveSqrRns a) (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (witnessPair508_checked _ (isIR_mulModQIR508 a a)) fun p hp =>
  Checked.bind (toRns_checked ha) fun aR haR =>
  Checked.bind (toRns_checked (fun h => (hp h).1)) fun cR hcR =>
  Checked.bind (toRns_checked (fun h => (hp h).2)) fun kR hkR =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) (.sqr aR) [] [cR] kR q 0
    (fun h => haR h) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp at hx; subst hx; exact hcR h) hkR) fun _ _ =>
  Checked.pure (p.1, cR) fun h => ⟨(hp h).1, hcR h⟩

theorem curveMulRns_safe {m : ℕ} (a b : Word 254) (ha : ReadsW m a) (hb : ReadsW m b) :
    Safe m (curveMulRns a b) (fun m' r => ReadsW m' r.1 ∧ RnsReads m' r.2) := by
  refine Safe.bind (witnessPair508_safe (mulModQIR508 a b) (fun _ hk _ _ hag =>
    eval_mulModQIR508_congr a b (fun i hi => (ha i hi).mono hk _ _ hag)
      (fun i hi => (hb i hi).mono hk _ _ hag))) fun m1 hm1 p hp => ?_
  refine Safe.bind (toRns_safe (readsW_mono ha hm1)) fun m2 hm2 aR haR => ?_
  refine Safe.bind (toRns_safe (readsW_mono hb (le_trans hm1 hm2))) fun m3 hm3 bR hbR => ?_
  refine Safe.bind (toRns_safe (readsW_mono hp.1 (le_trans hm2 hm3))) fun m4 hm4 cR hcR => ?_
  refine Safe.bind (toRns_safe (readsW_mono hp.2 (le_trans hm2 (le_trans hm3 hm4)))) fun m5 hm5 kR hkR => ?_
  refine Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0
    ⟨rnsReads_mono (le_trans hm3 (le_trans hm4 hm5)) haR, rnsReads_mono (le_trans hm4 hm5) hbR⟩
    (fun _ hx => by simp at hx)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono hm5 hcR) hkR) fun m6 hm6 _ _ => ?_
  exact Safe.pure (p.1, cR) fun _ hm7 =>
    ⟨readsW_mono hp.1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 hm7))))),
     rnsReads_mono (le_trans hm5 (le_trans hm6 hm7)) hcR⟩

theorem curveSqrRns_safe {m : ℕ} (a : Word 254) (ha : ReadsW m a) :
    Safe m (curveSqrRns a) (fun m' r => ReadsW m' r.1 ∧ RnsReads m' r.2) := by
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
  exact Safe.pure (p.1, cR) fun _ hm6 =>
    ⟨readsW_mono hp.1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6)))),
     rnsReads_mono (le_trans hm4 (le_trans hm5 hm6)) hcR⟩

theorem curveMulRns_sound (env : Environment K) (a b : Word 254) :
    soundJudge env (curveMulRns a b) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env a : Fq) * (wordVal env b : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold curveMulRns
  refine soundJudge.bind (witnessPair508_sound env _) fun p _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) a) fun aR haR => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) b) fun bR hbR => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) p.1) fun cR hcR => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) p.2) fun kR hkR => ?_
  have habs : 2 * |((wordVal env a : ℤ) * (wordVal env b : ℤ)) + ([] : List ℤ).sum -
      ([(wordVal env p.1 : ℤ)] : List ℤ).sum - (q : ℤ) * (wordVal env p.2 : ℤ) + 0| < (rnsLimitTrunc 30 : ℤ) := by
    simp only [List.sum_nil, List.sum_cons, add_zero]
    exact mulModEq_abs_bound_trunc30 (wordVal_lt env a) (wordVal_lt env b) (wordVal_lt env p.1)
      (lt_trans (wordVal_lt env p.2) (by norm_num : 2 ^ 254 < 2 ^ 255))
  refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0
    ((wordVal env a : ℤ) * (wordVal env b : ℤ)) (wordVal env p.2 : ℤ) [] [(wordVal env p.1 : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR habs) fun _ heq => ?_
  refine soundJudge.pure (p.1, cR) ⟨?_, hcR⟩
  have hZ : (wordVal env a : ℤ) * (wordVal env b : ℤ) =
      (wordVal env p.2 : ℤ) * (q : ℤ) + (wordVal env p.1 : ℤ) := by
    simp only [List.sum_nil, List.sum_cons, add_zero] at heq
    linarith only [heq]
  exact (zmod_eq_of_nat_mul_eq (by exact_mod_cast hZ)).symm



theorem curveMulRns_complete (env : ProverEnvironment K) (a b : Word 254)
    (ha : wordVal env.toEnvironment a < q) (hb : wordVal env.toEnvironment b < q) :
    completeJudge env (curveMulRns a b) (fun r => wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) = (wordVal env.toEnvironment a : Fq) * (wordVal env.toEnvironment b : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  have hspec := mulModQRaw_spec' ha hb
  refine completeJudge.bind (witnessPair508_complete env (mulModQIR508 a b)
    (lt_trans hspec.1 q_lt_2_254) (mulModQRaw_quotient_lt254 ha hb) (eval_mulModQIR508_raw a b env)) fun p hp => ?_
  have hlt : wordVal env.toEnvironment p.1 < q := by rw [hp.1]; exact hspec.1
  have heq : wordVal env.toEnvironment a * wordVal env.toEnvironment b =
      wordVal env.toEnvironment p.2 * q + wordVal env.toEnvironment p.1 := by
    rw [hp.1, hp.2]; exact hspec.2.2
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) a) fun aR haR => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) b) fun bR hbR => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) p.1) fun cR hcR => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) p.2) fun kR hkR => ?_
  have hZ : (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ) =
      (wordVal env.toEnvironment p.2 : ℤ) * (q : ℤ) + (wordVal env.toEnvironment p.1 : ℤ) := by
    exact_mod_cast heq
  refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0
    ((wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ))
    (wordVal env.toEnvironment p.2 : ℤ) [] [(wordVal env.toEnvironment p.1 : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR
    (by simp only [List.sum_nil, List.sum_cons, add_zero]; linarith only [hZ])) fun _ _ => ?_
  exact completeJudge.pure (p.1, cR) ⟨hlt, (zmod_eq_of_nat_mul_eq heq).symm, hcR⟩

theorem curveSqrRns_complete (env : ProverEnvironment K) (a : Word 254)
    (ha : wordVal env.toEnvironment a < q) :
    completeJudge env (curveSqrRns a) (fun r => wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) = (wordVal env.toEnvironment a : Fq) * (wordVal env.toEnvironment a : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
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
  exact completeJudge.pure (p.1, cR) ⟨hlt, (zmod_eq_of_nat_mul_eq heq).symm, hcR⟩

def checkCurve (x y : Word 254) : Circuit K Unit := do
  assertLtQ x
  assertLtQ y
  let (xx, xxR) ← curveSqrRns x
  let (yy, yyR) ← curveSqrRns y
  let (xy, xyR) ← curveMulRns xx yy
  relationRns xx yy xy xxR yyR xyR

def checkCurveCost : Count := ⟨253,254⟩ + ⟨253,254⟩ + curveSqrRnsCost + curveSqrRnsCost + curveMulRnsCost + relationRnsCost
def checkCurveElab : ℕ := 2*253 + 2*curveSqrRnsElab + curveMulRnsElab + relationRnsElab

theorem checkCurve_cost (x y : Word 254) : CostIs (checkCurve x y) checkCurveCost :=
  costIs_eq (CostIs.bind (assertLtQ_cost x) fun _ =>
  CostIs.bind (assertLtQ_cost y) fun _ =>
  CostIs.bind (curveSqrRns_cost x) fun xx =>
  CostIs.bind (curveSqrRns_cost y) fun yy =>
  CostIs.bind (curveMulRns_cost xx.1 yy.1) fun xy =>
  relationRns_cost xx.1 yy.1 xy.1 xx.2 yy.2 xy.2)
  (by simp only [checkCurveCost, count_assoc])

theorem checkCurve_elab (x y : Word 254) : ElabSpec (checkCurve x y) checkCurveElab :=
  ElabSpec.eq (ElabSpec.bind (assertLtQ_elab x) fun _ =>
  ElabSpec.bind (assertLtQ_elab y) fun _ =>
  ElabSpec.bind (curveSqrRns_elab x) fun xx =>
  ElabSpec.bind (curveSqrRns_elab y) fun yy =>
  ElabSpec.bind (curveMulRns_elab xx.1 yy.1) fun xy =>
  relationRns_elab xx.1 yy.1 xy.1 xx.2 yy.2 xy.2)
  (by simp only [checkCurveElab]; omega)

theorem checkCurve_checked {aff : Prop} (x y : Word 254)
    (hx : aff → GF2Core.AffineW x) (hy : aff → GF2Core.AffineW y) :
    Checked aff (checkCurve x y) (fun _ => True) :=
  Checked.bind (assertLtQ_checked x hx) fun _ _ =>
  Checked.bind (assertLtQ_checked y hy) fun _ _ =>
  Checked.bind (curveSqrRns_checked x hx) fun xx hxx =>
  Checked.bind (curveSqrRns_checked y hy) fun yy hyy =>
  Checked.bind (curveMulRns_checked xx.1 yy.1 (fun h => (hxx h).1) (fun h => (hyy h).1)) fun xy hxy =>
  relationRns_checked xx.1 yy.1 xy.1 xx.2 yy.2 xy.2
    (fun h => (hxx h).2) (fun h => (hyy h).2) (fun h => (hxy h).2)

theorem checkCurve_safe {m : ℕ} (x y : Word 254) (hx : ReadsW m x) (hy : ReadsW m y) :
    Safe m (checkCurve x y) (fun _ _ => True) := by
  refine Safe.bind (assertLtQ_safe x hx) fun m1 h1 _ _ => ?_
  have hx1 := readsW_mono hx h1; have hy1 := readsW_mono hy h1
  refine Safe.bind (assertLtQ_safe y hy1) fun m2 h2 _ _ => ?_
  have hx2 := readsW_mono hx1 h2; have hy2 := readsW_mono hy1 h2
  refine Safe.bind (curveSqrRns_safe x hx2) fun m3 h3 xx hxx => ?_
  have hy3 := readsW_mono hy2 h3
  refine Safe.bind (curveSqrRns_safe y hy3) fun m4 h4 yy hyy => ?_
  have hxx4 := readsW_mono hxx.1 h4; have hxxR4 := rnsReads_mono h4 hxx.2
  refine Safe.bind (curveMulRns_safe xx.1 yy.1 hxx4 hyy.1) fun m5 h5 xy hxy => ?_
  exact relationRns_safe xx.1 yy.1 xy.1 xx.2 yy.2 xy.2
    (readsW_mono hxx4 h5) (readsW_mono hyy.1 h5) hxy.1
    (rnsReads_mono h5 hxxR4) (rnsReads_mono h5 hyy.2) hxy.2



theorem checkCurve_complete (env : ProverEnvironment K) (x y : Word 254)
    (h : CurveValid env.toEnvironment x y) : completeJudge env (checkCurve x y) (fun _ => True) :=
  completeJudge.bind (assertLtQ_complete env x h.1) fun _ _ =>
  completeJudge.bind (assertLtQ_complete env y h.2.1) fun _ _ =>
  completeJudge.bind (curveSqrRns_complete env x h.1) fun xx hxx =>
  completeJudge.bind (curveSqrRns_complete env y h.2.1) fun yy hyy =>
  completeJudge.bind (curveMulRns_complete env xx.1 yy.1 hxx.1 hyy.1) fun xy hxy => by
    apply relationRns_complete env xx.1 yy.1 xy.1 xx.2 yy.2 xy.2 hxx.1 hyy.1 hxy.1 hxx.2.2 hyy.2.2 hxy.2.2
    rw [hxy.2.1, hxx.2.1, hyy.2.1]
    have he := h.2.2
    unfold OnCurve Specs.BabyJubJub.a Specs.BabyJubJub.d at he
    dsimp at he
    simpa only [pow_two, mul_assoc, Nat.cast_one] using he
end Solution.BabyJubJubScalarMulGF2.Short.Direct

