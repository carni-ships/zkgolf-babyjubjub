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

/-- Product of two 254-bit words already carrying their RNS representations. -/
def curveMulRnsReuse (a b : Word 254) (aR bR : RnsVal) : Circuit K (Word 254 × RnsVal) := do
  let p ← witnessPair508 (mulModQIR508 a b)
  let cR ← toRns p.1
  let kR ← toRns p.2
  rnsAssertQuadLinZeroP2 (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0
  pure (p.1, cR)

def curveMulRnsReuseCost : Count := ⟨508, 0⟩ + toRnsCost 254 + toRnsCost 254 +
  rnsAssertQuadLinZeroP2Cost 30 .mul 0 1 q 0
def curveMulRnsReuseElab : ℕ := 508 + toRnsElab 254 + toRnsElab 254 +
  rnsAssertQuadLinZeroP2Elab 30 .mul 0 1 q 0

theorem curveMulRnsReuse_cost (a b : Word 254) (aR bR : RnsVal) :
    CostIs (curveMulRnsReuse a b aR bR) curveMulRnsReuseCost :=
  costIs_eq (CostIs.bind (witnessPair508_cost _) fun p =>
    CostIs.bind (toRns_cost p.1) fun cR =>
    CostIs.bind (toRns_cost p.2) fun kR =>
    CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 30 .mul 0 1 q 0)
      (rnsAssertQuadLinZeroP2_cost (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0) rfl) fun _ =>
    CostIs.pure (p.1, cR))
    (by simp only [curveMulRnsReuseCost, count_assoc, count_add_zero])

theorem curveMulRnsReuse_elab (a b : Word 254) (aR bR : RnsVal) :
    ElabSpec (curveMulRnsReuse a b aR bR) curveMulRnsReuseElab :=
  ElabSpec.eq (ElabSpec.bind (witnessPair508_elab _) fun p =>
    ElabSpec.bind (toRns_elab p.1) fun cR =>
    ElabSpec.bind (toRns_elab p.2) fun kR =>
    ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 30 .mul 0 1 q 0)
      (rnsAssertQuadLinZeroP2_elab (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0) rfl) fun _ =>
    ElabSpec.pure _)
    (by simp only [curveMulRnsReuseElab]; omega)

theorem curveMulRnsReuse_checked {aff : Prop} (a b : Word 254) (aR bR : RnsVal)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b)
    (haR : aff → RnsAffine aR) (hbR : aff → RnsAffine bR) :
    Checked aff (curveMulRnsReuse a b aR bR) (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (witnessPair508_checked _ (isIR_mulModQIR508 a b)) fun p hp =>
  Checked.bind (toRns_checked (fun h => (hp h).1)) fun cR hcR =>
  Checked.bind (toRns_checked (fun h => (hp h).2)) fun kR hkR =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0
    (fun h => ⟨haR h, hbR h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp at hx; subst hx; exact hcR h) hkR) fun _ _ =>
  Checked.pure (p.1, cR) fun h => ⟨(hp h).1, hcR h⟩

theorem curveMulRnsReuse_safe {m : ℕ} (a b : Word 254) (aR bR : RnsVal)
    (ha : ReadsW m a) (hb : ReadsW m b) (haR : RnsReads m aR) (hbR : RnsReads m bR) :
    Safe m (curveMulRnsReuse a b aR bR) (fun m' r => ReadsW m' r.1 ∧ RnsReads m' r.2) := by
  refine Safe.bind (witnessPair508_safe (mulModQIR508 a b) (fun _ hk _ _ hag =>
    eval_mulModQIR508_congr a b (fun i hi => (ha i hi).mono hk _ _ hag)
      (fun i hi => (hb i hi).mono hk _ _ hag))) fun m1 hm1 p hp => ?_
  refine Safe.bind (toRns_safe hp.1) fun m2 hm2 cR hcR => ?_
  refine Safe.bind (toRns_safe (readsW_mono hp.2 hm2)) fun m3 hm3 kR hkR => ?_
  refine Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 30) (by decide) (by simp [pow2W]) (.mul aR bR) [] [cR] kR q 0
    ⟨rnsReads_mono (le_trans hm1 (le_trans hm2 hm3)) haR, rnsReads_mono (le_trans hm1 (le_trans hm2 hm3)) hbR⟩
    (fun _ hx => by simp at hx)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono hm3 hcR) hkR) fun m4 hm4 _ _ => ?_
  exact Safe.pure (p.1, cR) fun _ hm5 =>
    ⟨readsW_mono hp.1 (le_trans hm2 (le_trans hm3 (le_trans hm4 hm5))),
     rnsReads_mono (le_trans hm3 (le_trans hm4 hm5)) hcR⟩

theorem curveMulRnsReuse_sound (env : Environment K) (a b : Word 254) (aR bR : RnsVal)
    (haR : RnsRepresents env aR (wordVal env a))
    (hbR : RnsRepresents env bR (wordVal env b)) :
    soundJudge env (curveMulRnsReuse a b aR bR) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env a : Fq) * (wordVal env b : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold curveMulRnsReuse
  refine soundJudge.bind (witnessPair508_sound env _) fun p _ => ?_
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

theorem curveMulRnsReuse_complete (env : ProverEnvironment K) (a b : Word 254) (aR bR : RnsVal)
    (ha : wordVal env.toEnvironment a < q) (hb : wordVal env.toEnvironment b < q)
    (haR : RnsRepresents env.toEnvironment aR (wordVal env.toEnvironment a))
    (hbR : RnsRepresents env.toEnvironment bR (wordVal env.toEnvironment b)) :
    completeJudge env (curveMulRnsReuse a b aR bR) (fun r => wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) = (wordVal env.toEnvironment a : Fq) * (wordVal env.toEnvironment b : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  have hspec := mulModQRaw_spec' ha hb
  refine completeJudge.bind (witnessPair508_complete env (mulModQIR508 a b)
    (lt_trans hspec.1 q_lt_2_254) (mulModQRaw_quotient_lt254 ha hb) (eval_mulModQIR508_raw a b env)) fun p hp => ?_
  have hlt : wordVal env.toEnvironment p.1 < q := by rw [hp.1]; exact hspec.1
  have heq : wordVal env.toEnvironment a * wordVal env.toEnvironment b =
      wordVal env.toEnvironment p.2 * q + wordVal env.toEnvironment p.1 := by
    rw [hp.1, hp.2]; exact hspec.2.2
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

def checkCurveReuse (x y : Word 254) : Circuit K Unit := do
  assertLtQ x
  assertLtQ y
  let (xx, xxR) ← curveSqrRns x
  let (yy, yyR) ← curveSqrRns y
  let (xy, xyR) ← curveMulRnsReuse xx yy xxR yyR
  relationRns xx yy xy xxR yyR xyR

def checkCurveReuseCost : Count := ⟨253,254⟩ + ⟨253,254⟩ + curveSqrRnsCost + curveSqrRnsCost + curveMulRnsReuseCost + relationRnsCost
def checkCurveReuseElab : ℕ := 2*253 + 2*curveSqrRnsElab + curveMulRnsReuseElab + relationRnsElab

theorem checkCurveReuse_cost (x y : Word 254) : CostIs (checkCurveReuse x y) checkCurveReuseCost :=
  costIs_eq (CostIs.bind (assertLtQ_cost x) fun _ =>
  CostIs.bind (assertLtQ_cost y) fun _ =>
  CostIs.bind (curveSqrRns_cost x) fun xx =>
  CostIs.bind (curveSqrRns_cost y) fun yy =>
  CostIs.bind (curveMulRnsReuse_cost xx.1 yy.1 xx.2 yy.2) fun xy =>
  relationRns_cost xx.1 yy.1 xy.1 xx.2 yy.2 xy.2)
  (by simp only [checkCurveReuseCost, count_assoc])

theorem checkCurveReuse_elab (x y : Word 254) : ElabSpec (checkCurveReuse x y) checkCurveReuseElab :=
  ElabSpec.eq (ElabSpec.bind (assertLtQ_elab x) fun _ =>
  ElabSpec.bind (assertLtQ_elab y) fun _ =>
  ElabSpec.bind (curveSqrRns_elab x) fun xx =>
  ElabSpec.bind (curveSqrRns_elab y) fun yy =>
  ElabSpec.bind (curveMulRnsReuse_elab xx.1 yy.1 xx.2 yy.2) fun xy =>
  relationRns_elab xx.1 yy.1 xy.1 xx.2 yy.2 xy.2)
  (by simp only [checkCurveReuseElab]; omega)

theorem checkCurveReuse_checked {aff : Prop} (x y : Word 254)
    (hx : aff → GF2Core.AffineW x) (hy : aff → GF2Core.AffineW y) :
    Checked aff (checkCurveReuse x y) (fun _ => True) :=
  Checked.bind (assertLtQ_checked x hx) fun _ _ =>
  Checked.bind (assertLtQ_checked y hy) fun _ _ =>
  Checked.bind (curveSqrRns_checked x hx) fun xx hxx =>
  Checked.bind (curveSqrRns_checked y hy) fun yy hyy =>
  Checked.bind (curveMulRnsReuse_checked xx.1 yy.1 xx.2 yy.2
    (fun h => (hxx h).1) (fun h => (hyy h).1) (fun h => (hxx h).2) (fun h => (hyy h).2)) fun xy hxy =>
  relationRns_checked xx.1 yy.1 xy.1 xx.2 yy.2 xy.2
    (fun h => (hxx h).2) (fun h => (hyy h).2) (fun h => (hxy h).2)

theorem checkCurveReuse_safe {m : ℕ} (x y : Word 254) (hx : ReadsW m x) (hy : ReadsW m y) :
    Safe m (checkCurveReuse x y) (fun _ _ => True) := by
  refine Safe.bind (assertLtQ_safe x hx) fun m1 h1 _ _ => ?_
  have hx1 := readsW_mono hx h1; have hy1 := readsW_mono hy h1
  refine Safe.bind (assertLtQ_safe y hy1) fun m2 h2 _ _ => ?_
  have hx2 := readsW_mono hx1 h2; have hy2 := readsW_mono hy1 h2
  refine Safe.bind (curveSqrRns_safe x hx2) fun m3 h3 xx hxx => ?_
  have hy3 := readsW_mono hy2 h3
  refine Safe.bind (curveSqrRns_safe y hy3) fun m4 h4 yy hyy => ?_
  have hxx4 := readsW_mono hxx.1 h4; have hxxR4 := rnsReads_mono h4 hxx.2
  have hyy4 := hyy.1; have hyyR4 := hyy.2
  refine Safe.bind (curveMulRnsReuse_safe xx.1 yy.1 xx.2 yy.2 hxx4 hyy4 hxxR4 hyyR4) fun m5 h5 xy hxy => ?_
  exact relationRns_safe xx.1 yy.1 xy.1 xx.2 yy.2 xy.2
    (readsW_mono hxx4 h5) (readsW_mono hyy4 h5) hxy.1
    (rnsReads_mono h5 hxxR4) (rnsReads_mono h5 hyyR4) hxy.2



theorem checkCurveReuse_complete (env : ProverEnvironment K) (x y : Word 254)
    (h : CurveValid env.toEnvironment x y) : completeJudge env (checkCurveReuse x y) (fun _ => True) :=
  completeJudge.bind (assertLtQ_complete env x h.1) fun _ _ =>
  completeJudge.bind (assertLtQ_complete env y h.2.1) fun _ _ =>
  completeJudge.bind (curveSqrRns_complete env x h.1) fun xx hxx =>
  completeJudge.bind (curveSqrRns_complete env y h.2.1) fun yy hyy =>
  completeJudge.bind (curveMulRnsReuse_complete env xx.1 yy.1 xx.2 yy.2 hxx.1 hyy.1 hxx.2.2 hyy.2.2) fun xy hxy => by
    apply relationRns_complete env xx.1 yy.1 xy.1 xx.2 yy.2 xy.2 hxx.1 hyy.1 hxy.1 hxx.2.2 hyy.2.2 hxy.2.2
    rw [hxy.2.1, hxx.2.1, hyy.2.1]
    have he := h.2.2
    unfold OnCurve Specs.BabyJubJub.a Specs.BabyJubJub.d at he
    dsimp at he
    simpa only [pow_two, mul_assoc, Nat.cast_one] using he

end Solution.BabyJubJubScalarMulGF2.Short.Direct








