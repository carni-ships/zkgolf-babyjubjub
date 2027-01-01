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
import Solution.BabyJubJubScalarMulGF2.ReuseCurveSqr
import Solution.BabyJubJubScalarMulGF2.ShortCurveDirectReuse
import Solution.BabyJubJubScalarMulGF2.TangentMul2Skip
import Solution.BabyJubJubScalarMulGF2.WitgenNat

namespace Solution.BabyJubJubScalarMulGF2.Short.Direct
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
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

private theorem count_assoc_chk (a b c : Count) : (a+b)+c = a+(b+c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero_chk (c : Count) : c + Count.zero = c := by cases c; rfl

set_option exponentiation.threshold 600 in
private theorem bound_trunc1 (x y z k : ℕ) (hx : x < 2^254) (hy : y < 2^254)
    (hz : z < 2^254) (hk : k < 2^19) :
    2 * |168696*(z : ℤ) - (168700*(x : ℤ)+(y : ℤ)) - (q : ℤ)*(k : ℤ) + bias| < (rnsLimitTrunc 1 : ℤ) := by
  have hx' : (x : ℤ) < (2^254 : ℤ) := by exact_mod_cast hx
  have hy' : (y : ℤ) < (2^254 : ℤ) := by exact_mod_cast hy
  have hz' : (z : ℤ) < (2^254 : ℤ) := by exact_mod_cast hz
  have hk' : (k : ℤ) < (2^19 : ℤ) := by exact_mod_cast hk
  have hq : (q : ℤ) < (2^254 : ℤ) := by exact_mod_cast q_lt_2_254
  have hzx : 168696 * (z : ℤ) < (2^272 : ℤ) := by
    have h1 : 168696 * (z : ℤ) < 168696 * (2^254 : ℤ) :=
      mul_lt_mul_of_pos_left hz' (by norm_num)
    have h2 : (168696 : ℤ) * (2^254 : ℤ) < 2^272 := by norm_num
    linarith
  have hax : 168700 * (x : ℤ) < (2^272 : ℤ) := by
    have h1 : 168700 * (x : ℤ) < 168700 * (2^254 : ℤ) :=
      mul_lt_mul_of_pos_left hx' (by norm_num)
    have h2 : (168700 : ℤ) * (2^254 : ℤ) < 2^272 := by norm_num
    linarith
  have hqk : (q : ℤ) * (k : ℤ) < (2^273 : ℤ) := by
    have h1 : (q : ℤ) * (k : ℤ) < (2^254 : ℤ) * (2^19 : ℤ) :=
      mul_lt_mul'' hq hk' (by positivity) (by positivity)
    have h2 : ((2^254 : ℤ) * (2^19 : ℤ)) = (2^273 : ℤ) := by norm_num
    linarith
  have hbias : bias < (2^272 : ℤ) := by
    unfold bias
    have hq2 : 168701 * (q : ℤ) < (2^272 : ℤ) := by
      have h1 : 168701 * (q : ℤ) < 168701 * (2^254 : ℤ) :=
        mul_lt_mul_of_pos_left hq (by norm_num)
      have h2 : (168701 : ℤ) * (2^254 : ℤ) < 2^272 := by norm_num
      linarith
    linarith
  have hbias0 : 0 ≤ bias := by unfold bias; positivity
  have hzx0 : 0 ≤ 168696 * (z : ℤ) := by positivity
  have hax0 : 0 ≤ 168700 * (x : ℤ) := by positivity
  have hy0 : 0 ≤ (y : ℤ) := by positivity
  have hqk0 : 0 ≤ (q : ℤ) * (k : ℤ) := by positivity
  set E : ℤ := 168696*(z : ℤ) - (168700*(x : ℤ)+(y : ℤ)) - (q : ℤ)*(k : ℤ) + bias
  have hEhi : 2 * E < (2^276 : ℤ) := by
    have h1 : 2 * (168696 * (z : ℤ)) < 2 * (2^272 : ℤ) := by linarith
    have h2 : 0 ≤ 2 * (168700 * (x : ℤ) + (y : ℤ)) := by positivity
    have h3 : 0 ≤ 2 * ((q : ℤ) * (k : ℤ)) := by positivity
    have h4 : 2 * bias < 2 * (2^272 : ℤ) := by linarith
    dsimp [E]; linarith
  have hElo : -(2^276 : ℤ) < 2 * E := by
    have h1 : 2 * (168700 * (x : ℤ) + (y : ℤ)) < 2 * (2^272 + 2^254 : ℤ) := by
      have hx2 : 168700 * (x : ℤ) < (2^272 : ℤ) := hax
      linarith
    have h2 : 2 * ((q : ℤ) * (k : ℤ)) < 2 * (2^273 : ℤ) := by linarith
    have h3 : 0 ≤ 2 * (168696 * (z : ℤ)) := by positivity
    have h4 : 0 ≤ 2 * bias := by positivity
    dsimp [E]; linarith
  have h2 : 2 * |E| < (2^276 : ℤ) := by
    have h := abs_lt.mpr ⟨hElo, hEhi⟩
    have heq : 2 * |E| = |2 * E| := by rw [abs_mul]; norm_num
    rw [heq]; exact h
  have hL : (2^276 : ℤ) < (rnsLimitTrunc 1 : ℤ) := by
    have h1 : (2^276 : ℤ) < (2^480 : ℤ) := by norm_num
    have h2 : (2^480 : ℤ) < (rnsLimitTrunc 1 : ℤ) := by exact_mod_cast rnsLimitTrunc1_gt_2_480
    linarith
  linarith

def relationRnsFast (xx yy xy : Word 254) (xr yr zr : RnsVal) : Circuit K Unit := do
  let k ← allocWord 19 (quotientOutIR xx yy xy)
  let kr ← toRns (zextWord k 13)
  let wR ← rnsSub zr xr
  let mr ← rnsMulConst 168696 wR
  let f1 ← rnsMul2Fast xr
  let f2 ← rnsMul2Fast f1
  rnsAssertQuadLinZeroP2 (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2, yr] kr q bias

def relationRnsFastCost : Count := ⟨19, 0⟩ + toRnsCost 32 + rnsSubCost + rnsMulConstCost 168696 +
  rnsMul2FastCost + rnsMul2FastCost + rnsAssertQuadLinZeroP2Cost 1 .empty 1 2 q bias

def relationRnsFastElab : ℕ := 19 + toRnsElab 32 + rnsSubElab + rnsMulConstElab 168696 +
  rnsMul2FastElab + rnsMul2FastElab + rnsAssertQuadLinZeroP2Elab 1 .empty 1 2 q bias

def checkCurveReuseRnsCost : Count := ⟨253,254⟩ + ⟨253,254⟩ + curveSqrRnsCost + curveSqrRnsCost + curveMulRnsReuseCost + relationRnsFastCost
def checkCurveReuseRnsElab : ℕ := 2*253 + 2*curveSqrRnsElab + curveMulRnsReuseElab + relationRnsFastElab

theorem relationRnsFast_cost (xx yy xy : Word 254) (xr yr zr : RnsVal) :
    CostIs (relationRnsFast xx yy xy xr yr zr) relationRnsFastCost :=
  costIs_eq (CostIs.bind (allocWord_cost 19 _) fun k =>
  CostIs.bind (toRns_cost (zextWord k 13)) fun kr =>
  CostIs.bind (rnsSub_cost zr xr) fun wR =>
  CostIs.bind (rnsMulConst_cost 168696 wR) fun mr =>
  CostIs.bind (rnsMul2Fast_cost xr) fun f1 =>
  CostIs.bind (rnsMul2Fast_cost f1) fun f2 =>
  costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 1 .empty 1 2 q bias)
    (rnsAssertQuadLinZeroP2_cost (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias) rfl)
  (by simp only [relationRnsFastCost, count_assoc_chk])

theorem relationRnsFast_elab (xx yy xy : Word 254) (xr yr zr : RnsVal) :
    ElabSpec (relationRnsFast xx yy xy xr yr zr) relationRnsFastElab :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 19 _) fun k =>
  ElabSpec.bind (toRns_elab (zextWord k 13)) fun kr =>
  ElabSpec.bind (rnsSub_elab zr xr) fun wR =>
  ElabSpec.bind (rnsMulConst_elab 168696 wR) fun mr =>
  ElabSpec.bind (rnsMul2Fast_elab xr) fun f1 =>
  ElabSpec.bind (rnsMul2Fast_elab f1) fun f2 =>
  ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 1 .empty 1 2 q bias)
    (rnsAssertQuadLinZeroP2_elab (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias) rfl)
  (by simp only [relationRnsFastElab, Nat.add_assoc])

theorem relationRnsFast_checked {aff : Prop} (xx yy xy : Word 254) (xr yr zr : RnsVal)
    (hxr : aff → RnsAffine xr) (hyr : aff → RnsAffine yr) (hzr : aff → RnsAffine zr) :
    Checked aff (relationRnsFast xx yy xy xr yr zr) (fun _ => True) :=
  Checked.bind (allocWord_checked 19 _ (isIR_quotientOutIR xx yy xy)) fun k hk =>
  Checked.bind (toRns_checked (fun h => affine_zextWord (hk h) 13)) fun kr hkr =>
  Checked.bind (rnsSub_checked hzr hxr) fun wR hwR =>
  Checked.bind (rnsMulConst_checked 168696 hwR) fun mr hmr =>
  Checked.bind (rnsMul2Fast_checked hxr) fun f1 hf1 =>
  Checked.bind (rnsMul2Fast_checked hf1) fun f2 hf2 =>
  rnsAssertQuadLinZeroP2_checked (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias (fun _ => trivial)
    (fun h x hx => by simp at hx; subst x; exact hmr h)
    (fun h x hx => by simp at hx; rcases hx with rfl | rfl; exact hf2 h; exact hyr h) hkr

theorem relationRnsFast_safe {m : ℕ} (xx yy xy : Word 254) (xr yr zr : RnsVal)
    (hxx : ReadsW m xx) (hyy : ReadsW m yy) (hxy : ReadsW m xy)
    (hxr : RnsReads m xr) (hyr : RnsReads m yr) (hzr : RnsReads m zr) :
    Safe m (relationRnsFast xx yy xy xr yr zr) (fun _ _ => True) := by
  refine Safe.bind (allocWord_safe (quotientOutIR xx yy xy) (fun _ hk _ _ hag => eval_quotientOutIR_congr xx yy xy
    (fun i hi => (hxx i hi).mono hk _ _ hag) (fun i hi => (hyy i hi).mono hk _ _ hag)
    (fun i hi => (hxy i hi).mono hk _ _ hag))) fun m1 h1 k hk => ?_
  refine Safe.bind (toRns_safe (reads_zextWord hk 13)) fun m2 h2 kr hkr => ?_
  have hxr2 := rnsReads_mono (le_trans h1 h2) hxr
  have hzr2 := rnsReads_mono (le_trans h1 h2) hzr
  refine Safe.bind (rnsSub_safe hzr2 hxr2) fun m3 h3 wR hwR => ?_
  refine Safe.bind (rnsMulConst_safe 168696 hwR) fun m4 h4 mr hmr => ?_
  refine Safe.bind (rnsMul2Fast_safe (rnsReads_mono (le_trans h3 h4) hxr2)) fun m5 h5 f1 hf1 => ?_
  refine Safe.bind (rnsMul2Fast_safe hf1) fun m6 h6 f2 hf2 => ?_
  have h26 : m2 ≤ m6 := le_trans h3 (le_trans h4 (le_trans h5 h6))
  have h46 : m4 ≤ m6 := le_trans h5 h6
  have h56 : m5 ≤ m6 := h6
  exact rnsAssertQuadLinZeroP2_safe (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias trivial
    (fun x hx => by simp at hx; subst x; exact rnsReads_mono h46 hmr)
    (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hf2; exact rnsReads_mono h26 (rnsReads_mono (le_trans h1 h2) hyr))
    (rnsReads_mono h26 hkr)

theorem relationRnsFast_sound (env : Environment K) (xx yy xy : Word 254) (xr yr zr : RnsVal)
    (hxr : RnsRepresents env xr (wordVal env xx))
    (hyr : RnsRepresents env yr (wordVal env yy))
    (hzr : RnsRepresents env zr (wordVal env xy)) :
    soundJudge env (relationRnsFast xx yy xy xr yr zr) (fun _ =>
      (168700 : Fq) * (wordVal env xx : Fq) + (wordVal env yy : Fq) =
      1 + (168696 : Fq) * (wordVal env xy : Fq)) := by
  unfold relationRnsFast
  refine soundJudge.bind (allocWord_sound env 19 _) fun k _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) (zextWord k 13)) fun kr hkr => ?_
  have hkr' : RnsRepresents env kr (wordVal env k : ℤ) := by
    simpa only [wordVal_zextWord] using hkr
  refine soundJudge.bind (rnsSub_sound env hzr hxr) fun wR hwR => ?_
  refine soundJudge.bind (rnsMulConst_sound env 168696 hwR) fun mr hmr => ?_
  refine soundJudge.bind (rnsMul2Fast_sound env hxr) fun f1 hf1 => ?_
  refine soundJudge.bind (rnsMul2Fast_sound env hf1) fun f2 hf2 => ?_
  have habs : 2 * |(0 : ℤ) + ([168696 * ((wordVal env xy : ℤ) - wordVal env xx)] : List ℤ).sum -
      ([2 * (2 * (wordVal env xx : ℤ)), (wordVal env yy : ℤ)] : List ℤ).sum -
      (q : ℤ) * (wordVal env k : ℤ) + bias| < (rnsLimitTrunc 1 : ℤ) := by
    have heq : (0 : ℤ) + ([168696 * ((wordVal env xy : ℤ) - wordVal env xx)] : List ℤ).sum -
        ([2 * (2 * (wordVal env xx : ℤ)), (wordVal env yy : ℤ)] : List ℤ).sum -
        (q : ℤ) * (wordVal env k : ℤ) + bias =
        168696 * (wordVal env xy : ℤ) -
          (168700 * (wordVal env xx : ℤ) + (wordVal env yy : ℤ)) -
          (q : ℤ) * (wordVal env k : ℤ) + bias := by
      rw [List.sum_cons, List.sum_nil, List.sum_cons, List.sum_cons, List.sum_nil]
      ring
    exact lt_of_eq_of_lt (congrArg (fun z : ℤ => 2 * |z|) heq)
      (bound_trunc1 (wordVal env xx) (wordVal env yy) (wordVal env xy) (wordVal env k)
        (wordVal_lt env xx) (wordVal_lt env yy) (wordVal_lt env xy) (wordVal_lt env k))
  refine soundJudge.weaken (rnsAssertQuadLinZeroP2_sound env (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias
    0 (wordVal env k) [168696 * ((wordVal env xy : ℤ) - wordVal env xx)]
    [2 * (2 * (wordVal env xx : ℤ)), (wordVal env yy : ℤ)] rfl
    (List.Forall₂.cons hmr List.Forall₂.nil)
    (List.Forall₂.cons hf2 (List.Forall₂.cons hyr List.Forall₂.nil)) hkr' habs) fun _ h => ?_
  have h' : (168696 : ℤ) * (wordVal env xy : ℤ) -
      (168700 * (wordVal env xx : ℤ) + (wordVal env yy : ℤ)) -
      (q : ℤ) * (wordVal env k : ℤ) + bias = 0 := by
    rw [List.sum_cons, List.sum_nil, List.sum_cons, List.sum_cons, List.sum_nil] at h
    linarith only [h]
  simp only [bias] at h'
  have hf := congrArg (fun z : ℤ => (z : Fq)) h'
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, zero_mul, add_zero, sub_zero] at hf
  linear_combination -hf

theorem relationRnsFast_complete (env : ProverEnvironment K) (xx yy xy : Word 254) (xr yr zr : RnsVal)
    (hx : wordVal env.toEnvironment xx < q) (hy : wordVal env.toEnvironment yy < q)
    (hz : wordVal env.toEnvironment xy < q)
    (hxr : RnsRepresents env.toEnvironment xr (wordVal env.toEnvironment xx))
    (hyr : RnsRepresents env.toEnvironment yr (wordVal env.toEnvironment yy))
    (hzr : RnsRepresents env.toEnvironment zr (wordVal env.toEnvironment xy))
    (he : (168700 : Fq) * (wordVal env.toEnvironment xx : Fq) + (wordVal env.toEnvironment yy : Fq) =
      1 + (168696 : Fq) * (wordVal env.toEnvironment xy : Fq)) :
    completeJudge env (relationRnsFast xx yy xy xr yr zr) (fun _ => True) := by
  unfold relationRnsFast
  have hspec := quotientRaw_spec hx hy hz
  have heval : (quotientOutIR xx yy xy).eval env = bits19Value
    (quotientRaw (wordVal env.toEnvironment xx) (wordVal env.toEnvironment yy) (wordVal env.toEnvironment xy)).2 := by
    rw [eval_quotientOutIR]
    simp only [quotientOutValue, quotientRaw]
  rcases hraw : quotientRaw (wordVal env.toEnvironment xx) (wordVal env.toEnvironment yy) (wordVal env.toEnvironment xy) with ⟨r,k⟩
  rw [hraw] at hspec heval
  dsimp only at hspec heval
  have hk19 : k < 2 ^ 19 := by
    have h := quotientRaw_quotient_lt19 hx hy hz
    rw [hraw] at h
    exact h
  have hr : r = 0 := by
    have hf := congrArg (fun n : ℕ => (n : Fq)) hspec.2.2
    push_cast at hf
    have hqF : (q : Fq) = 0 := ZMod.natCast_self q
    change (168696 : Fq) * (wordVal env.toEnvironment xy : Fq) + (168701*(q : Fq)+1) =
      (k : Fq)*(q : Fq)+(r : Fq)+(168700*(wordVal env.toEnvironment xx : Fq)+(wordVal env.toEnvironment yy : Fq)) at hf
    rw [hqF] at hf
    simp only [mul_zero, zero_mul, add_zero] at hf
    have hrF : (r : Fq) = 0 := by linear_combination -(hf + he)
    have hv := congrArg ZMod.val hrF
    simpa [ZMod.val_natCast_of_lt hspec.1] using hv
  refine completeJudge.bind (allocWord_complete env 19 _) fun kw hkw => ?_
  have hkw_eq : wordVal env.toEnvironment kw = k := by
    unfold wordVal
    rw [hkw, heval, bits19Value_nat env.toEnvironment]
    exact Nat.mod_eq_of_lt hk19
  have hnat : 168696 * wordVal env.toEnvironment xy + (168701*q+1) =
      wordVal env.toEnvironment kw * q + (168700 * wordVal env.toEnvironment xx + wordVal env.toEnvironment yy) := by
    rw [hkw_eq]; omega
  have hzold : (168696 : ℤ) * (wordVal env.toEnvironment xy : ℤ) -
      (168700 * (wordVal env.toEnvironment xx : ℤ) + (wordVal env.toEnvironment yy : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment kw : ℤ) + bias = 0 := by
    have h := hnat
    zify at h
    unfold bias Specs.BabyJubJub.q
    simp only [Nat.cast_ofNat]
    linarith only [h]
  have hz : (168696 : ℤ) * ((wordVal env.toEnvironment xy : ℤ) - wordVal env.toEnvironment xx) -
      (4 * (wordVal env.toEnvironment xx : ℤ) + (wordVal env.toEnvironment yy : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment kw : ℤ) + bias = 0 := by
    linarith only [hzold]
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) (zextWord kw 13)) fun kr hkr => ?_
  have hkr' : RnsRepresents env.toEnvironment kr (wordVal env.toEnvironment kw : ℤ) := by
    simpa only [wordVal_zextWord] using hkr
  refine completeJudge.bind (rnsSub_complete env hzr hxr) fun wR hwR => ?_
  refine completeJudge.bind (rnsMulConst_complete env 168696 hwR) fun mr hmr => ?_
  refine completeJudge.bind (rnsMul2Fast_complete env hxr) fun f1 hf1 => ?_
  refine completeJudge.bind (rnsMul2Fast_complete env hf1) fun f2 hf2 => ?_
  exact rnsAssertQuadLinZeroP2_complete env (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias 0
    (wordVal env.toEnvironment kw) [168696 * ((wordVal env.toEnvironment xy : ℤ) - wordVal env.toEnvironment xx)]
    [2 * (2 * (wordVal env.toEnvironment xx : ℤ)), (wordVal env.toEnvironment yy : ℤ)] rfl
    (List.Forall₂.cons hmr List.Forall₂.nil)
    (List.Forall₂.cons hf2 (List.Forall₂.cons hyr List.Forall₂.nil)) hkr' (by
      rw [List.sum_cons, List.sum_nil, List.sum_cons, List.sum_cons, List.sum_nil]
      linarith only [hz])

/-- Curve check that also exposes the RNS representations of its two inputs. -/
def checkCurveReuseRns (x y : Word 254) : Circuit K (RnsVal × RnsVal) := do
  assertLtQ x
  assertLtQ y
  let (xx, xxR, xR) ← curveSqrRnsIn x
  let (yy, yyR, yR) ← curveSqrRnsIn y
  let (xy, xyR) ← curveMulRnsReuse xx yy xxR yyR
  relationRnsFast xx yy xy xxR yyR xyR
  pure (xR, yR)

theorem checkCurveReuseRns_cost (x y : Word 254) :
    CostIs (checkCurveReuseRns x y) checkCurveReuseRnsCost :=
  costIs_eq (CostIs.bind (assertLtQ_cost x) fun _ =>
  CostIs.bind (assertLtQ_cost y) fun _ =>
  CostIs.bind (curveSqrRnsIn_cost x) fun xx =>
  CostIs.bind (curveSqrRnsIn_cost y) fun yy =>
  CostIs.bind (curveMulRnsReuse_cost xx.1 yy.1 xx.2.1 yy.2.1) fun xy =>
  CostIs.bind (relationRnsFast_cost xx.1 yy.1 xy.1 xx.2.1 yy.2.1 xy.2) fun _ =>
  CostIs.pure _)
  (by simp only [checkCurveReuseRnsCost, count_assoc_chk, count_add_zero_chk])

theorem checkCurveReuseRns_elab (x y : Word 254) :
    ElabSpec (checkCurveReuseRns x y) checkCurveReuseRnsElab :=
  ElabSpec.eq (ElabSpec.bind (assertLtQ_elab x) fun _ =>
  ElabSpec.bind (assertLtQ_elab y) fun _ =>
  ElabSpec.bind (curveSqrRnsIn_elab x) fun xx =>
  ElabSpec.bind (curveSqrRnsIn_elab y) fun yy =>
  ElabSpec.bind (curveMulRnsReuse_elab xx.1 yy.1 xx.2.1 yy.2.1) fun xy =>
  ElabSpec.bind (relationRnsFast_elab xx.1 yy.1 xy.1 xx.2.1 yy.2.1 xy.2) fun _ =>
  ElabSpec.pure _)
  (by simp only [checkCurveReuseRnsElab]; omega)

theorem checkCurveReuseRns_checked {aff : Prop} (x y : Word 254)
    (hx : aff → GF2Core.AffineW x) (hy : aff → GF2Core.AffineW y) :
    Checked aff (checkCurveReuseRns x y) (fun r => RnsAffine r.1 ∧ RnsAffine r.2) :=
  Checked.bind (assertLtQ_checked x hx) fun _ _ =>
  Checked.bind (assertLtQ_checked y hy) fun _ _ =>
  Checked.bind (curveSqrRnsIn_checked x hx) fun xx hxx =>
  Checked.bind (curveSqrRnsIn_checked y hy) fun yy hyy =>
  Checked.bind (curveMulRnsReuse_checked xx.1 yy.1 xx.2.1 yy.2.1
    (fun h => (hxx h).1) (fun h => (hyy h).1) (fun h => (hxx h).2.1) (fun h => (hyy h).2.1)) fun xy hxy =>
  Checked.bind (relationRnsFast_checked xx.1 yy.1 xy.1 xx.2.1 yy.2.1 xy.2
    (fun h => (hxx h).2.1) (fun h => (hyy h).2.1) (fun h => (hxy h).2)) fun _ _ =>
  Checked.pure _ fun h => ⟨(hxx h).2.2, (hyy h).2.2⟩

theorem checkCurveReuseRns_safe {m : ℕ} (x y : Word 254) (hx : ReadsW m x) (hy : ReadsW m y) :
    Safe m (checkCurveReuseRns x y) (fun k r => RnsReads k r.1 ∧ RnsReads k r.2) := by
  refine Safe.bind (assertLtQ_safe x hx) fun m1 h1 _ _ => ?_
  have hx1 := readsW_mono hx h1; have hy1 := readsW_mono hy h1
  refine Safe.bind (assertLtQ_safe y hy1) fun m2 h2 _ _ => ?_
  have hx2 := readsW_mono hx1 h2; have hy2 := readsW_mono hy1 h2
  refine Safe.bind (curveSqrRnsIn_safe x hx2) fun m3 h3 xx hxx => ?_
  have hy3 := readsW_mono hy2 h3
  refine Safe.bind (curveSqrRnsIn_safe y hy3) fun m4 h4 yy hyy => ?_
  have hxx4 := readsW_mono hxx.1 h4; have hxxR4 := rnsReads_mono h4 hxx.2.1
  have hyy4 := hyy.1; have hyyR4 := hyy.2.1
  refine Safe.bind (curveMulRnsReuse_safe xx.1 yy.1 xx.2.1 yy.2.1 hxx4 hyy4 hxxR4 hyyR4) fun m5 h5 xy hxy => ?_
  refine Safe.bind (relationRnsFast_safe xx.1 yy.1 xy.1 xx.2.1 yy.2.1 xy.2
    (readsW_mono hxx4 h5) (readsW_mono hyy4 h5) hxy.1
    (rnsReads_mono h5 hxxR4) (rnsReads_mono h5 hyyR4) hxy.2) fun m6 h6 _ _ => ?_
  exact Safe.pure _ fun _ h7 =>
    ⟨rnsReads_mono (le_trans h4 (le_trans h5 (le_trans h6 h7))) hxx.2.2,
     rnsReads_mono (le_trans h5 (le_trans h6 h7)) hyy.2.2⟩

theorem checkCurveReuseRns_sound (env : Environment K) (x y : Word 254) :
    soundJudge env (checkCurveReuseRns x y) (fun r =>
      CurveValid env x y ∧
      RnsRepresents env r.1 (wordVal env x) ∧
      RnsRepresents env r.2 (wordVal env y)) :=
  soundJudge.bind (assertLtQ_sound env x) fun _ hx =>
  soundJudge.bind (assertLtQ_sound env y) fun _ hy =>
  soundJudge.bind (curveSqrRnsIn_sound env x hx) fun xx hxx =>
  soundJudge.bind (curveSqrRnsIn_sound env y hy) fun yy hyy =>
  soundJudge.bind (curveMulRnsReuse_sound env xx.1 yy.1 xx.2.1 yy.2.1 hxx.2.1 hyy.2.1) fun xy hxy =>
  soundJudge.bind (relationRnsFast_sound env xx.1 yy.1 xy.1 xx.2.1 yy.2.1 xy.2 hxx.2.1 hyy.2.1 hxy.2) fun _ he =>
  soundJudge.pure (xx.2.2, yy.2.2) (by
    refine ⟨⟨hx, hy, ?_⟩, hxx.2.2, hyy.2.2⟩
    rw [hxy.1, hxx.1, hyy.1] at he
    unfold OnCurve Specs.BabyJubJub.a Specs.BabyJubJub.d
    dsimp
    simpa only [pow_two, mul_assoc, Nat.cast_one] using he)

theorem checkCurveReuseRns_complete (env : ProverEnvironment K) (x y : Word 254)
    (h : CurveValid env.toEnvironment x y) :
    completeJudge env (checkCurveReuseRns x y) (fun r =>
      RnsRepresents env.toEnvironment r.1 (wordVal env.toEnvironment x) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment y)) :=
  completeJudge.bind (assertLtQ_complete env x h.1) fun _ _ =>
  completeJudge.bind (assertLtQ_complete env y h.2.1) fun _ _ =>
  completeJudge.bind (curveSqrRnsIn_complete env x h.1) fun xx hxx =>
  completeJudge.bind (curveSqrRnsIn_complete env y h.2.1) fun yy hyy =>
  completeJudge.bind (curveMulRnsReuse_complete env xx.1 yy.1 xx.2.1 yy.2.1 hxx.1 hyy.1 hxx.2.2.1 hyy.2.2.1) fun xy hxy => by
    refine completeJudge.bind (relationRnsFast_complete env xx.1 yy.1 xy.1 xx.2.1 yy.2.1 xy.2
      hxx.1 hyy.1 hxy.1 hxx.2.2.1 hyy.2.2.1 hxy.2.2 (by
        rw [hxy.2.1, hxx.2.1, hyy.2.1]
        have he := h.2.2
        unfold OnCurve Specs.BabyJubJub.a Specs.BabyJubJub.d at he
        dsimp at he
        simpa only [pow_two, mul_assoc, Nat.cast_one] using he)) fun _ _ => ?_
    refine completeJudge.pure _ ⟨hxx.2.2.2, hyy.2.2.2⟩

end Solution.BabyJubJubScalarMulGF2.Short.Direct
