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
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortCurveDirectIR
import Solution.BabyJubJubScalarMulGF2.WitgenNat
namespace Solution.BabyJubJubScalarMulGF2.Short.Direct
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra

def bias : ℤ := 168701 * (q : ℤ) + 1

def relation (xx yy xy : Word 254) : Circuit K Unit := do
  let k ← allocWord 19 (quotientOutIR xx yy xy)
  let xr ← toRns xx
  let yr ← toRns yy
  let zr ← toRns xy
  let kr ← toRns (zextWord k 13)
  let ar ← rnsMulConst 168700 xr
  let dr ← rnsMulConst 168696 zr
  rnsAssertQuadLinZero .empty [dr] [ar, yr] kr q bias

def relationCost : Count := ⟨19, 0⟩ + toRnsCost 254 + toRnsCost 254 + toRnsCost 254 + toRnsCost 32 + rnsMulConstCost 168700 + rnsMulConstCost 168696 + rnsAssertQuadLinZeroCost .empty 1 2 q bias

def relationElab : ℕ := 19 + toRnsElab 254 + toRnsElab 254 + toRnsElab 254 + toRnsElab 32 + rnsMulConstElab 168700 + rnsMulConstElab 168696 + rnsAssertQuadLinZeroElab .empty 1 2 q bias

private theorem count_assoc (a b c : Count) : (a+b)+c = a+(b+c) := by cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

theorem relation_cost (xx yy xy : Word 254) : CostIs (relation xx yy xy) relationCost :=
  costIs_eq (CostIs.bind (allocWord_cost 19 _) fun k =>
  CostIs.bind (toRns_cost xx) fun xr =>
  CostIs.bind (toRns_cost yy) fun yr =>
  CostIs.bind (toRns_cost xy) fun zr =>
  CostIs.bind (toRns_cost (zextWord k 13)) fun kr =>
  CostIs.bind (rnsMulConst_cost 168700 xr) fun ar =>
  CostIs.bind (rnsMulConst_cost 168696 zr) fun dr =>
  costIs_eq (c₂ := rnsAssertQuadLinZeroCost .empty 1 2 q bias)
    (rnsAssertQuadLinZero_cost .empty [dr] [ar,yr] kr q bias) rfl)
  (by simp only [relationCost, count_assoc])

theorem relation_elab (xx yy xy : Word 254) : ElabSpec (relation xx yy xy) relationElab :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 19 _) fun k =>
  ElabSpec.bind (toRns_elab xx) fun xr =>
  ElabSpec.bind (toRns_elab yy) fun yr =>
  ElabSpec.bind (toRns_elab xy) fun zr =>
  ElabSpec.bind (toRns_elab (zextWord k 13)) fun kr =>
  ElabSpec.bind (rnsMulConst_elab 168700 xr) fun ar =>
  ElabSpec.bind (rnsMulConst_elab 168696 zr) fun dr =>
  ElabSpec.eq (l₂ := rnsAssertQuadLinZeroElab .empty 1 2 q bias)
    (rnsAssertQuadLinZero_elab .empty [dr] [ar,yr] kr q bias) rfl)
  (by simp only [relationElab, Nat.add_assoc])

theorem relation_checked {aff : Prop} (xx yy xy : Word 254)
    (hx : aff → GF2Core.AffineW xx) (hy : aff → GF2Core.AffineW yy) (hz : aff → GF2Core.AffineW xy) :
    Checked aff (relation xx yy xy) (fun _ => True) :=
  Checked.bind (allocWord_checked 19 _ (isIR_quotientOutIR xx yy xy)) fun k hk =>
  Checked.bind (toRns_checked hx) fun xr hxr =>
  Checked.bind (toRns_checked hy) fun yr hyr =>
  Checked.bind (toRns_checked hz) fun zr hzr =>
  Checked.bind (toRns_checked (fun h => affine_zextWord (hk h) 13)) fun kr hkr =>
  Checked.bind (rnsMulConst_checked 168700 hxr) fun ar har =>
  Checked.bind (rnsMulConst_checked 168696 hzr) fun dr hdr =>
  rnsAssertQuadLinZero_checked .empty [dr] [ar,yr] kr q bias (fun _ => trivial)
    (fun h x hx => by simp at hx; subst x; exact hdr h)
    (fun h x hx => by simp at hx; rcases hx with rfl | rfl; exact har h; exact hyr h) hkr

theorem relation_safe {m : ℕ} (xx yy xy : Word 254)
    (hx : ReadsW m xx) (hy : ReadsW m yy) (hz : ReadsW m xy) :
    Safe m (relation xx yy xy) (fun _ _ => True) := by
  refine Safe.bind (allocWord_safe (quotientOutIR xx yy xy) (fun _ hk _ _ hag => eval_quotientOutIR_congr xx yy xy
    (fun i hi => (hx i hi).mono hk _ _ hag) (fun i hi => (hy i hi).mono hk _ _ hag)
    (fun i hi => (hz i hi).mono hk _ _ hag))) fun m1 h1 k hk => ?_
  refine Safe.bind (toRns_safe (readsW_mono hx h1)) fun m2 h2 xr hxr => ?_
  refine Safe.bind (toRns_safe (readsW_mono hy (le_trans h1 h2))) fun m3 h3 yr hyr => ?_
  refine Safe.bind (toRns_safe (readsW_mono hz (le_trans h1 (le_trans h2 h3)))) fun m4 h4 zr hzr => ?_
  refine Safe.bind (toRns_safe (reads_zextWord (readsW_mono hk (le_trans h2 (le_trans h3 h4))) 13)) fun m5 h5 kr hkr => ?_
  refine Safe.bind (rnsMulConst_safe 168700 (rnsReads_mono (le_trans h3 (le_trans h4 h5)) hxr)) fun m6 h6 ar har => ?_
  refine Safe.bind (rnsMulConst_safe 168696 (rnsReads_mono (le_trans h5 h6) hzr)) fun m7 h7 dr hdr => ?_
  exact rnsAssertQuadLinZero_safe .empty [dr] [ar,yr] kr q bias trivial
    (fun x hx => by simp at hx; subst x; exact hdr)
    (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact rnsReads_mono h7 har; exact rnsReads_mono (le_trans h4 (le_trans h5 (le_trans h6 h7))) hyr)
    (rnsReads_mono (le_trans h6 h7) hkr)


private theorem bound_linear {x y z kq qv A B L : ℤ}
    (hx : x < A) (hy : y < A) (hz : z < A) (hq : qv < A)
    (hkq : kq < 2*B) (hsmall : 168701*A+1 < B) (hl : 8*B < L)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hq0 : 0 ≤ qv) (hk0 : 0 ≤ kq) (hb : 0 < B) :
    2 * |168696*z - (168700*x+y) - kq + (168701*qv+1)| < L := by
  have habs : |168696*z - (168700*x+y) - kq + (168701*qv+1)| < 4*B := by
    rw [abs_lt]; constructor <;> linarith
  linarith

private theorem bound (x y z k : ℕ) (hx : x < 2^254) (hy : y < 2^254)
    (hz : z < 2^254) (hk : k < 2^255) :
    2 * |168696*(z : ℤ) - (168700*(x : ℤ)+(y : ℤ)) - (q : ℤ)*(k : ℤ) + bias| < (rnsLimit : ℤ) := by
  have hx' : (x : ℤ) < 2^254 := by exact_mod_cast hx
  have hy' : (y : ℤ) < 2^254 := by exact_mod_cast hy
  have hz' : (z : ℤ) < 2^254 := by exact_mod_cast hz
  have hk' : (k : ℤ) < 2^255 := by exact_mod_cast hk
  have hq : (q : ℤ) < 2^254 := by exact_mod_cast q_lt_2_254
  have hqk : (q : ℤ)*(k : ℤ) < 2*(2^508 : ℤ) := by
    calc (q : ℤ)*(k : ℤ) ≤ (q : ℤ)*(2^255 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hk') (by positivity)
      _ < (2^254 : ℤ)*(2^255 : ℤ) := mul_lt_mul_of_pos_right hq (by positivity)
      _ = 2*(2^508 : ℤ) := by rw [← pow_add, show 254+255=508+1 by decide, pow_succ, mul_comm]
  have hl : (8*2^508 : ℤ) < (rnsLimit : ℤ) := by
    have hgt := rnsLimit_gt
    have hpos : (0 : ℤ) < 2 ^ 508 := by positivity
    have h78 : (8 : ℤ) * 2 ^ 508 < 13 * 2 ^ 508 := mul_lt_mul_of_pos_right (by norm_num) hpos
    have h13 : (13 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ) := by exact_mod_cast rnsLimit_gt
    exact lt_trans h78 h13
  have hsmall : 168701*(2^254 : ℤ)+1 < (2^508 : ℤ) := by norm_num1 <;> decide
  exact bound_linear hx' hy' hz' hq hqk hsmall hl (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)


theorem relation_sound (env : Environment K) (xx yy xy : Word 254) :
    soundJudge env (relation xx yy xy) (fun _ =>
      (168700 : Fq) * (wordVal env xx : Fq) + (wordVal env yy : Fq) =
      1 + (168696 : Fq) * (wordVal env xy : Fq)) := by
  unfold relation
  refine soundJudge.bind (allocWord_sound env 19 _) fun k _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) xx) fun xr hxr => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) yy) fun yr hyr => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) xy) fun zr hzr => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) (zextWord k 13)) fun kr hkr => ?_
  have hkr' : RnsRepresents env kr (wordVal env k : ℤ) := by
    simpa only [wordVal_zextWord] using hkr
  refine soundJudge.bind (rnsMulConst_sound env 168700 hxr) fun ar har => ?_
  refine soundJudge.bind (rnsMulConst_sound env 168696 hzr) fun dr hdr => ?_
  have habs : 2 * |(0 : ℤ) + ([168696 * (wordVal env xy : ℤ)] : List ℤ).sum -
      ([168700 * (wordVal env xx : ℤ), (wordVal env yy : ℤ)] : List ℤ).sum -
      (q : ℤ) * (wordVal env k : ℤ) + bias| < (rnsLimit : ℤ) := by
    simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]
    exact bound _ _ _ _ (wordVal_lt env xx) (wordVal_lt env yy) (wordVal_lt env xy)
      (lt_trans (wordVal_lt env k) (by norm_num : 2 ^ 19 < 2 ^ 255))
  refine soundJudge.weaken (rnsAssertQuadLinZero_sound env .empty [dr] [ar,yr] kr q bias
    0 (wordVal env k) [168696 * (wordVal env xy : ℤ)]
    [168700 * (wordVal env xx : ℤ), (wordVal env yy : ℤ)] rfl
    (List.Forall₂.cons hdr List.Forall₂.nil)
    (List.Forall₂.cons har (List.Forall₂.cons hyr List.Forall₂.nil)) hkr' habs) fun _ h => ?_
  simp only [List.sum_cons, List.sum_nil, add_zero, zero_add, bias] at h
  have hf := congrArg (fun z : ℤ => (z : Fq)) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, zero_mul, add_zero, sub_zero] at hf
  linear_combination -hf


theorem relation_complete (env : ProverEnvironment K) (xx yy xy : Word 254)
    (hx : wordVal env.toEnvironment xx < q) (hy : wordVal env.toEnvironment yy < q)
    (hz : wordVal env.toEnvironment xy < q)
    (he : (168700 : Fq) * (wordVal env.toEnvironment xx : Fq) + (wordVal env.toEnvironment yy : Fq) =
      1 + (168696 : Fq) * (wordVal env.toEnvironment xy : Fq)) :
    completeJudge env (relation xx yy xy) (fun _ => True) := by
  unfold relation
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
  have hz : (168696 : ℤ) * (wordVal env.toEnvironment xy : ℤ) -
      (168700 * (wordVal env.toEnvironment xx : ℤ) + (wordVal env.toEnvironment yy : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment kw : ℤ) + bias = 0 := by
    have h := hnat
    zify at h
    unfold bias Specs.BabyJubJub.q
    simp only [Nat.cast_ofNat]
    linarith only [h]
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) xx) fun xr hxr => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) yy) fun yr hyr => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) xy) fun zr hzr => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) (zextWord kw 13)) fun kr hkr => ?_
  have hkr' : RnsRepresents env.toEnvironment kr (wordVal env.toEnvironment kw : ℤ) := by
    simpa only [wordVal_zextWord] using hkr
  refine completeJudge.bind (rnsMulConst_complete env 168700 hxr) fun ar har => ?_
  refine completeJudge.bind (rnsMulConst_complete env 168696 hzr) fun dr hdr => ?_
  exact rnsAssertQuadLinZero_complete env .empty [dr] [ar,yr] kr q bias 0
    (wordVal env.toEnvironment kw) [168696 * (wordVal env.toEnvironment xy : ℤ)]
    [168700 * (wordVal env.toEnvironment xx : ℤ), (wordVal env.toEnvironment yy : ℤ)] rfl
    (List.Forall₂.cons hdr List.Forall₂.nil)
    (List.Forall₂.cons har (List.Forall₂.cons hyr List.Forall₂.nil)) hkr' (by
      simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]; exact hz)


/-! ## RNS-input variant of the curve relation -/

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

def relationRns (xx yy xy : Word 254) (xr yr zr : RnsVal) : Circuit K Unit := do
  let k ← allocWord 19 (quotientOutIR xx yy xy)
  let kr ← toRns (zextWord k 13)
  let wR ← rnsSub zr xr
  let mr ← rnsMulConst 168696 wR
  let f1 ← rnsMul2 xr
  let f2 ← rnsMul2 f1
  rnsAssertQuadLinZeroP2 (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2, yr] kr q bias

def relationRnsCost : Count := ⟨19, 0⟩ + toRnsCost 32 + rnsSubCost + rnsMulConstCost 168696 +
  rnsMul2Cost + rnsMul2Cost + rnsAssertQuadLinZeroP2Cost 1 .empty 1 2 q bias

def relationRnsElab : ℕ := 19 + toRnsElab 32 + rnsSubElab + rnsMulConstElab 168696 +
  rnsMul2Elab + rnsMul2Elab + rnsAssertQuadLinZeroP2Elab 1 .empty 1 2 q bias

theorem relationRns_cost (xx yy xy : Word 254) (xr yr zr : RnsVal) :
    CostIs (relationRns xx yy xy xr yr zr) relationRnsCost :=
  costIs_eq (CostIs.bind (allocWord_cost 19 _) fun k =>
  CostIs.bind (toRns_cost (zextWord k 13)) fun kr =>
  CostIs.bind (rnsSub_cost zr xr) fun wR =>
  CostIs.bind (rnsMulConst_cost 168696 wR) fun mr =>
  CostIs.bind (rnsMul2_cost xr) fun f1 =>
  CostIs.bind (rnsMul2_cost f1) fun f2 =>
  costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 1 .empty 1 2 q bias)
    (rnsAssertQuadLinZeroP2_cost (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias) rfl)
  (by simp only [relationRnsCost, count_assoc])

theorem relationRns_elab (xx yy xy : Word 254) (xr yr zr : RnsVal) :
    ElabSpec (relationRns xx yy xy xr yr zr) relationRnsElab :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 19 _) fun k =>
  ElabSpec.bind (toRns_elab (zextWord k 13)) fun kr =>
  ElabSpec.bind (rnsSub_elab zr xr) fun wR =>
  ElabSpec.bind (rnsMulConst_elab 168696 wR) fun mr =>
  ElabSpec.bind (rnsMul2_elab xr) fun f1 =>
  ElabSpec.bind (rnsMul2_elab f1) fun f2 =>
  ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 1 .empty 1 2 q bias)
    (rnsAssertQuadLinZeroP2_elab (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias) rfl)
  (by simp only [relationRnsElab, Nat.add_assoc])

theorem relationRns_checked {aff : Prop} (xx yy xy : Word 254) (xr yr zr : RnsVal)
    (hxr : aff → RnsAffine xr) (hyr : aff → RnsAffine yr) (hzr : aff → RnsAffine zr) :
    Checked aff (relationRns xx yy xy xr yr zr) (fun _ => True) :=
  Checked.bind (allocWord_checked 19 _ (isIR_quotientOutIR xx yy xy)) fun k hk =>
  Checked.bind (toRns_checked (fun h => affine_zextWord (hk h) 13)) fun kr hkr =>
  Checked.bind (rnsSub_checked hzr hxr) fun wR hwR =>
  Checked.bind (rnsMulConst_checked 168696 hwR) fun mr hmr =>
  Checked.bind (rnsMul2_checked hxr) fun f1 hf1 =>
  Checked.bind (rnsMul2_checked hf1) fun f2 hf2 =>
  rnsAssertQuadLinZeroP2_checked (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias (fun _ => trivial)
    (fun h x hx => by simp at hx; subst x; exact hmr h)
    (fun h x hx => by simp at hx; rcases hx with rfl | rfl; exact hf2 h; exact hyr h) hkr

theorem relationRns_safe {m : ℕ} (xx yy xy : Word 254) (xr yr zr : RnsVal)
    (hxx : ReadsW m xx) (hyy : ReadsW m yy) (hxy : ReadsW m xy)
    (hxr : RnsReads m xr) (hyr : RnsReads m yr) (hzr : RnsReads m zr) :
    Safe m (relationRns xx yy xy xr yr zr) (fun _ _ => True) := by
  refine Safe.bind (allocWord_safe (quotientOutIR xx yy xy) (fun _ hk _ _ hag => eval_quotientOutIR_congr xx yy xy
    (fun i hi => (hxx i hi).mono hk _ _ hag) (fun i hi => (hyy i hi).mono hk _ _ hag)
    (fun i hi => (hxy i hi).mono hk _ _ hag))) fun m1 h1 k hk => ?_
  refine Safe.bind (toRns_safe (reads_zextWord hk 13)) fun m2 h2 kr hkr => ?_
  have hxr2 := rnsReads_mono (le_trans h1 h2) hxr
  have hzr2 := rnsReads_mono (le_trans h1 h2) hzr
  refine Safe.bind (rnsSub_safe hzr2 hxr2) fun m3 h3 wR hwR => ?_
  refine Safe.bind (rnsMulConst_safe 168696 hwR) fun m4 h4 mr hmr => ?_
  refine Safe.bind (rnsMul2_safe (rnsReads_mono (le_trans h3 h4) hxr2)) fun m5 h5 f1 hf1 => ?_
  refine Safe.bind (rnsMul2_safe hf1) fun m6 h6 f2 hf2 => ?_
  have h26 : m2 ≤ m6 := le_trans h3 (le_trans h4 (le_trans h5 h6))
  have h46 : m4 ≤ m6 := le_trans h5 h6
  have h56 : m5 ≤ m6 := h6
  exact rnsAssertQuadLinZeroP2_safe (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias trivial
    (fun x hx => by simp at hx; subst x; exact rnsReads_mono h46 hmr)
    (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hf2; exact rnsReads_mono h26 (rnsReads_mono (le_trans h1 h2) hyr))
    (rnsReads_mono h26 hkr)

theorem relationRns_sound (env : Environment K) (xx yy xy : Word 254) (xr yr zr : RnsVal)
    (hxr : RnsRepresents env xr (wordVal env xx))
    (hyr : RnsRepresents env yr (wordVal env yy))
    (hzr : RnsRepresents env zr (wordVal env xy)) :
    soundJudge env (relationRns xx yy xy xr yr zr) (fun _ =>
      (168700 : Fq) * (wordVal env xx : Fq) + (wordVal env yy : Fq) =
      1 + (168696 : Fq) * (wordVal env xy : Fq)) := by
  unfold relationRns
  refine soundJudge.bind (allocWord_sound env 19 _) fun k _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) (zextWord k 13)) fun kr hkr => ?_
  have hkr' : RnsRepresents env kr (wordVal env k : ℤ) := by
    simpa only [wordVal_zextWord] using hkr
  refine soundJudge.bind (rnsSub_sound env hzr hxr) fun wR hwR => ?_
  refine soundJudge.bind (rnsMulConst_sound env 168696 hwR) fun mr hmr => ?_
  refine soundJudge.bind (rnsMul2_sound env hxr) fun f1 hf1 => ?_
  refine soundJudge.bind (rnsMul2_sound env hf1) fun f2 hf2 => ?_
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

theorem relationRns_complete (env : ProverEnvironment K) (xx yy xy : Word 254) (xr yr zr : RnsVal)
    (hx : wordVal env.toEnvironment xx < q) (hy : wordVal env.toEnvironment yy < q)
    (hz : wordVal env.toEnvironment xy < q)
    (hxr : RnsRepresents env.toEnvironment xr (wordVal env.toEnvironment xx))
    (hyr : RnsRepresents env.toEnvironment yr (wordVal env.toEnvironment yy))
    (hzr : RnsRepresents env.toEnvironment zr (wordVal env.toEnvironment xy))
    (he : (168700 : Fq) * (wordVal env.toEnvironment xx : Fq) + (wordVal env.toEnvironment yy : Fq) =
      1 + (168696 : Fq) * (wordVal env.toEnvironment xy : Fq)) :
    completeJudge env (relationRns xx yy xy xr yr zr) (fun _ => True) := by
  unfold relationRns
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
  refine completeJudge.bind (rnsMul2_complete env hxr) fun f1 hf1 => ?_
  refine completeJudge.bind (rnsMul2_complete env hf1) fun f2 hf2 => ?_
  exact rnsAssertQuadLinZeroP2_complete env (pw := 1) (by decide) (by simp [pow2W]) .empty [mr] [f2,yr] kr q bias 0
    (wordVal env.toEnvironment kw) [168696 * ((wordVal env.toEnvironment xy : ℤ) - wordVal env.toEnvironment xx)]
    [2 * (2 * (wordVal env.toEnvironment xx : ℤ)), (wordVal env.toEnvironment yy : ℤ)] rfl
    (List.Forall₂.cons hmr List.Forall₂.nil)
    (List.Forall₂.cons hf2 (List.Forall₂.cons hyr List.Forall₂.nil)) hkr' (by
      rw [List.sum_cons, List.sum_nil, List.sum_cons, List.sum_cons, List.sum_nil]
      linarith only [hz])
end Solution.BabyJubJubScalarMulGF2.Short.Direct

