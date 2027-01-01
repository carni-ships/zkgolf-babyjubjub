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
import Solution.BabyJubJubScalarMulGF2.DeferredGuard
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeAssert
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeCore
import Solution.BabyJubJubScalarMulGF2.FusedValueBridge
import Solution.BabyJubJubScalarMulGF2.FusedWholeCircuit
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SelectedCore
import Solution.BabyJubJubScalarMulGF2.DoubleYHint
import Solution.BabyJubJubScalarMulGF2.TangentFastRns257

namespace Solution.BabyJubJubScalarMulGF2.DeferredSlopeCoreFast
open Challenge.F2Bits Challenge.WitgenIR Challenge.CostR1CS
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2MontRnsStep GF2RnsVec GF2RnsExtra
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000


def splitSlope (w : Word 511) : Word 254 × Word 257 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 257 => w[254 + i.val]'(by omega))

def witnessSlopePair (ir : Witgen.WitgenIR K 511) : Circuit K (Word 254 × Word 257) := do
  let w ← allocWord 511 ir
  pure (splitSlope w)


def slopeIR (m xp xd yp : Word 254) (helper : Word 255) : Witgen.WitgenIR K 511 :=
  sealIR (FusedWhole.programSlope m xp xd yp helper)

theorem isIR_slopeIR (m xp xd yp : Word 254) (helper : Word 255) :
    Challenge.WitgenIR.IsIR (slopeIR m xp xd yp helper) := isIR_sealIR _

theorem eval_slopeIR (m xp xd yp : Word 254) (helper : Word 255) (env : ProverEnvironment K) :
    (slopeIR m xp xd yp helper).eval env = FusedWhole.valueSlope m xp xd yp helper env := by
  rw [slopeIR, sealIR_eq]
  exact (FusedWhole.computes_programSlope #[] m xp xd yp helper).toIR env

theorem eval_slopeIR_raw (m xp xd yp : Word 254) (helper : Word 255) (env : ProverEnvironment K) :
    (slopeIR m xp xd yp helper).eval env =
      pairBitsVec511
        (FusedRawSpec.raw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
          (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).1
        ((FusedRawSpec.raw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
          (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).2 +
          4 * 2^254 - 2 * wordVal env.toEnvironment helper) := by
  rw [eval_slopeIR, FusedValueBridge.valueSlope_raw]

theorem eval_slopeIR_congr (m xp xd yp : Word 254) (helper : Word 255)
    {env env' : ProverEnvironment K}
    (hm : ∀ i (hi : i < 254), m[i].eval env.toEnvironment = m[i].eval env'.toEnvironment)
    (hxp : ∀ i (hi : i < 254), xp[i].eval env.toEnvironment = xp[i].eval env'.toEnvironment)
    (hxd : ∀ i (hi : i < 254), xd[i].eval env.toEnvironment = xd[i].eval env'.toEnvironment)
    (hyp : ∀ i (hi : i < 254), yp[i].eval env.toEnvironment = yp[i].eval env'.toEnvironment)
    (hh : ∀ i (hi : i < 255), helper[i].eval env.toEnvironment = helper[i].eval env'.toEnvironment) :
    (slopeIR m xp xd yp helper).eval env = (slopeIR m xp xd yp helper).eval env' := by
  rw [eval_slopeIR_raw, eval_slopeIR_raw]
  simp only [wordVal_congr m hm, wordVal_congr xp hxp, wordVal_congr xd hxd,
    wordVal_congr yp hyp, wordVal_congr helper hh]

def circuit (m xp xd : Word 254) (h : DoubleYHint.Hint)
    (mR xpR xdR rawYR : RnsVal) : Circuit K (Word 254 × RnsVal) := do
  let (n, k) ← witnessSlopePair (FusedWholeHint.slopeHintIR m xp xd h)
  DeferredGuard.guard k[253] k[254] k[255] k[256]
  let nR ← toRns n
  let kR ← FastRns257.fastToRns257 k
  let slopeR ← rnsAdd mR nR
  let denR ← rnsSub xpR xdR
  DeferredSlopeAssert.assertion slopeR denR rawYR kR
  pure (n, nR)

def cost : Count := ⟨511,0⟩ + ⟨1,2⟩ + toRnsCost 254 + FastRns257.fastToRns257Cost 257 +
  rnsAddCost + rnsSubCost + DeferredSlopeAssert.cost

private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

theorem witnessSlopePair_cost (ir : Witgen.WitgenIR K 511) :
    CostIs (witnessSlopePair ir) ⟨511, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost 511 ir) fun _ => CostIs.pure _) (count_add_zero _)

theorem witnessSlopePair_elab (ir : Witgen.WitgenIR K 511) :
    ElabSpec (witnessSlopePair ir) 511 :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 511 ir) fun _ => ElabSpec.pure _) (by omega)

theorem witnessSlopePair_checked {aff : Prop} (ir : Witgen.WitgenIR K 511) (hir : IsIR ir) :
    Checked aff (witnessSlopePair ir) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 511 ir hir) fun w hw =>
  Checked.pure (splitSlope w) fun h =>
    ⟨fun i hi => by simp only [splitSlope, Vector.getElem_ofFn]; exact hw h i (by omega),
     fun i hi => by simp only [splitSlope, Vector.getElem_ofFn]; exact hw h (254 + i) (by omega)⟩

theorem witnessSlopePair_safe {m : ℕ} (ir : Witgen.WitgenIR K 511)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (witnessSlopePair ir) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (allocWord_safe ir hir) fun _ _ w hw =>
  Safe.pure (splitSlope w) fun _ hk =>
    ⟨fun i hi => by simp only [splitSlope, Vector.getElem_ofFn]; exact (hw i (by omega)).mono hk,
     fun i hi => by simp only [splitSlope, Vector.getElem_ofFn]; exact (hw (254 + i) (by omega)).mono hk⟩

theorem witnessSlopePair_sound (env : Environment K) (ir : Witgen.WitgenIR K 511) :
    soundJudge env (witnessSlopePair ir) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 511 ir) fun _ _ => soundJudge.pure _ trivial

theorem witnessSlopePair_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 511)
    {va vb : ℕ} (hva : va < 2 ^ 254) (hvb : vb < 2 ^ 257)
    (heval : ir.eval env = pairBitsVec511 va vb) :
    completeJudge env (witnessSlopePair ir) (fun r =>
      wordVal env.toEnvironment r.1 = va ∧ wordVal env.toEnvironment r.2 = vb) :=
  completeJudge.bind (allocWord_complete env 511 ir) fun w hw =>
  completeJudge.pure (splitSlope w) (by
    have hbit : ∀ i (hi : i < 511), w[i].eval env.toEnvironment = (pairBitsVec511 va vb)[i] := by
      intro i hi
      have := congrArg (fun v : Vector K 511 => v[i]) (hw.trans heval)
      simpa using this
    exact ⟨wordVal_pairBits511_fst env.toEnvironment hva hbit,
           wordVal_pairBits511_snd env.toEnvironment hvb hbit⟩)


theorem circuit_cost (m xp xd : Word 254) (h : DoubleYHint.Hint) (mR xpR xdR rawYR : RnsVal) :
    CostIs (circuit m xp xd h mR xpR xdR rawYR) cost := by
  unfold circuit
  refine costIs_eq (CostIs.bind (witnessSlopePair_cost _) fun nk =>
    CostIs.bind (DeferredGuard.guard_cost _ _ _ _) fun _ =>
    CostIs.bind (toRns_cost nk.1) fun nR =>
    CostIs.bind (FastRns257.fastToRns257_cost nk.2) fun kR =>
    CostIs.bind (rnsAdd_cost mR nR) fun slopeR =>
    CostIs.bind (rnsSub_cost xpR xdR) fun denR =>
    CostIs.bind (DeferredSlopeAssert.assertion_cost slopeR denR rawYR kR) fun _ =>
    CostIs.pure (nk.1, nR)) (by simp only [cost, count_add_zero, count_add_assoc])

def elabCount : ℕ := 511 + 1 + toRnsElab 254 + FastRns257.fastToRns257Elab 257 +
  rnsAddElab + rnsSubElab + DeferredSlopeAssert.elabCount

theorem circuit_elab (m xp xd : Word 254) (h : DoubleYHint.Hint) (mR xpR xdR rawYR : RnsVal) :
    ElabSpec (circuit m xp xd h mR xpR xdR rawYR) elabCount := by
  unfold circuit
  refine ElabSpec.eq (ElabSpec.bind (witnessSlopePair_elab _) fun nk =>
    ElabSpec.bind (DeferredGuard.guard_elab _ _ _ _) fun _ =>
    ElabSpec.bind (toRns_elab nk.1) fun nR =>
    ElabSpec.bind (FastRns257.fastToRns257_elab nk.2) fun kR =>
    ElabSpec.bind (rnsAdd_elab mR nR) fun slopeR =>
    ElabSpec.bind (rnsSub_elab xpR xdR) fun denR =>
    ElabSpec.bind (DeferredSlopeAssert.assertion_elab slopeR denR rawYR kR) fun _ =>
    ElabSpec.pure (nk.1,nR)) (by simp only [elabCount, Nat.add_zero, Nat.add_assoc])

theorem circuit_checked {aff : Prop} (m xp xd : Word 254) (h : DoubleYHint.Hint)
    (mR xpR xdR rawYR : RnsVal)
    (hmR : aff → RnsAffine mR) (hxpR : aff → RnsAffine xpR)
    (hxdR : aff → RnsAffine xdR) (hyR : aff → RnsAffine rawYR) :
    Checked aff (circuit m xp xd h mR xpR xdR rawYR)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) := by
  unfold circuit
  refine Checked.bind (witnessSlopePair_checked _ (FusedWholeHint.isIR_slopeHintIR m xp xd h)) fun nk hnk => ?_
  refine Checked.bind (DeferredGuard.guard_checked _ _ _ _
    (fun h => (hnk h).2 253 (by decide)) (fun h => (hnk h).2 254 (by decide))
    (fun h => (hnk h).2 255 (by decide)) (fun h => (hnk h).2 256 (by decide))) fun _ _ => ?_
  refine Checked.bind (toRns_checked (fun h => (hnk h).1)) fun nR hnR => ?_
  refine Checked.bind (FastRns257.fastToRns257_checked (fun h => (hnk h).2)) fun kR hkR => ?_
  refine Checked.bind (rnsAdd_checked hmR hnR) fun slopeR hslopeR => ?_
  refine Checked.bind (rnsSub_checked hxpR hxdR) fun denR hdenR => ?_
  refine Checked.bind (DeferredSlopeAssert.assertion_checked slopeR denR rawYR kR hslopeR hdenR hyR hkR) fun _ _ => ?_
  exact Checked.pure (nk.1,nR) (fun h => ⟨(hnk h).1, hnR h⟩)

attribute [local irreducible] DeferredBounds.T DeferredBounds.B DeferredBounds.Q DeferredBounds.C32
set_option maxHeartbeats 350000 in
theorem slope_bound (env : Environment K) (m xp xd n : Word 254) (k : Word 257) (y : ℤ)
    (hy : |y| ≤ DeferredBounds.B + DeferredBounds.T)
    (hg : 2^253 ≤ wordVal env k ∧ wordVal env k < 15*2^253) :
      2 * |((wordVal env m : ℤ) + wordVal env n) *
        ((wordVal env xp : ℤ) - wordVal env xd) - 2*y -
        (Specs.BabyJubJub.q : ℤ) * wordVal env k +
        (4 * 2^254 * Specs.BabyJubJub.q : ℤ)| < (rnsLimitTrunc 32 : ℤ) := by
  have hm : (wordVal env m : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env m))
  have hn : (wordVal env n : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env n))
  have hx : (wordVal env xp : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env xp))
  have hd : (wordVal env xd : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env xd))
  have ht : 0 ≤ DeferredBounds.T := by unfold DeferredBounds.T; positivity
  have hsum0 : 0 ≤ (wordVal env m : ℤ) + wordVal env n :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hsum1 : (wordVal env m : ℤ) + wordVal env n ≤ 2 * DeferredBounds.T := by linarith
  have hdiff0 : -DeferredBounds.T ≤ (wordVal env xp : ℤ) - wordVal env xd := by
    have : 0 ≤ (wordVal env xp : ℤ) := Int.natCast_nonneg _
    linarith
  have hdiff1 : (wordVal env xp : ℤ) - wordVal env xd ≤ DeferredBounds.T := by
    have : 0 ≤ (wordVal env xd : ℤ) := Int.natCast_nonneg _
    linarith
  have hp : |((wordVal env m : ℤ) + wordVal env n) *
      ((wordVal env xp : ℤ) - wordVal env xd)| ≤ 2*DeferredBounds.B := by
    unfold DeferredBounds.B
    rw [abs_le]
    constructor <;> nlinarith
  have hT : DeferredBounds.T = 2 * (2^253 : ℤ) := by
    unfold DeferredBounds.T
    rw [show (254 : ℕ) = 253 + 1 by decide, pow_succ]
    ring
  have hg0 : DeferredBounds.T/2 ≤ (wordVal env k : ℤ) := by
    have h := Int.ofNat_le.mpr hg.1
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    rw [hT]
    omega
  have hg1 : (wordVal env k : ℤ) ≤ 15*DeferredBounds.T/2-1 := by
    have h := Int.ofNat_lt.mpr hg.2
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [hT]
    omega
  have hq : 0 ≤ DeferredBounds.Q := by unfold DeferredBounds.Q; positivity
  have hres := DeferredBounds.slope_guarded_interval _ _ _ hp hy
    (mul_le_mul_of_nonneg_left hg0 hq) (mul_le_mul_of_nonneg_left hg1 hq)
  unfold DeferredBounds.C32 DeferredBounds.Q DeferredBounds.T at hres
  simpa only [rnsLimitTrunc, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    (mul_lt_mul_of_pos_left hres (show (0 : ℤ) < 2 by decide))

set_option maxHeartbeats 350000 in
theorem residual_bound (env : Environment K) (lam x xd y : Word 254) :
    |(wordVal env lam : ℤ) * ((wordVal env x : ℤ) - wordVal env xd) -
      (wordVal env y : ℤ)| ≤ DeferredBounds.B + DeferredBounds.T := by
  have hl : (wordVal env lam : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env lam))
  have hx : (wordVal env x : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env x))
  have hd : (wordVal env xd : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env xd))
  have hy : (wordVal env y : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env y))
  have hl0 : 0 ≤ (wordVal env lam : ℤ) := Int.natCast_nonneg _
  have hx0 : 0 ≤ (wordVal env x : ℤ) := Int.natCast_nonneg _
  have hd0 : 0 ≤ (wordVal env xd : ℤ) := Int.natCast_nonneg _
  have hy0 : 0 ≤ (wordVal env y : ℤ) := Int.natCast_nonneg _
  have ht : 0 ≤ DeferredBounds.T := by unfold DeferredBounds.T; positivity
  unfold DeferredBounds.B
  rw [abs_le]
  constructor <;> nlinarith

theorem residual_bound_lt_B (env : Environment K) (lam x xd y : Word 254) :
    |(wordVal env lam : ℤ) * ((wordVal env x : ℤ) - wordVal env xd) -
      (wordVal env y : ℤ)| < DeferredBounds.B := by
  have hl : (wordVal env lam : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env lam))
  have hx : (wordVal env x : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env x))
  have hd : (wordVal env xd : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env xd))
  have hy : (wordVal env y : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using
      (Int.ofNat_lt.mpr (wordVal_lt env y))
  have hl0 : 0 ≤ (wordVal env lam : ℤ) := Int.natCast_nonneg _
  have hx0 : 0 ≤ (wordVal env x : ℤ) := Int.natCast_nonneg _
  have hd0 : 0 ≤ (wordVal env xd : ℤ) := Int.natCast_nonneg _
  have hy0 : 0 ≤ (wordVal env y : ℤ) := Int.natCast_nonneg _
  have ht : 0 ≤ DeferredBounds.T := by unfold DeferredBounds.T; positivity
  have hT1 : 0 < DeferredBounds.T - 1 := by unfold DeferredBounds.T; norm_num
  have hlT : (wordVal env lam : ℤ) ≤ DeferredBounds.T - 1 := by linarith
  have hxT : (wordVal env x : ℤ) ≤ DeferredBounds.T - 1 := by linarith
  have hdT : (wordVal env xd : ℤ) ≤ DeferredBounds.T - 1 := by linarith
  have hyT : (wordVal env y : ℤ) ≤ DeferredBounds.T - 1 := by linarith
  have hprod : (wordVal env lam : ℤ) * (wordVal env xd : ℤ) ≤
      (DeferredBounds.T - 1) * (DeferredBounds.T - 1) :=
    mul_le_mul hlT hdT hd0 (le_of_lt hT1)
  have hprod2 : (wordVal env lam : ℤ) * (wordVal env x : ℤ) ≤
      (DeferredBounds.T - 1) * (DeferredBounds.T - 1) :=
    mul_le_mul hlT hxT hx0 (le_of_lt hT1)
  have hlt : (DeferredBounds.T - 1) * (DeferredBounds.T - 1) <
      DeferredBounds.T * DeferredBounds.T := by nlinarith
  unfold DeferredBounds.B
  rw [abs_lt]
  constructor <;> nlinarith [hprod, hprod2, hyT, hlt]

theorem circuit_sound (env : Environment K) (m xp xd : Word 254) (h : DoubleYHint.Hint)
    (mR xpR xdR rawYR : RnsVal) (y : ℤ)
    (hmR : RnsRepresents env mR (wordVal env m : ℤ))
    (hxpR : RnsRepresents env xpR (wordVal env xp : ℤ))
    (hxdR : RnsRepresents env xdR (wordVal env xd : ℤ))
    (hyR : RnsRepresents env rawYR y)
    (hy : |y| ≤ DeferredBounds.B + DeferredBounds.T) :
    soundJudge env (circuit m xp xd h mR xpR xdR rawYR) (fun r =>
      (∃ k : Word 257, ((wordVal env m : ℤ) + wordVal env r.1) *
        ((wordVal env xp : ℤ) - wordVal env xd) - 2*y -
        (Specs.BabyJubJub.q : ℤ) * wordVal env k +
        (4 * 2^254 * Specs.BabyJubJub.q : ℤ) = 0) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold circuit
  refine soundJudge.bind (witnessSlopePair_sound env _) fun nk _ => ?_
  refine soundJudge.bind (DeferredGuard.guard_sound env _ _ _ _) fun _ hg => ?_
  have hg' := (DeferredGuard.word_guard_iff env nk.2).mp hg
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) nk.1) fun nR hnR => ?_
  refine soundJudge.bind (FastRns257.fastToRns257_sound env (by simp [pow2W]) nk.2) fun kR hkR => ?_
  refine soundJudge.bind (rnsAdd_sound env hmR hnR) fun slopeR hslopeR => ?_
  refine soundJudge.bind (rnsSub_sound env hxpR hxdR) fun denR hdenR => ?_
  refine soundJudge.bind (DeferredSlopeAssert.assertion_sound env slopeR denR rawYR kR
    ((wordVal env m : ℤ) + wordVal env nk.1)
    ((wordVal env xp : ℤ) - wordVal env xd) y (wordVal env nk.2)
    hslopeR hdenR hyR hkR (slope_bound env m xp xd nk.1 nk.2 y hy hg')) fun _ heq => ?_
  exact soundJudge.pure (nk.1, nR) ⟨⟨nk.2, heq⟩, hnR⟩

private theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') : ReadsW m' w := fun i hi => (hw i hi).mono h



theorem circuit_safe {k : ℕ} (m xp xd : Word 254) (h : DoubleYHint.Hint)
    (mR xpR xdR rawYR : RnsVal)
    (hm : ReadsW k m) (hxp : ReadsW k xp) (hxd : ReadsW k xd)
    (hh : h.Reads k) (hmR : RnsReads k mR) (hxpR : RnsReads k xpR)
    (hxdR : RnsReads k xdR) (hyR : RnsReads k rawYR) :
    Safe k (circuit m xp xd h mR xpR xdR rawYR)
      (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) := by
  unfold circuit
  refine Safe.bind (witnessSlopePair_safe (FusedWholeHint.slopeHintIR m xp xd h)
    (fun k' hk _ _ hag => FusedWholeHint.eval_slopeHintIR_congr m xp xd h
      (WeierWitgenHint.rawDigits_rem_len h)
      (FusedWholeHint.y3_rem_len m xp xd h)
      (fun i hi => (hm i hi).mono hk _ _ hag)
      (fun i hi => (hxp i hi).mono hk _ _ hag)
      (fun i hi => (hxd i hi).mono hk _ _ hag)
      (fun i hi => (hh.1 i hi).mono hk _ _ hag)
      (fun i hi => (hh.2.1 i hi).mono hk _ _ hag)
      (fun i hi => (hh.2.2.1 i hi).mono hk _ _ hag)
      (fun i hi => (hh.2.2.2 i hi).mono hk _ _ hag))) fun k1 h1 nk hnk => ?_
  refine Safe.bind (DeferredGuard.guard_safe _ _ _ _ (hnk.2 253 (by decide)) (hnk.2 254 (by decide))
    (hnk.2 255 (by decide)) (hnk.2 256 (by decide))) fun k2 h2 _ _ => ?_
  refine Safe.bind (toRns_safe (readsW_mono hnk.1 (by omega))) fun k3 h3 nR hnR => ?_
  refine Safe.bind (FastRns257.fastToRns257_safe (readsW_mono hnk.2 (by omega))) fun k4 h4 kR hkR => ?_
  refine Safe.bind (rnsAdd_safe (rnsReads_mono (by omega) hmR) (rnsReads_mono (by omega) hnR)) fun k5 h5 slope hslope => ?_
  refine Safe.bind (rnsSub_safe (rnsReads_mono (by omega) hxpR) (rnsReads_mono (by omega) hxdR)) fun k6 h6 den hden => ?_
  refine Safe.bind (DeferredSlopeAssert.assertion_safe slope den rawYR kR
    (rnsReads_mono (by omega) hslope) hden (rnsReads_mono (by omega) hyR)
    (rnsReads_mono (by omega) hkR)) fun k7 h7 _ _ => ?_
  exact Safe.pure (nk.1,nR) fun _ hk =>
    ⟨readsW_mono hnk.1 (by omega), rnsReads_mono (by omega) hnR⟩



private theorem pair_fst_snd_of_let' {p : ℕ × ℕ} {P : Prop}
    (h : let (a, b) := p; a < Specs.BabyJubJub.q ∧ b < 2 ^ 255 ∧ P) :
    p.1 < Specs.BabyJubJub.q ∧ p.2 < 2 ^ 255 := by
  rcases p with ⟨a, b⟩; exact ⟨h.1, h.2.1⟩

private theorem rawPair_bounds' (h : DoubleYHint.Hint) (env : ProverEnvironment K)
    (hl : wordVal env.toEnvironment h.lam < Specs.BabyJubJub.q)
    (hx : wordVal env.toEnvironment h.x < Specs.BabyJubJub.q)
    (hx2 : wordVal env.toEnvironment h.x2 < Specs.BabyJubJub.q)
    (hy : wordVal env.toEnvironment h.y < Specs.BabyJubJub.q) :
    (DoubleYHint.rawPair h env).1 < Specs.BabyJubJub.q ∧
    (DoubleYHint.rawPair h env).2 < 2 ^ 255 := by
  unfold DoubleYHint.rawPair
  exact pair_fst_snd_of_let' (montY3SubRaw_spec hl hx hx2 hy)

attribute [local irreducible] DoubleYHint.rawDigits DoubleYHint.rawPair

private theorem ofNat_lval_take8_dsc {xs : List ℕ} (hb : WitgenNat.Bounded (xs.take 8))
    (hlen : (xs.take 8).length = 8) :
    WitgenNat.ofNat (WitgenNat.lval (xs.take 8)) 8 = xs.take 8 := by
  have ht := FusedDigits.ofNat_lval_take (xs.take 8) hb 8 (Nat.le_of_eq hlen.symm)
  rwa [List.take_take, Nat.min_self] at ht

private theorem bounded_take_of_bounded {xs : List ℕ} (hb : WitgenNat.Bounded xs) (n : ℕ) :
    WitgenNat.Bounded (xs.take n) :=
  fun x hx => hb x (List.mem_of_mem_take hx)

private theorem length_addc_eq : ∀ (a b : List ℕ) (c : ℕ),
    (WitgenNat.addc a b c).length = max a.length b.length + 1 := by
  intro a
  induction a with
  | nil =>
    intro b
    induction b with
    | nil => intro c; simp [WitgenNat.addc]
    | cons _ _ ih => intro c; simp [WitgenNat.addc, ih]
  | cons _ _ ih =>
    intro b c
    cases b with
    | nil => simp [WitgenNat.addc, ih]
    | cons _ _ => simp [WitgenNat.addc, ih, Nat.succ_max_succ]

private theorem ofNat_succ_eq_append_zero : ∀ (n v : ℕ), v < WitgenNat.base ^ n →
    WitgenNat.ofNat v (n + 1) = WitgenNat.ofNat v n ++ [0]
  | 0, v, hv => by
    simp only [pow_zero] at hv
    have : v = 0 := by omega
    subst this; rfl
  | n + 1, v, hv => by
    have hdiv : v / WitgenNat.base < WitgenNat.base ^ n := by
      rw [pow_succ'] at hv
      exact Nat.div_lt_of_lt_mul hv
    exact congrArg (v % WitgenNat.base :: ·)
      (ofNat_succ_eq_append_zero n (v / WitgenNat.base) hdiv)

private theorem subb_singleton_zero : ∀ (x : List ℕ) (b : ℕ),
    WitgenNat.subb x [0] b = WitgenNat.subb x [] b
  | [], _ => rfl
  | _ :: xs, _ => by simp [WitgenNat.subb]

private theorem subb_append_zero : ∀ (x y : List ℕ) (b : ℕ),
    WitgenNat.subb x (y ++ [0]) b = WitgenNat.subb x y b
  | [], _, _ => rfl
  | x :: xs, [], b => subb_singleton_zero (x :: xs) b
  | _ :: xs, _ :: ys, b => by
    simp only [List.cons_append, List.headD_cons, List.tail_cons, WitgenNat.subb]
    rw [subb_append_zero]

private theorem ofNat_lval_eq9_dsc {xs : List ℕ} (hb : WitgenNat.Bounded xs) (hlen : xs.length = 9) :
    WitgenNat.ofNat (WitgenNat.lval xs) 9 = xs := by
  have ht := FusedDigits.ofNat_lval_take xs hb 9 (Nat.le_of_eq hlen.symm)
  rwa [List.take_of_length_le (Nat.le_of_eq hlen)] at ht

private theorem eval_slopeHintIR_raw (m xp xd : Word 254) (h : DoubleYHint.Hint)
    (env : ProverEnvironment K)
    (hl : wordVal env.toEnvironment h.lam < Specs.BabyJubJub.q)
    (hx : wordVal env.toEnvironment h.x < Specs.BabyJubJub.q)
    (hx2 : wordVal env.toEnvironment h.x2 < Specs.BabyJubJub.q)
    (hy : wordVal env.toEnvironment h.y < Specs.BabyJubJub.q) :
    (FusedWholeHint.slopeHintIR m xp xd h).eval env =
      pairBitsVec511
        (FusedRawSpec.raw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
          (wordVal env.toEnvironment xd) (DoubleYHint.rawPair h env).1).1
        ((FusedRawSpec.raw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
          (wordVal env.toEnvironment xd) (DoubleYHint.rawPair h env).1).2 +
          4 * 2^254 - 2 * (DoubleYHint.rawPair h env).2) := by
  have hev := FusedWholeHint.eval_slopeHintIR m xp xd h env
    (WeierWitgenHint.rawDigits_rem_len h)
    (FusedWholeHint.y3_rem_len m xp xd h)
  rw [hev]
  have hyp := DoubleYHint.rawDigits_take8_yp h env hl hx hx2 hy
  have hhlp := DoubleYHint.rawDigits_take8_helper h env hl hx hx2 hy
  have hpb := DoubleYHint.rawDigits_bounded_and_lengths h env hl hx hx2 hy
  have hpair := rawPair_bounds' h env hl hx hx2 hy
  have hyp_lt : (DoubleYHint.rawPair h env).1 < 2 ^ 254 := lt_trans hpair.1 q_lt_2_254
  have hhlp_lt : (DoubleYHint.rawPair h env).2 < 2 ^ 255 := hpair.2
  let ypW := GF2Core.constWord 254 (DoubleYHint.rawPair h env).1
  let hlpW := GF2Core.constWord 255 (DoubleYHint.rawPair h env).2
  have hypW_val : wordVal env.toEnvironment ypW = (DoubleYHint.rawPair h env).1 := by
    rw [GF2Core.wordVal_constWord]; exact Nat.mod_eq_of_lt hyp_lt
  have hhlpW_val : wordVal env.toEnvironment hlpW = (DoubleYHint.rawPair h env).2 := by
    rw [GF2Core.wordVal_constWord]; exact Nat.mod_eq_of_lt hhlp_lt
  have hbridge := FusedValueBridge.valueSlope_raw m xp xd ypW hlpW env
  rw [hypW_val, hhlpW_val] at hbridge
  rw [← hbridge]
  have hyp_ofNat : WitgenNat.ofNat (DoubleYHint.rawPair h env).1 8 = (DoubleYHint.rawDigits h env).2.take 8 := by
    rw [← hyp]
    exact ofNat_lval_take8_dsc (bounded_take_of_bounded hpb.2.1 8) (by rw [List.length_take, hpb.2.2.2]; decide)
  have hhlp_ofNat : WitgenNat.ofNat (DoubleYHint.rawPair h env).2 8 = (DoubleYHint.rawDigits h env).1.take 8 := by
    rw [← hhlp]
    exact ofNat_lval_take8_dsc (bounded_take_of_bounded hpb.1 8) (by rw [List.length_take, hpb.2.2.1]; decide)
  have hb8 : WitgenNat.base ^ 8 = 2 ^ 256 := by norm_num [WitgenNat.base, WitgenNat.W]
  have h2hlp_lt : 2 * (DoubleYHint.rawPair h env).2 < WitgenNat.base ^ 8 := by
    rw [hb8]; have := hpair.2; omega
  have hshl_val : wordVal env.toEnvironment (GF2Arith.shlWord 1 hlpW) = 2 * (DoubleYHint.rawPair h env).2 := by
    rw [GF2Arith.wordVal_shlWord, hhlpW_val, pow_one]
  have h_addc_eq_app :
      WitgenNat.addc (WitgenNat.ofNat (DoubleYHint.rawPair h env).2 8)
        (WitgenNat.ofNat (DoubleYHint.rawPair h env).2 8) 0 =
      WitgenNat.ofNat (2 * (DoubleYHint.rawPair h env).2) 8 ++ [0] := by
    have hlen : (WitgenNat.addc (WitgenNat.ofNat (DoubleYHint.rawPair h env).2 8)
        (WitgenNat.ofNat (DoubleYHint.rawPair h env).2 8) 0).length = 9 := by
      rw [length_addc_eq, WitgenNat.length_ofNat, Nat.max_self]
    have hb : WitgenNat.Bounded (WitgenNat.addc (WitgenNat.ofNat (DoubleYHint.rawPair h env).2 8)
        (WitgenNat.ofNat (DoubleYHint.rawPair h env).2 8) 0) :=
      WitgenNat.bounded_addc _ _ 0 (WitgenNat.bounded_ofNat _ _) (WitgenNat.bounded_ofNat _ _) WitgenNat.base_pos
    have hv : WitgenNat.lval (WitgenNat.addc (WitgenNat.ofNat (DoubleYHint.rawPair h env).2 8)
        (WitgenNat.ofNat (DoubleYHint.rawPair h env).2 8) 0) = 2 * (DoubleYHint.rawPair h env).2 := by
      rw [WitgenNat.lval_addc, WitgenNat.lval_ofNat_of_lt (by rw [hb8]; have := hpair.2; omega)]; ring
    rw [← ofNat_lval_eq9_dsc hb hlen, hv, ofNat_succ_eq_append_zero 8 _ h2hlp_lt]
  unfold FusedWholeHint.slopeHintRawValue FusedWhole.valueSlope FusedBind.prefixValue
  unfold FusedWholeHint.suffixSlopeDigitsValue FusedSuffix.suffixSlopeValue
  simp only [FusedWholeHint.y3DigitsValue, FusedPrefix.y3Value,
    FusedWholeHint.slopeDigitsValue, FusedSlopePrefix.slopeValue,
    FusedWholeHint.kqrDigitsValue, FusedKPrefix.kValue,
    hypW_val, hhlpW_val, hshl_val, hyp_ofNat.symm, hhlp_ofNat.symm]
  rw [h_addc_eq_app, subb_append_zero]

theorem circuit_complete (env : ProverEnvironment K) (m xp xd : Word 254) (h : DoubleYHint.Hint)
    (mR xpR xdR rawYR : RnsVal) (y : ℤ)
    (hm : wordVal env.toEnvironment m < Specs.BabyJubJub.q)
    (hxp : wordVal env.toEnvironment xp < Specs.BabyJubJub.q)
    (hxd : wordVal env.toEnvironment xd < Specs.BabyJubJub.q)
    (hh : h.LtQ env.toEnvironment)
    (hyp : (DoubleYHint.rawPair h env).1 < Specs.BabyJubJub.q)
    (hne : (wordVal env.toEnvironment xp : Specs.BabyJubJub.Fq) ≠ (wordVal env.toEnvironment xd : Specs.BabyJubJub.Fq))
    (hmR : RnsRepresents env.toEnvironment mR (wordVal env.toEnvironment m : ℤ))
    (hxpR : RnsRepresents env.toEnvironment xpR (wordVal env.toEnvironment xp : ℤ))
    (hxdR : RnsRepresents env.toEnvironment xdR (wordVal env.toEnvironment xd : ℤ))
    (hyR : RnsRepresents env.toEnvironment rawYR y)
    (hy : |y| ≤ DeferredBounds.Q*DeferredBounds.Q+DeferredBounds.Q)
    (hraw : y = ((DoubleYHint.rawPair h env).1 : ℤ) + (Specs.BabyJubJub.q : ℤ) *
      (((DoubleYHint.rawPair h env).2 : ℤ) - 2^254)) :
    completeJudge env (circuit m xp xd h mR xpR xdR rawYR) (fun r =>
      wordVal env.toEnvironment r.1 < Specs.BabyJubJub.q ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold circuit
  set E := env.toEnvironment
  have hspec := FusedRawSpec.raw_spec hm hxp hxd hyp hne
  have heval := eval_slopeHintIR_raw m xp xd h env hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  rcases hraw' : FusedRawSpec.raw (wordVal E m) (wordVal E xp) (wordVal E xd) (DoubleYHint.rawPair h env).1 with ⟨vn,vk⟩
  rw [hraw'] at hspec heval
  dsimp only at hspec heval
  have hklt : vk < 2^256 := by
    have hr := congrArg Prod.snd hraw'
    simp only [FusedRawSpec.raw] at hr
    rw [← hr]
    exact Nat.mod_lt _ (by norm_num)
  have hhlt : (DoubleYHint.rawPair h env).2 < 2^255 := (rawPair_bounds' h env hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).2
  have hsub0 : 2 * (DoubleYHint.rawPair h env).2 ≤ vk + 4 * 2^254 := by
    have : 4 * 2^254 = 2^256 := by norm_num
    omega
  have hknewlt : vk + 4 * 2^254 - 2 * (DoubleYHint.rawPair h env).2 < 2^257 := by
    have hp257 : (2:ℕ)^257 = 2 * 2^256 := by
      rw [show (257:ℕ) = 1 + 256 by decide, pow_add]; norm_num
    have hp256 : (2:ℕ)^256 = 4 * 2^254 := by
      rw [show (256:ℕ) = 2 + 254 by decide, pow_add]; norm_num
    rw [hp257]
    omega
  refine completeJudge.bind (witnessSlopePair_complete env _ (lt_trans hspec.1 q_lt_2_254) hknewlt heval) fun nk hnk => ?_
  have hnlt : wordVal E nk.1 < Specs.BabyJubJub.q := by rw [hnk.1]; exact hspec.1
  have hkZ : (wordVal E nk.2 : ℤ) = (vk : ℤ) + 4 * 2^254 - 2 * ((DoubleYHint.rawPair h env).2 : ℤ) := by
    rw [hnk.2, Nat.cast_sub hsub0]
    push_cast
    ring
  have heq' : ((wordVal E m : ℤ) + wordVal E nk.1) * ((wordVal E xp : ℤ) - wordVal E xd) -
      2*y - (Specs.BabyJubJub.q : ℤ) * wordVal E nk.2 + (4 * 2^254 * Specs.BabyJubJub.q : ℤ) = 0 := by
    rw [hraw, hnk.1, hkZ]
    linear_combination hspec.2
  have hp : |((wordVal E m : ℤ) + wordVal E nk.1) * ((wordVal E xp : ℤ) - wordVal E xd)| ≤
      2*DeferredBounds.Q*DeferredBounds.Q := by
    have hm' := Int.ofNat_lt.mpr hm
    have hn' := Int.ofNat_lt.mpr hnlt
    have hx' := Int.ofNat_lt.mpr hxp
    have hd' := Int.ofNat_lt.mpr hxd
    have hm0 : (0 : ℤ) ≤ wordVal E m := Int.natCast_nonneg _
    have hn0 : (0 : ℤ) ≤ wordVal E nk.1 := Int.natCast_nonneg _
    have hx0 : (0 : ℤ) ≤ wordVal E xp := Int.natCast_nonneg _
    have hd0 : (0 : ℤ) ≤ wordVal E xd := Int.natCast_nonneg _
    unfold DeferredBounds.Q
    rw [abs_le]
    constructor <;> nlinarith
  have hgZ := DeferredBounds.slope_honest_guard
    (((wordVal E m : ℤ) + wordVal E nk.1) * ((wordVal E xp : ℤ) - wordVal E xd)) y
    (wordVal E nk.2 : ℤ) hp hy (by
      unfold DeferredBounds.T DeferredBounds.Q
      linear_combination heq')
  have hg : 2^253 ≤ wordVal E nk.2 ∧ wordVal E nk.2 < 15*2^253 := by
    unfold DeferredBounds.T at hgZ
    have ht : (2:ℤ)^254 = 2*(2:ℤ)^253 := by
      rw [show (254:ℕ) = 253+1 by decide, pow_succ]
      ring
    rw [ht] at hgZ
    have ha : (2:ℤ)^253 ≤ (wordVal E nk.2 : ℤ) := by omega
    have hb : (wordVal E nk.2 : ℤ) < 15*(2:ℤ)^253 := by omega
    constructor
    · exact_mod_cast ha
    · exact_mod_cast hb
  refine completeJudge.bind (DeferredGuard.guard_complete env _ _ _ _ ((DeferredGuard.word_guard_iff E nk.2).mpr hg)) fun _ _ => ?_
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) nk.1) fun nR hnR => ?_
  refine completeJudge.bind (FastRns257.fastToRns257_complete env (by simp [pow2W]) nk.2) fun kR hkR => ?_
  refine completeJudge.bind (rnsAdd_complete env hmR hnR) fun slopeR hslopeR => ?_
  refine completeJudge.bind (rnsSub_complete env hxpR hxdR) fun denR hdenR => ?_
  refine completeJudge.bind (DeferredSlopeAssert.assertion_complete env slopeR denR rawYR kR
    ((wordVal E m : ℤ) + wordVal E nk.1) ((wordVal E xp : ℤ) - wordVal E xd)
    y (wordVal E nk.2) hslopeR hdenR hyR hkR heq') fun _ _ => ?_
  exact completeJudge.pure (nk.1,nR) ⟨hnlt, hnR⟩



end Solution.BabyJubJubScalarMulGF2.DeferredSlopeCoreFast
