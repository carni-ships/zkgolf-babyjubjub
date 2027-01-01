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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TangentMul2Skip
import Solution.BabyJubJubScalarMulGF2.TangentSquareNZ
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep

/-!
# Tier-2A RNS-Carrying Montgomery Addition (`weierAddRns`)
-/

namespace OptOther11

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open GF2BatchTileTree.HighWindow

attribute [local irreducible] toRns rnsSub rnsSqr rnsMulConstAddConst rnsMul2Fast muxRns
  rnsAssertQuadLinZero rnsAssertQuadLinZeroP2 assertLtQ witnessPair509 constRns
  isZeroWord orGate muxWord isEqWord andGate
  highX3NZ montY3StepRnsSubRet montDblRns weierAddLamIR

private theorem pow2W_le_254 : pow2W ≤ 254 := by simp [pow2W]
private theorem pow2W_le_255 : pow2W ≤ 255 := by simp [pow2W]
private theorem pow2W_le_256 : pow2W ≤ 256 := by simp [pow2W]

private theorem count_eta (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl
private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

private theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') :
    ReadsW m' w := fun i hi => (hw i hi).mono h

private theorem list_sum_one (a : ℤ) : ([a] : List ℤ).sum = a := by
  rw [List.sum_cons, List.sum_nil, add_zero]

private theorem list_sum_two (a b : ℤ) : ([a, b] : List ℤ).sum = a + b := by
  rw [List.sum_cons, List.sum_cons, List.sum_nil, add_zero]

private theorem list_sum_three (a b c : ℤ) : ([a, b, c] : List ℤ).sum = a + (b + c) := by
  rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil, add_zero]

private theorem zmod_val_eq_iff {a b : ℕ} (ha : a < q) (hb : b < q) :
    (a : Fq) = (b : Fq) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h1
    exact h1
  · intro h; rw [h]

private theorem zmod_eq_zero_iff_nat {a : ℕ} (ha : a < q) : (a : Fq) = 0 ↔ a = 0 := by
  simpa using zmod_val_eq_iff ha q_pos

private theorem f2_and_eq_one (a b : K) : a * b = 1 ↔ (a = 1 ∧ b = 1) := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;> decide

private theorem f2_skip_iff (p q o : K) (b : Bool)
    (ho : o = 1 ↔ (p = 1 ∧ q = 1) ∨ b = true)
    (hb : b = true → p = 0 ∧ q = 0) :
    (p + q + o = 1) ↔ (p = 1 ∨ q = 1 ∨ b = true) := by
  rcases f2_cases p with hp | hp <;> rcases f2_cases q with hq | hq <;>
    rcases f2_cases o with ho' | ho' <;> cases b <;> simp_all <;> decide

private theorem rnsLimit_gt_Z : (13 * 2 ^ 508 : ℤ) < (rnsLimit : ℤ) := by
  exact_mod_cast rnsLimit_gt

private theorem q_lt_2_254_Z : (q : ℤ) < (2 ^ 254 : ℤ) := by
  exact_mod_cast q_lt_2_254

private theorem q_lt_49_248_Z : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := by
  have : q < 49 * 2 ^ 248 := by decide
  exact_mod_cast this

private theorem q_mul_word255_lt {k : ℕ} (hk : k < 2 ^ 255) :
    (q : ℤ) * (k : ℤ) < 2 * (2 ^ 508 : ℤ) := by
  have hqZ : (q : ℤ) < (2 ^ 254 : ℤ) := q_lt_2_254_Z
  have hkZ : (k : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk
  calc (q : ℤ) * (k : ℤ)
      ≤ (q : ℤ) * (2 ^ 255 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hkZ) (Nat.cast_nonneg q)
    _ < (2 ^ 254 : ℤ) * (2 ^ 255 : ℤ) := mul_lt_mul_of_pos_right hqZ (by positivity)
    _ = 2 * (2 ^ 508 : ℤ) := by
        rw [← pow_add, show 254 + 255 = 508 + 1 by decide, pow_succ, mul_comm]

private theorem q_mul_word257_lt {k : ℕ} (hk : k < 2 ^ 257) :
    8 * ((q : ℤ) * (k : ℤ)) < 49 * (2 ^ 508 : ℤ) := by
  have hqZ : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := q_lt_49_248_Z
  have hkZ : (k : ℤ) < (2 ^ 257 : ℤ) := by exact_mod_cast hk
  have hmul : (q : ℤ) * (k : ℤ) < 49 * (2 ^ 505 : ℤ) :=
    calc (q : ℤ) * (k : ℤ)
        ≤ (q : ℤ) * (2 ^ 257 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hkZ) (Nat.cast_nonneg q)
      _ < (49 * (2 ^ 248 : ℤ)) * (2 ^ 257 : ℤ) := mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 49 * (2 ^ 505 : ℤ) := by rw [mul_assoc, ← pow_add]
  have h508 : (2 ^ 508 : ℤ) = 8 * (2 ^ 505 : ℤ) := by
    rw [show (508 : ℕ) = 3 + 505 by decide, pow_add, show (2 ^ 3 : ℤ) = 8 by decide]
  rw [h508]; linarith

private theorem mul_word254_lt {a b : ℕ} (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) :
    (a : ℤ) * (b : ℤ) < (2 ^ 508 : ℤ) := by
  have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hb
  calc (a : ℤ) * (b : ℤ)
      ≤ (a : ℤ) * (2 ^ 254 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hbZ) (Nat.cast_nonneg a)
    _ < (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) := mul_lt_mul_of_pos_right haZ (by positivity)
    _ = (2 ^ (254 + 254) : ℤ) := (pow_add (2 : ℤ) 254 254).symm

private theorem mul_word254_two254_lt {a : ℕ} (ha : a < 2 ^ 254) {d : ℤ}
    (hd : |d| < 2 * (2 ^ 254 : ℤ)) :
    |(a : ℤ) * d| < 2 * (2 ^ 508 : ℤ) := by
  have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
  have ha0 : 0 ≤ (a : ℤ) := Nat.cast_nonneg a
  rw [abs_mul, abs_of_nonneg ha0]
  calc (a : ℤ) * |d|
      ≤ (a : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_le_mul_of_nonneg_left (le_of_lt hd) ha0
    _ < (2 ^ 254 : ℤ) * (2 * (2 ^ 254 : ℤ)) := mul_lt_mul_of_pos_right haZ (by positivity)
    _ = 2 * (2 ^ 508 : ℤ) := by
        rw [mul_left_comm, ← pow_add, show 254 + 254 = 508 by decide]


private theorem rnsLimitTrunc32_gt_add_Z : (1065 * 2 ^ 508 : ℤ) < 100 * (rnsLimitTrunc 32 : ℤ) := by
  exact_mod_cast rnsLimitTrunc32_gt_add

private theorem dblBiasQ_gt_171_100 : 171 * 2 ^ 508 < 100 * dblBiasQ := by
  unfold dblBiasQ dblBiasK montANat q; decide

private theorem dblBiasQ_lt_172_100 : 100 * dblBiasQ < 172 * 2 ^ 508 := by
  unfold dblBiasQ dblBiasK montANat q; decide

private theorem q_mul_2_256_lt_303_add : 100 * (q * 2 ^ 256) < 303 * 2 ^ 508 := by
  unfold q; decide

private theorem lin_addLam28 {lden num kq dbias B L : ℤ}
    (hlden : |lden| < 2 * B) (hnum0 : -B < num) (hnum1 : num < 2 * B)
    (hkq0 : 0 ≤ kq) (hkq : 100 * kq < 303 * B)
    (hdb_lo : 171 * B < 100 * dbias) (hdb_hi : 100 * dbias < 172 * B)
    (hlcm : 1065 * B < 100 * L) :
    2 * |lden - num - kq + dbias| < L := by
  have hl1 : -(2 * B) < lden := (abs_lt.mp hlden).1
  have hl2 : lden < 2 * B := (abs_lt.mp hlden).2
  rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_lt]
  constructor <;> linarith

private theorem addLam_abs_bound {lam klam : ℕ} {denZ numZ : ℤ}
    (hlam : lam < 2 ^ 254) (hklam : klam < 2 ^ 256)
    (hden : |denZ| < 2 * (2 ^ 254 : ℤ))
    (hnum0 : -(2 ^ 508 : ℤ) < numZ) (hnum1 : numZ < 2 * (2 ^ 508 : ℤ)) :
    2 * |((lam : ℤ) * denZ) - numZ - (q : ℤ) * (klam : ℤ) + (dblBiasQ : ℤ)| < (rnsLimitTrunc 32 : ℤ) := by
  have hkq : (100 : ℤ) * ((q : ℤ) * (klam : ℤ)) < 303 * (2 ^ 508 : ℤ) := by
    have hkZ : (klam : ℤ) < (2 ^ 256 : ℤ) := by exact_mod_cast hklam
    have hmul : (q : ℤ) * (klam : ℤ) < (q : ℤ) * (2 ^ 256 : ℤ) :=
      mul_lt_mul_of_pos_left hkZ (by exact_mod_cast q_pos)
    have hq303 : (100 : ℤ) * ((q : ℤ) * (2 ^ 256 : ℤ)) < 303 * (2 ^ 508 : ℤ) := by
      exact_mod_cast q_mul_2_256_lt_303_add
    linarith
  exact lin_addLam28 (mul_word254_two254_lt hlam hden) hnum0 hnum1 (by positivity) hkq
    (by exact_mod_cast dblBiasQ_gt_171_100) (by exact_mod_cast dblBiasQ_lt_172_100) rnsLimitTrunc32_gt_add_Z



def weierX3StepRnsRetHigh (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let r ← highX3NZ lam x1 x2 lamR x1R x2R
  assertLtQ r.1
  pure r

def weierX3StepRnsRetHighCost : Count := highX3NZCost + ⟨253, 254⟩

def weierX3StepRnsRetHighElab : ℕ := highX3NZElab + 253

theorem weierX3StepRnsRetHigh_cost (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    CostIs (weierX3StepRnsRetHigh lam x1 x2 lamR x1R x2R) weierX3StepRnsRetHighCost :=
  costIs_eq
    (CostIs.bind (highX3NZ_cost lam x1 x2 lamR x1R x2R) fun r =>
     CostIs.bind (assertLtQ_cost r.1) fun _ => CostIs.pure r)
    (by simp only [weierX3StepRnsRetHighCost, count_add_zero])

theorem weierX3StepRnsRetHigh_elab (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal) :
    ElabSpec (weierX3StepRnsRetHigh lam x1 x2 lamR x1R x2R) weierX3StepRnsRetHighElab :=
  ElabSpec.eq
    (ElabSpec.bind (highX3NZ_elab lam x1 x2 lamR x1R x2R) fun r =>
     ElabSpec.bind (assertLtQ_elab r.1) fun _ => ElabSpec.pure r)
    (by simp only [weierX3StepRnsRetHighElab, Nat.add_assoc])

theorem weierX3StepRnsRetHigh_checked {aff : Prop} (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW lam)
    (hlamR : aff → RnsAffine lamR) (hx1R : aff → RnsAffine x1R) (hx2R : aff → RnsAffine x2R) :
    Checked aff (weierX3StepRnsRetHigh lam x1 x2 lamR x1R x2R)
      (fun r => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (highX3NZ_checked lam x1 x2 lamR x1R x2R hlam hlamR hx1R hx2R) fun r hr =>
  Checked.bind (assertLtQ_checked r.1 (fun h => (hr h).1)) fun _ _ =>
  Checked.pure r hr

theorem weierX3StepRnsRetHigh_safe {m : ℕ} (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : ReadsW m lam) (hx1 : ReadsW m x1) (hx2 : ReadsW m x2)
    (hlamR : RnsReads m lamR) (hx1R : RnsReads m x1R) (hx2R : RnsReads m x2R) :
    Safe m (weierX3StepRnsRetHigh lam x1 x2 lamR x1R x2R) (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) := by
  refine Safe.bind (highX3NZ_safe lam x1 x2 lamR x1R x2R hlam hx1 hx2 hlamR hx1R hx2R) fun m1 h1 r hr => ?_
  refine Safe.bind (assertLtQ_safe r.1 hr.1) fun m2 h2 _ _ => ?_
  exact Safe.pure r fun _ hk => ⟨readsW_mono hr.1 (le_trans h2 hk),
    rnsReads_mono (le_trans h2 hk) hr.2⟩

theorem weierX3StepRnsRetHigh_sound (env : Environment K) (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hx1R : RnsRepresents env x1R (wordVal env x1))
    (hx2R : RnsRepresents env x2R (wordVal env x2)) :
    soundJudge env (weierX3StepRnsRetHigh lam x1 x2 lamR x1R x2R) (fun r =>
      wordVal env r.1 < q ∧
      (wordVal env r.1 : Fq) = (wordVal env lam : Fq) ^ 2 - (wordVal env x1 : Fq) - (wordVal env x2 : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold weierX3StepRnsRetHigh
  refine soundJudge.bind (highX3NZ_sound env lam x1 x2 lamR x1R x2R hlamR hx1R hx2R) fun r hr => ?_
  refine soundJudge.bind (assertLtQ_sound env r.1) fun _ hlt => ?_
  exact soundJudge.pure r ⟨hlt, hr.1, hr.2⟩

theorem weierX3StepRnsRetHigh_complete (env : ProverEnvironment K) (lam x1 x2 : Word 254) (lamR x1R x2R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx1R : RnsRepresents env.toEnvironment x1R (wordVal env.toEnvironment x1))
    (hx2R : RnsRepresents env.toEnvironment x2R (wordVal env.toEnvironment x2)) :
    completeJudge env (weierX3StepRnsRetHigh lam x1 x2 lamR x1R x2R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) ^ 2 - (wordVal env.toEnvironment x1 : Fq) - (wordVal env.toEnvironment x2 : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold weierX3StepRnsRetHigh
  refine completeJudge.bind (highX3NZ_complete env lam x1 x2 lamR x1R x2R hlam hx1 hx2 hlamR hx1R hx2R) fun r hr => ?_
  refine completeJudge.bind (assertLtQ_complete env r.1 hr.1) fun _ _ => ?_
  exact completeJudge.pure r hr

/-! ## 6. `weierAddRns` (`179,286` allocs) -/

def weierAddRnsPre (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire) : Circuit K MontRnsWire := do
  let eqU ← isEqWordFast p.1 qm.1
  let eqV ← isEqWordFast p.2.1 qm.2.1
  let isV0 ← pure isV0
  let bothFin ← andGate ((1 : Wire) + p.2.2.1) ((1 : Wire) + qm.2.2)
  let bothFinEqU ← andGate bothFin eqU
  let neqVOrV0 ← orGate ((1 : Wire) + eqV) isV0
  let isNeg ← andGate bothFinEqU neqVOrV0
  let eqVAndNz ← andGate eqV ((1 : Wire) + isV0)
  let isDbl ← andGate bothFinEqU eqVAndNz
  let bothInf ← andGate p.2.2.1 qm.2.2
  let outInf ← orGate bothInf isNeg
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  let u1SqR ← rnsSqr p.2.2.2.1
  let dNumR ← rnsMulConstAddConst 3 aW_nat u1SqR
  let dDenR ← rnsMul2Fast p.2.2.2.2
  let aNumR ← rnsSub v2R p.2.2.2.2
  let aDenR ← rnsSub u2R p.2.2.2.1
  let numR ← muxRns isDbl dNumR aNumR
  let denR ← muxRns isDbl dDenR aDenR
  let denSafeR ← muxRns skipDiv (constRns 1) denR
  let (lam, klam) ← witnessPair510 (weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv)
  let lamR ← toRns lam
  let klamR ← fastToRns klam
  rnsAssertQuadLinZeroP2 (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
  let (u3, u3R) ← weierX3StepRnsRetHigh lam p.1 qm.1 lamR p.2.2.2.1 u2R
  let (v3, v3R) ← montY3StepRnsSubRet lam p.1 u3 p.2.1 lamR p.2.2.2.1 u3R p.2.2.2.2
  let uMid ← muxWord qm.2.2 p.1 u3
  let vMid ← muxWord qm.2.2 p.2.1 v3
  let uOut ← muxWord p.2.2.1 qm.1 uMid
  let vOut ← muxWord p.2.2.1 qm.2.1 vMid
  let uMidR ← muxRns qm.2.2 p.2.2.2.1 u3R
  let vMidR ← muxRns qm.2.2 p.2.2.2.2 v3R
  let uOutR ← muxRns p.2.2.1 u2R uMidR
  let vOutR ← muxRns p.2.2.1 v2R vMidR
  pure (uOut, vOut, outInf, uOutR, vOutR)

def weierAddRnsPreCost : Count :=
  ⟨253, 253⟩ + ⟨253, 253⟩ +
  ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ +
  rnsSqrCost + rnsMulConstAddConstCost 3 aW_nat +
  rnsMul2FastCost + rnsSubCost + rnsSubCost +
  ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩ +
  ⟨510, 0⟩ + toRnsCost 254 + fastToRnsCost 256 +
  rnsAssertQuadLinZeroP2Cost 32 .mul 0 1 q (dblBiasQ : ℤ) +
  weierX3StepRnsRetHighCost + montY3StepRnsSubRetCost +
  ⟨254, 254⟩ + ⟨254, 254⟩ + ⟨254, 254⟩ + ⟨254, 254⟩ +
  ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩

def weierAddRnsPreElab : ℕ :=
  253 + 253 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  rnsSqrElab + rnsMulConstAddConstElab 3 aW_nat +
  rnsMul2FastElab + rnsSubElab + rnsSubElab +
  muxRnsWidth + muxRnsWidth + muxRnsWidth +
  510 + toRnsElab 254 + fastToRnsElab 256 +
  rnsAssertQuadLinZeroP2Elab 32 .mul 0 1 q (dblBiasQ : ℤ) +
  weierX3StepRnsRetHighElab + montY3StepRnsSubRetElab +
  254 + 254 + 254 + 254 +
  muxRnsWidth + muxRnsWidth + muxRnsWidth + muxRnsWidth

theorem weierAddRnsPre_cost (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire) :
    CostIs (weierAddRnsPre p qm u2R v2R isV0) weierAddRnsPreCost :=
  costIs_eq
    (CostIs.bind (isEqWordFast_cost p.1 qm.1) fun eqU =>
     CostIs.bind (isEqWordFast_cost p.2.1 qm.2.1) fun eqV =>
     CostIs.bind (CostIs.pure isV0) fun isV0 =>
     CostIs.bind (andGate_cost _ _) fun bothFin =>
     CostIs.bind (andGate_cost bothFin eqU) fun bothFinEqU =>
     CostIs.bind (orGate_cost _ isV0) fun neqVOrV0 =>
     CostIs.bind (andGate_cost bothFinEqU neqVOrV0) fun isNeg =>
     CostIs.bind (andGate_cost eqV _) fun eqVAndNz =>
     CostIs.bind (andGate_cost bothFinEqU eqVAndNz) fun isDbl =>
     CostIs.bind (andGate_cost p.2.2.1 qm.2.2) fun bothInf =>
     CostIs.bind (orGate_cost bothInf isNeg) fun outInf =>
     let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
     CostIs.bind (rnsSqr_cost p.2.2.2.1) fun u1SqR =>
     CostIs.bind (rnsMulConstAddConst_cost 3 aW_nat u1SqR) fun dNumR =>
     CostIs.bind (rnsMul2Fast_cost p.2.2.2.2) fun dDenR =>
     CostIs.bind (rnsSub_cost v2R p.2.2.2.2) fun aNumR =>
     CostIs.bind (rnsSub_cost u2R p.2.2.2.1) fun aDenR =>
     CostIs.bind (muxRns_cost isDbl dNumR aNumR) fun numR =>
     CostIs.bind (muxRns_cost isDbl dDenR aDenR) fun denR =>
     CostIs.bind (muxRns_cost skipDiv (constRns 1) denR) fun denSafeR =>
     CostIs.bind (witnessPair510_cost _) fun plam =>
     CostIs.bind (toRns_cost plam.1) fun lamR =>
     CostIs.bind (fastToRns_cost plam.2) fun klamR =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 32 .mul 0 1 q (dblBiasQ : ℤ))
       (rnsAssertQuadLinZeroP2_cost (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)) rfl) fun _ =>
     CostIs.bind (weierX3StepRnsRetHigh_cost plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R) fun pu3 =>
     CostIs.bind (montY3StepRnsSubRet_cost plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2) fun pv3 =>
     CostIs.bind (muxWord_cost qm.2.2 p.1 pu3.1) fun uMid =>
     CostIs.bind (muxWord_cost qm.2.2 p.2.1 pv3.1) fun vMid =>
     CostIs.bind (muxWord_cost p.2.2.1 qm.1 uMid) fun uOut =>
     CostIs.bind (muxWord_cost p.2.2.1 qm.2.1 vMid) fun vOut =>
     CostIs.bind (muxRns_cost qm.2.2 p.2.2.2.1 pu3.2) fun uMidR =>
     CostIs.bind (muxRns_cost qm.2.2 p.2.2.2.2 pv3.2) fun vMidR =>
     CostIs.bind (muxRns_cost p.2.2.1 u2R uMidR) fun uOutR =>
     CostIs.bind (muxRns_cost p.2.2.1 v2R vMidR) fun vOutR =>
     CostIs.pure _)
    (by simp only [weierAddRnsPreCost, count_add_zero, count_add_assoc, Count.zero_add, Nat.reduceSub])

theorem weierAddRnsPre_elab (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire) :
    ElabSpec (weierAddRnsPre p qm u2R v2R isV0) weierAddRnsPreElab :=
  ElabSpec.eq
    (ElabSpec.bind (isEqWordFast_elab p.1 qm.1) fun eqU =>
     ElabSpec.bind (isEqWordFast_elab p.2.1 qm.2.1) fun eqV =>
     ElabSpec.bind (ElabSpec.pure isV0) fun isV0 =>
     ElabSpec.bind (andGate_elab _ _) fun bothFin =>
     ElabSpec.bind (andGate_elab bothFin eqU) fun bothFinEqU =>
     ElabSpec.bind (orGate_elab _ isV0) fun neqVOrV0 =>
     ElabSpec.bind (andGate_elab bothFinEqU neqVOrV0) fun isNeg =>
     ElabSpec.bind (andGate_elab eqV _) fun eqVAndNz =>
     ElabSpec.bind (andGate_elab bothFinEqU eqVAndNz) fun isDbl =>
     ElabSpec.bind (andGate_elab p.2.2.1 qm.2.2) fun bothInf =>
     ElabSpec.bind (orGate_elab bothInf isNeg) fun outInf =>
     let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
     ElabSpec.bind (rnsSqr_elab p.2.2.2.1) fun u1SqR =>
     ElabSpec.bind (rnsMulConstAddConst_elab 3 aW_nat u1SqR) fun dNumR =>
     ElabSpec.bind (rnsMul2Fast_elab p.2.2.2.2) fun dDenR =>
     ElabSpec.bind (rnsSub_elab v2R p.2.2.2.2) fun aNumR =>
     ElabSpec.bind (rnsSub_elab u2R p.2.2.2.1) fun aDenR =>
     ElabSpec.bind (muxRns_elab isDbl dNumR aNumR) fun numR =>
     ElabSpec.bind (muxRns_elab isDbl dDenR aDenR) fun denR =>
     ElabSpec.bind (muxRns_elab skipDiv (constRns 1) denR) fun denSafeR =>
     ElabSpec.bind (witnessPair510_elab _) fun plam =>
     ElabSpec.bind (toRns_elab plam.1) fun lamR =>
     ElabSpec.bind (fastToRns_elab plam.2) fun klamR =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 32 .mul 0 1 q (dblBiasQ : ℤ))
       (rnsAssertQuadLinZeroP2_elab (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)) rfl) fun _ =>
     ElabSpec.bind (weierX3StepRnsRetHigh_elab plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R) fun pu3 =>
     ElabSpec.bind (montY3StepRnsSubRet_elab plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2) fun pv3 =>
     ElabSpec.bind (muxWord_elab qm.2.2 p.1 pu3.1) fun uMid =>
     ElabSpec.bind (muxWord_elab qm.2.2 p.2.1 pv3.1) fun vMid =>
     ElabSpec.bind (muxWord_elab p.2.2.1 qm.1 uMid) fun uOut =>
     ElabSpec.bind (muxWord_elab p.2.2.1 qm.2.1 vMid) fun vOut =>
     ElabSpec.bind (muxRns_elab qm.2.2 p.2.2.2.1 pu3.2) fun uMidR =>
     ElabSpec.bind (muxRns_elab qm.2.2 p.2.2.2.2 pv3.2) fun vMidR =>
     ElabSpec.bind (muxRns_elab p.2.2.1 u2R uMidR) fun uOutR =>
     ElabSpec.bind (muxRns_elab p.2.2.1 v2R vMidR) fun vOutR =>
     ElabSpec.pure _)
    (by simp only [weierAddRnsPreElab, Nat.add_zero, Nat.add_assoc, Nat.zero_add, Nat.reduceSub])

theorem weierAddRnsPre_checked {aff : Prop} (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire)
    (hp : aff → AffineMR p) (hq : aff → AffineM qm)
    (hu2R : aff → RnsAffine u2R) (hv2R : aff → RnsAffine v2R) (hisV0 : aff → Affine isV0) :
    Checked aff (weierAddRnsPre p qm u2R v2R isV0) AffineMR :=
  Checked.bind (isEqWordFast_checked p.1 qm.1 (fun h => (hp h).1) (fun h => (hq h).1)) fun eqU heqU =>
  Checked.bind (isEqWordFast_checked p.2.1 qm.2.1 (fun h => (hp h).2.1) (fun h => (hq h).2.1)) fun eqV heqV =>
  Checked.bind (Checked.pure (aff := aff) (p := fun r => Affine r) isV0 (fun h => hisV0 h)) fun isV0 hisV0 =>
  Checked.bind (andGate_checked _ _ (fun h => affine_add (affine_const 1) (hp h).2.2.1) (fun h => affine_add (affine_const 1) (hq h).2.2)) fun bothFin hbothFin =>
  Checked.bind (andGate_checked bothFin eqU hbothFin heqU) fun bothFinEqU hbothFinEqU =>
  Checked.bind (orGate_checked _ isV0 (fun h => affine_add (affine_const 1) (heqV h)) hisV0) fun neqVOrV0 hneqVOrV0 =>
  Checked.bind (andGate_checked bothFinEqU neqVOrV0 hbothFinEqU hneqVOrV0) fun isNeg hisNeg =>
  Checked.bind (andGate_checked eqV _ heqV (fun h => affine_add (affine_const 1) (hisV0 h))) fun eqVAndNz heqVAndNz =>
  Checked.bind (andGate_checked bothFinEqU eqVAndNz hbothFinEqU heqVAndNz) fun isDbl hisDbl =>
  Checked.bind (andGate_checked p.2.2.1 qm.2.2 (fun h => (hp h).2.2.1) (fun h => (hq h).2.2)) fun bothInf hbothInf =>
  Checked.bind (orGate_checked bothInf isNeg hbothInf hisNeg) fun outInf houtInf =>
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  have hskipDiv : aff → Affine skipDiv := fun h => affine_add (affine_add ((hp h).2.2.1) ((hq h).2.2)) (houtInf h)
  Checked.bind (rnsSqr_checked (fun h => (hp h).2.2.2.1)) fun u1SqR hu1SqR =>
  Checked.bind (rnsMulConstAddConst_checked 3 aW_nat hu1SqR) fun dNumR hdNumR =>
  Checked.bind (rnsMul2Fast_checked (fun h => (hp h).2.2.2.2)) fun dDenR hdDenR =>
  Checked.bind (rnsSub_checked hv2R (fun h => (hp h).2.2.2.2)) fun aNumR haNumR =>
  Checked.bind (rnsSub_checked hu2R (fun h => (hp h).2.2.2.1)) fun aDenR haDenR =>
  Checked.bind (muxRns_checked isDbl dNumR aNumR hisDbl hdNumR haNumR) fun numR hnumR =>
  Checked.bind (muxRns_checked isDbl dDenR aDenR hisDbl hdDenR haDenR) fun denR hdenR =>
  Checked.bind (muxRns_checked skipDiv (constRns 1) denR hskipDiv (fun _ => constRns_affine 1) hdenR) fun denSafeR hdenSafeR =>
  Checked.bind (witnessPair510_checked _ (isIR_weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (fastToRns_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
    (fun h => ⟨hlamR h, hdenSafeR h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; exact hnumR h)
    hklamR) fun _ _ =>
  Checked.bind (weierX3StepRnsRetHigh_checked plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R
    (fun h => (hplam h).1) hlamR (fun h => (hp h).2.2.2.1) hu2R) fun pu3 hpu3 =>
  Checked.bind (montY3StepRnsSubRet_checked plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
    hlamR (fun h => (hp h).2.2.2.1) (fun h => (hpu3 h).2) (fun h => (hp h).2.2.2.2)) fun pv3 hpv3 =>
  Checked.bind (muxWord_checked qm.2.2 p.1 pu3.1 (fun h => (hq h).2.2) (fun h => (hp h).1) (fun h => (hpu3 h).1)) fun uMid huMid =>
  Checked.bind (muxWord_checked qm.2.2 p.2.1 pv3.1 (fun h => (hq h).2.2) (fun h => (hp h).2.1) (fun h => (hpv3 h).1)) fun vMid hvMid =>
  Checked.bind (muxWord_checked p.2.2.1 qm.1 uMid (fun h => (hp h).2.2.1) (fun h => (hq h).1) huMid) fun uOut huOut =>
  Checked.bind (muxWord_checked p.2.2.1 qm.2.1 vMid (fun h => (hp h).2.2.1) (fun h => (hq h).2.1) hvMid) fun vOut hvOut =>
  Checked.bind (muxRns_checked qm.2.2 p.2.2.2.1 pu3.2 (fun h => (hq h).2.2) (fun h => (hp h).2.2.2.1) (fun h => (hpu3 h).2)) fun uMidR huMidR =>
  Checked.bind (muxRns_checked qm.2.2 p.2.2.2.2 pv3.2 (fun h => (hq h).2.2) (fun h => (hp h).2.2.2.2) (fun h => (hpv3 h).2)) fun vMidR hvMidR =>
  Checked.bind (muxRns_checked p.2.2.1 u2R uMidR (fun h => (hp h).2.2.1) hu2R huMidR) fun uOutR huOutR =>
  Checked.bind (muxRns_checked p.2.2.1 v2R vMidR (fun h => (hp h).2.2.1) hv2R hvMidR) fun vOutR hvOutR =>
  Checked.pure (uOut, vOut, outInf, uOutR, vOutR) fun h =>
    ⟨huOut h, hvOut h, houtInf h, huOutR h, hvOutR h⟩

theorem weierAddRnsPre_safe {k : ℕ} (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire)
    (hp : ReadsMR k p) (hq : ReadsM k qm)
    (hu2R : RnsReads k u2R) (hv2R : RnsReads k v2R) (hisV0 : Reads k isV0) :
    Safe k (weierAddRnsPre p qm u2R v2R isV0) ReadsMR := by
  refine Safe.bind (isEqWordFast_safe p.1 qm.1 hp.1 hq.1) fun m1 h1 eqU heqU => ?_
  have hp1 := readsMR_mono hp h1; have hq1 := readsM_mono hq h1
  refine Safe.bind (isEqWordFast_safe p.2.1 qm.2.1 hp1.2.1 hq1.2.1) fun m2 h2 eqV heqV => ?_
  have hp2 := readsMR_mono hp1 h2; have hq2 := readsM_mono hq1 h2; have heqU2 := heqU.mono h2
  refine Safe.bind (Safe.pure (p := fun k' r => Reads k' r) isV0 (fun k' hk' => hisV0.mono (le_trans (le_trans h1 h2) hk'))) fun m3 h3 isV0 hisV0 => ?_
  have hp3 := readsMR_mono hp2 h3; have hq3 := readsM_mono hq2 h3
  have heqU3 := heqU2.mono h3; have heqV3 := heqV.mono h3
  refine Safe.bind (andGate_safe _ _ (Reads.add (Reads.const m3 1) hp3.2.2.1) (Reads.add (Reads.const m3 1) hq3.2.2)) fun m4 h4 bothFin hbothFin => ?_
  have hp4 := readsMR_mono hp3 h4; have hq4 := readsM_mono hq3 h4
  have heqU4 := heqU3.mono h4; have heqV4 := heqV3.mono h4; have hisV04 := hisV0.mono h4
  refine Safe.bind (andGate_safe bothFin eqU hbothFin heqU4) fun m5 h5 bothFinEqU hbothFinEqU => ?_
  have hp5 := readsMR_mono hp4 h5; have hq5 := readsM_mono hq4 h5
  have heqV5 := heqV4.mono h5; have hisV05 := hisV04.mono h5
  refine Safe.bind (orGate_safe _ isV0 (Reads.add (Reads.const m5 1) heqV5) hisV05) fun m6 h6 neqVOrV0 hneqVOrV0 => ?_
  have hp6 := readsMR_mono hp5 h6; have hq6 := readsM_mono hq5 h6
  have heqV6 := heqV5.mono h6; have hisV06 := hisV05.mono h6; have hbfu6 := hbothFinEqU.mono h6
  refine Safe.bind (andGate_safe bothFinEqU neqVOrV0 hbfu6 hneqVOrV0) fun m7 h7 isNeg hisNeg => ?_
  have hp7 := readsMR_mono hp6 h7; have hq7 := readsM_mono hq6 h7
  have heqV7 := heqV6.mono h7; have hisV07 := hisV06.mono h7; have hbfu7 := hbfu6.mono h7
  refine Safe.bind (andGate_safe eqV _ heqV7 (Reads.add (Reads.const m7 1) hisV07)) fun m8 h8 eqVAndNz heqVAndNz => ?_
  have hp8 := readsMR_mono hp7 h8; have hq8 := readsM_mono hq7 h8
  have hbfu8 := hbfu7.mono h8; have hisNeg8 := hisNeg.mono h8
  refine Safe.bind (andGate_safe bothFinEqU eqVAndNz hbfu8 heqVAndNz) fun m9 h9 isDbl hisDbl => ?_
  have hp9 := readsMR_mono hp8 h9; have hq9 := readsM_mono hq8 h9; have hisNeg9 := hisNeg8.mono h9
  refine Safe.bind (andGate_safe p.2.2.1 qm.2.2 hp9.2.2.1 hq9.2.2) fun m10 h10 bothInf hbothInf => ?_
  have hp10 := readsMR_mono hp9 h10; have hq10 := readsM_mono hq9 h10
  have hisNeg10 := hisNeg9.mono h10; have hisDbl10 := hisDbl.mono h10
  refine Safe.bind (orGate_safe bothInf isNeg hbothInf hisNeg10) fun m11 h11 outInf houtInf => ?_
  have hp11 := readsMR_mono hp10 h11; have hq11 := readsM_mono hq10 h11
  have hisNeg11 := hisNeg10.mono h11; have hisDbl11 := hisDbl10.mono h11
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  have hskipDiv : Reads m11 skipDiv := (Reads.add hp11.2.2.1 hq11.2.2).add houtInf
  have hp15 := hp11; have hq15 := hq11
  have hisDbl15 := hisDbl11; have houtInf15 := houtInf; have hskip15 := hskipDiv
  have hu2R15 := rnsReads_mono (by omega : k ≤ m11) hu2R
  have hv2R := rnsReads_mono (by omega : k ≤ m11) hv2R
  refine Safe.bind (rnsSqr_safe hp15.2.2.2.1) fun m16 h16 u1SqR hu1SqR => ?_
  have hp16 := readsMR_mono hp15 h16; have hq16 := readsM_mono hq15 h16
  have hisDbl16 := hisDbl15.mono h16; have houtInf16 := houtInf15.mono h16; have hskip16 := hskip15.mono h16
  have hu2R16 := rnsReads_mono h16 hu2R15; have hv2R16 := rnsReads_mono h16 hv2R
  refine Safe.bind (rnsMulConstAddConst_safe 3 aW_nat hu1SqR) fun m20 h20 dNumR hdNumR => ?_
  have hp20 := readsMR_mono hp16 h20; have hq20 := readsM_mono hq16 h20
  have hisDbl20 := hisDbl16.mono h20; have houtInf20 := houtInf16.mono h20; have hskip20 := hskip16.mono h20
  have hu2R20 := rnsReads_mono h20 hu2R16; have hv2R20 := rnsReads_mono h20 hv2R16
  refine Safe.bind (rnsMul2Fast_safe hp20.2.2.2.2) fun m21 h21 dDenR hdDenR => ?_
  have hp21 := readsMR_mono hp20 h21; have hq21 := readsM_mono hq20 h21
  have hisDbl21 := hisDbl20.mono h21; have houtInf21 := houtInf20.mono h21; have hskip21 := hskip20.mono h21
  have hu2R21 := rnsReads_mono h21 hu2R20; have hv2R21 := rnsReads_mono h21 hv2R20
  have hdNum21 := rnsReads_mono h21 hdNumR
  refine Safe.bind (rnsSub_safe hv2R21 hp21.2.2.2.2) fun m22 h22 aNumR haNumR => ?_
  have hp22 := readsMR_mono hp21 h22; have hq22 := readsM_mono hq21 h22
  have hisDbl22 := hisDbl21.mono h22; have houtInf22 := houtInf21.mono h22; have hskip22 := hskip21.mono h22
  have hu2R22 := rnsReads_mono h22 hu2R21; have hv2R22 := rnsReads_mono h22 hv2R21
  have hdNum22 := rnsReads_mono h22 hdNum21; have hdDen22 := rnsReads_mono h22 hdDenR
  refine Safe.bind (rnsSub_safe hu2R22 hp22.2.2.2.1) fun m23 h23 aDenR haDenR => ?_
  have hp23 := readsMR_mono hp22 h23; have hq23 := readsM_mono hq22 h23
  have hisDbl23 := hisDbl22.mono h23; have houtInf23 := houtInf22.mono h23; have hskip23 := hskip22.mono h23
  have hu2R23 := rnsReads_mono h23 hu2R22; have hv2R23 := rnsReads_mono h23 hv2R22
  have hdNum23 := rnsReads_mono h23 hdNum22; have hdDen23 := rnsReads_mono h23 hdDen22
  have haNum23 := rnsReads_mono h23 haNumR
  refine Safe.bind (muxRns_safe isDbl dNumR aNumR hisDbl23 hdNum23 haNum23) fun m24 h24 numR hnumR => ?_
  have hp24 := readsMR_mono hp23 h24; have hq24 := readsM_mono hq23 h24
  have hisDbl24 := hisDbl23.mono h24; have houtInf24 := houtInf23.mono h24; have hskip24 := hskip23.mono h24
  have hu2R24 := rnsReads_mono h24 hu2R23; have hv2R24 := rnsReads_mono h24 hv2R23
  have hdDen24 := rnsReads_mono h24 hdDen23; have haDen24 := rnsReads_mono h24 haDenR
  refine Safe.bind (muxRns_safe isDbl dDenR aDenR hisDbl24 hdDen24 haDen24) fun m25 h25 denR hdenR => ?_
  have hp25 := readsMR_mono hp24 h25; have hq25 := readsM_mono hq24 h25
  have hisDbl25 := hisDbl24.mono h25; have houtInf25 := houtInf24.mono h25; have hskip25 := hskip24.mono h25
  have hu2R25 := rnsReads_mono h25 hu2R24; have hv2R25 := rnsReads_mono h25 hv2R24
  have hnumR25 := rnsReads_mono h25 hnumR
  refine Safe.bind (muxRns_safe skipDiv (constRns 1) denR hskip25 (constRns_reads m25 1) hdenR) fun m26 h26 denSafeR hdenSafeR => ?_
  have hp26 := readsMR_mono hp25 h26; have hq26 := readsM_mono hq25 h26
  have hisDbl26 := hisDbl25.mono h26; have houtInf26 := houtInf25.mono h26; have hskip26 := hskip25.mono h26
  have hu2R26 := rnsReads_mono h26 hu2R25; have hv2R26 := rnsReads_mono h26 hv2R25
  have hnumR26 := rnsReads_mono h26 hnumR25
  refine Safe.bind (witnessPair510_safe (weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv)
    (fun k' hk _ _ hag =>
      eval_weierAddLamIR_congr p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv
        (fun i hi => (hp26.1 i hi).mono hk _ _ hag)
        (fun i hi => (hp26.2.1 i hi).mono hk _ _ hag)
        (fun i hi => (hq26.1 i hi).mono hk _ _ hag)
        (fun i hi => (hq26.2.1 i hi).mono hk _ _ hag)
        (hisDbl26.mono hk _ _ hag)
        (hskip26.mono hk _ _ hag))) fun m27 h27 plam hplam => ?_
  have hp27 := readsMR_mono hp26 h27; have hq27 := readsM_mono hq26 h27
  have houtInf27 := houtInf26.mono h27
  have hu2R27 := rnsReads_mono h27 hu2R26; have hv2R27 := rnsReads_mono h27 hv2R26
  have hnumR27 := rnsReads_mono h27 hnumR26; have hdenSafe27 := rnsReads_mono h27 hdenSafeR
  refine Safe.bind (toRns_safe hplam.1) fun m28 h28 lamR hlamR => ?_
  have hp28 := readsMR_mono hp27 h28; have hq28 := readsM_mono hq27 h28
  have houtInf28 := houtInf27.mono h28
  have hu2R28 := rnsReads_mono h28 hu2R27; have hv2R28 := rnsReads_mono h28 hv2R27
  have hnumR28 := rnsReads_mono h28 hnumR27; have hdenSafe28 := rnsReads_mono h28 hdenSafe27
  have hplam28 := And.intro (readsW_mono hplam.1 h28) (readsW_mono hplam.2 h28)
  refine Safe.bind (fastToRns_safe hplam28.2) fun m29 h29 klamR hklamR => ?_
  have hp29 := readsMR_mono hp28 h29; have hq29 := readsM_mono hq28 h29
  have houtInf29 := houtInf28.mono h29
  have hu2R29 := rnsReads_mono h29 hu2R28; have hv2R29 := rnsReads_mono h29 hv2R28
  have hnumR29 := rnsReads_mono h29 hnumR28; have hdenSafe29 := rnsReads_mono h29 hdenSafe28
  have hlamR29 := rnsReads_mono h29 hlamR; have hplam29 := readsW_mono hplam28.1 h29
  refine Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
    ⟨hlamR29, hdenSafe29⟩ (fun _ hx => by simp at hx)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; exact hnumR29)
    hklamR) fun m30 h30 _ _ => ?_
  have hp31 := readsMR_mono hp29 h30; have hq31 := readsM_mono hq29 h30
  have houtInf31 := houtInf29.mono h30
  have hu2R31 := rnsReads_mono h30 hu2R29; have hv2R31 := rnsReads_mono h30 hv2R29
  have hlamR31 := rnsReads_mono h30 hlamR29; have hplam31 := readsW_mono hplam29 h30
  refine Safe.bind (weierX3StepRnsRetHigh_safe plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R
    hplam31 hp31.1 hq31.1 hlamR31 hp31.2.2.2.1 hu2R31) fun m32 h32 pu3 hpu3 => ?_
  have hp32 := readsMR_mono hp31 h32; have hq32 := readsM_mono hq31 h32
  have houtInf32 := houtInf31.mono h32
  have hu2R32 := rnsReads_mono h32 hu2R31; have hv2R32 := rnsReads_mono h32 hv2R31
  have hlamR32 := rnsReads_mono h32 hlamR31; have hplam32 := readsW_mono hplam31 h32
  refine Safe.bind (montY3StepRnsSubRet_safe plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
    hplam32 hp32.1 hpu3.1 hp32.2.1 hlamR32 hp32.2.2.2.1 hpu3.2 hp32.2.2.2.2) fun m33 h33 pv3 hpv3 => ?_
  have hp33 := readsMR_mono hp32 h33; have hq33 := readsM_mono hq32 h33
  have houtInf33 := houtInf32.mono h33
  have hu2R33 := rnsReads_mono h33 hu2R32; have hv2R33 := rnsReads_mono h33 hv2R32
  have hu3_33 := readsW_mono hpu3.1 h33; have hu3R_33 := rnsReads_mono h33 hpu3.2
  refine Safe.bind (muxWord_safe qm.2.2 p.1 pu3.1 hq33.2.2 hp33.1 hu3_33) fun m34 h34 uMid huMid => ?_
  have hp34 := readsMR_mono hp33 h34; have hq34 := readsM_mono hq33 h34
  have houtInf34 := houtInf33.mono h34
  have hu2R34 := rnsReads_mono h34 hu2R33; have hv2R34 := rnsReads_mono h34 hv2R33
  have hu3R_34 := rnsReads_mono h34 hu3R_33; have hv3_34 := readsW_mono hpv3.1 h34; have hv3R_34 := rnsReads_mono h34 hpv3.2
  refine Safe.bind (muxWord_safe qm.2.2 p.2.1 pv3.1 hq34.2.2 hp34.2.1 hv3_34) fun m35 h35 vMid hvMid => ?_
  have hp35 := readsMR_mono hp34 h35; have hq35 := readsM_mono hq34 h35
  have houtInf35 := houtInf34.mono h35
  have hu2R35 := rnsReads_mono h35 hu2R34; have hv2R35 := rnsReads_mono h35 hv2R34
  have hu3R_35 := rnsReads_mono h35 hu3R_34; have hv3R_35 := rnsReads_mono h35 hv3R_34
  have huMid35 := readsW_mono huMid h35
  refine Safe.bind (muxWord_safe p.2.2.1 qm.1 uMid hp35.2.2.1 hq35.1 huMid35) fun m36 h36 uOut huOut => ?_
  have hp36 := readsMR_mono hp35 h36; have hq36 := readsM_mono hq35 h36
  have houtInf36 := houtInf35.mono h36
  have hu2R36 := rnsReads_mono h36 hu2R35; have hv2R36 := rnsReads_mono h36 hv2R35
  have hu3R_36 := rnsReads_mono h36 hu3R_35; have hv3R_36 := rnsReads_mono h36 hv3R_35
  have hvMid36 := readsW_mono hvMid h36; have huOut36 := readsW_mono huOut (le_refl _)
  refine Safe.bind (muxWord_safe p.2.2.1 qm.2.1 vMid hp36.2.2.1 hq36.2.1 hvMid36) fun m37 h37 vOut hvOut => ?_
  have hp37 := readsMR_mono hp36 h37; have hq37 := readsM_mono hq36 h37
  have houtInf37 := houtInf36.mono h37
  have hu2R37 := rnsReads_mono h37 hu2R36; have hv2R37 := rnsReads_mono h37 hv2R36
  have hu3R_37 := rnsReads_mono h37 hu3R_36; have hv3R_37 := rnsReads_mono h37 hv3R_36
  have huOut37 := readsW_mono huOut36 h37; have hvOut37 := readsW_mono hvOut (le_refl _)
  refine Safe.bind (muxRns_safe qm.2.2 p.2.2.2.1 pu3.2 hq37.2.2 hp37.2.2.2.1 hu3R_37) fun m38 h38 uMidR huMidR => ?_
  have hp38 := readsMR_mono hp37 h38; have hq38 := readsM_mono hq37 h38
  have houtInf38 := houtInf37.mono h38
  have hu2R38 := rnsReads_mono h38 hu2R37; have hv2R38 := rnsReads_mono h38 hv2R37
  have hv3R_38 := rnsReads_mono h38 hv3R_37
  have huOut38 := readsW_mono huOut37 h38; have hvOut38 := readsW_mono hvOut37 h38
  refine Safe.bind (muxRns_safe qm.2.2 p.2.2.2.2 pv3.2 hq38.2.2 hp38.2.2.2.2 hv3R_38) fun m39 h39 vMidR hvMidR => ?_
  have hp39 := readsMR_mono hp38 h39
  have houtInf39 := houtInf38.mono h39
  have hu2R39 := rnsReads_mono h39 hu2R38; have hv2R39 := rnsReads_mono h39 hv2R38
  have huMidR39 := rnsReads_mono h39 huMidR
  have huOut39 := readsW_mono huOut38 h39; have hvOut39 := readsW_mono hvOut38 h39
  refine Safe.bind (muxRns_safe p.2.2.1 u2R uMidR hp39.2.2.1 hu2R39 huMidR39) fun m40 h40 uOutR huOutR => ?_
  have hp40 := readsMR_mono hp39 h40
  have houtInf40 := houtInf39.mono h40
  have hv2R40 := rnsReads_mono h40 hv2R39; have hvMidR40 := rnsReads_mono h40 hvMidR
  have huOut40 := readsW_mono huOut39 h40; have hvOut40 := readsW_mono hvOut39 h40
  have huOutR40 := rnsReads_mono (le_refl _) huOutR
  refine Safe.bind (muxRns_safe p.2.2.1 v2R vMidR hp40.2.2.1 hv2R40 hvMidR40) fun m41 h41 vOutR hvOutR => ?_
  exact Safe.pure (uOut, vOut, outInf, uOutR, vOutR) fun _ hk =>
    ⟨readsW_mono huOut40 (le_trans h41 hk), readsW_mono hvOut40 (le_trans h41 hk),
     houtInf40.mono (le_trans h41 hk),
     rnsReads_mono (le_trans h41 hk) huOutR40, rnsReads_mono hk hvOutR⟩

private theorem addLam_fq_of_Z {lam klam : ℕ} {denZ numZ : ℤ}
    (h : (lam : ℤ) * denZ - numZ - (q : ℤ) * (klam : ℤ) + (dblBiasQ : ℤ) = 0) :
    (denZ : Fq) * (lam : Fq) = (numZ : Fq) := by
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have hdb0 : ((dblBiasQ : ℤ) : Fq) = 0 := by exact_mod_cast dblBiasQ_cast_zero
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    hq0, hdb0, zero_mul, sub_zero, add_zero] at hc
  linear_combination hc

private theorem bool_eq_iff_eval (b : Bool) (w : K) (h : w = 1 ↔ b = true) :
    decide (w = 1) = b := by
  cases b <;> simp_all

private lemma lin_num_pos {u2 tu B : ℤ} (hu0 : 0 ≤ u2) (hu : u2 < B) (ht0 : 0 ≤ tu) (ht : tu < B) (h1 : 1 < B) :
    -B < 3 * u2 + tu + 1 ∧ 3 * u2 + tu + 1 < 4 * B := by
  constructor <;> linarith

private lemma lin_num_neg {v1 v2 B254 B : ℤ} (hv10 : 0 ≤ v1) (hv1 : v1 < B254)
    (hv20 : 0 ≤ v2) (hv2 : v2 < B254) (h254 : B254 < B) :
    -B < v2 - v1 ∧ v2 - v1 < 2 * B := by
  constructor <;> linarith

def WeierWireValid (env : Environment K) (P : Point) (m : MontWire) : Prop :=
  wordVal env m.1 < q ∧ wordVal env m.2.1 < q ∧ WeierRepValid P (montRepOfEnv env m)

private theorem mul_q_lt_19_32 {a : ℕ} (ha : a < q) :
    3 * ((a : ℤ) * (a : ℤ)) < 2 * (2 ^ 508 : ℤ) - (2 ^ 254 : ℤ) := by
  have haZ : (a : ℤ) < 49 * (2 ^ 248 : ℤ) := lt_trans (by exact_mod_cast ha) q_lt_49_248_Z
  have hsq : (a : ℤ) * (a : ℤ) < 2401 * (2 ^ 496 : ℤ) := by
    calc (a : ℤ) * (a : ℤ) ≤ (a : ℤ) * (49 * (2 ^ 248 : ℤ)) := mul_le_mul_of_nonneg_left (le_of_lt haZ) (Nat.cast_nonneg a)
      _ < (49 * (2 ^ 248 : ℤ)) * (49 * (2 ^ 248 : ℤ)) := mul_lt_mul_of_pos_right haZ (by positivity)
      _ = 2401 * (2 ^ 496 : ℤ) := by rw [mul_mul_mul_comm, ← pow_add]; norm_num
  have h508 : (2 ^ 508 : ℤ) = 4096 * (2 ^ 496 : ℤ) := by
    rw [show (508 : ℕ) = 12 + 496 by decide, pow_add, show (2 ^ 12 : ℤ) = 4096 by decide]
  have h254 : (2 ^ 254 : ℤ) < (2 ^ 496 : ℤ) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 254 < 496)
  have h2_508 : 2 * (2 ^ 508 : ℤ) = 8192 * (2 ^ 496 : ℤ) := by rw [h508]; ring
  have hpos : (0 : ℤ) < 2 ^ 496 := by positivity
  calc 3 * ((a : ℤ) * (a : ℤ))
      < 3 * (2401 * (2 ^ 496 : ℤ)) := mul_lt_mul_of_pos_left hsq (by decide)
    _ = 7203 * (2 ^ 496 : ℤ) := by ring
    _ < 8191 * (2 ^ 496 : ℤ) := mul_lt_mul_of_pos_right (by decide) hpos
    _ = 8192 * (2 ^ 496 : ℤ) - (2 ^ 496 : ℤ) := by ring
    _ < 2 * (2 ^ 508 : ℤ) - (2 ^ 254 : ℤ) := by rw [h2_508]; exact sub_lt_sub_left h254 _

private theorem lin_weier_num_pos {u2 aw B B254 : ℤ} (hu0 : 0 ≤ u2) (hu1 : 3 * u2 < 2 * B - B254)
    (haw0 : 0 ≤ aw) (haw1 : aw < B254) (hB0 : 0 ≤ B) :
    -B < 3 * u2 + aw ∧ 3 * u2 + aw < 2 * B :=
  ⟨by linarith, by linarith⟩

theorem weierAddRnsPre_sound (env : Environment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (u2R v2R : RnsVal) (isV0 : Wire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env P p) (hq : WeierWireValid env Q qm)
    (hu2R : RnsRepresents env u2R (wordVal env qm.1 : ℤ))
    (hv2R : RnsRepresents env v2R (wordVal env qm.2.1 : ℤ))
    (hisV0 : isV0.eval env = 1 ↔ wordVal env p.2.1 = 0) :
    soundJudge env (weierAddRnsPre p qm u2R v2R isV0) (fun r => WeierRnsWireValid env (add P Q) r) :=
  soundJudge.bind (isEqWordFast_sound env p.1 qm.1) fun eqU heqU =>
  soundJudge.bind (isEqWordFast_sound env p.2.1 qm.2.1) fun eqV heqV =>
  soundJudge.bind (soundJudge.pure (p := fun r => r.eval env = 1 ↔ wordVal env p.2.1 = 0) isV0 hisV0) fun isV0 hisV0 =>
  soundJudge.bind (andGate_sound env _ _) fun bothFin hbothFin =>
  soundJudge.bind (andGate_sound env bothFin eqU) fun bothFinEqU hbothFinEqU =>
  soundJudge.bind (orGate_sound env _ isV0) fun neqVOrV0 hneqVOrV0 =>
  soundJudge.bind (andGate_sound env bothFinEqU neqVOrV0) fun isNeg hisNeg =>
  soundJudge.bind (andGate_sound env eqV _) fun eqVAndNz heqVAndNz =>
  soundJudge.bind (andGate_sound env bothFinEqU eqVAndNz) fun isDbl hisDbl =>
  soundJudge.bind (andGate_sound env p.2.2.1 qm.2.2) fun bothInf hbothInf =>
  soundJudge.bind (orGate_sound env bothInf isNeg) fun outInf houtInf =>
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  soundJudge.bind (rnsSqr_sound env hp.2.2.2.1) fun u1SqR hu1SqR =>
  soundJudge.bind (rnsMulConstAddConst_sound env 3 aW_nat hu1SqR) fun dNumR hdNumR =>
  soundJudge.bind (rnsMul2Fast_sound env hp.2.2.2.2) fun dDenR hdDenR =>
  soundJudge.bind (rnsSub_sound env hv2R hp.2.2.2.2) fun aNumR haNumR =>
  soundJudge.bind (rnsSub_sound env hu2R hp.2.2.2.1) fun aDenR haDenR =>
  soundJudge.bind (muxRns_sound env isDbl dNumR aNumR hdNumR haNumR) fun numR hnumR =>
  soundJudge.bind (muxRns_sound env isDbl dDenR aDenR hdDenR haDenR) fun denR hdenR =>
  soundJudge.bind (muxRns_sound env skipDiv (constRns 1) denR (constRns_represents env 1) hdenR) fun denSafeR hdenSafeR =>
  soundJudge.bind (witnessPair510_sound env _) fun plam _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 plam.1) fun lamR hlamR =>
  soundJudge.bind (fastToRns_sound env pow2W_le_256 plam.2) fun klamR hklamR => by
    set numZ : ℤ := if isDbl.eval env = 1 then
      (3 : ℤ) * ((wordVal env p.1 : ℤ) * (wordVal env p.1 : ℤ)) + ((aW_nat : ℕ) : ℤ)
      else (wordVal env qm.2.1 : ℤ) - (wordVal env p.2.1 : ℤ)
    set denZ : ℤ := if skipDiv.eval env = 1 then (1 : ℕ)
      else if isDbl.eval env = 1 then (2 : ℤ) * (wordVal env p.2.1 : ℤ)
      else (wordVal env qm.1 : ℤ) - (wordVal env p.1 : ℤ)
    have hnum_rep : RnsRepresents env numR numZ := by
      simpa only [numZ, Nat.cast_ofNat, Nat.cast_one, add_assoc] using hnumR
    have hden_rep : RnsRepresents env denSafeR denZ := by
      simpa only [denZ, Nat.cast_ofNat] using hdenSafeR
    have hden_abs : |denZ| < 2 * (2 ^ 254 : ℤ) := by
      dsimp only [denZ]; split_ifs
      · simp
      · have h1 : (wordVal env p.2.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env p.2.1
        have h0 : 0 ≤ (2 : ℤ) * (wordVal env p.2.1 : ℤ) := mul_nonneg (by decide) (Nat.cast_nonneg _)
        rw [abs_of_nonneg h0]
        exact mul_lt_mul_of_pos_left h1 (by decide : (0 : ℤ) < 2)
      · have h1 : (wordVal env qm.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env qm.1
        have h2 : (wordVal env p.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env p.1
        rw [abs_lt]; constructor <;> linarith only [h1, h2]
    have hnum_bounds : -(2 ^ 508 : ℤ) < numZ ∧ numZ < 2 * (2 ^ 508 : ℤ) := by
      dsimp only [numZ]; split_ifs
      · have hu1 := mul_q_lt_19_32 hp.1
        have hu0 : (0 : ℤ) ≤ (wordVal env p.1 : ℤ) * (wordVal env p.1 : ℤ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have haw_lt : (aW_nat : ℤ) < (2 ^ 254 : ℤ) := by
          exact_mod_cast lt_trans aW_nat_lt_q q_lt_2_254
        have haw0 : (0 : ℤ) ≤ (aW_nat : ℤ) := Nat.cast_nonneg _
        exact lin_weier_num_pos hu0 hu1 haw0 haw_lt (by positivity)
      · have hv1 : (wordVal env p.2.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env p.2.1
        have hv2 : (wordVal env qm.2.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env qm.2.1
        have hv10 : (0 : ℤ) ≤ (wordVal env p.2.1 : ℤ) := Nat.cast_nonneg _
        have hv20 : (0 : ℤ) ≤ (wordVal env qm.2.1 : ℤ) := Nat.cast_nonneg _
        have h254 : (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
          exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 254 < 508)
        exact lin_num_neg hv10 hv1 hv20 hv2 h254
    have habs : 2 * |((wordVal env plam.1 : ℤ) * denZ) + ([] : List ℤ).sum - ([numZ] : List ℤ).sum -
        (q : ℤ) * (wordVal env plam.2 : ℤ) + (dblBiasQ : ℤ)| < (rnsLimitTrunc 32 : ℤ) := by
      rw [List.sum_nil, add_zero, list_sum_one]
      exact addLam_abs_bound (wordVal_lt env plam.1) (wordVal_lt env plam.2) hden_abs hnum_bounds.1 hnum_bounds.2
    refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
      ((wordVal env plam.1 : ℤ) * denZ) (wordVal env plam.2 : ℤ) [] [numZ]
      ⟨_, _, hlamR, hden_rep, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hnum_rep List.Forall₂.nil)
      hklamR habs) fun _ heqLam => ?_
    refine soundJudge.bind (weierX3StepRnsRetHigh_sound env plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R hlamR hp.2.2.2.1 hu2R)
      fun pu3 ⟨hu3lt, hu3eq, hu3R⟩ => ?_
    refine soundJudge.bind (montY3StepRnsSubRet_sound env plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
      hlamR hp.2.2.2.1 hu3R hp.2.2.2.2) fun pv3 ⟨hv3lt, hv3eq, hv3R⟩ => ?_
    refine soundJudge.bind (muxWord_sound env qm.2.2 p.1 pu3.1) fun uMid huMid => ?_
    refine soundJudge.bind (muxWord_sound env qm.2.2 p.2.1 pv3.1) fun vMid hvMid => ?_
    refine soundJudge.bind (muxWord_sound env p.2.2.1 qm.1 uMid) fun uOut huOut => ?_
    refine soundJudge.bind (muxWord_sound env p.2.2.1 qm.2.1 vMid) fun vOut hvOut => ?_
    refine soundJudge.bind (muxRns_sound env qm.2.2 p.2.2.2.1 pu3.2 hp.2.2.2.1 hu3R) fun uMidR huMidR => ?_
    refine soundJudge.bind (muxRns_sound env qm.2.2 p.2.2.2.2 pv3.2 hp.2.2.2.2 hv3R) fun vMidR hvMidR => ?_
    refine soundJudge.bind (muxRns_sound env p.2.2.1 u2R uMidR hu2R huMidR) fun uOutR huOutR => ?_
    refine soundJudge.bind (muxRns_sound env p.2.2.1 v2R vMidR hv2R hvMidR) fun vOutR hvOutR => ?_
    refine soundJudge.pure (uOut, vOut, outInf, uOutR, vOutR) ?_
    set mP := montRepOfEnv env (p.1, p.2.1, p.2.2.1)
    set mQ := montRepOfEnv env qm
    have hPinf : p.2.2.1.eval env = 1 ↔ mP.isInf = true := ⟨decide_eq_true, of_decide_eq_true⟩
    have hQinf : qm.2.2.eval env = 1 ↔ mQ.isInf = true := ⟨decide_eq_true, of_decide_eq_true⟩
    have heqU_iff : eqU.eval env = 1 ↔ mP.u = mQ.u := by
      rw [heqU]; exact (zmod_val_eq_iff hp.1 hq.1).symm
    have heqV_iff : eqV.eval env = 1 ↔ mP.v = mQ.v := by
      rw [heqV]; exact (zmod_val_eq_iff hp.2.1 hq.2.1).symm
    have hisV0_iff : isV0.eval env = 1 ↔ mP.v = 0 := by
      rw [hisV0]; exact (zmod_eq_zero_iff_nat hp.2.1).symm
    have hbf : bothFin.eval env = 1 ↔ (!mP.isInf && !mQ.isInf) = true := by
      rw [hbothFin, f2_and_eq_one]
      simp only [Expression.eval, f2_not_eq_one, Bool.and_eq_true, Bool.not_eq_true']
      have h1 : p.2.2.1.eval env = 0 ↔ mP.isInf = false := by
        constructor
        · intro h0; exact decide_eq_false (by rw [h0]; decide)
        · intro hf; rcases f2_cases (p.2.2.1.eval env) with h | h; exact h
          exact absurd (decide_eq_true h) (by change mP.isInf ≠ true; rw [hf]; decide)
      have h2 : qm.2.2.eval env = 0 ↔ mQ.isInf = false := by
        constructor
        · intro h0; exact decide_eq_false (by rw [h0]; decide)
        · intro hf; rcases f2_cases (qm.2.2.eval env) with h | h; exact h
          exact absurd (decide_eq_true h) (by change mQ.isInf ≠ true; rw [hf]; decide)
      rw [h1, h2]
    have hbfu : bothFinEqU.eval env = 1 ↔ (!mP.isInf && !mQ.isInf && decide (mP.u = mQ.u)) = true := by
      rw [hbothFinEqU, f2_and_eq_one, hbf, heqU_iff]; simp
    have hneqV : neqVOrV0.eval env = 1 ↔ (decide (mP.v ≠ mQ.v) || decide (mP.v = 0)) = true := by
      rw [hneqVOrV0, hisV0_iff]
      simp only [Expression.eval, f2_not_eq_one, Bool.or_eq_true, decide_eq_true_eq]
      have h1 : eqV.eval env = 0 ↔ mP.v ≠ mQ.v := by
        rcases f2_cases (eqV.eval env) with h | h
        · constructor
          · intro _ heq; have := heqV_iff.mpr heq; rw [h] at this; exact (by decide : (0 : K) ≠ 1) this
          · intro _; exact h
        · simp [h, heqV_iff.mp h]
      rw [h1]
    set bNeg : Bool := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && (decide (mP.v ≠ mQ.v) || decide (mP.v = 0))
    set bDbl : Bool := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && decide (mP.v = mQ.v) && decide (mP.v ≠ 0)
    have hisNeg_iff : isNeg.eval env = 1 ↔ bNeg = true := by
      rw [hisNeg, f2_and_eq_one, hbfu, hneqV]; simp [bNeg]
    have hisDbl_iff : isDbl.eval env = 1 ↔ bDbl = true := by
      rw [hisDbl, f2_and_eq_one, hbfu, heqVAndNz, f2_and_eq_one, heqV_iff]
      simp only [Expression.eval, f2_not_eq_one]
      have hnz : isV0.eval env = 0 ↔ mP.v ≠ 0 := by
        rcases f2_cases (isV0.eval env) with h | h
        · constructor
          · intro _ heq; have := hisV0_iff.mpr heq; rw [h] at this; exact (by decide : (0 : K) ≠ 1) this
          · intro _; exact h
        · simp [h, hisV0_iff.mp h]
      rw [hnz]; simp only [bDbl, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
    have houtInf_iff : outInf.eval env = 1 ↔ ((mP.isInf && mQ.isInf) || bNeg) = true := by
      rw [houtInf, hbothInf, f2_and_eq_one, hPinf, hQinf, hisNeg_iff]; simp
    have hneg_zero : bNeg = true → p.2.2.1.eval env = 0 ∧ qm.2.2.eval env = 0 := by
      intro hb
      have hn : isNeg.eval env = 1 := hisNeg_iff.mpr hb
      have hbfu1 : bothFinEqU.eval env = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hisNeg] using hn) |>.1
      have hbf1 : bothFin.eval env = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFinEqU] using hbfu1) |>.1
      have hb1 : ((1 : Wire) + p.2.2.1).eval env = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFin] using hbf1) |>.1
      have hb2 : ((1 : Wire) + qm.2.2).eval env = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFin] using hbf1) |>.2
      exact ⟨(f2_not_eq_one _).mp (by simpa [Expression.eval] using hb1),
        (f2_not_eq_one _).mp (by simpa [Expression.eval] using hb2)⟩
    have hout_iff' : outInf.eval env = 1 ↔
        ((p.2.2.1.eval env = 1 ∧ qm.2.2.eval env = 1) ∨ bNeg = true) := by
      rw [houtInf_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, ← hPinf, ← hQinf]
    have hskip_iff : skipDiv.eval env = 1 ↔ (mP.isInf || mQ.isInf || bNeg) = true := by
      have h := f2_skip_iff (p.2.2.1.eval env) (qm.2.2.eval env) (outInf.eval env) bNeg hout_iff' hneg_zero
      simpa [skipDiv, Expression.eval, hPinf, hQinf, Bool.or_eq_true, or_assoc] using h
    rw [List.sum_nil, add_zero, list_sum_one] at heqLam
    have hlam_fq := addLam_fq_of_Z heqLam
    have hnum_fq : (numZ : Fq) = if bDbl then 3 * mP.u ^ 2 + aW else mQ.v - mP.v := by
      have hmu1 : (wordVal env p.1 : Fq) = mP.u := rfl
      have hmv1 : (wordVal env p.2.1 : Fq) = mP.v := rfl
      have hmv2 : (wordVal env qm.2.1 : Fq) = mQ.v := rfl
      dsimp only [numZ]
      by_cases hd : bDbl = true
      · rw [if_pos hd, if_pos (hisDbl_iff.mpr hd)]
        push_cast; have : (aW_nat : Fq) = aW := rfl; rw [this, hmu1, sq]
      · have hne : isDbl.eval env ≠ 1 := fun h => hd (hisDbl_iff.mp h)
        rw [if_neg hd, if_neg hne]
        push_cast; rw [hmv1, hmv2]
    have hden_fq : (denZ : Fq) =
        if (mP.isInf || mQ.isInf || bNeg) = true then (1 : Fq)
        else if bDbl = true then 2 * mP.v else mQ.u - mP.u := by
      have hmu1 : (wordVal env p.1 : Fq) = mP.u := rfl
      have hmv1 : (wordVal env p.2.1 : Fq) = mP.v := rfl
      have hmu2 : (wordVal env qm.1 : Fq) = mQ.u := rfl
      dsimp only [denZ]
      by_cases hs : (mP.isInf || mQ.isInf || bNeg) = true
      · rw [if_pos hs, if_pos (hskip_iff.mpr hs)]; simp
      · have hnes : skipDiv.eval env ≠ 1 := fun h => hs (hskip_iff.mp h)
        rw [if_neg hs, if_neg hnes]
        by_cases hd : bDbl = true
        · rw [if_pos hd, if_pos (hisDbl_iff.mpr hd)]; push_cast; rw [hmv1]
        · have hned : isDbl.eval env ≠ 1 := fun h => hd (hisDbl_iff.mp h)
          rw [if_neg hd, if_neg hned]; push_cast; rw [hmu1, hmu2]
    have hlam_eq :
        (if (mP.isInf || mQ.isInf || bNeg) = true then (1 : Fq) else if bDbl = true then 2 * mP.v else mQ.u - mP.u) *
          (wordVal env plam.1 : Fq) =
        if bDbl = true then 3 * mP.u ^ 2 + aW else mQ.v - mP.v := by
      rw [← hden_fq, ← hnum_fq, hlam_fq]
    have hspec := weierAddComplete_spec hP hQ hp.2.2.1 hq.2.2 hlam_eq hu3eq hv3eq
    have huOut_lt : wordVal env uOut < q := by
      rw [huOut]; split_ifs
      · exact hq.1
      · rw [huMid]; split_ifs; exact hp.1; exact hu3lt
    have hvOut_lt : wordVal env vOut < q := by
      rw [hvOut]; split_ifs
      · exact hq.2.1
      · rw [hvMid]; split_ifs; exact hp.2.1; exact hv3lt
    have huOut_fq : (wordVal env uOut : Fq) =
        if mP.isInf then mQ.u else if mQ.isInf then mP.u else (wordVal env pu3.1 : Fq) := by
      rw [huOut]
      by_cases hp1 : mP.isInf = true
      · rw [if_pos hp1, if_pos (hPinf.mpr hp1)]; rfl
      · have hnep : p.2.2.1.eval env ≠ 1 := fun h => hp1 (hPinf.mp h)
        rw [if_neg hp1, if_neg hnep, huMid]
        by_cases hq1 : mQ.isInf = true
        · rw [if_pos hq1, if_pos (hQinf.mpr hq1)]; rfl
        · have hneq : qm.2.2.eval env ≠ 1 := fun h => hq1 (hQinf.mp h)
          rw [if_neg hq1, if_neg hneq]
    have hvOut_fq : (wordVal env vOut : Fq) =
        if mP.isInf then mQ.v else if mQ.isInf then mP.v else (wordVal env pv3.1 : Fq) := by
      rw [hvOut]
      by_cases hp1 : mP.isInf = true
      · rw [if_pos hp1, if_pos (hPinf.mpr hp1)]; rfl
      · have hnep : p.2.2.1.eval env ≠ 1 := fun h => hp1 (hPinf.mp h)
        rw [if_neg hp1, if_neg hnep, hvMid]
        by_cases hq1 : mQ.isInf = true
        · rw [if_pos hq1, if_pos (hQinf.mpr hq1)]; rfl
        · have hneq : qm.2.2.eval env ≠ 1 := fun h => hq1 (hQinf.mp h)
          rw [if_neg hq1, if_neg hneq]
    have houtInf_dec : decide (outInf.eval env = 1) = ((mP.isInf && mQ.isInf) || bNeg) :=
      bool_eq_iff_eval _ _ houtInf_iff
    have huOutR_rep : RnsRepresents env uOutR (wordVal env uOut) := by
      rw [huOut]
      by_cases hp1 : p.2.2.1.eval env = 1
      · simp only [hp1, ↓reduceIte] at huOutR ⊢; exact huOutR
      · simp only [hp1, ↓reduceIte, huMid] at huOutR ⊢
        by_cases hq1 : qm.2.2.eval env = 1
        · simp only [hq1, ↓reduceIte] at huOutR ⊢; exact huOutR
        · simp only [hq1, ↓reduceIte] at huOutR ⊢; exact huOutR
    have hvOutR_rep : RnsRepresents env vOutR (wordVal env vOut) := by
      rw [hvOut]
      by_cases hp1 : p.2.2.1.eval env = 1
      · simp only [hp1, ↓reduceIte] at hvOutR ⊢; exact hvOutR
      · simp only [hp1, ↓reduceIte, hvMid] at hvOutR ⊢
        by_cases hq1 : qm.2.2.eval env = 1
        · simp only [hq1, ↓reduceIte] at hvOutR ⊢; exact hvOutR
        · simp only [hq1, ↓reduceIte] at hvOutR ⊢; exact hvOutR
    refine ⟨huOut_lt, hvOut_lt, ?_, huOutR_rep, hvOutR_rep⟩
    unfold montRepOfEnv
    rw [huOut_fq, hvOut_fq, houtInf_dec]
    exact hspec

theorem weierAddRnsPre_complete (env : ProverEnvironment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (u2R v2R : RnsVal) (isV0 : Wire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env.toEnvironment P p) (hq : WeierWireValid env.toEnvironment Q qm)
    (hu2R : RnsRepresents env.toEnvironment u2R (wordVal env.toEnvironment qm.1 : ℤ))
    (hv2R : RnsRepresents env.toEnvironment v2R (wordVal env.toEnvironment qm.2.1 : ℤ))
    (hisV0 : isV0.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment p.2.1 = 0) :
    completeJudge env (weierAddRnsPre p qm u2R v2R isV0) (fun r => WeierRnsWireValid env.toEnvironment (add P Q) r) :=
  completeJudge.bind (isEqWordFast_complete env p.1 qm.1) fun eqU heqU =>
  completeJudge.bind (isEqWordFast_complete env p.2.1 qm.2.1) fun eqV heqV =>
  completeJudge.bind (completeJudge.pure (p := fun r => r.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment p.2.1 = 0) isV0 hisV0) fun isV0 hisV0 =>
  completeJudge.bind (andGate_complete env _ _) fun bothFin hbothFin =>
  completeJudge.bind (andGate_complete env bothFin eqU) fun bothFinEqU hbothFinEqU =>
  completeJudge.bind (orGate_complete env _ isV0) fun neqVOrV0 hneqVOrV0 =>
  completeJudge.bind (andGate_complete env bothFinEqU neqVOrV0) fun isNeg hisNeg =>
  completeJudge.bind (andGate_complete env eqV _) fun eqVAndNz heqVAndNz =>
  completeJudge.bind (andGate_complete env bothFinEqU eqVAndNz) fun isDbl hisDbl =>
  completeJudge.bind (andGate_complete env p.2.2.1 qm.2.2) fun bothInf hbothInf =>
  completeJudge.bind (orGate_complete env bothInf isNeg) fun outInf houtInf =>
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  completeJudge.bind (rnsSqr_complete env hp.2.2.2.1) fun u1SqR hu1SqR =>
  completeJudge.bind (rnsMulConstAddConst_complete env 3 aW_nat hu1SqR) fun dNumR hdNumR =>
  completeJudge.bind (rnsMul2Fast_complete env hp.2.2.2.2) fun dDenR hdDenR =>
  completeJudge.bind (rnsSub_complete env hv2R hp.2.2.2.2) fun aNumR haNumR =>
  completeJudge.bind (rnsSub_complete env hu2R hp.2.2.2.1) fun aDenR haDenR =>
  completeJudge.bind (muxRns_complete env isDbl dNumR aNumR hdNumR haNumR) fun numR hnumR =>
  completeJudge.bind (muxRns_complete env isDbl dDenR aDenR hdDenR haDenR) fun denR hdenR =>
  completeJudge.bind (muxRns_complete env skipDiv (constRns 1) denR (constRns_represents env.toEnvironment 1) hdenR) fun denSafeR hdenSafeR => by
    set E := env.toEnvironment
    set mP := montRepOfEnv E (p.1, p.2.1, p.2.2.1)
    set mQ := montRepOfEnv E qm
    have hPinf : p.2.2.1.eval E = 1 ↔ mP.isInf = true := ⟨decide_eq_true, of_decide_eq_true⟩
    have hQinf : qm.2.2.eval E = 1 ↔ mQ.isInf = true := ⟨decide_eq_true, of_decide_eq_true⟩
    have heqU_iff : eqU.eval E = 1 ↔ mP.u = mQ.u := by
      rw [heqU]; exact (zmod_val_eq_iff hp.1 hq.1).symm
    have heqV_iff : eqV.eval E = 1 ↔ mP.v = mQ.v := by
      rw [heqV]; exact (zmod_val_eq_iff hp.2.1 hq.2.1).symm
    have hisV0_iff : isV0.eval E = 1 ↔ mP.v = 0 := by
      rw [hisV0]; exact (zmod_eq_zero_iff_nat hp.2.1).symm
    have hbf : bothFin.eval E = 1 ↔ (!mP.isInf && !mQ.isInf) = true := by
      rw [hbothFin, f2_and_eq_one]
      simp only [Expression.eval, f2_not_eq_one, Bool.and_eq_true, Bool.not_eq_true']
      have h1 : p.2.2.1.eval E = 0 ↔ mP.isInf = false := by
        constructor
        · intro h0; exact decide_eq_false (by rw [h0]; decide)
        · intro hf; rcases f2_cases (p.2.2.1.eval E) with h | h; exact h
          exact absurd (decide_eq_true h) (by change mP.isInf ≠ true; rw [hf]; decide)
      have h2 : qm.2.2.eval E = 0 ↔ mQ.isInf = false := by
        constructor
        · intro h0; exact decide_eq_false (by rw [h0]; decide)
        · intro hf; rcases f2_cases (qm.2.2.eval E) with h | h; exact h
          exact absurd (decide_eq_true h) (by change mQ.isInf ≠ true; rw [hf]; decide)
      rw [h1, h2]
    have hbfu : bothFinEqU.eval E = 1 ↔ (!mP.isInf && !mQ.isInf && decide (mP.u = mQ.u)) = true := by
      rw [hbothFinEqU, f2_and_eq_one, hbf, heqU_iff]; simp
    have hneqV : neqVOrV0.eval E = 1 ↔ (decide (mP.v ≠ mQ.v) || decide (mP.v = 0)) = true := by
      rw [hneqVOrV0, hisV0_iff]
      simp only [Expression.eval, f2_not_eq_one, Bool.or_eq_true, decide_eq_true_eq]
      have h1 : eqV.eval E = 0 ↔ mP.v ≠ mQ.v := by
        rcases f2_cases (eqV.eval E) with h | h
        · constructor
          · intro _ heq; have := heqV_iff.mpr heq; rw [h] at this; exact (by decide : (0 : K) ≠ 1) this
          · intro _; exact h
        · simp [h, heqV_iff.mp h]
      rw [h1]
    set bNeg : Bool := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && (decide (mP.v ≠ mQ.v) || decide (mP.v = 0))
    set bDbl : Bool := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && decide (mP.v = mQ.v) && decide (mP.v ≠ 0)
    have hisNeg_iff : isNeg.eval E = 1 ↔ bNeg = true := by
      rw [hisNeg, f2_and_eq_one, hbfu, hneqV]; simp [bNeg]
    have hisDbl_iff : isDbl.eval E = 1 ↔ bDbl = true := by
      rw [hisDbl, f2_and_eq_one, hbfu, heqVAndNz, f2_and_eq_one, heqV_iff]
      simp only [Expression.eval, f2_not_eq_one]
      have hnz : isV0.eval E = 0 ↔ mP.v ≠ 0 := by
        rcases f2_cases (isV0.eval E) with h | h
        · constructor
          · intro _ heq; have := hisV0_iff.mpr heq; rw [h] at this; exact (by decide : (0 : K) ≠ 1) this
          · intro _; exact h
        · simp [h, hisV0_iff.mp h]
      rw [hnz]; simp only [bDbl, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
    have houtInf_iff : outInf.eval E = 1 ↔ ((mP.isInf && mQ.isInf) || bNeg) = true := by
      rw [houtInf, hbothInf, f2_and_eq_one, hPinf, hQinf, hisNeg_iff]; simp
    have hneg_zero : bNeg = true → p.2.2.1.eval E = 0 ∧ qm.2.2.eval E = 0 := by
      intro hb
      have hn : isNeg.eval E = 1 := hisNeg_iff.mpr hb
      have hbfu1 : bothFinEqU.eval E = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hisNeg] using hn) |>.1
      have hbf1 : bothFin.eval E = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFinEqU] using hbfu1) |>.1
      have hb1 : ((1 : Wire) + p.2.2.1).eval E = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFin] using hbf1) |>.1
      have hb2 : ((1 : Wire) + qm.2.2).eval E = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFin] using hbf1) |>.2
      exact ⟨(f2_not_eq_one _).mp (by simpa [Expression.eval] using hb1),
        (f2_not_eq_one _).mp (by simpa [Expression.eval] using hb2)⟩
    have hout_iff' : outInf.eval E = 1 ↔
        ((p.2.2.1.eval E = 1 ∧ qm.2.2.eval E = 1) ∨ bNeg = true) := by
      rw [houtInf_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, ← hPinf, ← hQinf]
    have hskip_iff : skipDiv.eval E = 1 ↔ (mP.isInf || mQ.isInf || bNeg) = true := by
      have h := f2_skip_iff (p.2.2.1.eval E) (qm.2.2.eval E) (outInf.eval E) bNeg hout_iff' hneg_zero
      simpa [skipDiv, Expression.eval, hPinf, hQinf, Bool.or_eq_true, or_assoc] using h
    have hden_ne : (skipDiv.eval E).val = 0 →
        (if (isDbl.eval E).val = 0 then ((wordVal E qm.1 : Fq) - (wordVal E p.1 : Fq))
         else 2 * (wordVal E p.2.1 : Fq)) ≠ 0 := by
      intro hs0
      have hs_ne1 : skipDiv.eval E ≠ 1 := by
        intro h1; rw [h1] at hs0; exact (by decide : ZMod.val (1 : K) ≠ 0) hs0
      have hskip_false : (mP.isInf || mQ.isInf || bNeg) ≠ true := fun h => hs_ne1 (hskip_iff.mpr h)
      have hPfin : mP.isInf = false := by
        cases hc : mP.isInf; rfl; exfalso; apply hskip_false; simp [hc]
      have hQfin : mQ.isInf = false := by
        cases hc : mQ.isInf; rfl; exfalso; apply hskip_false; simp [hc]
      have hbNeg_false : bNeg = false := by
        cases hc : bNeg; rfl; exfalso; apply hskip_false; simp [hc]
      by_cases hd0 : (isDbl.eval E).val = 0
      · rw [if_pos hd0]
        have hd_ne1 : isDbl.eval E ≠ 1 := by
          intro h1; rw [h1] at hd0; exact (by decide : ZMod.val (1 : K) ≠ 0) hd0
        have hbDbl_false : bDbl = false := by
          cases hc : bDbl; rfl; exfalso; exact hd_ne1 (hisDbl_iff.mpr hc)
        intro hsub0
        have hu_eq : mP.u = mQ.u := (sub_eq_zero.mp hsub0).symm
        by_cases hv_eq : mP.v = mQ.v
        · by_cases hv0 : mP.v = 0
          · have : bNeg = true := by simp [bNeg, hPfin, hQfin, hu_eq, hv0]
            rw [this] at hbNeg_false; cases hbNeg_false
          · have hqv0 : mQ.v ≠ 0 := hv_eq ▸ hv0
            have : bDbl = true := by simp [bDbl, hPfin, hQfin, hu_eq, hv_eq, hqv0]
            rw [this] at hbDbl_false; cases hbDbl_false
        · have : bNeg = true := by simp [bNeg, hPfin, hQfin, hu_eq, hv_eq]
          rw [this] at hbNeg_false; cases hbNeg_false
      · rw [if_neg hd0]
        have hd1 : isDbl.eval E = 1 := by
          rcases f2_cases (isDbl.eval E) with h | h
          · exact absurd (by rw [h]; decide) hd0
          · exact h
        have hbDbl_true : bDbl = true := hisDbl_iff.mp hd1
        have hv0 : mP.v ≠ 0 := by simp [bDbl] at hbDbl_true; exact hbDbl_true.2
        have h2ne : (2 : Fq) ≠ 0 := by decide
        exact mul_ne_zero h2ne hv0
    have hspec := weierAddLamRaw_spec hp.1 hp.2.1 hq.1 hq.2.1 hden_ne
    have heval := eval_weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv env
    unfold weierAddLamValue at heval
    rcases hraw : weierAddLamRaw (wordVal E p.1) (wordVal E p.2.1) (wordVal E qm.1) (wordVal E qm.2.1)
      (isDbl.eval E).val (skipDiv.eval E).val with ⟨vlam, vklam⟩
    rw [hraw] at hspec heval
    dsimp only at hspec heval
    refine completeJudge.bind (witnessPair510_complete env _
      (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun plam hplam => ?_
    have hlamLt : wordVal E plam.1 < q := by rw [hplam.1]; exact hspec.1
    refine completeJudge.bind (toRns_complete env pow2W_le_254 plam.1) fun lamR hlamR => ?_
    refine completeJudge.bind (fastToRns_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
    set numZ : ℤ := if isDbl.eval E = 1 then
      (3 : ℤ) * ((wordVal E p.1 : ℤ) * (wordVal E p.1 : ℤ)) + ((aW_nat : ℕ) : ℤ)
      else (wordVal E qm.2.1 : ℤ) - (wordVal E p.2.1 : ℤ)
    set denZ : ℤ := if skipDiv.eval E = 1 then (1 : ℕ)
      else if isDbl.eval E = 1 then (2 : ℤ) * (wordVal E p.2.1 : ℤ)
      else (wordVal E qm.1 : ℤ) - (wordVal E p.1 : ℤ)
    have hnum_rep : RnsRepresents E numR numZ := by
      simpa only [numZ, Nat.cast_ofNat, Nat.cast_one, add_assoc] using hnumR
    have hden_rep : RnsRepresents E denSafeR denZ := by
      simpa only [denZ, Nat.cast_ofNat] using hdenSafeR
    have hnum_raw : numZ = if (isDbl.eval E).val = 0 then (wordVal E qm.2.1 : ℤ) - (wordVal E p.2.1 : ℤ)
        else 3 * ((wordVal E p.1 : ℤ) * (wordVal E p.1 : ℤ)) + (aW_nat : ℤ) := by
      dsimp only [numZ]
      rcases f2_cases (isDbl.eval E) with h0 | h1
      · have hne : isDbl.eval E ≠ 1 := by rw [h0]; decide
        have hv0 : (isDbl.eval E).val = 0 := by rw [h0]; decide
        rw [if_neg hne, if_pos hv0]
      · have hv1 : (isDbl.eval E).val ≠ 0 := by rw [h1]; decide
        rw [if_pos h1, if_neg hv1]
    have hden_raw : denZ = if (skipDiv.eval E).val = 0 then
        (if (isDbl.eval E).val = 0 then (wordVal E qm.1 : ℤ) - (wordVal E p.1 : ℤ)
         else 2 * (wordVal E p.2.1 : ℤ))
        else 1 := by
      dsimp only [denZ]
      rcases f2_cases (skipDiv.eval E) with hs0 | hs1
      · have hnes : skipDiv.eval E ≠ 1 := by rw [hs0]; decide
        have hvs0 : (skipDiv.eval E).val = 0 := by rw [hs0]; decide
        rw [if_neg hnes, if_pos hvs0]
        rcases f2_cases (isDbl.eval E) with hd0 | hd1
        · have hned : isDbl.eval E ≠ 1 := by rw [hd0]; decide
          have hvd0 : (isDbl.eval E).val = 0 := by rw [hd0]; decide
          rw [if_neg hned, if_pos hvd0]
        · have hvd1 : (isDbl.eval E).val ≠ 0 := by rw [hd1]; decide
          rw [if_pos hd1, if_neg hvd1]
      · have hvs1 : (skipDiv.eval E).val ≠ 0 := by rw [hs1]; decide
        rw [if_pos hs1, if_neg hvs1]; rfl
    have heqZ : (wordVal E plam.1 : ℤ) * denZ + ([] : List ℤ).sum - ([numZ] : List ℤ).sum -
        (q : ℤ) * (wordVal E plam.2 : ℤ) + (dblBiasQ : ℤ) = 0 := by
      rw [List.sum_nil, add_zero, list_sum_one, hnum_raw, hden_raw]
      have hspec2 := hspec.2.2
      rw [← hplam.1, ← hplam.2] at hspec2
      have hZ := congrArg Int.ofNat hspec2
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ
      have hq_val : (q : ℤ) = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
      by_cases hs : (skipDiv.eval E).val = 0 <;> by_cases hd : (isDbl.eval E).val = 0 <;>
        (simp only [hs, hd, ↓reduceIte] at hZ ⊢;
         push_cast at hZ; dsimp only [E] at hZ ⊢;
         rw [hq_val]; linarith only [hZ])
    refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
      ((wordVal E plam.1 : ℤ) * denZ) (wordVal E plam.2 : ℤ) [] [numZ]
      ⟨_, _, hlamR, hden_rep, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hnum_rep List.Forall₂.nil)
      hklamR heqZ) fun _ _ => ?_
    refine completeJudge.bind (weierX3StepRnsRetHigh_complete env plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R
      hlamLt hp.1 hq.1 hlamR hp.2.2.2.1 hu2R) fun pu3 ⟨hu3lt, hu3eq, hu3R⟩ => ?_
    refine completeJudge.bind (montY3StepRnsSubRet_complete env plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
      hlamLt hp.1 hu3lt hp.2.1 hlamR hp.2.2.2.1 hu3R hp.2.2.2.2) fun pv3 ⟨hv3lt, hv3eq, hv3R⟩ => ?_
    refine completeJudge.bind (muxWord_complete env qm.2.2 p.1 pu3.1) fun uMid huMid => ?_
    refine completeJudge.bind (muxWord_complete env qm.2.2 p.2.1 pv3.1) fun vMid hvMid => ?_
    refine completeJudge.bind (muxWord_complete env p.2.2.1 qm.1 uMid) fun uOut huOut => ?_
    refine completeJudge.bind (muxWord_complete env p.2.2.1 qm.2.1 vMid) fun vOut hvOut => ?_
    refine completeJudge.bind (muxRns_complete env qm.2.2 p.2.2.2.1 pu3.2 hp.2.2.2.1 hu3R) fun uMidR huMidR => ?_
    refine completeJudge.bind (muxRns_complete env qm.2.2 p.2.2.2.2 pv3.2 hp.2.2.2.2 hv3R) fun vMidR hvMidR => ?_
    refine completeJudge.bind (muxRns_complete env p.2.2.1 u2R uMidR hu2R huMidR) fun uOutR huOutR => ?_
    refine completeJudge.bind (muxRns_complete env p.2.2.1 v2R vMidR hv2R hvMidR) fun vOutR hvOutR => ?_
    refine completeJudge.pure (uOut, vOut, outInf, uOutR, vOutR) ?_
    rw [List.sum_nil, add_zero, list_sum_one] at heqZ
    have hlam_fq := addLam_fq_of_Z heqZ
    have hnum_fq : (numZ : Fq) = if bDbl then 3 * mP.u ^ 2 + aW else mQ.v - mP.v := by
      have hmu1 : (wordVal E p.1 : Fq) = mP.u := rfl
      have hmv1 : (wordVal E p.2.1 : Fq) = mP.v := rfl
      have hmv2 : (wordVal E qm.2.1 : Fq) = mQ.v := rfl
      dsimp only [numZ]
      by_cases hd : bDbl = true
      · rw [if_pos hd, if_pos (hisDbl_iff.mpr hd)]
        push_cast; have : (aW_nat : Fq) = aW := rfl; rw [this, hmu1, sq]
      · have hne : isDbl.eval E ≠ 1 := fun h => hd (hisDbl_iff.mp h)
        rw [if_neg hd, if_neg hne]
        push_cast; rw [hmv1, hmv2]
    have hden_fq : (denZ : Fq) =
        if (mP.isInf || mQ.isInf || bNeg) = true then (1 : Fq)
        else if bDbl = true then 2 * mP.v else mQ.u - mP.u := by
      have hmu1 : (wordVal E p.1 : Fq) = mP.u := rfl
      have hmv1 : (wordVal E p.2.1 : Fq) = mP.v := rfl
      have hmu2 : (wordVal E qm.1 : Fq) = mQ.u := rfl
      dsimp only [denZ]
      by_cases hs : (mP.isInf || mQ.isInf || bNeg) = true
      · rw [if_pos hs, if_pos (hskip_iff.mpr hs)]; simp
      · have hnes : skipDiv.eval E ≠ 1 := fun h => hs (hskip_iff.mp h)
        rw [if_neg hs, if_neg hnes]
        by_cases hd : bDbl = true
        · rw [if_pos hd, if_pos (hisDbl_iff.mpr hd)]; push_cast; rw [hmv1]
        · have hned : isDbl.eval E ≠ 1 := fun h => hd (hisDbl_iff.mp h)
          rw [if_neg hd, if_neg hned]; push_cast; rw [hmu1, hmu2]
    have hlam_eq :
        (if (mP.isInf || mQ.isInf || bNeg) = true then (1 : Fq) else if bDbl = true then 2 * mP.v else mQ.u - mP.u) *
          (wordVal E plam.1 : Fq) =
        if bDbl = true then 3 * mP.u ^ 2 + aW else mQ.v - mP.v := by
      rw [← hden_fq, ← hnum_fq, hlam_fq]
    have hspec2 := weierAddComplete_spec hP hQ hp.2.2.1 hq.2.2 hlam_eq hu3eq hv3eq
    have huOut_lt : wordVal E uOut < q := by
      rw [huOut]; split_ifs
      · exact hq.1
      · rw [huMid]; split_ifs; exact hp.1; exact hu3lt
    have hvOut_lt : wordVal E vOut < q := by
      rw [hvOut]; split_ifs
      · exact hq.2.1
      · rw [hvMid]; split_ifs; exact hp.2.1; exact hv3lt
    have huOut_fq : (wordVal E uOut : Fq) =
        if mP.isInf then mQ.u else if mQ.isInf then mP.u else (wordVal E pu3.1 : Fq) := by
      rw [huOut]
      by_cases hp1 : mP.isInf = true
      · rw [if_pos hp1, if_pos (hPinf.mpr hp1)]; rfl
      · have hnep : p.2.2.1.eval E ≠ 1 := fun h => hp1 (hPinf.mp h)
        rw [if_neg hp1, if_neg hnep, huMid]
        by_cases hq1 : mQ.isInf = true
        · rw [if_pos hq1, if_pos (hQinf.mpr hq1)]; rfl
        · have hneq : qm.2.2.eval E ≠ 1 := fun h => hq1 (hQinf.mp h)
          rw [if_neg hq1, if_neg hneq]
    have hvOut_fq : (wordVal E vOut : Fq) =
        if mP.isInf then mQ.v else if mQ.isInf then mP.v else (wordVal E pv3.1 : Fq) := by
      rw [hvOut]
      by_cases hp1 : mP.isInf = true
      · rw [if_pos hp1, if_pos (hPinf.mpr hp1)]; rfl
      · have hnep : p.2.2.1.eval E ≠ 1 := fun h => hp1 (hPinf.mp h)
        rw [if_neg hp1, if_neg hnep, hvMid]
        by_cases hq1 : mQ.isInf = true
        · rw [if_pos hq1, if_pos (hQinf.mpr hq1)]; rfl
        · have hneq : qm.2.2.eval E ≠ 1 := fun h => hq1 (hQinf.mp h)
          rw [if_neg hq1, if_neg hneq]
    have houtInf_dec : decide (outInf.eval E = 1) = ((mP.isInf && mQ.isInf) || bNeg) :=
      bool_eq_iff_eval _ _ houtInf_iff
    have huOutR_rep : RnsRepresents E uOutR (wordVal E uOut) := by
      rw [huOut]
      by_cases hp1 : p.2.2.1.eval env.toEnvironment = 1
      · rw [if_pos hp1] at huOutR; rw [if_pos (by exact hp1 : p.2.2.1.eval E = 1)]; exact huOutR
      · rw [if_neg hp1] at huOutR; rw [if_neg (by exact hp1 : p.2.2.1.eval E ≠ 1), huMid]
        by_cases hq1 : qm.2.2.eval env.toEnvironment = 1
        · rw [if_pos hq1] at huOutR; rw [if_pos (by exact hq1 : qm.2.2.eval E = 1)]; exact huOutR
        · rw [if_neg hq1] at huOutR; rw [if_neg (by exact hq1 : qm.2.2.eval E ≠ 1)]; exact huOutR
    have hvOutR_rep : RnsRepresents E vOutR (wordVal E vOut) := by
      rw [hvOut]
      by_cases hp1 : p.2.2.1.eval env.toEnvironment = 1
      · rw [if_pos hp1] at hvOutR; rw [if_pos (by exact hp1 : p.2.2.1.eval E = 1)]; exact hvOutR
      · rw [if_neg hp1] at hvOutR; rw [if_neg (by exact hp1 : p.2.2.1.eval E ≠ 1), hvMid]
        by_cases hq1 : qm.2.2.eval env.toEnvironment = 1
        · rw [if_pos hq1] at hvOutR; rw [if_pos (by exact hq1 : qm.2.2.eval E = 1)]; exact hvOutR
        · rw [if_neg hq1] at hvOutR; rw [if_neg (by exact hq1 : qm.2.2.eval E ≠ 1)]; exact hvOutR
    refine ⟨huOut_lt, hvOut_lt, ?_, huOutR_rep, hvOutR_rep⟩
    unfold montRepOfEnv
    rw [huOut_fq, hvOut_fq, houtInf_dec]
    exact hspec2


theorem weierAddRnsPreCost_alloc : weierAddRnsPreCost.allocations = weierAddRnsPreElab := by rfl

def weierAddRns (p : MontRnsWire) (qm : MontWire) : Circuit K MontRnsWire := do
  let u2R ← toRns qm.1
  let v2R ← toRns qm.2.1
  let isV0 ← isZeroWordFast p.2.1
  weierAddRnsPre p qm u2R v2R isV0

def weierAddRnsCost : Count :=
  toRnsCost 254 + toRnsCost 254 + ⟨253, 253⟩ + weierAddRnsPreCost

def weierAddRnsElab : ℕ :=
  toRnsElab 254 + toRnsElab 254 + 253 + weierAddRnsPreElab

theorem weierAddRns_cost (p : MontRnsWire) (qm : MontWire) :
    CostIs (weierAddRns p qm) weierAddRnsCost :=
  costIs_eq
    (CostIs.bind (toRns_cost qm.1) fun u2R =>
     CostIs.bind (toRns_cost qm.2.1) fun v2R =>
     CostIs.bind (isZeroWordFast_cost p.2.1) fun isV0 =>
     weierAddRnsPre_cost p qm u2R v2R isV0)
    (by simp only [weierAddRnsCost, count_add_assoc])

theorem weierAddRns_elab (p : MontRnsWire) (qm : MontWire) :
    ElabSpec (weierAddRns p qm) weierAddRnsElab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab qm.1) fun u2R =>
     ElabSpec.bind (toRns_elab qm.2.1) fun v2R =>
     ElabSpec.bind (isZeroWordFast_elab p.2.1) fun isV0 =>
     weierAddRnsPre_elab p qm u2R v2R isV0)
    (by simp only [weierAddRnsElab, Nat.add_assoc])

theorem weierAddRns_checked {aff : Prop} (p : MontRnsWire) (qm : MontWire)
    (hp : aff → AffineMR p) (hq : aff → AffineM qm) :
    Checked aff (weierAddRns p qm) AffineMR :=
  Checked.bind (toRns_checked (fun h => (hq h).1)) fun u2R hu2R =>
  Checked.bind (toRns_checked (fun h => (hq h).2.1)) fun v2R hv2R =>
  Checked.bind (isZeroWordFast_checked p.2.1 (fun h => (hp h).2.1)) fun isV0 hisV0 =>
  weierAddRnsPre_checked p qm u2R v2R isV0 hp hq hu2R hv2R hisV0

theorem weierAddRns_safe {k : ℕ} (p : MontRnsWire) (qm : MontWire)
    (hp : ReadsMR k p) (hq : ReadsM k qm) :
    Safe k (weierAddRns p qm) ReadsMR :=
  Safe.bind (toRns_safe hq.1) fun _ h1 u2R hu2R =>
  Safe.bind (toRns_safe (readsM_mono hq h1).2.1) fun _ h2 v2R hv2R =>
  Safe.bind (isZeroWordFast_safe p.2.1 ((readsMR_mono hp (le_trans h1 h2)).2.1)) fun _ h3 isV0 hisV0 =>
  weierAddRnsPre_safe p qm u2R v2R isV0
    (readsMR_mono hp (le_trans h1 (le_trans h2 h3)))
    (readsM_mono hq (le_trans h1 (le_trans h2 h3)))
    (rnsReads_mono (le_trans h2 h3) hu2R) (rnsReads_mono h3 hv2R) hisV0

theorem weierAddRns_sound (env : Environment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env P p) (hq : WeierWireValid env Q qm) :
    soundJudge env (weierAddRns p qm) (fun r => WeierRnsWireValid env (add P Q) r) :=
  soundJudge.bind (toRns_sound env pow2W_le_254 qm.1) fun u2R hu2R =>
  soundJudge.bind (toRns_sound env pow2W_le_254 qm.2.1) fun v2R hv2R =>
  soundJudge.bind (isZeroWordFast_sound env p.2.1) fun isV0 hisV0 =>
  weierAddRnsPre_sound env P Q p qm u2R v2R isV0 hP hQ hp hq hu2R hv2R hisV0

theorem weierAddRns_complete (env : ProverEnvironment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env.toEnvironment P p) (hq : WeierWireValid env.toEnvironment Q qm) :
    completeJudge env (weierAddRns p qm) (fun r => WeierRnsWireValid env.toEnvironment (add P Q) r) :=
  completeJudge.bind (toRns_complete env pow2W_le_254 qm.1) fun u2R hu2R =>
  completeJudge.bind (toRns_complete env pow2W_le_254 qm.2.1) fun v2R hv2R =>
  completeJudge.bind (isZeroWordFast_complete env p.2.1) fun isV0 hisV0 =>
  weierAddRnsPre_complete env P Q p qm u2R v2R isV0 hP hQ hp hq hu2R hv2R hisV0

def weierAddRnsRns (p q : MontRnsWire) : Circuit K MontRnsWire := do
  let isV0 ← isZeroWordFast p.2.1
  weierAddRnsPre p (q.1, q.2.1, q.2.2.1) q.2.2.2.1 q.2.2.2.2 isV0

theorem weierAddRnsRns_cost (p q : MontRnsWire) :
    CostIs (weierAddRnsRns p q) (⟨253, 253⟩ + weierAddRnsPreCost) :=
  costIs_eq
    (CostIs.bind (isZeroWordFast_cost p.2.1) fun isV0 =>
     weierAddRnsPre_cost p (q.1, q.2.1, q.2.2.1) q.2.2.2.1 q.2.2.2.2 isV0)
    (by simp only [count_add_assoc])

theorem weierAddRnsRns_elab (p q : MontRnsWire) :
    ElabSpec (weierAddRnsRns p q) (253 + weierAddRnsPreElab) :=
  ElabSpec.eq
    (ElabSpec.bind (isZeroWordFast_elab p.2.1) fun isV0 =>
     weierAddRnsPre_elab p (q.1, q.2.1, q.2.2.1) q.2.2.2.1 q.2.2.2.2 isV0)
    (by simp only [Nat.add_assoc])

theorem weierAddRnsRns_checked {aff : Prop} (p q : MontRnsWire)
    (hp : aff → AffineMR p) (hq : aff → AffineMR q) :
    Checked aff (weierAddRnsRns p q) AffineMR :=
  Checked.bind (isZeroWordFast_checked p.2.1 (fun h => (hp h).2.1)) fun isV0 hisV0 =>
  weierAddRnsPre_checked p (q.1, q.2.1, q.2.2.1) q.2.2.2.1 q.2.2.2.2 isV0 hp
    (fun h => ⟨(hq h).1, (hq h).2.1, (hq h).2.2.1⟩)
    (fun h => (hq h).2.2.2.1) (fun h => (hq h).2.2.2.2) hisV0

theorem weierAddRnsRns_safe {k : ℕ} (p q : MontRnsWire)
    (hp : ReadsMR k p) (hq : ReadsMR k q) :
    Safe k (weierAddRnsRns p q) ReadsMR :=
  Safe.bind (isZeroWordFast_safe p.2.1 hp.2.1) fun _ h1 isV0 hisV0 =>
  weierAddRnsPre_safe p (q.1, q.2.1, q.2.2.1) q.2.2.2.1 q.2.2.2.2 isV0
    (readsMR_mono hp h1) ⟨readsW_mono hq.1 h1, readsW_mono hq.2.1 h1, hq.2.2.1.mono h1⟩
    (rnsReads_mono h1 hq.2.2.2.1) (rnsReads_mono h1 hq.2.2.2.2) hisV0

theorem weierAddRnsRns_sound (env : Environment K) (P Q : Point) (p q : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env P p) (hq : WeierRnsWireValid env Q q) :
    soundJudge env (weierAddRnsRns p q) (fun r => WeierRnsWireValid env (add P Q) r) :=
  soundJudge.bind (isZeroWordFast_sound env p.2.1) fun isV0 hisV0 =>
  weierAddRnsPre_sound env P Q p (q.1, q.2.1, q.2.2.1) q.2.2.2.1 q.2.2.2.2 isV0
    hP hQ hp ⟨hq.1, hq.2.1, hq.2.2.1⟩ hq.2.2.2.1 hq.2.2.2.2 hisV0

theorem weierAddRnsRns_complete (env : ProverEnvironment K) (P Q : Point) (p q : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env.toEnvironment P p) (hq : WeierRnsWireValid env.toEnvironment Q q) :
    completeJudge env (weierAddRnsRns p q) (fun r => WeierRnsWireValid env.toEnvironment (add P Q) r) :=
  completeJudge.bind (isZeroWordFast_complete env p.2.1) fun isV0 hisV0 =>
  weierAddRnsPre_complete env P Q p (q.1, q.2.1, q.2.2.1) q.2.2.2.1 q.2.2.2.2 isV0
    hP hQ hp ⟨hq.1, hq.2.1, hq.2.2.1⟩ hq.2.2.2.1 hq.2.2.2.2 hisV0

def weierAddRnsPreNoLtX (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire) : Circuit K MontRnsWire := do
  let eqU ← isEqWordFast p.1 qm.1
  let eqV ← isEqWordFast p.2.1 qm.2.1
  let isV0 ← pure isV0
  let bothFin ← andGate ((1 : Wire) + p.2.2.1) ((1 : Wire) + qm.2.2)
  let bothFinEqU ← andGate bothFin eqU
  let neqVOrV0 ← orGate ((1 : Wire) + eqV) isV0
  let isNeg ← andGate bothFinEqU neqVOrV0
  let eqVAndNz ← andGate eqV ((1 : Wire) + isV0)
  let isDbl ← andGate bothFinEqU eqVAndNz
  let bothInf ← andGate p.2.2.1 qm.2.2
  let outInf ← orGate bothInf isNeg
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  let u1SqR ← rnsSqr p.2.2.2.1
  let dNumR ← rnsMulConstAddConst 3 aW_nat u1SqR
  let dDenR ← rnsMul2Fast p.2.2.2.2
  let aNumR ← rnsSub v2R p.2.2.2.2
  let aDenR ← rnsSub u2R p.2.2.2.1
  let numR ← muxRns isDbl dNumR aNumR
  let denR ← muxRns isDbl dDenR aDenR
  let denSafeR ← muxRns skipDiv (constRns 1) denR
  let (lam, klam) ← witnessPair510 (weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv)
  let lamR ← toRns lam
  let klamR ← fastToRns klam
  rnsAssertQuadLinZeroP2 (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
  let (u3, u3R) ← highX3NZ lam p.1 qm.1 lamR p.2.2.2.1 u2R
  let (v3, v3R) ← montY3StepRnsSubRet lam p.1 u3 p.2.1 lamR p.2.2.2.1 u3R p.2.2.2.2
  let uMid ← muxWord qm.2.2 p.1 u3
  let vMid ← muxWord qm.2.2 p.2.1 v3
  let uOut ← muxWord p.2.2.1 qm.1 uMid
  let vOut ← muxWord p.2.2.1 qm.2.1 vMid
  let uMidR ← muxRns qm.2.2 p.2.2.2.1 u3R
  let vMidR ← muxRns qm.2.2 p.2.2.2.2 v3R
  let uOutR ← muxRns p.2.2.1 u2R uMidR
  let vOutR ← muxRns p.2.2.1 v2R vMidR
  pure (uOut, vOut, outInf, uOutR, vOutR)

def weierAddRnsPreNoLtXCost : Count :=
  ⟨253, 253⟩ + ⟨253, 253⟩ +
  ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ + ⟨1, 1⟩ +
  rnsSqrCost + rnsMulConstAddConstCost 3 aW_nat +
  rnsMul2FastCost + rnsSubCost + rnsSubCost +
  ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩ +
  ⟨510, 0⟩ + toRnsCost 254 + fastToRnsCost 256 +
  rnsAssertQuadLinZeroP2Cost 32 .mul 0 1 q (dblBiasQ : ℤ) +
  highX3NZCost + montY3StepRnsSubRetCost +
  ⟨254, 254⟩ + ⟨254, 254⟩ + ⟨254, 254⟩ + ⟨254, 254⟩ +
  ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩ + ⟨muxRnsWidth, muxRnsWidth⟩

def weierAddRnsPreNoLtXElab : ℕ :=
  253 + 253 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
  rnsSqrElab + rnsMulConstAddConstElab 3 aW_nat +
  rnsMul2FastElab + rnsSubElab + rnsSubElab +
  muxRnsWidth + muxRnsWidth + muxRnsWidth +
  510 + toRnsElab 254 + fastToRnsElab 256 +
  rnsAssertQuadLinZeroP2Elab 32 .mul 0 1 q (dblBiasQ : ℤ) +
  highX3NZElab + montY3StepRnsSubRetElab +
  254 + 254 + 254 + 254 +
  muxRnsWidth + muxRnsWidth + muxRnsWidth + muxRnsWidth

theorem weierAddRnsPreNoLtX_cost (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire) :
    CostIs (weierAddRnsPreNoLtX p qm u2R v2R isV0) weierAddRnsPreNoLtXCost :=
  costIs_eq
    (CostIs.bind (isEqWordFast_cost p.1 qm.1) fun eqU =>
     CostIs.bind (isEqWordFast_cost p.2.1 qm.2.1) fun eqV =>
     CostIs.bind (CostIs.pure isV0) fun isV0 =>
     CostIs.bind (andGate_cost _ _) fun bothFin =>
     CostIs.bind (andGate_cost bothFin eqU) fun bothFinEqU =>
     CostIs.bind (orGate_cost _ isV0) fun neqVOrV0 =>
     CostIs.bind (andGate_cost bothFinEqU neqVOrV0) fun isNeg =>
     CostIs.bind (andGate_cost eqV _) fun eqVAndNz =>
     CostIs.bind (andGate_cost bothFinEqU eqVAndNz) fun isDbl =>
     CostIs.bind (andGate_cost p.2.2.1 qm.2.2) fun bothInf =>
     CostIs.bind (orGate_cost bothInf isNeg) fun outInf =>
     let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
     CostIs.bind (rnsSqr_cost p.2.2.2.1) fun u1SqR =>
     CostIs.bind (rnsMulConstAddConst_cost 3 aW_nat u1SqR) fun dNumR =>
     CostIs.bind (rnsMul2Fast_cost p.2.2.2.2) fun dDenR =>
     CostIs.bind (rnsSub_cost v2R p.2.2.2.2) fun aNumR =>
     CostIs.bind (rnsSub_cost u2R p.2.2.2.1) fun aDenR =>
     CostIs.bind (muxRns_cost isDbl dNumR aNumR) fun numR =>
     CostIs.bind (muxRns_cost isDbl dDenR aDenR) fun denR =>
     CostIs.bind (muxRns_cost skipDiv (constRns 1) denR) fun denSafeR =>
     CostIs.bind (witnessPair510_cost _) fun plam =>
     CostIs.bind (toRns_cost plam.1) fun lamR =>
     CostIs.bind (fastToRns_cost plam.2) fun klamR =>
     CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 32 .mul 0 1 q (dblBiasQ : ℤ))
       (rnsAssertQuadLinZeroP2_cost (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)) rfl) fun _ =>
     CostIs.bind (highX3NZ_cost plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R) fun pu3 =>
     CostIs.bind (montY3StepRnsSubRet_cost plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2) fun pv3 =>
     CostIs.bind (muxWord_cost qm.2.2 p.1 pu3.1) fun uMid =>
     CostIs.bind (muxWord_cost qm.2.2 p.2.1 pv3.1) fun vMid =>
     CostIs.bind (muxWord_cost p.2.2.1 qm.1 uMid) fun uOut =>
     CostIs.bind (muxWord_cost p.2.2.1 qm.2.1 vMid) fun vOut =>
     CostIs.bind (muxRns_cost qm.2.2 p.2.2.2.1 pu3.2) fun uMidR =>
     CostIs.bind (muxRns_cost qm.2.2 p.2.2.2.2 pv3.2) fun vMidR =>
     CostIs.bind (muxRns_cost p.2.2.1 u2R uMidR) fun uOutR =>
     CostIs.bind (muxRns_cost p.2.2.1 v2R vMidR) fun vOutR =>
     CostIs.pure _)
    (by simp only [weierAddRnsPreNoLtXCost, count_add_zero, count_add_assoc, Count.zero_add, Nat.reduceSub])

theorem weierAddRnsPreNoLtX_elab (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire) :
    ElabSpec (weierAddRnsPreNoLtX p qm u2R v2R isV0) weierAddRnsPreNoLtXElab :=
  ElabSpec.eq
    (ElabSpec.bind (isEqWordFast_elab p.1 qm.1) fun eqU =>
     ElabSpec.bind (isEqWordFast_elab p.2.1 qm.2.1) fun eqV =>
     ElabSpec.bind (ElabSpec.pure isV0) fun isV0 =>
     ElabSpec.bind (andGate_elab _ _) fun bothFin =>
     ElabSpec.bind (andGate_elab bothFin eqU) fun bothFinEqU =>
     ElabSpec.bind (orGate_elab _ isV0) fun neqVOrV0 =>
     ElabSpec.bind (andGate_elab bothFinEqU neqVOrV0) fun isNeg =>
     ElabSpec.bind (andGate_elab eqV _) fun eqVAndNz =>
     ElabSpec.bind (andGate_elab bothFinEqU eqVAndNz) fun isDbl =>
     ElabSpec.bind (andGate_elab p.2.2.1 qm.2.2) fun bothInf =>
     ElabSpec.bind (orGate_elab bothInf isNeg) fun outInf =>
     let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
     ElabSpec.bind (rnsSqr_elab p.2.2.2.1) fun u1SqR =>
     ElabSpec.bind (rnsMulConstAddConst_elab 3 aW_nat u1SqR) fun dNumR =>
     ElabSpec.bind (rnsMul2Fast_elab p.2.2.2.2) fun dDenR =>
     ElabSpec.bind (rnsSub_elab v2R p.2.2.2.2) fun aNumR =>
     ElabSpec.bind (rnsSub_elab u2R p.2.2.2.1) fun aDenR =>
     ElabSpec.bind (muxRns_elab isDbl dNumR aNumR) fun numR =>
     ElabSpec.bind (muxRns_elab isDbl dDenR aDenR) fun denR =>
     ElabSpec.bind (muxRns_elab skipDiv (constRns 1) denR) fun denSafeR =>
     ElabSpec.bind (witnessPair510_elab _) fun plam =>
     ElabSpec.bind (toRns_elab plam.1) fun lamR =>
     ElabSpec.bind (fastToRns_elab plam.2) fun klamR =>
     ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 32 .mul 0 1 q (dblBiasQ : ℤ))
       (rnsAssertQuadLinZeroP2_elab (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)) rfl) fun _ =>
     ElabSpec.bind (highX3NZ_elab plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R) fun pu3 =>
     ElabSpec.bind (montY3StepRnsSubRet_elab plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2) fun pv3 =>
     ElabSpec.bind (muxWord_elab qm.2.2 p.1 pu3.1) fun uMid =>
     ElabSpec.bind (muxWord_elab qm.2.2 p.2.1 pv3.1) fun vMid =>
     ElabSpec.bind (muxWord_elab p.2.2.1 qm.1 uMid) fun uOut =>
     ElabSpec.bind (muxWord_elab p.2.2.1 qm.2.1 vMid) fun vOut =>
     ElabSpec.bind (muxRns_elab qm.2.2 p.2.2.2.1 pu3.2) fun uMidR =>
     ElabSpec.bind (muxRns_elab qm.2.2 p.2.2.2.2 pv3.2) fun vMidR =>
     ElabSpec.bind (muxRns_elab p.2.2.1 u2R uMidR) fun uOutR =>
     ElabSpec.bind (muxRns_elab p.2.2.1 v2R vMidR) fun vOutR =>
     ElabSpec.pure _)
    (by simp only [weierAddRnsPreNoLtXElab, Nat.add_zero, Nat.add_assoc, Nat.zero_add, Nat.reduceSub])

theorem weierAddRnsPreNoLtX_checked {aff : Prop} (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire)
    (hp : aff → AffineMR p) (hq : aff → AffineM qm)
    (hu2R : aff → RnsAffine u2R) (hv2R : aff → RnsAffine v2R) (hisV0 : aff → Affine isV0) :
    Checked aff (weierAddRnsPreNoLtX p qm u2R v2R isV0) AffineMR :=
  Checked.bind (isEqWordFast_checked p.1 qm.1 (fun h => (hp h).1) (fun h => (hq h).1)) fun eqU heqU =>
  Checked.bind (isEqWordFast_checked p.2.1 qm.2.1 (fun h => (hp h).2.1) (fun h => (hq h).2.1)) fun eqV heqV =>
  Checked.bind (Checked.pure (aff := aff) (p := fun r => Affine r) isV0 (fun h => hisV0 h)) fun isV0 hisV0 =>
  Checked.bind (andGate_checked _ _ (fun h => affine_add (affine_const 1) (hp h).2.2.1) (fun h => affine_add (affine_const 1) (hq h).2.2)) fun bothFin hbothFin =>
  Checked.bind (andGate_checked bothFin eqU hbothFin heqU) fun bothFinEqU hbothFinEqU =>
  Checked.bind (orGate_checked _ isV0 (fun h => affine_add (affine_const 1) (heqV h)) hisV0) fun neqVOrV0 hneqVOrV0 =>
  Checked.bind (andGate_checked bothFinEqU neqVOrV0 hbothFinEqU hneqVOrV0) fun isNeg hisNeg =>
  Checked.bind (andGate_checked eqV _ heqV (fun h => affine_add (affine_const 1) (hisV0 h))) fun eqVAndNz heqVAndNz =>
  Checked.bind (andGate_checked bothFinEqU eqVAndNz hbothFinEqU heqVAndNz) fun isDbl hisDbl =>
  Checked.bind (andGate_checked p.2.2.1 qm.2.2 (fun h => (hp h).2.2.1) (fun h => (hq h).2.2)) fun bothInf hbothInf =>
  Checked.bind (orGate_checked bothInf isNeg hbothInf hisNeg) fun outInf houtInf =>
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  have hskipDiv : aff → Affine skipDiv := fun h => affine_add (affine_add ((hp h).2.2.1) ((hq h).2.2)) (houtInf h)
  Checked.bind (rnsSqr_checked (fun h => (hp h).2.2.2.1)) fun u1SqR hu1SqR =>
  Checked.bind (rnsMulConstAddConst_checked 3 aW_nat hu1SqR) fun dNumR hdNumR =>
  Checked.bind (rnsMul2Fast_checked (fun h => (hp h).2.2.2.2)) fun dDenR hdDenR =>
  Checked.bind (rnsSub_checked hv2R (fun h => (hp h).2.2.2.2)) fun aNumR haNumR =>
  Checked.bind (rnsSub_checked hu2R (fun h => (hp h).2.2.2.1)) fun aDenR haDenR =>
  Checked.bind (muxRns_checked isDbl dNumR aNumR hisDbl hdNumR haNumR) fun numR hnumR =>
  Checked.bind (muxRns_checked isDbl dDenR aDenR hisDbl hdDenR haDenR) fun denR hdenR =>
  Checked.bind (muxRns_checked skipDiv (constRns 1) denR hskipDiv (fun _ => constRns_affine 1) hdenR) fun denSafeR hdenSafeR =>
  Checked.bind (witnessPair510_checked _ (isIR_weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv)) fun plam hplam =>
  Checked.bind (toRns_checked (fun h => (hplam h).1)) fun lamR hlamR =>
  Checked.bind (fastToRns_checked (fun h => (hplam h).2)) fun klamR hklamR =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
    (fun h => ⟨hlamR h, hdenSafeR h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; exact hnumR h)
    hklamR) fun _ _ =>
  Checked.bind (highX3NZ_checked plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R
    (fun h => (hplam h).1) hlamR (fun h => (hp h).2.2.2.1) hu2R) fun pu3 hpu3 =>
  Checked.bind (montY3StepRnsSubRet_checked plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
    hlamR (fun h => (hp h).2.2.2.1) (fun h => (hpu3 h).2) (fun h => (hp h).2.2.2.2)) fun pv3 hpv3 =>
  Checked.bind (muxWord_checked qm.2.2 p.1 pu3.1 (fun h => (hq h).2.2) (fun h => (hp h).1) (fun h => (hpu3 h).1)) fun uMid huMid =>
  Checked.bind (muxWord_checked qm.2.2 p.2.1 pv3.1 (fun h => (hq h).2.2) (fun h => (hp h).2.1) (fun h => (hpv3 h).1)) fun vMid hvMid =>
  Checked.bind (muxWord_checked p.2.2.1 qm.1 uMid (fun h => (hp h).2.2.1) (fun h => (hq h).1) huMid) fun uOut huOut =>
  Checked.bind (muxWord_checked p.2.2.1 qm.2.1 vMid (fun h => (hp h).2.2.1) (fun h => (hq h).2.1) hvMid) fun vOut hvOut =>
  Checked.bind (muxRns_checked qm.2.2 p.2.2.2.1 pu3.2 (fun h => (hq h).2.2) (fun h => (hp h).2.2.2.1) (fun h => (hpu3 h).2)) fun uMidR huMidR =>
  Checked.bind (muxRns_checked qm.2.2 p.2.2.2.2 pv3.2 (fun h => (hq h).2.2) (fun h => (hp h).2.2.2.2) (fun h => (hpv3 h).2)) fun vMidR hvMidR =>
  Checked.bind (muxRns_checked p.2.2.1 u2R uMidR (fun h => (hp h).2.2.1) hu2R huMidR) fun uOutR huOutR =>
  Checked.bind (muxRns_checked p.2.2.1 v2R vMidR (fun h => (hp h).2.2.1) hv2R hvMidR) fun vOutR hvOutR =>
  Checked.pure (uOut, vOut, outInf, uOutR, vOutR) fun h =>
    ⟨huOut h, hvOut h, houtInf h, huOutR h, hvOutR h⟩

theorem weierAddRnsPreNoLtX_safe {k : ℕ} (p : MontRnsWire) (qm : MontWire) (u2R v2R : RnsVal) (isV0 : Wire)
    (hp : ReadsMR k p) (hq : ReadsM k qm)
    (hu2R : RnsReads k u2R) (hv2R : RnsReads k v2R) (hisV0 : Reads k isV0) :
    Safe k (weierAddRnsPreNoLtX p qm u2R v2R isV0) ReadsMR := by
  refine Safe.bind (isEqWordFast_safe p.1 qm.1 hp.1 hq.1) fun m1 h1 eqU heqU => ?_
  have hp1 := readsMR_mono hp h1; have hq1 := readsM_mono hq h1
  refine Safe.bind (isEqWordFast_safe p.2.1 qm.2.1 hp1.2.1 hq1.2.1) fun m2 h2 eqV heqV => ?_
  have hp2 := readsMR_mono hp1 h2; have hq2 := readsM_mono hq1 h2; have heqU2 := heqU.mono h2
  refine Safe.bind (Safe.pure (p := fun k' r => Reads k' r) isV0 (fun k' hk' => hisV0.mono (le_trans (le_trans h1 h2) hk'))) fun m3 h3 isV0 hisV0 => ?_
  have hp3 := readsMR_mono hp2 h3; have hq3 := readsM_mono hq2 h3
  have heqU3 := heqU2.mono h3; have heqV3 := heqV.mono h3
  refine Safe.bind (andGate_safe _ _ (Reads.add (Reads.const m3 1) hp3.2.2.1) (Reads.add (Reads.const m3 1) hq3.2.2)) fun m4 h4 bothFin hbothFin => ?_
  have hp4 := readsMR_mono hp3 h4; have hq4 := readsM_mono hq3 h4
  have heqU4 := heqU3.mono h4; have heqV4 := heqV3.mono h4; have hisV04 := hisV0.mono h4
  refine Safe.bind (andGate_safe bothFin eqU hbothFin heqU4) fun m5 h5 bothFinEqU hbothFinEqU => ?_
  have hp5 := readsMR_mono hp4 h5; have hq5 := readsM_mono hq4 h5
  have heqV5 := heqV4.mono h5; have hisV05 := hisV04.mono h5
  refine Safe.bind (orGate_safe _ isV0 (Reads.add (Reads.const m5 1) heqV5) hisV05) fun m6 h6 neqVOrV0 hneqVOrV0 => ?_
  have hp6 := readsMR_mono hp5 h6; have hq6 := readsM_mono hq5 h6
  have heqV6 := heqV5.mono h6; have hisV06 := hisV05.mono h6; have hbfu6 := hbothFinEqU.mono h6
  refine Safe.bind (andGate_safe bothFinEqU neqVOrV0 hbfu6 hneqVOrV0) fun m7 h7 isNeg hisNeg => ?_
  have hp7 := readsMR_mono hp6 h7; have hq7 := readsM_mono hq6 h7
  have heqV7 := heqV6.mono h7; have hisV07 := hisV06.mono h7; have hbfu7 := hbfu6.mono h7
  refine Safe.bind (andGate_safe eqV _ heqV7 (Reads.add (Reads.const m7 1) hisV07)) fun m8 h8 eqVAndNz heqVAndNz => ?_
  have hp8 := readsMR_mono hp7 h8; have hq8 := readsM_mono hq7 h8
  have hbfu8 := hbfu7.mono h8; have hisNeg8 := hisNeg.mono h8
  refine Safe.bind (andGate_safe bothFinEqU eqVAndNz hbfu8 heqVAndNz) fun m9 h9 isDbl hisDbl => ?_
  have hp9 := readsMR_mono hp8 h9; have hq9 := readsM_mono hq8 h9; have hisNeg9 := hisNeg8.mono h9
  refine Safe.bind (andGate_safe p.2.2.1 qm.2.2 hp9.2.2.1 hq9.2.2) fun m10 h10 bothInf hbothInf => ?_
  have hp10 := readsMR_mono hp9 h10; have hq10 := readsM_mono hq9 h10
  have hisNeg10 := hisNeg9.mono h10; have hisDbl10 := hisDbl.mono h10
  refine Safe.bind (orGate_safe bothInf isNeg hbothInf hisNeg10) fun m11 h11 outInf houtInf => ?_
  have hp11 := readsMR_mono hp10 h11; have hq11 := readsM_mono hq10 h11
  have hisNeg11 := hisNeg10.mono h11; have hisDbl11 := hisDbl10.mono h11
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  have hskipDiv : Reads m11 skipDiv := (Reads.add hp11.2.2.1 hq11.2.2).add houtInf
  have hp15 := hp11; have hq15 := hq11
  have hisDbl15 := hisDbl11; have houtInf15 := houtInf; have hskip15 := hskipDiv
  have hu2R15 := rnsReads_mono (by omega : k ≤ m11) hu2R
  have hv2R := rnsReads_mono (by omega : k ≤ m11) hv2R
  refine Safe.bind (rnsSqr_safe hp15.2.2.2.1) fun m16 h16 u1SqR hu1SqR => ?_
  have hp16 := readsMR_mono hp15 h16; have hq16 := readsM_mono hq15 h16
  have hisDbl16 := hisDbl15.mono h16; have houtInf16 := houtInf15.mono h16; have hskip16 := hskip15.mono h16
  have hu2R16 := rnsReads_mono h16 hu2R15; have hv2R16 := rnsReads_mono h16 hv2R
  refine Safe.bind (rnsMulConstAddConst_safe 3 aW_nat hu1SqR) fun m20 h20 dNumR hdNumR => ?_
  have hp20 := readsMR_mono hp16 h20; have hq20 := readsM_mono hq16 h20
  have hisDbl20 := hisDbl16.mono h20; have houtInf20 := houtInf16.mono h20; have hskip20 := hskip16.mono h20
  have hu2R20 := rnsReads_mono h20 hu2R16; have hv2R20 := rnsReads_mono h20 hv2R16
  refine Safe.bind (rnsMul2Fast_safe hp20.2.2.2.2) fun m21 h21 dDenR hdDenR => ?_
  have hp21 := readsMR_mono hp20 h21; have hq21 := readsM_mono hq20 h21
  have hisDbl21 := hisDbl20.mono h21; have houtInf21 := houtInf20.mono h21; have hskip21 := hskip20.mono h21
  have hu2R21 := rnsReads_mono h21 hu2R20; have hv2R21 := rnsReads_mono h21 hv2R20
  have hdNum21 := rnsReads_mono h21 hdNumR
  refine Safe.bind (rnsSub_safe hv2R21 hp21.2.2.2.2) fun m22 h22 aNumR haNumR => ?_
  have hp22 := readsMR_mono hp21 h22; have hq22 := readsM_mono hq21 h22
  have hisDbl22 := hisDbl21.mono h22; have houtInf22 := houtInf21.mono h22; have hskip22 := hskip21.mono h22
  have hu2R22 := rnsReads_mono h22 hu2R21; have hv2R22 := rnsReads_mono h22 hv2R21
  have hdNum22 := rnsReads_mono h22 hdNum21; have hdDen22 := rnsReads_mono h22 hdDenR
  refine Safe.bind (rnsSub_safe hu2R22 hp22.2.2.2.1) fun m23 h23 aDenR haDenR => ?_
  have hp23 := readsMR_mono hp22 h23; have hq23 := readsM_mono hq22 h23
  have hisDbl23 := hisDbl22.mono h23; have houtInf23 := houtInf22.mono h23; have hskip23 := hskip22.mono h23
  have hu2R23 := rnsReads_mono h23 hu2R22; have hv2R23 := rnsReads_mono h23 hv2R22
  have hdNum23 := rnsReads_mono h23 hdNum22; have hdDen23 := rnsReads_mono h23 hdDen22
  have haNum23 := rnsReads_mono h23 haNumR
  refine Safe.bind (muxRns_safe isDbl dNumR aNumR hisDbl23 hdNum23 haNum23) fun m24 h24 numR hnumR => ?_
  have hp24 := readsMR_mono hp23 h24; have hq24 := readsM_mono hq23 h24
  have hisDbl24 := hisDbl23.mono h24; have houtInf24 := houtInf23.mono h24; have hskip24 := hskip23.mono h24
  have hu2R24 := rnsReads_mono h24 hu2R23; have hv2R24 := rnsReads_mono h24 hv2R23
  have hdDen24 := rnsReads_mono h24 hdDen23; have haDen24 := rnsReads_mono h24 haDenR
  refine Safe.bind (muxRns_safe isDbl dDenR aDenR hisDbl24 hdDen24 haDen24) fun m25 h25 denR hdenR => ?_
  have hp25 := readsMR_mono hp24 h25; have hq25 := readsM_mono hq24 h25
  have hisDbl25 := hisDbl24.mono h25; have houtInf25 := houtInf24.mono h25; have hskip25 := hskip24.mono h25
  have hu2R25 := rnsReads_mono h25 hu2R24; have hv2R25 := rnsReads_mono h25 hv2R24
  have hnumR25 := rnsReads_mono h25 hnumR
  refine Safe.bind (muxRns_safe skipDiv (constRns 1) denR hskip25 (constRns_reads m25 1) hdenR) fun m26 h26 denSafeR hdenSafeR => ?_
  have hp26 := readsMR_mono hp25 h26; have hq26 := readsM_mono hq25 h26
  have hisDbl26 := hisDbl25.mono h26; have houtInf26 := houtInf25.mono h26; have hskip26 := hskip25.mono h26
  have hu2R26 := rnsReads_mono h26 hu2R25; have hv2R26 := rnsReads_mono h26 hv2R25
  have hnumR26 := rnsReads_mono h26 hnumR25
  refine Safe.bind (witnessPair510_safe (weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv)
    (fun k' hk _ _ hag =>
      eval_weierAddLamIR_congr p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv
        (fun i hi => (hp26.1 i hi).mono hk _ _ hag)
        (fun i hi => (hp26.2.1 i hi).mono hk _ _ hag)
        (fun i hi => (hq26.1 i hi).mono hk _ _ hag)
        (fun i hi => (hq26.2.1 i hi).mono hk _ _ hag)
        (hisDbl26.mono hk _ _ hag)
        (hskip26.mono hk _ _ hag))) fun m27 h27 plam hplam => ?_
  have hp27 := readsMR_mono hp26 h27; have hq27 := readsM_mono hq26 h27
  have houtInf27 := houtInf26.mono h27
  have hu2R27 := rnsReads_mono h27 hu2R26; have hv2R27 := rnsReads_mono h27 hv2R26
  have hnumR27 := rnsReads_mono h27 hnumR26; have hdenSafe27 := rnsReads_mono h27 hdenSafeR
  refine Safe.bind (toRns_safe hplam.1) fun m28 h28 lamR hlamR => ?_
  have hp28 := readsMR_mono hp27 h28; have hq28 := readsM_mono hq27 h28
  have houtInf28 := houtInf27.mono h28
  have hu2R28 := rnsReads_mono h28 hu2R27; have hv2R28 := rnsReads_mono h28 hv2R27
  have hnumR28 := rnsReads_mono h28 hnumR27; have hdenSafe28 := rnsReads_mono h28 hdenSafe27
  have hplam28 := And.intro (readsW_mono hplam.1 h28) (readsW_mono hplam.2 h28)
  refine Safe.bind (fastToRns_safe hplam28.2) fun m29 h29 klamR hklamR => ?_
  have hp29 := readsMR_mono hp28 h29; have hq29 := readsM_mono hq28 h29
  have houtInf29 := houtInf28.mono h29
  have hu2R29 := rnsReads_mono h29 hu2R28; have hv2R29 := rnsReads_mono h29 hv2R28
  have hnumR29 := rnsReads_mono h29 hnumR28; have hdenSafe29 := rnsReads_mono h29 hdenSafe28
  have hlamR29 := rnsReads_mono h29 hlamR; have hplam29 := readsW_mono hplam28.1 h29
  refine Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
    ⟨hlamR29, hdenSafe29⟩ (fun _ hx => by simp at hx)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; exact hnumR29)
    hklamR) fun m30 h30 _ _ => ?_
  have hp31 := readsMR_mono hp29 h30; have hq31 := readsM_mono hq29 h30
  have houtInf31 := houtInf29.mono h30
  have hu2R31 := rnsReads_mono h30 hu2R29; have hv2R31 := rnsReads_mono h30 hv2R29
  have hlamR31 := rnsReads_mono h30 hlamR29; have hplam31 := readsW_mono hplam29 h30
  refine Safe.bind (highX3NZ_safe plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R
    hplam31 hp31.1 hq31.1 hlamR31 hp31.2.2.2.1 hu2R31) fun m32 h32 pu3 hpu3 => ?_
  have hp32 := readsMR_mono hp31 h32; have hq32 := readsM_mono hq31 h32
  have houtInf32 := houtInf31.mono h32
  have hu2R32 := rnsReads_mono h32 hu2R31; have hv2R32 := rnsReads_mono h32 hv2R31
  have hlamR32 := rnsReads_mono h32 hlamR31; have hplam32 := readsW_mono hplam31 h32
  refine Safe.bind (montY3StepRnsSubRet_safe plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
    hplam32 hp32.1 hpu3.1 hp32.2.1 hlamR32 hp32.2.2.2.1 hpu3.2 hp32.2.2.2.2) fun m33 h33 pv3 hpv3 => ?_
  have hp33 := readsMR_mono hp32 h33; have hq33 := readsM_mono hq32 h33
  have houtInf33 := houtInf32.mono h33
  have hu2R33 := rnsReads_mono h33 hu2R32; have hv2R33 := rnsReads_mono h33 hv2R32
  have hu3_33 := readsW_mono hpu3.1 h33; have hu3R_33 := rnsReads_mono h33 hpu3.2
  refine Safe.bind (muxWord_safe qm.2.2 p.1 pu3.1 hq33.2.2 hp33.1 hu3_33) fun m34 h34 uMid huMid => ?_
  have hp34 := readsMR_mono hp33 h34; have hq34 := readsM_mono hq33 h34
  have houtInf34 := houtInf33.mono h34
  have hu2R34 := rnsReads_mono h34 hu2R33; have hv2R34 := rnsReads_mono h34 hv2R33
  have hu3R_34 := rnsReads_mono h34 hu3R_33; have hv3_34 := readsW_mono hpv3.1 h34; have hv3R_34 := rnsReads_mono h34 hpv3.2
  refine Safe.bind (muxWord_safe qm.2.2 p.2.1 pv3.1 hq34.2.2 hp34.2.1 hv3_34) fun m35 h35 vMid hvMid => ?_
  have hp35 := readsMR_mono hp34 h35; have hq35 := readsM_mono hq34 h35
  have houtInf35 := houtInf34.mono h35
  have hu2R35 := rnsReads_mono h35 hu2R34; have hv2R35 := rnsReads_mono h35 hv2R34
  have hu3R_35 := rnsReads_mono h35 hu3R_34; have hv3R_35 := rnsReads_mono h35 hv3R_34
  have huMid35 := readsW_mono huMid h35
  refine Safe.bind (muxWord_safe p.2.2.1 qm.1 uMid hp35.2.2.1 hq35.1 huMid35) fun m36 h36 uOut huOut => ?_
  have hp36 := readsMR_mono hp35 h36; have hq36 := readsM_mono hq35 h36
  have houtInf36 := houtInf35.mono h36
  have hu2R36 := rnsReads_mono h36 hu2R35; have hv2R36 := rnsReads_mono h36 hv2R35
  have hu3R_36 := rnsReads_mono h36 hu3R_35; have hv3R_36 := rnsReads_mono h36 hv3R_35
  have hvMid36 := readsW_mono hvMid h36; have huOut36 := readsW_mono huOut (le_refl _)
  refine Safe.bind (muxWord_safe p.2.2.1 qm.2.1 vMid hp36.2.2.1 hq36.2.1 hvMid36) fun m37 h37 vOut hvOut => ?_
  have hp37 := readsMR_mono hp36 h37; have hq37 := readsM_mono hq36 h37
  have houtInf37 := houtInf36.mono h37
  have hu2R37 := rnsReads_mono h37 hu2R36; have hv2R37 := rnsReads_mono h37 hv2R36
  have hu3R_37 := rnsReads_mono h37 hu3R_36; have hv3R_37 := rnsReads_mono h37 hv3R_36
  have huOut37 := readsW_mono huOut36 h37; have hvOut37 := readsW_mono hvOut (le_refl _)
  refine Safe.bind (muxRns_safe qm.2.2 p.2.2.2.1 pu3.2 hq37.2.2 hp37.2.2.2.1 hu3R_37) fun m38 h38 uMidR huMidR => ?_
  have hp38 := readsMR_mono hp37 h38; have hq38 := readsM_mono hq37 h38
  have houtInf38 := houtInf37.mono h38
  have hu2R38 := rnsReads_mono h38 hu2R37; have hv2R38 := rnsReads_mono h38 hv2R37
  have hv3R_38 := rnsReads_mono h38 hv3R_37
  have huOut38 := readsW_mono huOut37 h38; have hvOut38 := readsW_mono hvOut37 h38
  refine Safe.bind (muxRns_safe qm.2.2 p.2.2.2.2 pv3.2 hq38.2.2 hp38.2.2.2.2 hv3R_38) fun m39 h39 vMidR hvMidR => ?_
  have hp39 := readsMR_mono hp38 h39
  have houtInf39 := houtInf38.mono h39
  have hu2R39 := rnsReads_mono h39 hu2R38; have hv2R39 := rnsReads_mono h39 hv2R38
  have huMidR39 := rnsReads_mono h39 huMidR
  have huOut39 := readsW_mono huOut38 h39; have hvOut39 := readsW_mono hvOut38 h39
  refine Safe.bind (muxRns_safe p.2.2.1 u2R uMidR hp39.2.2.1 hu2R39 huMidR39) fun m40 h40 uOutR huOutR => ?_
  have hp40 := readsMR_mono hp39 h40
  have houtInf40 := houtInf39.mono h40
  have hv2R40 := rnsReads_mono h40 hv2R39; have hvMidR40 := rnsReads_mono h40 hvMidR
  have huOut40 := readsW_mono huOut39 h40; have hvOut40 := readsW_mono hvOut39 h40
  have huOutR40 := rnsReads_mono (le_refl _) huOutR
  refine Safe.bind (muxRns_safe p.2.2.1 v2R vMidR hp40.2.2.1 hv2R40 hvMidR40) fun m41 h41 vOutR hvOutR => ?_
  exact Safe.pure (uOut, vOut, outInf, uOutR, vOutR) fun _ hk =>
    ⟨readsW_mono huOut40 (le_trans h41 hk), readsW_mono hvOut40 (le_trans h41 hk),
     houtInf40.mono (le_trans h41 hk),
     rnsReads_mono (le_trans h41 hk) huOutR40, rnsReads_mono hk hvOutR⟩


theorem weierAddRnsPreNoLtX_sound (env : Environment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (u2R v2R : RnsVal) (isV0 : Wire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env P p) (hq : WeierWireValid env Q qm)
    (hu2R : RnsRepresents env u2R (wordVal env qm.1 : ℤ))
    (hv2R : RnsRepresents env v2R (wordVal env qm.2.1 : ℤ))
    (hisV0 : isV0.eval env = 1 ↔ wordVal env p.2.1 = 0) :
    soundJudge env (weierAddRnsPreNoLtX p qm u2R v2R isV0) (fun r => WeierRnsWireValidNoLtX env (add P Q) r) :=
  soundJudge.bind (isEqWordFast_sound env p.1 qm.1) fun eqU heqU =>
  soundJudge.bind (isEqWordFast_sound env p.2.1 qm.2.1) fun eqV heqV =>
  soundJudge.bind (soundJudge.pure (p := fun r => r.eval env = 1 ↔ wordVal env p.2.1 = 0) isV0 hisV0) fun isV0 hisV0 =>
  soundJudge.bind (andGate_sound env _ _) fun bothFin hbothFin =>
  soundJudge.bind (andGate_sound env bothFin eqU) fun bothFinEqU hbothFinEqU =>
  soundJudge.bind (orGate_sound env _ isV0) fun neqVOrV0 hneqVOrV0 =>
  soundJudge.bind (andGate_sound env bothFinEqU neqVOrV0) fun isNeg hisNeg =>
  soundJudge.bind (andGate_sound env eqV _) fun eqVAndNz heqVAndNz =>
  soundJudge.bind (andGate_sound env bothFinEqU eqVAndNz) fun isDbl hisDbl =>
  soundJudge.bind (andGate_sound env p.2.2.1 qm.2.2) fun bothInf hbothInf =>
  soundJudge.bind (orGate_sound env bothInf isNeg) fun outInf houtInf =>
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  soundJudge.bind (rnsSqr_sound env hp.2.2.2.1) fun u1SqR hu1SqR =>
  soundJudge.bind (rnsMulConstAddConst_sound env 3 aW_nat hu1SqR) fun dNumR hdNumR =>
  soundJudge.bind (rnsMul2Fast_sound env hp.2.2.2.2) fun dDenR hdDenR =>
  soundJudge.bind (rnsSub_sound env hv2R hp.2.2.2.2) fun aNumR haNumR =>
  soundJudge.bind (rnsSub_sound env hu2R hp.2.2.2.1) fun aDenR haDenR =>
  soundJudge.bind (muxRns_sound env isDbl dNumR aNumR hdNumR haNumR) fun numR hnumR =>
  soundJudge.bind (muxRns_sound env isDbl dDenR aDenR hdDenR haDenR) fun denR hdenR =>
  soundJudge.bind (muxRns_sound env skipDiv (constRns 1) denR (constRns_represents env 1) hdenR) fun denSafeR hdenSafeR =>
  soundJudge.bind (witnessPair510_sound env _) fun plam _ =>
  soundJudge.bind (toRns_sound env pow2W_le_254 plam.1) fun lamR hlamR =>
  soundJudge.bind (fastToRns_sound env pow2W_le_256 plam.2) fun klamR hklamR => by
    set numZ : ℤ := if isDbl.eval env = 1 then
      (3 : ℤ) * ((wordVal env p.1 : ℤ) * (wordVal env p.1 : ℤ)) + ((aW_nat : ℕ) : ℤ)
      else (wordVal env qm.2.1 : ℤ) - (wordVal env p.2.1 : ℤ)
    set denZ : ℤ := if skipDiv.eval env = 1 then (1 : ℕ)
      else if isDbl.eval env = 1 then (2 : ℤ) * (wordVal env p.2.1 : ℤ)
      else (wordVal env qm.1 : ℤ) - (wordVal env p.1 : ℤ)
    have hnum_rep : RnsRepresents env numR numZ := by
      simpa only [numZ, Nat.cast_ofNat, Nat.cast_one, add_assoc] using hnumR
    have hden_rep : RnsRepresents env denSafeR denZ := by
      simpa only [denZ, Nat.cast_ofNat] using hdenSafeR
    have hden_abs : |denZ| < 2 * (2 ^ 254 : ℤ) := by
      dsimp only [denZ]; split_ifs
      · simp
      · have h1 : (wordVal env p.2.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env p.2.1
        have h0 : 0 ≤ (2 : ℤ) * (wordVal env p.2.1 : ℤ) := mul_nonneg (by decide) (Nat.cast_nonneg _)
        rw [abs_of_nonneg h0]
        exact mul_lt_mul_of_pos_left h1 (by decide : (0 : ℤ) < 2)
      · have h1 : (wordVal env qm.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env qm.1
        have h2 : (wordVal env p.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env p.1
        rw [abs_lt]; constructor <;> linarith only [h1, h2]
    have hnum_bounds : -(2 ^ 508 : ℤ) < numZ ∧ numZ < 2 * (2 ^ 508 : ℤ) := by
      dsimp only [numZ]; split_ifs
      · have hu1 := mul_q_lt_19_32 hp.1
        have hu0 : (0 : ℤ) ≤ (wordVal env p.1 : ℤ) * (wordVal env p.1 : ℤ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have haw_lt : (aW_nat : ℤ) < (2 ^ 254 : ℤ) := by
          exact_mod_cast lt_trans aW_nat_lt_q q_lt_2_254
        have haw0 : (0 : ℤ) ≤ (aW_nat : ℤ) := Nat.cast_nonneg _
        exact lin_weier_num_pos hu0 hu1 haw0 haw_lt (by positivity)
      · have hv1 : (wordVal env p.2.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env p.2.1
        have hv2 : (wordVal env qm.2.1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast wordVal_lt env qm.2.1
        have hv10 : (0 : ℤ) ≤ (wordVal env p.2.1 : ℤ) := Nat.cast_nonneg _
        have hv20 : (0 : ℤ) ≤ (wordVal env qm.2.1 : ℤ) := Nat.cast_nonneg _
        have h254 : (2 ^ 254 : ℤ) < (2 ^ 508 : ℤ) := by
          exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 254 < 508)
        exact lin_num_neg hv10 hv1 hv20 hv2 h254
    have habs : 2 * |((wordVal env plam.1 : ℤ) * denZ) + ([] : List ℤ).sum - ([numZ] : List ℤ).sum -
        (q : ℤ) * (wordVal env plam.2 : ℤ) + (dblBiasQ : ℤ)| < (rnsLimitTrunc 32 : ℤ) := by
      rw [List.sum_nil, add_zero, list_sum_one]
      exact addLam_abs_bound (wordVal_lt env plam.1) (wordVal_lt env plam.2) hden_abs hnum_bounds.1 hnum_bounds.2
    refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
      ((wordVal env plam.1 : ℤ) * denZ) (wordVal env plam.2 : ℤ) [] [numZ]
      ⟨_, _, hlamR, hden_rep, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hnum_rep List.Forall₂.nil)
      hklamR habs) fun _ heqLam => ?_
    refine soundJudge.bind (highX3NZ_sound env plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R hlamR hp.2.2.2.1 hu2R)
      fun pu3 ⟨hu3eq, hu3R⟩ => ?_
    refine soundJudge.bind (montY3StepRnsSubRet_sound env plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
      hlamR hp.2.2.2.1 hu3R hp.2.2.2.2) fun pv3 ⟨hv3lt, hv3eq, hv3R⟩ => ?_
    refine soundJudge.bind (muxWord_sound env qm.2.2 p.1 pu3.1) fun uMid huMid => ?_
    refine soundJudge.bind (muxWord_sound env qm.2.2 p.2.1 pv3.1) fun vMid hvMid => ?_
    refine soundJudge.bind (muxWord_sound env p.2.2.1 qm.1 uMid) fun uOut huOut => ?_
    refine soundJudge.bind (muxWord_sound env p.2.2.1 qm.2.1 vMid) fun vOut hvOut => ?_
    refine soundJudge.bind (muxRns_sound env qm.2.2 p.2.2.2.1 pu3.2 hp.2.2.2.1 hu3R) fun uMidR huMidR => ?_
    refine soundJudge.bind (muxRns_sound env qm.2.2 p.2.2.2.2 pv3.2 hp.2.2.2.2 hv3R) fun vMidR hvMidR => ?_
    refine soundJudge.bind (muxRns_sound env p.2.2.1 u2R uMidR hu2R huMidR) fun uOutR huOutR => ?_
    refine soundJudge.bind (muxRns_sound env p.2.2.1 v2R vMidR hv2R hvMidR) fun vOutR hvOutR => ?_
    refine soundJudge.pure (uOut, vOut, outInf, uOutR, vOutR) ?_
    set mP := montRepOfEnv env (p.1, p.2.1, p.2.2.1)
    set mQ := montRepOfEnv env qm
    have hPinf : p.2.2.1.eval env = 1 ↔ mP.isInf = true := ⟨decide_eq_true, of_decide_eq_true⟩
    have hQinf : qm.2.2.eval env = 1 ↔ mQ.isInf = true := ⟨decide_eq_true, of_decide_eq_true⟩
    have heqU_iff : eqU.eval env = 1 ↔ mP.u = mQ.u := by
      rw [heqU]; exact (zmod_val_eq_iff hp.1 hq.1).symm
    have heqV_iff : eqV.eval env = 1 ↔ mP.v = mQ.v := by
      rw [heqV]; exact (zmod_val_eq_iff hp.2.1 hq.2.1).symm
    have hisV0_iff : isV0.eval env = 1 ↔ mP.v = 0 := by
      rw [hisV0]; exact (zmod_eq_zero_iff_nat hp.2.1).symm
    have hbf : bothFin.eval env = 1 ↔ (!mP.isInf && !mQ.isInf) = true := by
      rw [hbothFin, f2_and_eq_one]
      simp only [Expression.eval, f2_not_eq_one, Bool.and_eq_true, Bool.not_eq_true']
      have h1 : p.2.2.1.eval env = 0 ↔ mP.isInf = false := by
        constructor
        · intro h0; exact decide_eq_false (by rw [h0]; decide)
        · intro hf; rcases f2_cases (p.2.2.1.eval env) with h | h; exact h
          exact absurd (decide_eq_true h) (by change mP.isInf ≠ true; rw [hf]; decide)
      have h2 : qm.2.2.eval env = 0 ↔ mQ.isInf = false := by
        constructor
        · intro h0; exact decide_eq_false (by rw [h0]; decide)
        · intro hf; rcases f2_cases (qm.2.2.eval env) with h | h; exact h
          exact absurd (decide_eq_true h) (by change mQ.isInf ≠ true; rw [hf]; decide)
      rw [h1, h2]
    have hbfu : bothFinEqU.eval env = 1 ↔ (!mP.isInf && !mQ.isInf && decide (mP.u = mQ.u)) = true := by
      rw [hbothFinEqU, f2_and_eq_one, hbf, heqU_iff]; simp
    have hneqV : neqVOrV0.eval env = 1 ↔ (decide (mP.v ≠ mQ.v) || decide (mP.v = 0)) = true := by
      rw [hneqVOrV0, hisV0_iff]
      simp only [Expression.eval, f2_not_eq_one, Bool.or_eq_true, decide_eq_true_eq]
      have h1 : eqV.eval env = 0 ↔ mP.v ≠ mQ.v := by
        rcases f2_cases (eqV.eval env) with h | h
        · constructor
          · intro _ heq; have := heqV_iff.mpr heq; rw [h] at this; exact (by decide : (0 : K) ≠ 1) this
          · intro _; exact h
        · simp [h, heqV_iff.mp h]
      rw [h1]
    set bNeg : Bool := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && (decide (mP.v ≠ mQ.v) || decide (mP.v = 0))
    set bDbl : Bool := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && decide (mP.v = mQ.v) && decide (mP.v ≠ 0)
    have hisNeg_iff : isNeg.eval env = 1 ↔ bNeg = true := by
      rw [hisNeg, f2_and_eq_one, hbfu, hneqV]; simp [bNeg]
    have hisDbl_iff : isDbl.eval env = 1 ↔ bDbl = true := by
      rw [hisDbl, f2_and_eq_one, hbfu, heqVAndNz, f2_and_eq_one, heqV_iff]
      simp only [Expression.eval, f2_not_eq_one]
      have hnz : isV0.eval env = 0 ↔ mP.v ≠ 0 := by
        rcases f2_cases (isV0.eval env) with h | h
        · constructor
          · intro _ heq; have := hisV0_iff.mpr heq; rw [h] at this; exact (by decide : (0 : K) ≠ 1) this
          · intro _; exact h
        · simp [h, hisV0_iff.mp h]
      rw [hnz]; simp only [bDbl, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
    have houtInf_iff : outInf.eval env = 1 ↔ ((mP.isInf && mQ.isInf) || bNeg) = true := by
      rw [houtInf, hbothInf, f2_and_eq_one, hPinf, hQinf, hisNeg_iff]; simp
    have hneg_zero : bNeg = true → p.2.2.1.eval env = 0 ∧ qm.2.2.eval env = 0 := by
      intro hb
      have hn : isNeg.eval env = 1 := hisNeg_iff.mpr hb
      have hbfu1 : bothFinEqU.eval env = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hisNeg] using hn) |>.1
      have hbf1 : bothFin.eval env = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFinEqU] using hbfu1) |>.1
      have hb1 : ((1 : Wire) + p.2.2.1).eval env = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFin] using hbf1) |>.1
      have hb2 : ((1 : Wire) + qm.2.2).eval env = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFin] using hbf1) |>.2
      exact ⟨(f2_not_eq_one _).mp (by simpa [Expression.eval] using hb1),
        (f2_not_eq_one _).mp (by simpa [Expression.eval] using hb2)⟩
    have hout_iff' : outInf.eval env = 1 ↔
        ((p.2.2.1.eval env = 1 ∧ qm.2.2.eval env = 1) ∨ bNeg = true) := by
      rw [houtInf_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, ← hPinf, ← hQinf]
    have hskip_iff : skipDiv.eval env = 1 ↔ (mP.isInf || mQ.isInf || bNeg) = true := by
      have h := f2_skip_iff (p.2.2.1.eval env) (qm.2.2.eval env) (outInf.eval env) bNeg hout_iff' hneg_zero
      simpa [skipDiv, Expression.eval, hPinf, hQinf, Bool.or_eq_true, or_assoc] using h
    rw [List.sum_nil, add_zero, list_sum_one] at heqLam
    have hlam_fq := addLam_fq_of_Z heqLam
    have hnum_fq : (numZ : Fq) = if bDbl then 3 * mP.u ^ 2 + aW else mQ.v - mP.v := by
      have hmu1 : (wordVal env p.1 : Fq) = mP.u := rfl
      have hmv1 : (wordVal env p.2.1 : Fq) = mP.v := rfl
      have hmv2 : (wordVal env qm.2.1 : Fq) = mQ.v := rfl
      dsimp only [numZ]
      by_cases hd : bDbl = true
      · rw [if_pos hd, if_pos (hisDbl_iff.mpr hd)]
        push_cast; have : (aW_nat : Fq) = aW := rfl; rw [this, hmu1, sq]
      · have hne : isDbl.eval env ≠ 1 := fun h => hd (hisDbl_iff.mp h)
        rw [if_neg hd, if_neg hne]
        push_cast; rw [hmv1, hmv2]
    have hden_fq : (denZ : Fq) =
        if (mP.isInf || mQ.isInf || bNeg) = true then (1 : Fq)
        else if bDbl = true then 2 * mP.v else mQ.u - mP.u := by
      have hmu1 : (wordVal env p.1 : Fq) = mP.u := rfl
      have hmv1 : (wordVal env p.2.1 : Fq) = mP.v := rfl
      have hmu2 : (wordVal env qm.1 : Fq) = mQ.u := rfl
      dsimp only [denZ]
      by_cases hs : (mP.isInf || mQ.isInf || bNeg) = true
      · rw [if_pos hs, if_pos (hskip_iff.mpr hs)]; simp
      · have hnes : skipDiv.eval env ≠ 1 := fun h => hs (hskip_iff.mp h)
        rw [if_neg hs, if_neg hnes]
        by_cases hd : bDbl = true
        · rw [if_pos hd, if_pos (hisDbl_iff.mpr hd)]; push_cast; rw [hmv1]
        · have hned : isDbl.eval env ≠ 1 := fun h => hd (hisDbl_iff.mp h)
          rw [if_neg hd, if_neg hned]; push_cast; rw [hmu1, hmu2]
    have hlam_eq :
        (if (mP.isInf || mQ.isInf || bNeg) = true then (1 : Fq) else if bDbl = true then 2 * mP.v else mQ.u - mP.u) *
          (wordVal env plam.1 : Fq) =
        if bDbl = true then 3 * mP.u ^ 2 + aW else mQ.v - mP.v := by
      rw [← hden_fq, ← hnum_fq, hlam_fq]
    have hspec := weierAddComplete_spec hP hQ hp.2.2.1 hq.2.2 hlam_eq hu3eq hv3eq
    have hvOut_lt : wordVal env vOut < q := by
      rw [hvOut]; split_ifs
      · exact hq.2.1
      · rw [hvMid]; split_ifs; exact hp.2.1; exact hv3lt
    have huOut_fq : (wordVal env uOut : Fq) =
        if mP.isInf then mQ.u else if mQ.isInf then mP.u else (wordVal env pu3.1 : Fq) := by
      rw [huOut]
      by_cases hp1 : mP.isInf = true
      · rw [if_pos hp1, if_pos (hPinf.mpr hp1)]; rfl
      · have hnep : p.2.2.1.eval env ≠ 1 := fun h => hp1 (hPinf.mp h)
        rw [if_neg hp1, if_neg hnep, huMid]
        by_cases hq1 : mQ.isInf = true
        · rw [if_pos hq1, if_pos (hQinf.mpr hq1)]; rfl
        · have hneq : qm.2.2.eval env ≠ 1 := fun h => hq1 (hQinf.mp h)
          rw [if_neg hq1, if_neg hneq]
    have hvOut_fq : (wordVal env vOut : Fq) =
        if mP.isInf then mQ.v else if mQ.isInf then mP.v else (wordVal env pv3.1 : Fq) := by
      rw [hvOut]
      by_cases hp1 : mP.isInf = true
      · rw [if_pos hp1, if_pos (hPinf.mpr hp1)]; rfl
      · have hnep : p.2.2.1.eval env ≠ 1 := fun h => hp1 (hPinf.mp h)
        rw [if_neg hp1, if_neg hnep, hvMid]
        by_cases hq1 : mQ.isInf = true
        · rw [if_pos hq1, if_pos (hQinf.mpr hq1)]; rfl
        · have hneq : qm.2.2.eval env ≠ 1 := fun h => hq1 (hQinf.mp h)
          rw [if_neg hq1, if_neg hneq]
    have houtInf_dec : decide (outInf.eval env = 1) = ((mP.isInf && mQ.isInf) || bNeg) :=
      bool_eq_iff_eval _ _ houtInf_iff
    have huOutR_rep : RnsRepresents env uOutR (wordVal env uOut) := by
      rw [huOut]
      by_cases hp1 : p.2.2.1.eval env = 1
      · simp only [hp1, ↓reduceIte] at huOutR ⊢; exact huOutR
      · simp only [hp1, ↓reduceIte, huMid] at huOutR ⊢
        by_cases hq1 : qm.2.2.eval env = 1
        · simp only [hq1, ↓reduceIte] at huOutR ⊢; exact huOutR
        · simp only [hq1, ↓reduceIte] at huOutR ⊢; exact huOutR
    have hvOutR_rep : RnsRepresents env vOutR (wordVal env vOut) := by
      rw [hvOut]
      by_cases hp1 : p.2.2.1.eval env = 1
      · simp only [hp1, ↓reduceIte] at hvOutR ⊢; exact hvOutR
      · simp only [hp1, ↓reduceIte, hvMid] at hvOutR ⊢
        by_cases hq1 : qm.2.2.eval env = 1
        · simp only [hq1, ↓reduceIte] at hvOutR ⊢; exact hvOutR
        · simp only [hq1, ↓reduceIte] at hvOutR ⊢; exact hvOutR
    refine ⟨rfl, hvOut_lt, ?_, huOutR_rep, hvOutR_rep⟩
    unfold montRepOfEnv
    rw [huOut_fq, hvOut_fq, houtInf_dec]
    exact hspec

theorem weierAddRnsPreNoLtX_complete (env : ProverEnvironment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (u2R v2R : RnsVal) (isV0 : Wire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env.toEnvironment P p) (hq : WeierWireValid env.toEnvironment Q qm)
    (hu2R : RnsRepresents env.toEnvironment u2R (wordVal env.toEnvironment qm.1 : ℤ))
    (hv2R : RnsRepresents env.toEnvironment v2R (wordVal env.toEnvironment qm.2.1 : ℤ))
    (hisV0 : isV0.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment p.2.1 = 0) :
    completeJudge env (weierAddRnsPreNoLtX p qm u2R v2R isV0) (fun r => WeierRnsWireValid env.toEnvironment (add P Q) r) :=
  completeJudge.bind (isEqWordFast_complete env p.1 qm.1) fun eqU heqU =>
  completeJudge.bind (isEqWordFast_complete env p.2.1 qm.2.1) fun eqV heqV =>
  completeJudge.bind (completeJudge.pure (p := fun r => r.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment p.2.1 = 0) isV0 hisV0) fun isV0 hisV0 =>
  completeJudge.bind (andGate_complete env _ _) fun bothFin hbothFin =>
  completeJudge.bind (andGate_complete env bothFin eqU) fun bothFinEqU hbothFinEqU =>
  completeJudge.bind (orGate_complete env _ isV0) fun neqVOrV0 hneqVOrV0 =>
  completeJudge.bind (andGate_complete env bothFinEqU neqVOrV0) fun isNeg hisNeg =>
  completeJudge.bind (andGate_complete env eqV _) fun eqVAndNz heqVAndNz =>
  completeJudge.bind (andGate_complete env bothFinEqU eqVAndNz) fun isDbl hisDbl =>
  completeJudge.bind (andGate_complete env p.2.2.1 qm.2.2) fun bothInf hbothInf =>
  completeJudge.bind (orGate_complete env bothInf isNeg) fun outInf houtInf =>
  let skipDiv : Wire := p.2.2.1 + qm.2.2 + outInf
  completeJudge.bind (rnsSqr_complete env hp.2.2.2.1) fun u1SqR hu1SqR =>
  completeJudge.bind (rnsMulConstAddConst_complete env 3 aW_nat hu1SqR) fun dNumR hdNumR =>
  completeJudge.bind (rnsMul2Fast_complete env hp.2.2.2.2) fun dDenR hdDenR =>
  completeJudge.bind (rnsSub_complete env hv2R hp.2.2.2.2) fun aNumR haNumR =>
  completeJudge.bind (rnsSub_complete env hu2R hp.2.2.2.1) fun aDenR haDenR =>
  completeJudge.bind (muxRns_complete env isDbl dNumR aNumR hdNumR haNumR) fun numR hnumR =>
  completeJudge.bind (muxRns_complete env isDbl dDenR aDenR hdDenR haDenR) fun denR hdenR =>
  completeJudge.bind (muxRns_complete env skipDiv (constRns 1) denR (constRns_represents env.toEnvironment 1) hdenR) fun denSafeR hdenSafeR => by
    set E := env.toEnvironment
    set mP := montRepOfEnv E (p.1, p.2.1, p.2.2.1)
    set mQ := montRepOfEnv E qm
    have hPinf : p.2.2.1.eval E = 1 ↔ mP.isInf = true := ⟨decide_eq_true, of_decide_eq_true⟩
    have hQinf : qm.2.2.eval E = 1 ↔ mQ.isInf = true := ⟨decide_eq_true, of_decide_eq_true⟩
    have heqU_iff : eqU.eval E = 1 ↔ mP.u = mQ.u := by
      rw [heqU]; exact (zmod_val_eq_iff hp.1 hq.1).symm
    have heqV_iff : eqV.eval E = 1 ↔ mP.v = mQ.v := by
      rw [heqV]; exact (zmod_val_eq_iff hp.2.1 hq.2.1).symm
    have hisV0_iff : isV0.eval E = 1 ↔ mP.v = 0 := by
      rw [hisV0]; exact (zmod_eq_zero_iff_nat hp.2.1).symm
    have hbf : bothFin.eval E = 1 ↔ (!mP.isInf && !mQ.isInf) = true := by
      rw [hbothFin, f2_and_eq_one]
      simp only [Expression.eval, f2_not_eq_one, Bool.and_eq_true, Bool.not_eq_true']
      have h1 : p.2.2.1.eval E = 0 ↔ mP.isInf = false := by
        constructor
        · intro h0; exact decide_eq_false (by rw [h0]; decide)
        · intro hf; rcases f2_cases (p.2.2.1.eval E) with h | h; exact h
          exact absurd (decide_eq_true h) (by change mP.isInf ≠ true; rw [hf]; decide)
      have h2 : qm.2.2.eval E = 0 ↔ mQ.isInf = false := by
        constructor
        · intro h0; exact decide_eq_false (by rw [h0]; decide)
        · intro hf; rcases f2_cases (qm.2.2.eval E) with h | h; exact h
          exact absurd (decide_eq_true h) (by change mQ.isInf ≠ true; rw [hf]; decide)
      rw [h1, h2]
    have hbfu : bothFinEqU.eval E = 1 ↔ (!mP.isInf && !mQ.isInf && decide (mP.u = mQ.u)) = true := by
      rw [hbothFinEqU, f2_and_eq_one, hbf, heqU_iff]; simp
    have hneqV : neqVOrV0.eval E = 1 ↔ (decide (mP.v ≠ mQ.v) || decide (mP.v = 0)) = true := by
      rw [hneqVOrV0, hisV0_iff]
      simp only [Expression.eval, f2_not_eq_one, Bool.or_eq_true, decide_eq_true_eq]
      have h1 : eqV.eval E = 0 ↔ mP.v ≠ mQ.v := by
        rcases f2_cases (eqV.eval E) with h | h
        · constructor
          · intro _ heq; have := heqV_iff.mpr heq; rw [h] at this; exact (by decide : (0 : K) ≠ 1) this
          · intro _; exact h
        · simp [h, heqV_iff.mp h]
      rw [h1]
    set bNeg : Bool := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && (decide (mP.v ≠ mQ.v) || decide (mP.v = 0))
    set bDbl : Bool := !mP.isInf && !mQ.isInf && decide (mP.u = mQ.u) && decide (mP.v = mQ.v) && decide (mP.v ≠ 0)
    have hisNeg_iff : isNeg.eval E = 1 ↔ bNeg = true := by
      rw [hisNeg, f2_and_eq_one, hbfu, hneqV]; simp [bNeg]
    have hisDbl_iff : isDbl.eval E = 1 ↔ bDbl = true := by
      rw [hisDbl, f2_and_eq_one, hbfu, heqVAndNz, f2_and_eq_one, heqV_iff]
      simp only [Expression.eval, f2_not_eq_one]
      have hnz : isV0.eval E = 0 ↔ mP.v ≠ 0 := by
        rcases f2_cases (isV0.eval E) with h | h
        · constructor
          · intro _ heq; have := hisV0_iff.mpr heq; rw [h] at this; exact (by decide : (0 : K) ≠ 1) this
          · intro _; exact h
        · simp [h, hisV0_iff.mp h]
      rw [hnz]; simp only [bDbl, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]
    have houtInf_iff : outInf.eval E = 1 ↔ ((mP.isInf && mQ.isInf) || bNeg) = true := by
      rw [houtInf, hbothInf, f2_and_eq_one, hPinf, hQinf, hisNeg_iff]; simp
    have hneg_zero : bNeg = true → p.2.2.1.eval E = 0 ∧ qm.2.2.eval E = 0 := by
      intro hb
      have hn : isNeg.eval E = 1 := hisNeg_iff.mpr hb
      have hbfu1 : bothFinEqU.eval E = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hisNeg] using hn) |>.1
      have hbf1 : bothFin.eval E = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFinEqU] using hbfu1) |>.1
      have hb1 : ((1 : Wire) + p.2.2.1).eval E = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFin] using hbf1) |>.1
      have hb2 : ((1 : Wire) + qm.2.2).eval E = 1 :=
        (f2_and_eq_one _ _).mp (by simpa [hbothFin] using hbf1) |>.2
      exact ⟨(f2_not_eq_one _).mp (by simpa [Expression.eval] using hb1),
        (f2_not_eq_one _).mp (by simpa [Expression.eval] using hb2)⟩
    have hout_iff' : outInf.eval E = 1 ↔
        ((p.2.2.1.eval E = 1 ∧ qm.2.2.eval E = 1) ∨ bNeg = true) := by
      rw [houtInf_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, ← hPinf, ← hQinf]
    have hskip_iff : skipDiv.eval E = 1 ↔ (mP.isInf || mQ.isInf || bNeg) = true := by
      have h := f2_skip_iff (p.2.2.1.eval E) (qm.2.2.eval E) (outInf.eval E) bNeg hout_iff' hneg_zero
      simpa [skipDiv, Expression.eval, hPinf, hQinf, Bool.or_eq_true, or_assoc] using h
    have hden_ne : (skipDiv.eval E).val = 0 →
        (if (isDbl.eval E).val = 0 then ((wordVal E qm.1 : Fq) - (wordVal E p.1 : Fq))
         else 2 * (wordVal E p.2.1 : Fq)) ≠ 0 := by
      intro hs0
      have hs_ne1 : skipDiv.eval E ≠ 1 := by
        intro h1; rw [h1] at hs0; exact (by decide : ZMod.val (1 : K) ≠ 0) hs0
      have hskip_false : (mP.isInf || mQ.isInf || bNeg) ≠ true := fun h => hs_ne1 (hskip_iff.mpr h)
      have hPfin : mP.isInf = false := by
        cases hc : mP.isInf; rfl; exfalso; apply hskip_false; simp [hc]
      have hQfin : mQ.isInf = false := by
        cases hc : mQ.isInf; rfl; exfalso; apply hskip_false; simp [hc]
      have hbNeg_false : bNeg = false := by
        cases hc : bNeg; rfl; exfalso; apply hskip_false; simp [hc]
      by_cases hd0 : (isDbl.eval E).val = 0
      · rw [if_pos hd0]
        have hd_ne1 : isDbl.eval E ≠ 1 := by
          intro h1; rw [h1] at hd0; exact (by decide : ZMod.val (1 : K) ≠ 0) hd0
        have hbDbl_false : bDbl = false := by
          cases hc : bDbl; rfl; exfalso; exact hd_ne1 (hisDbl_iff.mpr hc)
        intro hsub0
        have hu_eq : mP.u = mQ.u := (sub_eq_zero.mp hsub0).symm
        by_cases hv_eq : mP.v = mQ.v
        · by_cases hv0 : mP.v = 0
          · have : bNeg = true := by simp [bNeg, hPfin, hQfin, hu_eq, hv0]
            rw [this] at hbNeg_false; cases hbNeg_false
          · have hqv0 : mQ.v ≠ 0 := hv_eq ▸ hv0
            have : bDbl = true := by simp [bDbl, hPfin, hQfin, hu_eq, hv_eq, hqv0]
            rw [this] at hbDbl_false; cases hbDbl_false
        · have : bNeg = true := by simp [bNeg, hPfin, hQfin, hu_eq, hv_eq]
          rw [this] at hbNeg_false; cases hbNeg_false
      · rw [if_neg hd0]
        have hd1 : isDbl.eval E = 1 := by
          rcases f2_cases (isDbl.eval E) with h | h
          · exact absurd (by rw [h]; decide) hd0
          · exact h
        have hbDbl_true : bDbl = true := hisDbl_iff.mp hd1
        have hv0 : mP.v ≠ 0 := by simp [bDbl] at hbDbl_true; exact hbDbl_true.2
        have h2ne : (2 : Fq) ≠ 0 := by decide
        exact mul_ne_zero h2ne hv0
    have hspec := weierAddLamRaw_spec hp.1 hp.2.1 hq.1 hq.2.1 hden_ne
    have heval := eval_weierAddLamIR p.1 p.2.1 qm.1 qm.2.1 isDbl skipDiv env
    unfold weierAddLamValue at heval
    rcases hraw : weierAddLamRaw (wordVal E p.1) (wordVal E p.2.1) (wordVal E qm.1) (wordVal E qm.2.1)
      (isDbl.eval E).val (skipDiv.eval E).val with ⟨vlam, vklam⟩
    rw [hraw] at hspec heval
    dsimp only at hspec heval
    refine completeJudge.bind (witnessPair510_complete env _
      (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun plam hplam => ?_
    have hlamLt : wordVal E plam.1 < q := by rw [hplam.1]; exact hspec.1
    refine completeJudge.bind (toRns_complete env pow2W_le_254 plam.1) fun lamR hlamR => ?_
    refine completeJudge.bind (fastToRns_complete env pow2W_le_256 plam.2) fun klamR hklamR => ?_
    set numZ : ℤ := if isDbl.eval E = 1 then
      (3 : ℤ) * ((wordVal E p.1 : ℤ) * (wordVal E p.1 : ℤ)) + ((aW_nat : ℕ) : ℤ)
      else (wordVal E qm.2.1 : ℤ) - (wordVal E p.2.1 : ℤ)
    set denZ : ℤ := if skipDiv.eval E = 1 then (1 : ℕ)
      else if isDbl.eval E = 1 then (2 : ℤ) * (wordVal E p.2.1 : ℤ)
      else (wordVal E qm.1 : ℤ) - (wordVal E p.1 : ℤ)
    have hnum_rep : RnsRepresents E numR numZ := by
      simpa only [numZ, Nat.cast_ofNat, Nat.cast_one, add_assoc] using hnumR
    have hden_rep : RnsRepresents E denSafeR denZ := by
      simpa only [denZ, Nat.cast_ofNat] using hdenSafeR
    have hnum_raw : numZ = if (isDbl.eval E).val = 0 then (wordVal E qm.2.1 : ℤ) - (wordVal E p.2.1 : ℤ)
        else 3 * ((wordVal E p.1 : ℤ) * (wordVal E p.1 : ℤ)) + (aW_nat : ℤ) := by
      dsimp only [numZ]
      rcases f2_cases (isDbl.eval E) with h0 | h1
      · have hne : isDbl.eval E ≠ 1 := by rw [h0]; decide
        have hv0 : (isDbl.eval E).val = 0 := by rw [h0]; decide
        rw [if_neg hne, if_pos hv0]
      · have hv1 : (isDbl.eval E).val ≠ 0 := by rw [h1]; decide
        rw [if_pos h1, if_neg hv1]
    have hden_raw : denZ = if (skipDiv.eval E).val = 0 then
        (if (isDbl.eval E).val = 0 then (wordVal E qm.1 : ℤ) - (wordVal E p.1 : ℤ)
         else 2 * (wordVal E p.2.1 : ℤ))
        else 1 := by
      dsimp only [denZ]
      rcases f2_cases (skipDiv.eval E) with hs0 | hs1
      · have hnes : skipDiv.eval E ≠ 1 := by rw [hs0]; decide
        have hvs0 : (skipDiv.eval E).val = 0 := by rw [hs0]; decide
        rw [if_neg hnes, if_pos hvs0]
        rcases f2_cases (isDbl.eval E) with hd0 | hd1
        · have hned : isDbl.eval E ≠ 1 := by rw [hd0]; decide
          have hvd0 : (isDbl.eval E).val = 0 := by rw [hd0]; decide
          rw [if_neg hned, if_pos hvd0]
        · have hvd1 : (isDbl.eval E).val ≠ 0 := by rw [hd1]; decide
          rw [if_pos hd1, if_neg hvd1]
      · have hvs1 : (skipDiv.eval E).val ≠ 0 := by rw [hs1]; decide
        rw [if_pos hs1, if_neg hvs1]; rfl
    have heqZ : (wordVal E plam.1 : ℤ) * denZ + ([] : List ℤ).sum - ([numZ] : List ℤ).sum -
        (q : ℤ) * (wordVal E plam.2 : ℤ) + (dblBiasQ : ℤ) = 0 := by
      rw [List.sum_nil, add_zero, list_sum_one, hnum_raw, hden_raw]
      have hspec2 := hspec.2.2
      rw [← hplam.1, ← hplam.2] at hspec2
      have hZ := congrArg Int.ofNat hspec2
      simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ
      have hq_val : (q : ℤ) = 21888242871839275222246405745257275088548364400416034343698204186575808495617 := rfl
      by_cases hs : (skipDiv.eval E).val = 0 <;> by_cases hd : (isDbl.eval E).val = 0 <;>
        (simp only [hs, hd, ↓reduceIte] at hZ ⊢;
         push_cast at hZ; dsimp only [E] at hZ ⊢;
         rw [hq_val]; linarith only [hZ])
    refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 32) (by decide) (by simp [pow2W]) (.mul lamR denSafeR) [] [numR] klamR q (dblBiasQ : ℤ)
      ((wordVal E plam.1 : ℤ) * denZ) (wordVal E plam.2 : ℤ) [] [numZ]
      ⟨_, _, hlamR, hden_rep, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hnum_rep List.Forall₂.nil)
      hklamR heqZ) fun _ _ => ?_
    refine completeJudge.bind (highX3NZ_complete env plam.1 p.1 qm.1 lamR p.2.2.2.1 u2R
      hlamLt hp.1 hq.1 hlamR hp.2.2.2.1 hu2R) fun pu3 ⟨hu3lt, hu3eq, hu3R⟩ => ?_
    refine completeJudge.bind (montY3StepRnsSubRet_complete env plam.1 p.1 pu3.1 p.2.1 lamR p.2.2.2.1 pu3.2 p.2.2.2.2
      hlamLt hp.1 hu3lt hp.2.1 hlamR hp.2.2.2.1 hu3R hp.2.2.2.2) fun pv3 ⟨hv3lt, hv3eq, hv3R⟩ => ?_
    refine completeJudge.bind (muxWord_complete env qm.2.2 p.1 pu3.1) fun uMid huMid => ?_
    refine completeJudge.bind (muxWord_complete env qm.2.2 p.2.1 pv3.1) fun vMid hvMid => ?_
    refine completeJudge.bind (muxWord_complete env p.2.2.1 qm.1 uMid) fun uOut huOut => ?_
    refine completeJudge.bind (muxWord_complete env p.2.2.1 qm.2.1 vMid) fun vOut hvOut => ?_
    refine completeJudge.bind (muxRns_complete env qm.2.2 p.2.2.2.1 pu3.2 hp.2.2.2.1 hu3R) fun uMidR huMidR => ?_
    refine completeJudge.bind (muxRns_complete env qm.2.2 p.2.2.2.2 pv3.2 hp.2.2.2.2 hv3R) fun vMidR hvMidR => ?_
    refine completeJudge.bind (muxRns_complete env p.2.2.1 u2R uMidR hu2R huMidR) fun uOutR huOutR => ?_
    refine completeJudge.bind (muxRns_complete env p.2.2.1 v2R vMidR hv2R hvMidR) fun vOutR hvOutR => ?_
    refine completeJudge.pure (uOut, vOut, outInf, uOutR, vOutR) ?_
    rw [List.sum_nil, add_zero, list_sum_one] at heqZ
    have hlam_fq := addLam_fq_of_Z heqZ
    have hnum_fq : (numZ : Fq) = if bDbl then 3 * mP.u ^ 2 + aW else mQ.v - mP.v := by
      have hmu1 : (wordVal E p.1 : Fq) = mP.u := rfl
      have hmv1 : (wordVal E p.2.1 : Fq) = mP.v := rfl
      have hmv2 : (wordVal E qm.2.1 : Fq) = mQ.v := rfl
      dsimp only [numZ]
      by_cases hd : bDbl = true
      · rw [if_pos hd, if_pos (hisDbl_iff.mpr hd)]
        push_cast; have : (aW_nat : Fq) = aW := rfl; rw [this, hmu1, sq]
      · have hne : isDbl.eval E ≠ 1 := fun h => hd (hisDbl_iff.mp h)
        rw [if_neg hd, if_neg hne]
        push_cast; rw [hmv1, hmv2]
    have hden_fq : (denZ : Fq) =
        if (mP.isInf || mQ.isInf || bNeg) = true then (1 : Fq)
        else if bDbl = true then 2 * mP.v else mQ.u - mP.u := by
      have hmu1 : (wordVal E p.1 : Fq) = mP.u := rfl
      have hmv1 : (wordVal E p.2.1 : Fq) = mP.v := rfl
      have hmu2 : (wordVal E qm.1 : Fq) = mQ.u := rfl
      dsimp only [denZ]
      by_cases hs : (mP.isInf || mQ.isInf || bNeg) = true
      · rw [if_pos hs, if_pos (hskip_iff.mpr hs)]; simp
      · have hnes : skipDiv.eval E ≠ 1 := fun h => hs (hskip_iff.mp h)
        rw [if_neg hs, if_neg hnes]
        by_cases hd : bDbl = true
        · rw [if_pos hd, if_pos (hisDbl_iff.mpr hd)]; push_cast; rw [hmv1]
        · have hned : isDbl.eval E ≠ 1 := fun h => hd (hisDbl_iff.mp h)
          rw [if_neg hd, if_neg hned]; push_cast; rw [hmu1, hmu2]
    have hlam_eq :
        (if (mP.isInf || mQ.isInf || bNeg) = true then (1 : Fq) else if bDbl = true then 2 * mP.v else mQ.u - mP.u) *
          (wordVal E plam.1 : Fq) =
        if bDbl = true then 3 * mP.u ^ 2 + aW else mQ.v - mP.v := by
      rw [← hden_fq, ← hnum_fq, hlam_fq]
    have hspec2 := weierAddComplete_spec hP hQ hp.2.2.1 hq.2.2 hlam_eq hu3eq hv3eq
    have huOut_lt : wordVal E uOut < q := by
      rw [huOut]; split_ifs
      · exact hq.1
      · rw [huMid]; split_ifs; exact hp.1; exact hu3lt
    have hvOut_lt : wordVal E vOut < q := by
      rw [hvOut]; split_ifs
      · exact hq.2.1
      · rw [hvMid]; split_ifs; exact hp.2.1; exact hv3lt
    have huOut_fq : (wordVal E uOut : Fq) =
        if mP.isInf then mQ.u else if mQ.isInf then mP.u else (wordVal E pu3.1 : Fq) := by
      rw [huOut]
      by_cases hp1 : mP.isInf = true
      · rw [if_pos hp1, if_pos (hPinf.mpr hp1)]; rfl
      · have hnep : p.2.2.1.eval E ≠ 1 := fun h => hp1 (hPinf.mp h)
        rw [if_neg hp1, if_neg hnep, huMid]
        by_cases hq1 : mQ.isInf = true
        · rw [if_pos hq1, if_pos (hQinf.mpr hq1)]; rfl
        · have hneq : qm.2.2.eval E ≠ 1 := fun h => hq1 (hQinf.mp h)
          rw [if_neg hq1, if_neg hneq]
    have hvOut_fq : (wordVal E vOut : Fq) =
        if mP.isInf then mQ.v else if mQ.isInf then mP.v else (wordVal E pv3.1 : Fq) := by
      rw [hvOut]
      by_cases hp1 : mP.isInf = true
      · rw [if_pos hp1, if_pos (hPinf.mpr hp1)]; rfl
      · have hnep : p.2.2.1.eval E ≠ 1 := fun h => hp1 (hPinf.mp h)
        rw [if_neg hp1, if_neg hnep, hvMid]
        by_cases hq1 : mQ.isInf = true
        · rw [if_pos hq1, if_pos (hQinf.mpr hq1)]; rfl
        · have hneq : qm.2.2.eval E ≠ 1 := fun h => hq1 (hQinf.mp h)
          rw [if_neg hq1, if_neg hneq]
    have houtInf_dec : decide (outInf.eval E = 1) = ((mP.isInf && mQ.isInf) || bNeg) :=
      bool_eq_iff_eval _ _ houtInf_iff
    have huOutR_rep : RnsRepresents E uOutR (wordVal E uOut) := by
      rw [huOut]
      by_cases hp1 : p.2.2.1.eval env.toEnvironment = 1
      · rw [if_pos hp1] at huOutR; rw [if_pos (by exact hp1 : p.2.2.1.eval E = 1)]; exact huOutR
      · rw [if_neg hp1] at huOutR; rw [if_neg (by exact hp1 : p.2.2.1.eval E ≠ 1), huMid]
        by_cases hq1 : qm.2.2.eval env.toEnvironment = 1
        · rw [if_pos hq1] at huOutR; rw [if_pos (by exact hq1 : qm.2.2.eval E = 1)]; exact huOutR
        · rw [if_neg hq1] at huOutR; rw [if_neg (by exact hq1 : qm.2.2.eval E ≠ 1)]; exact huOutR
    have hvOutR_rep : RnsRepresents E vOutR (wordVal E vOut) := by
      rw [hvOut]
      by_cases hp1 : p.2.2.1.eval env.toEnvironment = 1
      · rw [if_pos hp1] at hvOutR; rw [if_pos (by exact hp1 : p.2.2.1.eval E = 1)]; exact hvOutR
      · rw [if_neg hp1] at hvOutR; rw [if_neg (by exact hp1 : p.2.2.1.eval E ≠ 1), hvMid]
        by_cases hq1 : qm.2.2.eval env.toEnvironment = 1
        · rw [if_pos hq1] at hvOutR; rw [if_pos (by exact hq1 : qm.2.2.eval E = 1)]; exact hvOutR
        · rw [if_neg hq1] at hvOutR; rw [if_neg (by exact hq1 : qm.2.2.eval E ≠ 1)]; exact hvOutR
    refine ⟨huOut_lt, hvOut_lt, ?_, huOutR_rep, hvOutR_rep⟩
    unfold montRepOfEnv
    rw [huOut_fq, hvOut_fq, houtInf_dec]
    exact hspec2



def weierAddRnsNoLtX (p : MontRnsWire) (qm : MontWire) : Circuit K MontRnsWire := do
  let u2R ← toRns qm.1
  let v2R ← toRns qm.2.1
  let isV0 ← isZeroWordFast p.2.1
  weierAddRnsPreNoLtX p qm u2R v2R isV0

def weierAddRnsNoLtXCost : Count :=
  toRnsCost 254 + toRnsCost 254 + ⟨253, 253⟩ + weierAddRnsPreNoLtXCost

def weierAddRnsNoLtXElab : ℕ :=
  toRnsElab 254 + toRnsElab 254 + 253 + weierAddRnsPreNoLtXElab

theorem weierAddRnsNoLtX_cost (p : MontRnsWire) (qm : MontWire) :
    CostIs (weierAddRnsNoLtX p qm) weierAddRnsNoLtXCost :=
  costIs_eq
    (CostIs.bind (toRns_cost qm.1) fun u2R =>
     CostIs.bind (toRns_cost qm.2.1) fun v2R =>
     CostIs.bind (isZeroWordFast_cost p.2.1) fun isV0 =>
     weierAddRnsPreNoLtX_cost p qm u2R v2R isV0)
    (by simp only [weierAddRnsNoLtXCost, count_add_assoc])

theorem weierAddRnsNoLtX_elab (p : MontRnsWire) (qm : MontWire) :
    ElabSpec (weierAddRnsNoLtX p qm) weierAddRnsNoLtXElab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab qm.1) fun u2R =>
     ElabSpec.bind (toRns_elab qm.2.1) fun v2R =>
     ElabSpec.bind (isZeroWordFast_elab p.2.1) fun isV0 =>
     weierAddRnsPreNoLtX_elab p qm u2R v2R isV0)
    (by simp only [weierAddRnsNoLtXElab, Nat.add_assoc])

theorem weierAddRnsNoLtX_checked {aff : Prop} (p : MontRnsWire) (qm : MontWire)
    (hp : aff → AffineMR p) (hq : aff → AffineM qm) :
    Checked aff (weierAddRnsNoLtX p qm) AffineMR :=
  Checked.bind (toRns_checked (fun h => (hq h).1)) fun u2R hu2R =>
  Checked.bind (toRns_checked (fun h => (hq h).2.1)) fun v2R hv2R =>
  Checked.bind (isZeroWordFast_checked p.2.1 (fun h => (hp h).2.1)) fun isV0 hisV0 =>
  weierAddRnsPreNoLtX_checked p qm u2R v2R isV0 hp hq hu2R hv2R hisV0

theorem weierAddRnsNoLtX_safe {k : ℕ} (p : MontRnsWire) (qm : MontWire)
    (hp : ReadsMR k p) (hq : ReadsM k qm) :
    Safe k (weierAddRnsNoLtX p qm) ReadsMR :=
  Safe.bind (toRns_safe hq.1) fun _ h1 u2R hu2R =>
  Safe.bind (toRns_safe (readsM_mono hq h1).2.1) fun _ h2 v2R hv2R =>
  Safe.bind (isZeroWordFast_safe p.2.1 ((readsMR_mono hp (le_trans h1 h2)).2.1)) fun _ h3 isV0 hisV0 =>
  weierAddRnsPreNoLtX_safe p qm u2R v2R isV0
    (readsMR_mono hp (le_trans h1 (le_trans h2 h3)))
    (readsM_mono hq (le_trans h1 (le_trans h2 h3)))
    (rnsReads_mono (le_trans h2 h3) hu2R) (rnsReads_mono h3 hv2R) hisV0

theorem weierAddRnsNoLtX_sound (env : Environment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env P p) (hq : WeierWireValid env Q qm) :
    soundJudge env (weierAddRnsNoLtX p qm) (fun r => WeierRnsWireValidNoLtX env (add P Q) r) :=
  soundJudge.bind (toRns_sound env pow2W_le_254 qm.1) fun u2R hu2R =>
  soundJudge.bind (toRns_sound env pow2W_le_254 qm.2.1) fun v2R hv2R =>
  soundJudge.bind (isZeroWordFast_sound env p.2.1) fun isV0 hisV0 =>
  weierAddRnsPreNoLtX_sound env P Q p qm u2R v2R isV0 hP hQ hp hq hu2R hv2R hisV0

theorem weierAddRnsNoLtX_complete (env : ProverEnvironment K) (P Q : Point) (p : MontRnsWire) (qm : MontWire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hp : WeierRnsWireValid env.toEnvironment P p) (hq : WeierWireValid env.toEnvironment Q qm) :
    completeJudge env (weierAddRnsNoLtX p qm) (fun r => WeierRnsWireValid env.toEnvironment (add P Q) r) :=
  completeJudge.bind (toRns_complete env pow2W_le_254 qm.1) fun u2R hu2R =>
  completeJudge.bind (toRns_complete env pow2W_le_254 qm.2.1) fun v2R hv2R =>
  completeJudge.bind (isZeroWordFast_complete env p.2.1) fun isV0 hisV0 =>
  weierAddRnsPreNoLtX_complete env P Q p qm u2R v2R isV0 hP hQ hp hq hu2R hv2R hisV0

theorem weierAddRnsNoLtXCost_alloc : weierAddRnsNoLtXCost.allocations = weierAddRnsNoLtXElab := by rfl

theorem weierAddRnsCost_alloc : weierAddRnsCost.allocations = weierAddRnsElab := by rfl


end OptOther11

