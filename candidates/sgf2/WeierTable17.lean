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
import Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep


section



/-!
# 17-Entry Short Weierstrass Table (`T[0..16]`), `muxWeier17`, and `condNegWeier`

Self-contained Short Weierstrass table builder and multiplexers (without importing `GF2MontRnsAdd`
or `GF2Window4Var`, keeping the import graph lean).
-/

set_option linter.dupNamespace false

namespace Solution.BabyJubJubScalarMulGF2.WeierTable17

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits)
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd

private theorem smul_onCurve' {P : Point} (hP : OnCurve P) (n : ℕ) : OnCurve (smul n P) := by
  induction n with
  | zero => exact zero_onCurve
  | succ n ih => exact add_onCurve ih hP

private theorem add_smul_self {P : Point} (hP : OnCurve P) (n : ℕ) :
    add (smul n P) (smul n P) = smul (2 * n) P := by
  rw [← smul_add hP, two_mul]

private theorem add_smul_one {P : Point} (_hP : OnCurve P) (n : ℕ) :
    add (smul n P) P = smul (n + 1) P := rfl

theorem weierWireValid_inf (env : Environment K) : WeierWireValid env zero infMontWire := by
  unfold infMontWire
  refine ⟨?_, ?_, ?_⟩
  · rw [wordVal_constWord, Nat.zero_mod]; decide
  · rw [wordVal_constWord, Nat.zero_mod]; decide
  · unfold montRepOfEnv
    have h1 : (1 : Wire).eval env = 1 := by simp [Expression.eval]
    simp only [h1]
    exact weierRepValid_zero _ _

private theorem weierWireValid_of_eq (env : Environment K) {P : Point} {x r : MontWire}
    (hx : WeierWireValid env P x)
    (hu : wordVal env r.1 = wordVal env x.1)
    (hv : wordVal env r.2.1 = wordVal env x.2.1)
    (hinf : r.2.2.eval env = x.2.2.eval env) :
    WeierWireValid env P r := by
  refine ⟨by rw [hu]; exact hx.1, by rw [hv]; exact hx.2.1, ?_⟩
  have hrep : montRepOfEnv env r = montRepOfEnv env x := by
    unfold montRepOfEnv; rw [hu, hv, hinf]
  rw [hrep]; exact hx.2.2

theorem muxWeier_sound (env : Environment K) (s : Wire) (P1 P0 : Point) (x y : MontWire)
    (hx : WeierWireValid env P1 x) (hy : WeierWireValid env P0 y) :
    soundJudge env (muxMont s x y) (fun r =>
      WeierWireValid env (if s.eval env = 1 then P1 else P0) r) :=
  soundJudge.weaken (muxMont_sound env s x y) fun r ⟨hu, hv, hinf⟩ => by
    rcases f2_cases (s.eval env) with hs | hs
    · rw [hs, if_neg (by decide : (0 : K) ≠ 1)] at hu hv hinf ⊢
      exact weierWireValid_of_eq env hy hu hv hinf
    · rw [hs, if_pos rfl] at hu hv hinf ⊢
      exact weierWireValid_of_eq env hx hu hv hinf

theorem muxWeier_complete (env : ProverEnvironment K) (s : Wire) (P1 P0 : Point) (x y : MontWire)
    (hx : WeierWireValid env.toEnvironment P1 x) (hy : WeierWireValid env.toEnvironment P0 y) :
    completeJudge env (muxMont s x y) (fun r =>
      WeierWireValid env.toEnvironment (if s.eval env.toEnvironment = 1 then P1 else P0) r) :=
  completeJudge.weaken (muxMont_complete env s x y) fun r ⟨hu, hv, hinf⟩ => by
    rcases f2_cases (s.eval env.toEnvironment) with hs | hs
    · rw [hs, if_neg (by decide : (0 : K) ≠ 1)] at hu hv hinf ⊢
      exact weierWireValid_of_eq env.toEnvironment hy hu hv hinf
    · rw [hs, if_pos rfl] at hu hv hinf ⊢
      exact weierWireValid_of_eq env.toEnvironment hx hu hv hinf

/-! ## 1. `muxWeier4` -/

def muxWeier4Cost : ℕ := 3 * 509

def muxWeier4 (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire) : Circuit K MontWire := do
  let lo ← muxMont b0 m1 m0
  let hi ← muxMont b0 m3 m2
  muxMont b1 hi lo

theorem muxWeier4_cost (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire) :
    CostIs (muxWeier4 b0 b1 m0 m1 m2 m3) ⟨muxWeier4Cost, muxWeier4Cost⟩ :=
  costIs_eq
    (CostIs.bind (muxMont_cost b0 m1 m0) fun lo =>
     CostIs.bind (muxMont_cost b0 m3 m2) fun hi =>
     muxMont_cost b1 hi lo)
    (by simp only [muxWeier4Cost, count_add_mk])

theorem muxWeier4_elab (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire) :
    ElabSpec (muxWeier4 b0 b1 m0 m1 m2 m3) muxWeier4Cost :=
  ElabSpec.eq
    (ElabSpec.bind (muxMont_elab b0 m1 m0) fun lo =>
     ElabSpec.bind (muxMont_elab b0 m3 m2) fun hi =>
     muxMont_elab b1 hi lo)
    (by simp only [muxWeier4Cost])

theorem muxWeier4_checked {aff : Prop} (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire)
    (hb0 : aff → Affine b0) (hb1 : aff → Affine b1)
    (hm0 : aff → AffineM m0) (hm1 : aff → AffineM m1)
    (hm2 : aff → AffineM m2) (hm3 : aff → AffineM m3) :
    Checked aff (muxWeier4 b0 b1 m0 m1 m2 m3) AffineM :=
  Checked.bind (muxMont_checked b0 m1 m0 hb0 hm1 hm0) fun lo hlo =>
  Checked.bind (muxMont_checked b0 m3 m2 hb0 hm3 hm2) fun hi hhi =>
  muxMont_checked b1 hi lo hb1 hhi hlo

theorem muxWeier4_safe {n : ℕ} (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire)
    (hb0 : Reads n b0) (hb1 : Reads n b1)
    (hm0 : ReadsM n m0) (hm1 : ReadsM n m1) (hm2 : ReadsM n m2) (hm3 : ReadsM n m3) :
    Safe n (muxWeier4 b0 b1 m0 m1 m2 m3) ReadsM :=
  Safe.bind (muxMont_safe b0 m1 m0 hb0 hm1 hm0) fun _ h1 lo hlo =>
  Safe.bind (muxMont_safe b0 m3 m2 (hb0.mono h1) (readsM_mono hm3 h1) (readsM_mono hm2 h1)) fun _ h2 hi hhi =>
  muxMont_safe b1 hi lo (hb1.mono (le_trans h1 h2)) hhi (readsM_mono hlo h2)

theorem muxWeier4_sound (env : Environment K) (b0 b1 : Wire)
    (P0 P1 P2 P3 : Point) (m0 m1 m2 m3 : MontWire)
    (h0 : WeierWireValid env P0 m0) (h1 : WeierWireValid env P1 m1)
    (h2 : WeierWireValid env P2 m2) (h3 : WeierWireValid env P3 m3) :
    soundJudge env (muxWeier4 b0 b1 m0 m1 m2 m3) (fun r =>
      WeierWireValid env (match (b0.eval env).val + 2 * (b1.eval env).val with
        | 0 => P0 | 1 => P1 | 2 => P2 | _ => P3) r) :=
  soundJudge.bind (muxWeier_sound env b0 P1 P0 m1 m0 h1 h0) fun lo hlo =>
  soundJudge.bind (muxWeier_sound env b0 P3 P2 m3 m2 h3 h2) fun hi hhi =>
  soundJudge.weaken (muxWeier_sound env b1 _ _ hi lo hhi hlo) (fun r hr => by
    rcases f2_cases (b0.eval env) with hb0 | hb0 <;> rcases f2_cases (b1.eval env) with hb1 | hb1
    · rw [hb0, hb1, if_neg (by decide : (0 : K) ≠ 1), if_neg (by decide : (0 : K) ≠ 1)] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_pos rfl, if_neg (by decide : (0 : K) ≠ 1)] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_neg (by decide : (0 : K) ≠ 1), if_pos rfl] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_pos rfl, if_pos rfl] at hr
      rw [hb0, hb1]; exact hr)

theorem muxWeier4_complete (env : ProverEnvironment K) (b0 b1 : Wire)
    (P0 P1 P2 P3 : Point) (m0 m1 m2 m3 : MontWire)
    (h0 : WeierWireValid env.toEnvironment P0 m0) (h1 : WeierWireValid env.toEnvironment P1 m1)
    (h2 : WeierWireValid env.toEnvironment P2 m2) (h3 : WeierWireValid env.toEnvironment P3 m3) :
    completeJudge env (muxWeier4 b0 b1 m0 m1 m2 m3) (fun r =>
      WeierWireValid env.toEnvironment (match (b0.eval env.toEnvironment).val + 2 * (b1.eval env.toEnvironment).val with
        | 0 => P0 | 1 => P1 | 2 => P2 | _ => P3) r) :=
  completeJudge.bind (muxWeier_complete env b0 P1 P0 m1 m0 h1 h0) fun lo hlo =>
  completeJudge.bind (muxWeier_complete env b0 P3 P2 m3 m2 h3 h2) fun hi hhi =>
  completeJudge.weaken (muxWeier_complete env b1 _ _ hi lo hhi hlo) (fun r hr => by
    rcases f2_cases (b0.eval env.toEnvironment) with hb0 | hb0 <;>
      rcases f2_cases (b1.eval env.toEnvironment) with hb1 | hb1
    · rw [hb0, hb1, if_neg (by decide : (0 : K) ≠ 1), if_neg (by decide : (0 : K) ≠ 1)] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_pos rfl, if_neg (by decide : (0 : K) ≠ 1)] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_neg (by decide : (0 : K) ≠ 1), if_pos rfl] at hr
      rw [hb0, hb1]; exact hr
    · rw [hb0, hb1, if_pos rfl, if_pos rfl] at hr
      rw [hb0, hb1]; exact hr)

attribute [local irreducible] muxWeier4

/-! ## 2. `WeierTable16` & `muxWeier16` -/

structure WeierTable16 where
  t0  : MontWire
  t1  : MontWire
  t2  : MontWire
  t3  : MontWire
  t4  : MontWire
  t5  : MontWire
  t6  : MontWire
  t7  : MontWire
  t8  : MontWire
  t9  : MontWire
  t10 : MontWire
  t11 : MontWire
  t12 : MontWire
  t13 : MontWire
  t14 : MontWire
  t15 : MontWire

def AffineWT16 (T : WeierTable16) : Prop :=
  AffineM T.t0 ∧ AffineM T.t1 ∧ AffineM T.t2 ∧ AffineM T.t3 ∧
  AffineM T.t4 ∧ AffineM T.t5 ∧ AffineM T.t6 ∧ AffineM T.t7 ∧
  AffineM T.t8 ∧ AffineM T.t9 ∧ AffineM T.t10 ∧ AffineM T.t11 ∧
  AffineM T.t12 ∧ AffineM T.t13 ∧ AffineM T.t14 ∧ AffineM T.t15

def ReadsWT16 (n : ℕ) (T : WeierTable16) : Prop :=
  ReadsM n T.t0 ∧ ReadsM n T.t1 ∧ ReadsM n T.t2 ∧ ReadsM n T.t3 ∧
  ReadsM n T.t4 ∧ ReadsM n T.t5 ∧ ReadsM n T.t6 ∧ ReadsM n T.t7 ∧
  ReadsM n T.t8 ∧ ReadsM n T.t9 ∧ ReadsM n T.t10 ∧ ReadsM n T.t11 ∧
  ReadsM n T.t12 ∧ ReadsM n T.t13 ∧ ReadsM n T.t14 ∧ ReadsM n T.t15

theorem readsWT16_mono {n m : ℕ} {T : WeierTable16} (h : ReadsWT16 n T) (hnm : n ≤ m) :
    ReadsWT16 m T :=
  ⟨readsM_mono h.1 hnm, readsM_mono h.2.1 hnm, readsM_mono h.2.2.1 hnm, readsM_mono h.2.2.2.1 hnm,
   readsM_mono h.2.2.2.2.1 hnm, readsM_mono h.2.2.2.2.2.1 hnm, readsM_mono h.2.2.2.2.2.2.1 hnm,
   readsM_mono h.2.2.2.2.2.2.2.1 hnm, readsM_mono h.2.2.2.2.2.2.2.2.1 hnm,
   readsM_mono h.2.2.2.2.2.2.2.2.2.1 hnm, readsM_mono h.2.2.2.2.2.2.2.2.2.2.1 hnm,
   readsM_mono h.2.2.2.2.2.2.2.2.2.2.2.1 hnm, readsM_mono h.2.2.2.2.2.2.2.2.2.2.2.2.1 hnm,
   readsM_mono h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnm, readsM_mono h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnm,
   readsM_mono h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hnm⟩

def WeierTable16Valid (env : Environment K) (P : Point) (T : WeierTable16) : Prop :=
  WeierWireValid env (smul 0 P) T.t0 ∧
  WeierWireValid env (smul 1 P) T.t1 ∧
  WeierWireValid env (smul 2 P) T.t2 ∧
  WeierWireValid env (smul 3 P) T.t3 ∧
  WeierWireValid env (smul 4 P) T.t4 ∧
  WeierWireValid env (smul 5 P) T.t5 ∧
  WeierWireValid env (smul 6 P) T.t6 ∧
  WeierWireValid env (smul 7 P) T.t7 ∧
  WeierWireValid env (smul 8 P) T.t8 ∧
  WeierWireValid env (smul 9 P) T.t9 ∧
  WeierWireValid env (smul 10 P) T.t10 ∧
  WeierWireValid env (smul 11 P) T.t11 ∧
  WeierWireValid env (smul 12 P) T.t12 ∧
  WeierWireValid env (smul 13 P) T.t13 ∧
  WeierWireValid env (smul 14 P) T.t14 ∧
  WeierWireValid env (smul 15 P) T.t15

def muxWeier16Cost : ℕ := 5 * muxWeier4Cost

def muxWeier16 (b0 b1 b2 b3 : Wire) (T : WeierTable16) : Circuit K MontWire := do
  let q0 ← muxWeier4 b0 b1 T.t0 T.t1 T.t2 T.t3
  let q1 ← muxWeier4 b0 b1 T.t4 T.t5 T.t6 T.t7
  let q2 ← muxWeier4 b0 b1 T.t8 T.t9 T.t10 T.t11
  let q3 ← muxWeier4 b0 b1 T.t12 T.t13 T.t14 T.t15
  muxWeier4 b2 b3 q0 q1 q2 q3

theorem muxWeier16_cost (b0 b1 b2 b3 : Wire) (T : WeierTable16) :
    CostIs (muxWeier16 b0 b1 b2 b3 T) ⟨muxWeier16Cost, muxWeier16Cost⟩ :=
  costIs_eq
    (CostIs.bind (muxWeier4_cost b0 b1 T.t0 T.t1 T.t2 T.t3) fun q0 =>
     CostIs.bind (muxWeier4_cost b0 b1 T.t4 T.t5 T.t6 T.t7) fun q1 =>
     CostIs.bind (muxWeier4_cost b0 b1 T.t8 T.t9 T.t10 T.t11) fun q2 =>
     CostIs.bind (muxWeier4_cost b0 b1 T.t12 T.t13 T.t14 T.t15) fun q3 =>
     muxWeier4_cost b2 b3 q0 q1 q2 q3)
    (by simp only [muxWeier16Cost, count_add_mk]; congr 1)

theorem muxWeier16_elab (b0 b1 b2 b3 : Wire) (T : WeierTable16) :
    ElabSpec (muxWeier16 b0 b1 b2 b3 T) muxWeier16Cost :=
  ElabSpec.eq
    (ElabSpec.bind (muxWeier4_elab b0 b1 T.t0 T.t1 T.t2 T.t3) fun q0 =>
     ElabSpec.bind (muxWeier4_elab b0 b1 T.t4 T.t5 T.t6 T.t7) fun q1 =>
     ElabSpec.bind (muxWeier4_elab b0 b1 T.t8 T.t9 T.t10 T.t11) fun q2 =>
     ElabSpec.bind (muxWeier4_elab b0 b1 T.t12 T.t13 T.t14 T.t15) fun q3 =>
     muxWeier4_elab b2 b3 q0 q1 q2 q3)
    (by simp only [muxWeier16Cost]; omega)

theorem muxWeier16_checked {aff : Prop} (b0 b1 b2 b3 : Wire) (T : WeierTable16)
    (hb0 : aff → Affine b0) (hb1 : aff → Affine b1)
    (hb2 : aff → Affine b2) (hb3 : aff → Affine b3)
    (hT : aff → AffineWT16 T) :
    Checked aff (muxWeier16 b0 b1 b2 b3 T) AffineM :=
  Checked.bind (muxWeier4_checked b0 b1 T.t0 T.t1 T.t2 T.t3 hb0 hb1
    (fun h => (hT h).1) (fun h => (hT h).2.1) (fun h => (hT h).2.2.1) (fun h => (hT h).2.2.2.1)) fun q0 hq0 =>
  Checked.bind (muxWeier4_checked b0 b1 T.t4 T.t5 T.t6 T.t7 hb0 hb1
    (fun h => (hT h).2.2.2.2.1) (fun h => (hT h).2.2.2.2.2.1)
    (fun h => (hT h).2.2.2.2.2.2.1) (fun h => (hT h).2.2.2.2.2.2.2.1)) fun q1 hq1 =>
  Checked.bind (muxWeier4_checked b0 b1 T.t8 T.t9 T.t10 T.t11 hb0 hb1
    (fun h => (hT h).2.2.2.2.2.2.2.2.1) (fun h => (hT h).2.2.2.2.2.2.2.2.2.1)
    (fun h => (hT h).2.2.2.2.2.2.2.2.2.2.1) (fun h => (hT h).2.2.2.2.2.2.2.2.2.2.2.1)) fun q2 hq2 =>
  Checked.bind (muxWeier4_checked b0 b1 T.t12 T.t13 T.t14 T.t15 hb0 hb1
    (fun h => (hT h).2.2.2.2.2.2.2.2.2.2.2.2.1) (fun h => (hT h).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun h => (hT h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun h => (hT h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) fun q3 hq3 =>
  muxWeier4_checked b2 b3 q0 q1 q2 q3 hb2 hb3 hq0 hq1 hq2 hq3

theorem muxWeier16_safe {n : ℕ} (b0 b1 b2 b3 : Wire) (T : WeierTable16)
    (hb0 : Reads n b0) (hb1 : Reads n b1) (hb2 : Reads n b2) (hb3 : Reads n b3)
    (hT : ReadsWT16 n T) :
    Safe n (muxWeier16 b0 b1 b2 b3 T) ReadsM :=
  Safe.bind (muxWeier4_safe b0 b1 T.t0 T.t1 T.t2 T.t3 hb0 hb1
    hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1) fun _ h0 q0 hq0 =>
  Safe.bind (muxWeier4_safe b0 b1 T.t4 T.t5 T.t6 T.t7 (hb0.mono h0) (hb1.mono h0)
    (readsM_mono hT.2.2.2.2.1 h0) (readsM_mono hT.2.2.2.2.2.1 h0)
    (readsM_mono hT.2.2.2.2.2.2.1 h0) (readsM_mono hT.2.2.2.2.2.2.2.1 h0)) fun _ h1 q1 hq1 =>
  Safe.bind (muxWeier4_safe b0 b1 T.t8 T.t9 T.t10 T.t11
    (hb0.mono (le_trans h0 h1)) (hb1.mono (le_trans h0 h1))
    (readsM_mono hT.2.2.2.2.2.2.2.2.1 (le_trans h0 h1))
    (readsM_mono hT.2.2.2.2.2.2.2.2.2.1 (le_trans h0 h1))
    (readsM_mono hT.2.2.2.2.2.2.2.2.2.2.1 (le_trans h0 h1))
    (readsM_mono hT.2.2.2.2.2.2.2.2.2.2.2.1 (le_trans h0 h1))) fun _ h2 q2 hq2 =>
  Safe.bind (muxWeier4_safe b0 b1 T.t12 T.t13 T.t14 T.t15
    (hb0.mono (by omega)) (hb1.mono (by omega))
    (readsM_mono hT.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))
    (readsM_mono hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))
    (readsM_mono hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))
    (readsM_mono hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega))) fun _ h3 q3 hq3 =>
  muxWeier4_safe b2 b3 q0 q1 q2 q3 (hb2.mono (by omega)) (hb3.mono (by omega))
    (readsM_mono hq0 (by omega)) (readsM_mono hq1 (by omega)) (readsM_mono hq2 h3) hq3

private theorem match4_smul' (P : Point) (k : ℕ) (a b : K) :
    (match a.val + 2 * b.val with
      | 0 => smul (4 * k) P
      | 1 => smul (4 * k + 1) P
      | 2 => smul (4 * k + 2) P
      | _ => smul (4 * k + 3) P) = smul (4 * k + (a.val + 2 * b.val)) P := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;> rfl

private theorem match16_smul' (P : Point) (a b c d : K) :
    (match c.val + 2 * d.val with
      | 0 => smul (0 + (a.val + 2 * b.val)) P
      | 1 => smul (4 + (a.val + 2 * b.val)) P
      | 2 => smul (8 + (a.val + 2 * b.val)) P
      | _ => smul (12 + (a.val + 2 * b.val)) P) =
    smul (a.val + 2 * b.val + 4 * c.val + 8 * d.val) P := by
  rcases f2_cases c with rfl | rfl <;> rcases f2_cases d with rfl | rfl <;>
    (simp only [ZMod.val_zero, ZMod.val_one]; congr 1; omega)

theorem muxWeier16_sound (env : Environment K) (b0 b1 b2 b3 : Wire) (P : Point) (T : WeierTable16)
    (hT : WeierTable16Valid env P T) :
    soundJudge env (muxWeier16 b0 b1 b2 b3 T) (fun r =>
      WeierWireValid env (smul ((b0.eval env).val + 2 * (b1.eval env).val +
        4 * (b2.eval env).val + 8 * (b3.eval env).val) P) r) :=
  soundJudge.bind (muxWeier4_sound env b0 b1 _ _ _ _ T.t0 T.t1 T.t2 T.t3
    hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1) fun q0 hq0 =>
  soundJudge.bind (muxWeier4_sound env b0 b1 _ _ _ _ T.t4 T.t5 T.t6 T.t7
    hT.2.2.2.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.1) fun q1 hq1 =>
  soundJudge.bind (muxWeier4_sound env b0 b1 _ _ _ _ T.t8 T.t9 T.t10 T.t11
    hT.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.1) fun q2 hq2 =>
  soundJudge.bind (muxWeier4_sound env b0 b1 _ _ _ _ T.t12 T.t13 T.t14 T.t15
    hT.2.2.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) fun q3 hq3 => by
    have hq0' : WeierWireValid env (smul (0 + ((b0.eval env).val + 2 * (b1.eval env).val)) P) q0 := by
      have hm := match4_smul' P 0 (b0.eval env) (b1.eval env); rw [← hm]; exact hq0
    have hq1' : WeierWireValid env (smul (4 + ((b0.eval env).val + 2 * (b1.eval env).val)) P) q1 := by
      have hm := match4_smul' P 1 (b0.eval env) (b1.eval env); rw [← hm]; exact hq1
    have hq2' : WeierWireValid env (smul (8 + ((b0.eval env).val + 2 * (b1.eval env).val)) P) q2 := by
      have hm := match4_smul' P 2 (b0.eval env) (b1.eval env); rw [← hm]; exact hq2
    have hq3' : WeierWireValid env (smul (12 + ((b0.eval env).val + 2 * (b1.eval env).val)) P) q3 := by
      have hm := match4_smul' P 3 (b0.eval env) (b1.eval env); rw [← hm]; exact hq3
    exact soundJudge.weaken (muxWeier4_sound env b2 b3 _ _ _ _ q0 q1 q2 q3 hq0' hq1' hq2' hq3')
      (fun r hr => by rw [match16_smul'] at hr; exact hr)

theorem muxWeier16_complete (env : ProverEnvironment K) (b0 b1 b2 b3 : Wire) (P : Point) (T : WeierTable16)
    (hT : WeierTable16Valid env.toEnvironment P T) :
    completeJudge env (muxWeier16 b0 b1 b2 b3 T) (fun r =>
      WeierWireValid env.toEnvironment (smul ((b0.eval env.toEnvironment).val + 2 * (b1.eval env.toEnvironment).val +
        4 * (b2.eval env.toEnvironment).val + 8 * (b3.eval env.toEnvironment).val) P) r) :=
  completeJudge.bind (muxWeier4_complete env b0 b1 _ _ _ _ T.t0 T.t1 T.t2 T.t3
    hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1) fun q0 hq0 =>
  completeJudge.bind (muxWeier4_complete env b0 b1 _ _ _ _ T.t4 T.t5 T.t6 T.t7
    hT.2.2.2.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.1) fun q1 hq1 =>
  completeJudge.bind (muxWeier4_complete env b0 b1 _ _ _ _ T.t8 T.t9 T.t10 T.t11
    hT.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.1) fun q2 hq2 =>
  completeJudge.bind (muxWeier4_complete env b0 b1 _ _ _ _ T.t12 T.t13 T.t14 T.t15
    hT.2.2.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) fun q3 hq3 => by
    have hq0' : WeierWireValid env.toEnvironment (smul (0 + ((b0.eval env.toEnvironment).val + 2 * (b1.eval env.toEnvironment).val)) P) q0 := by
      have hm := match4_smul' P 0 (b0.eval env.toEnvironment) (b1.eval env.toEnvironment); rw [← hm]; exact hq0
    have hq1' : WeierWireValid env.toEnvironment (smul (4 + ((b0.eval env.toEnvironment).val + 2 * (b1.eval env.toEnvironment).val)) P) q1 := by
      have hm := match4_smul' P 1 (b0.eval env.toEnvironment) (b1.eval env.toEnvironment); rw [← hm]; exact hq1
    have hq2' : WeierWireValid env.toEnvironment (smul (8 + ((b0.eval env.toEnvironment).val + 2 * (b1.eval env.toEnvironment).val)) P) q2 := by
      have hm := match4_smul' P 2 (b0.eval env.toEnvironment) (b1.eval env.toEnvironment); rw [← hm]; exact hq2
    have hq3' : WeierWireValid env.toEnvironment (smul (12 + ((b0.eval env.toEnvironment).val + 2 * (b1.eval env.toEnvironment).val)) P) q3 := by
      have hm := match4_smul' P 3 (b0.eval env.toEnvironment) (b1.eval env.toEnvironment); rw [← hm]; exact hq3
    exact completeJudge.weaken (muxWeier4_complete env b2 b3 _ _ _ _ q0 q1 q2 q3 hq0' hq1' hq2' hq3')
      (fun r hr => by rw [match16_smul'] at hr; exact hr)

private theorem slotZero_sound (env : Environment K) (b0 b1 b2 b3 : Wire) (P : Point) (T : WeierTable16)
    (Q : Point) (h0 : WeierWireValid env Q T.t0)
    (hT : WeierTable16Valid env P { T with t0 := infMontWire })
    (h01 : (b0.eval env).val + 2 * (b1.eval env).val = 0)
    (h23 : (b2.eval env).val + 2 * (b3.eval env).val = 0) :
    soundJudge env (muxWeier16 b0 b1 b2 b3 T) (fun r => WeierWireValid env Q r) :=
  soundJudge.bind (muxWeier4_sound env b0 b1 _ _ _ _ T.t0 T.t1 T.t2 T.t3
    h0 hT.2.1 hT.2.2.1 hT.2.2.2.1) fun q0 hq0 =>
  soundJudge.bind (muxWeier4_sound env b0 b1 _ _ _ _ T.t4 T.t5 T.t6 T.t7
    hT.2.2.2.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.1) fun q1 hq1 =>
  soundJudge.bind (muxWeier4_sound env b0 b1 _ _ _ _ T.t8 T.t9 T.t10 T.t11
    hT.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.1) fun q2 hq2 =>
  soundJudge.bind (muxWeier4_sound env b0 b1 _ _ _ _ T.t12 T.t13 T.t14 T.t15
    hT.2.2.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) fun q3 hq3 => by
    exact soundJudge.weaken (muxWeier4_sound env b2 b3 _ _ _ _ q0 q1 q2 q3 hq0 hq1 hq2 hq3)
      (fun r hr => by rw [h23, h01] at hr; exact hr)

private theorem slotZero_complete (env : ProverEnvironment K) (b0 b1 b2 b3 : Wire) (P : Point) (T : WeierTable16)
    (Q : Point) (h0 : WeierWireValid env.toEnvironment Q T.t0)
    (hT : WeierTable16Valid env.toEnvironment P { T with t0 := infMontWire })
    (h01 : (b0.eval env.toEnvironment).val + 2 * (b1.eval env.toEnvironment).val = 0)
    (h23 : (b2.eval env.toEnvironment).val + 2 * (b3.eval env.toEnvironment).val = 0) :
    completeJudge env (muxWeier16 b0 b1 b2 b3 T) (fun r => WeierWireValid env.toEnvironment Q r) :=
  completeJudge.bind (muxWeier4_complete env b0 b1 _ _ _ _ T.t0 T.t1 T.t2 T.t3
    h0 hT.2.1 hT.2.2.1 hT.2.2.2.1) fun q0 hq0 =>
  completeJudge.bind (muxWeier4_complete env b0 b1 _ _ _ _ T.t4 T.t5 T.t6 T.t7
    hT.2.2.2.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.1) fun q1 hq1 =>
  completeJudge.bind (muxWeier4_complete env b0 b1 _ _ _ _ T.t8 T.t9 T.t10 T.t11
    hT.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.1) fun q2 hq2 =>
  completeJudge.bind (muxWeier4_complete env b0 b1 _ _ _ _ T.t12 T.t13 T.t14 T.t15
    hT.2.2.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) fun q3 hq3 => by
    exact completeJudge.weaken (muxWeier4_complete env b2 b3 _ _ _ _ q0 q1 q2 q3 hq0 hq1 hq2 hq3)
      (fun r hr => by rw [h23, h01] at hr; exact hr)

attribute [local irreducible] muxWeier16

/-! ## 3. `WeierTable17`, `weierBuildTable17`, and `muxWeier17` -/

structure WeierTable17 where
  base : WeierTable16
  t16  : MontWire

def AffineWT17 (T : WeierTable17) : Prop :=
  AffineWT16 T.base ∧ AffineM T.t16

def ReadsWT17 (n : ℕ) (T : WeierTable17) : Prop :=
  ReadsWT16 n T.base ∧ ReadsM n T.t16

theorem readsWT17_mono {n m : ℕ} {T : WeierTable17} (h : ReadsWT17 n T) (hnm : n ≤ m) :
    ReadsWT17 m T :=
  ⟨readsWT16_mono h.1 hnm, readsM_mono h.2 hnm⟩

def WeierTable17Valid (env : Environment K) (P : Point) (T : WeierTable17) : Prop :=
  WeierTable16Valid env P T.base ∧ WeierWireValid env (smul 16 P) T.t16

private def toMont' (m : MontRnsWire) : MontWire := (m.1, m.2.1, m.2.2.1)

private theorem affineM_toMont' {m : MontRnsWire} (hm : AffineMR m) : AffineM (toMont' m) :=
  ⟨hm.1, hm.2.1, hm.2.2.1⟩

private theorem readsM_toMont' {k : ℕ} {m : MontRnsWire} (hm : ReadsMR k m) : ReadsM k (toMont' m) :=
  ⟨hm.1, hm.2.1, hm.2.2.1⟩

private theorem weierWireValid_of_rns {env : Environment K} {P : Point} {m : MontRnsWire}
    (hm : WeierRnsWireValid env P m) : WeierWireValid env P (toMont' m) :=
  ⟨hm.1, hm.2.1, hm.2.2.1⟩

private theorem count_eta_wt17 (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl

attribute [local irreducible] toMontRns weierDblRns 




















/-- Magnitudes range from 0 to 16. Use the coordinates of 16P for both endpoints.
    The point at infinity has no prescribed coordinates, so only its flag needs
    a fifth selector. This saves 508 allocations and constraints per digit. -/
private def shareSlot (T : WeierTable17) (flag : Wire) : WeierTable16 :=
  { T.base with t0 := (T.t16.1, T.t16.2.1, flag) }

def muxWeier17Cost : ℕ := muxWeier16Cost + 1

def muxWeier17 (d0 d1 d2 d3 d4 : Wire) (T : WeierTable17) : Circuit K MontWire := do
  let flag ← muxGate d4 T.t16.2.2 T.base.t0.2.2
  muxWeier16 d0 d1 d2 d3 (shareSlot T flag)

theorem muxWeier17_cost (d0 d1 d2 d3 d4 : Wire) (T : WeierTable17) :
    CostIs (muxWeier17 d0 d1 d2 d3 d4 T) ⟨muxWeier17Cost, muxWeier17Cost⟩ :=
  costIs_eq (CostIs.bind (muxGate_cost d4 T.t16.2.2 T.base.t0.2.2) fun flag =>
    muxWeier16_cost d0 d1 d2 d3 (shareSlot T flag)) rfl

theorem muxWeier17_elab (d0 d1 d2 d3 d4 : Wire) (T : WeierTable17) :
    ElabSpec (muxWeier17 d0 d1 d2 d3 d4 T) muxWeier17Cost :=
  ElabSpec.eq (ElabSpec.bind (muxGate_elab d4 T.t16.2.2 T.base.t0.2.2) fun flag =>
    muxWeier16_elab d0 d1 d2 d3 (shareSlot T flag)) rfl

theorem muxWeier17_checked {aff : Prop} (d0 d1 d2 d3 d4 : Wire) (T : WeierTable17)
    (hd0 : aff → Affine d0) (hd1 : aff → Affine d1)
    (hd2 : aff → Affine d2) (hd3 : aff → Affine d3) (hd4 : aff → Affine d4)
    (hT : aff → AffineWT17 T) :
    Checked aff (muxWeier17 d0 d1 d2 d3 d4 T) AffineM :=
  Checked.bind (muxGate_checked d4 T.t16.2.2 T.base.t0.2.2 hd4
    (fun h => (hT h).2.2.2) (fun h => (hT h).1.1.2.2)) fun flag hf =>
  muxWeier16_checked d0 d1 d2 d3 (shareSlot T flag) hd0 hd1 hd2 hd3
    (fun h => ⟨⟨(hT h).2.1, (hT h).2.2.1, hf h⟩, (hT h).1.2⟩)

theorem muxWeier17_safe {n : ℕ} (d0 d1 d2 d3 d4 : Wire) (T : WeierTable17)
    (hd0 : Reads n d0) (hd1 : Reads n d1) (hd2 : Reads n d2) (hd3 : Reads n d3) (hd4 : Reads n d4)
    (hT : ReadsWT17 n T) :
    Safe n (muxWeier17 d0 d1 d2 d3 d4 T) ReadsM :=
  Safe.bind (muxGate_safe d4 T.t16.2.2 T.base.t0.2.2 hd4 hT.2.2.2 hT.1.1.2.2) fun _ h flag hf =>
  muxWeier16_safe d0 d1 d2 d3 (shareSlot T flag) (hd0.mono h) (hd1.mono h) (hd2.mono h) (hd3.mono h)
    ⟨⟨readsW_mono hT.2.1 h, readsW_mono hT.2.2.1 h, hf⟩, (readsWT16_mono hT.1 h).2⟩

private theorem shareSlot_valid (env : Environment K) (P : Point) (T : WeierTable17)
    (hT : WeierTable17Valid env P T) (flag : Wire)
    (hf : flag.eval env = T.base.t0.2.2.eval env) :
    WeierTable16Valid env P (shareSlot T flag) := by
  refine ⟨⟨hT.2.1, hT.2.2.1, ?_⟩, hT.1.2⟩
  have h := hT.1.1.2.2
  change WeierRepValid zero (montRepOfEnv env T.base.t0) at h
  change WeierRepValid zero (montRepOfEnv env (T.t16.1, T.t16.2.1, flag))
  simp only [WeierRepValid, MontRepValid, if_true, montRepOfEnv, hf] at h ⊢
  exact h

private theorem slot16_index (env : Environment K) (d : Word 5)
    (hle : wordVal env d ≤ 16) (h4 : (d[4]'(by decide)).eval env = 1) :
    wordVal env d = 16 ∧
    ((d[0]'(by decide)).eval env).val + 2 * ((d[1]'(by decide)).eval env).val = 0 ∧
    ((d[2]'(by decide)).eval env).val + 2 * ((d[3]'(by decide)).eval env).val = 0 := by
  have hsum : wordVal env d =
      ((d[0]'(by decide)).eval env).val + 2 * ((d[1]'(by decide)).eval env).val +
      4 * ((d[2]'(by decide)).eval env).val + 8 * ((d[3]'(by decide)).eval env).val +
      16 * ((d[4]'(by decide)).eval env).val := by
    rw [wordVal_eq_sum]; simp [Finset.sum_range_succ]; omega
  rw [h4, ZMod.val_one, Nat.mul_one] at hsum
  omega

private theorem mux17_idx_eq' (env : Environment K) (d : Word 5) (hle : wordVal env d ≤ 16) :
    (if (d[4]'(by decide)).eval env = 1 then 16
     else ((d[0]'(by decide)).eval env).val + 2 * ((d[1]'(by decide)).eval env).val +
       4 * ((d[2]'(by decide)).eval env).val + 8 * ((d[3]'(by decide)).eval env).val) =
      wordVal env d := by
  have hsum : wordVal env d =
      ((d[0]'(by decide)).eval env).val + 2 * ((d[1]'(by decide)).eval env).val +
      4 * ((d[2]'(by decide)).eval env).val + 8 * ((d[3]'(by decide)).eval env).val +
      16 * ((d[4]'(by decide)).eval env).val := by
    rw [wordVal_eq_sum]; simp [Finset.sum_range_succ]; omega
  rcases f2_cases ((d[4]'(by decide)).eval env) with h4 | h4
  · rw [h4, ZMod.val_zero, Nat.mul_zero, Nat.add_zero] at hsum
    rw [h4, if_neg (by decide : (0 : K) ≠ 1)]; exact hsum.symm
  · rw [h4, ZMod.val_one, Nat.mul_one] at hsum
    rw [h4, if_pos rfl]; omega

theorem muxWeier17_sound (env : Environment K) (d : Word 5) (P : Point) (T : WeierTable17)
    (hT : WeierTable17Valid env P T) (hle : wordVal env d ≤ 16) :
    soundJudge env (muxWeier17 (d[0]'(by decide)) (d[1]'(by decide))
      (d[2]'(by decide)) (d[3]'(by decide)) (d[4]'(by decide)) T)
      (fun r => WeierWireValid env (smul (wordVal env d) P) r) :=
  soundJudge.bind (muxGate_sound env (d[4]'(by decide)) T.t16.2.2 T.base.t0.2.2) fun flag hf => by
    by_cases h4 : (d[4]'(by decide)).eval env = 1
    · rw [if_pos h4] at hf
      obtain ⟨hi, h01, h23⟩ := slot16_index env d hle h4
      rw [hi]
      exact slotZero_sound env _ _ _ _ P (shareSlot T flag) (smul 16 P)
        (weierWireValid_of_eq env hT.2 rfl rfl hf)
        ⟨weierWireValid_inf env, hT.1.2⟩ h01 h23
    · rw [if_neg h4] at hf
      have hid := mux17_idx_eq' env d hle
      rw [if_neg h4] at hid
      rw [← hid]
      exact muxWeier16_sound env _ _ _ _ P (shareSlot T flag) (shareSlot_valid env P T hT flag hf)

theorem muxWeier17_complete (env : ProverEnvironment K) (d : Word 5) (P : Point) (T : WeierTable17)
    (hT : WeierTable17Valid env.toEnvironment P T) (hle : wordVal env.toEnvironment d ≤ 16) :
    completeJudge env (muxWeier17 (d[0]'(by decide)) (d[1]'(by decide))
      (d[2]'(by decide)) (d[3]'(by decide)) (d[4]'(by decide)) T)
      (fun r => WeierWireValid env.toEnvironment (smul (wordVal env.toEnvironment d) P) r) :=
  completeJudge.bind (muxGate_complete env (d[4]'(by decide)) T.t16.2.2 T.base.t0.2.2) fun flag hf => by
    by_cases h4 : (d[4]'(by decide)).eval env.toEnvironment = 1
    · rw [if_pos h4] at hf
      obtain ⟨hi, h01, h23⟩ := slot16_index env.toEnvironment d hle h4
      rw [hi]
      exact slotZero_complete env _ _ _ _ P (shareSlot T flag) (smul 16 P)
        (weierWireValid_of_eq env.toEnvironment hT.2 rfl rfl hf)
        ⟨weierWireValid_inf env.toEnvironment, hT.1.2⟩ h01 h23
    · rw [if_neg h4] at hf
      have hid := mux17_idx_eq' env.toEnvironment d hle
      rw [if_neg h4] at hid
      rw [← hid]
      exact muxWeier16_complete env _ _ _ _ P (shareSlot T flag) (shareSlot_valid env.toEnvironment P T hT flag hf)

attribute [local irreducible] muxWeier17

private theorem condNegWeier_valid (env : Environment K) (sign : Wire) (Q : Point) (m : MontWire)
    (hq : WeierWireValid env Q m) {vNeg vOut : Word 254}
    (hvNeg : wordVal env vNeg < q ∧
      wordVal env vNeg = if 0 ≥ wordVal env m.2.1 then 0 - wordVal env m.2.1 else 0 + q - wordVal env m.2.1)
    (hvOut : wordVal env vOut = if sign.eval env = 1 then wordVal env vNeg else wordVal env m.2.1) :
    WeierWireValid env (if sign.eval env = 1 then edNeg Q else Q) (m.1, vOut, m.2.2) := by
  by_cases hs : sign.eval env = 1
  · rw [if_pos hs]; rw [if_pos hs] at hvOut
    refine ⟨hq.1, by rw [hvOut]; exact hvNeg.1, ?_⟩
    have hv_fq : (wordVal env vOut : Fq) = -(wordVal env m.2.1 : Fq) := by
      rw [hvOut, hvNeg.2]
      split_ifs with h0
      · have hm0 : wordVal env m.2.1 = 0 := by omega
        rw [hm0]; simp
      · have hle : wordVal env m.2.1 ≤ q := le_of_lt hq.2.1
        rw [Nat.zero_add, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    have hrep : montRepOfEnv env (m.1, vOut, m.2.2) =
        ⟨(montRepOfEnv env m).u, -(montRepOfEnv env m).v, (montRepOfEnv env m).isInf⟩ := by
      unfold montRepOfEnv; rw [hv_fq]
    rw [hrep]; exact weierRepValid_neg hq.2.2
  · rw [if_neg hs]; rw [if_neg hs] at hvOut
    refine ⟨hq.1, by rw [hvOut]; exact hq.2.1, ?_⟩
    have hrep : montRepOfEnv env (m.1, vOut, m.2.2) = montRepOfEnv env m := by
      unfold montRepOfEnv; rw [hvOut]
    rw [hrep]; exact hq.2.2

theorem condNegWeier_sound (env : Environment K) (sign : Wire) (Q : Point) (m : MontWire)
    (hq : WeierWireValid env Q m) :
    soundJudge env (condNegMont sign m) (fun r =>
      WeierWireValid env (if sign.eval env = 1 then edNeg Q else Q) r) :=
  soundJudge.bind (modSubQ_sound env (constWord 254 0) m.2.1
    (by rw [wordVal_constWord, Nat.zero_mod]; exact (by decide : 0 < q)) hq.2.1) fun vNeg hvNeg =>
  soundJudge.bind (muxWord_sound env sign vNeg m.2.1) fun vOut hvOut => by
    rw [wordVal_constWord, Nat.zero_mod] at hvNeg
    exact soundJudge.pure (m.1, vOut, m.2.2) (condNegWeier_valid env sign Q m hq hvNeg hvOut)

theorem condNegWeier_complete (env : ProverEnvironment K) (sign : Wire) (Q : Point) (m : MontWire)
    (hq : WeierWireValid env.toEnvironment Q m) :
    completeJudge env (condNegMont sign m) (fun r =>
      WeierWireValid env.toEnvironment (if sign.eval env.toEnvironment = 1 then edNeg Q else Q) r) :=
  completeJudge.bind (modSubQ_complete env (constWord 254 0) m.2.1
    (by rw [wordVal_constWord, Nat.zero_mod]; exact (by decide : 0 < q)) hq.2.1) fun vNeg hvNeg =>
  completeJudge.bind (muxWord_complete env sign vNeg m.2.1) fun vOut hvOut => by
    rw [wordVal_constWord, Nat.zero_mod] at hvNeg
    exact completeJudge.pure (m.1, vOut, m.2.2) (condNegWeier_valid env.toEnvironment sign Q m hq hvNeg hvOut)

end Solution.BabyJubJubScalarMulGF2.WeierTable17

end

section


namespace Solution.BabyJubJubScalarMulGF2.WeierTable17

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits)
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd


/-! Pairwise one-hot products over GF(2). A fixed table is reused by
all windows. The XOR of its pair products is paid for once. -/

set_option maxHeartbeats 1500000

def colAnd : {n : ℕ} → Word n → Word n → Circuit K (Word n)
  | 0, _, _ => pure #v[]
  | m + 1, x, y => do
    let lo ← colAnd (vpop x) (vpop y)
    let hi ← andGate x[m] y[m]
    return lo.push hi

theorem colAnd_cost : ∀ {n : ℕ} (x y : Word n), CostIs (colAnd x y) ⟨n, n⟩
  | 0, _, _ => CostIs.pure _
  | m + 1, x, y =>
    costIs_eq (CostIs.bind (colAnd_cost (vpop x) (vpop y)) fun _ =>
      CostIs.bind (andGate_cost x[m] y[m]) fun _ => CostIs.pure _) (by
        change (⟨m, m⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) = ⟨m + 1, m + 1⟩; rfl)

theorem colAnd_elab : ∀ {n : ℕ} (x y : Word n), ElabSpec (colAnd x y) n
  | 0, _, _ => ElabSpec.pure _
  | m + 1, x, y =>
    (ElabSpec.bind (colAnd_elab (vpop x) (vpop y)) fun _ =>
      ElabSpec.bind (andGate_elab x[m] y[m]) fun _ => ElabSpec.pure _).eq (by omega)

theorem colAnd_checked {aff : Prop} :
    ∀ {n : ℕ} (x y : Word n),
      (aff → GF2Core.AffineW x) → (aff → GF2Core.AffineW y) →
      Checked aff (colAnd x y) GF2Core.AffineW
  | 0, _, _, _, _ => Checked.pure #v[] fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, x, y, hx, hy =>
    Checked.bind (colAnd_checked (vpop x) (vpop y)
      (fun h i hi => by simpa using hx h i (Nat.lt_succ_of_lt hi))
      (fun h i hi => by simpa using hy h i (Nat.lt_succ_of_lt hi))) fun lo hlo =>
    Checked.bind (andGate_checked x[m] y[m]
      (fun h => hx h m (Nat.lt_succ_self m)) (fun h => hy h m (Nat.lt_succ_self m))) fun hi hhi =>
    Checked.pure (lo.push hi) fun h i hit => by
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]; exact hlo h i him
      · have heq : i = m := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hhi h

theorem colAnd_safe : ∀ {n k : ℕ} (x y : Word n),
    ReadsW k x → ReadsW k y → Safe k (colAnd x y) (fun k' w => ReadsW k' w)
  | 0, k, _, _, _, _ => Safe.pure #v[] fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, k, x, y, hx, hy =>
    Safe.bind (colAnd_safe (vpop x) (vpop y)
      (fun i hi => by simpa using hx i (Nat.lt_succ_of_lt hi))
      (fun i hi => by simpa using hy i (Nat.lt_succ_of_lt hi))) fun k1 hk1 lo hlo =>
    Safe.bind (andGate_safe x[m] y[m]
      ((hx m (Nat.lt_succ_self m)).mono hk1) ((hy m (Nat.lt_succ_self m)).mono hk1)) fun _ hk2 hi hhi =>
    Safe.pure (lo.push hi) fun _ hk3 i hit => by
      by_cases him : i < m
      · rw [Vector.getElem_push_lt him]; exact (hlo i him).mono (le_trans hk2 hk3)
      · have heq : i = m := by omega
        subst heq; rw [Vector.getElem_push_eq]; exact hhi.mono hk3

theorem colAnd_sound (env : Environment K) :
    ∀ {n : ℕ} (x y : Word n),
      soundJudge env (colAnd x y) (fun out =>
        ∀ i (hi : i < n), out[i].eval env = x[i].eval env * y[i].eval env)
  | 0, _, _ => soundJudge.pure #v[] (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | m + 1, x, y =>
    soundJudge.bind (colAnd_sound env (vpop x) (vpop y)) fun lo hlo =>
    soundJudge.bind (andGate_sound env x[m] y[m]) fun top htop =>
    soundJudge.pure (lo.push top) fun i hi => by
      by_cases h : i < m
      · rw [Vector.getElem_push_lt h]; simpa using hlo i h
      · have : i = m := by omega
        subst i; rw [Vector.getElem_push_eq]; exact htop

theorem colAnd_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (x y : Word n),
      completeJudge env (colAnd x y) (fun out =>
        ∀ i (hi : i < n), out[i].eval env.toEnvironment = x[i].eval env.toEnvironment * y[i].eval env.toEnvironment)
  | 0, _, _ => completeJudge.pure #v[] (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | m + 1, x, y =>
    completeJudge.bind (colAnd_complete env (vpop x) (vpop y)) fun lo hlo =>
    completeJudge.bind (andGate_complete env x[m] y[m]) fun top htop =>
    completeJudge.pure (lo.push top) fun i hi => by
      by_cases h : i < m
      · rw [Vector.getElem_push_lt h]; simpa using hlo i h
      · have : i = m := by omega
        subst i; rw [Vector.getElem_push_eq]; exact htop

def columns (p : MontWire) : Word 509 :=
  Vector.ofFn fun i => if h : i.val < 254 then p.1[i.val] else
    if h' : i.val < 508 then p.2.1[i.val - 254]'(by omega) else p.2.2

def broadcast (a : Word 509) (w : Wire) : Word 509 :=
  Vector.ofFn fun i => a[i.val] + w

theorem columns_ok {Q : Wire → Prop} {p : MontWire}
    (h : (∀ i (hi : i < 254), Q p.1[i]) ∧ (∀ i (hi : i < 254), Q p.2.1[i]) ∧ Q p.2.2)
    (i : ℕ) (hi : i < 509) : Q (columns p)[i] := by
  simp only [columns, Vector.getElem_ofFn]
  split_ifs with h1 h2
  · exact h.1 _ h1
  · exact h.2.1 _ _
  · exact h.2.2

inductive PairTree
  | leaf (a b : MontWire)
  | node (k : ℕ) (l r : PairTree)

namespace PairTree

def Ok (Q : MontWire → Prop) : PairTree → Prop
  | .leaf a b => Q a ∧ Q b
  | .node _ l r => l.Ok Q ∧ r.Ok Q

theorem Ok.mono {Q R : MontWire → Prop} {t : PairTree}
    (h : t.Ok Q) (f : ∀ p, Q p → R p) : t.Ok R := by
  induction t with
  | leaf a b => exact ⟨f _ h.1, f _ h.2⟩
  | node _ _ _ il ir => exact ⟨il h.1, ir h.2⟩

def key (e : Environment K) (i : ℕ) (hi : i < 509) : PairTree → K
  | .leaf a b => (columns a)[i].eval e * (columns b)[i].eval e
  | .node _ l r => l.key e i hi + r.key e i hi

def pick (e : Environment K) (d : ℕ → Wire) : PairTree → MontWire
  | .leaf a b => if (d 0).eval e = 1 then b else a
  | .node k l r => if (d k).eval e = 1 then r.pick e d else l.pick e d

def count : PairTree → ℕ
  | .leaf _ _ => 1 + 509
  | .node _ l r => 1 + (l.count + r.count)

def walk (d : ℕ → Wire) : PairTree → Wire → Circuit K (Word 509)
  | .leaf a b, en => do
    let sel ← andGate en (d 0)
    colAnd (broadcast (columns a) sel) (broadcast (columns b) (en + sel))
  | .node k l r, en => do
    let sel ← andGate en (d k)
    let u ← l.walk d (en + sel)
    let v ← r.walk d sel
    pure (xorWord u v)

theorem walk_cost (d : ℕ → Wire) (t : PairTree) (en : Wire) :
    CostIs (t.walk d en) ⟨t.count, t.count⟩ := by
  induction t generalizing en with
  | leaf a b =>
    exact CostIs.bind (andGate_cost en (d 0)) fun sel =>
      colAnd_cost (broadcast (columns a) sel) (broadcast (columns b) (en + sel))
  | node k l r il ir =>
    exact CostIs.bind (andGate_cost en (d k)) fun sel =>
      CostIs.bind (il (en + sel)) fun _ =>
      CostIs.bind (ir sel) fun _ => CostIs.pure _

theorem walk_elab (d : ℕ → Wire) (t : PairTree) (en : Wire) :
    ElabSpec (t.walk d en) t.count := by
  induction t generalizing en with
  | leaf a b =>
    exact ElabSpec.bind (andGate_elab en (d 0)) fun sel =>
      colAnd_elab (broadcast (columns a) sel) (broadcast (columns b) (en + sel))
  | node k l r il ir =>
    exact ElabSpec.bind (andGate_elab en (d k)) fun sel =>
      ElabSpec.bind (il (en + sel)) fun _ =>
      ElabSpec.bind (ir sel) fun _ => ElabSpec.pure _

theorem bcChecked {p : MontWire} {s : Wire} (hp : AffineM p) (hs : Affine s) :
    GF2Core.AffineW (broadcast (columns p) s) := fun i hi => by
  simp only [broadcast, Vector.getElem_ofFn]
  exact affine_add (columns_ok (Q := Affine) hp i hi) hs

theorem bcReads {n : ℕ} {p : MontWire} {s : Wire} (hp : ReadsM n p) (hs : Reads n s) :
    ReadsW n (broadcast (columns p) s) := fun i hi => by
  simp only [broadcast, Vector.getElem_ofFn]
  exact Reads.add (columns_ok (Q := Reads n) hp i hi) hs

theorem walk_checked {aff : Prop} (d : ℕ → Wire) (t : PairTree) (en : Wire)
    (hd : aff → ∀ k, Affine (d k)) (ht : aff → t.Ok AffineM) (he : aff → Affine en) :
    Checked aff (t.walk d en) GF2Core.AffineW := by
  induction t generalizing en with
  | leaf a b =>
    exact Checked.bind (andGate_checked en (d 0) he (fun h => hd h 0)) fun sel hs =>
      colAnd_checked _ _ (fun h => bcChecked (ht h).1 (hs h))
        (fun h => bcChecked (ht h).2 (affine_add (he h) (hs h)))
  | node k l r il ir =>
    exact Checked.bind (andGate_checked en (d k) he (fun h => hd h k)) fun sel hs =>
      Checked.bind (il (en + sel) (fun h => (ht h).1) (fun h => affine_add (he h) (hs h))) fun u hu =>
      Checked.bind (ir sel (fun h => (ht h).2) hs) fun v hv =>
      Checked.pure (xorWord u v) fun h => affine_xorWord (hu h) (hv h)

theorem walk_safe {n : ℕ} (d : ℕ → Wire) (t : PairTree) (en : Wire)
    (hd : ∀ k, Reads n (d k)) (ht : t.Ok (ReadsM n)) (he : Reads n en) :
    Safe n (t.walk d en) (fun k w => ReadsW k w) := by
  induction t generalizing n en with
  | leaf a b =>
    exact Safe.bind (andGate_safe en (d 0) he (hd 0)) fun n1 h1 sel hs =>
      colAnd_safe _ _ (bcReads (readsM_mono ht.1 h1) hs)
        (bcReads (readsM_mono ht.2 h1) (Reads.add (he.mono h1) hs))
  | node k l r il ir =>
    exact Safe.bind (andGate_safe en (d k) he (hd k)) fun n1 h1 sel hs =>
      Safe.bind (il (en + sel) (fun i => (hd i).mono h1)
        (Ok.mono ht.1 (fun _ hu => readsM_mono hu h1)) (Reads.add (he.mono h1) hs)) fun n2 h2 u hu =>
      Safe.bind (ir sel (fun i => (hd i).mono (le_trans h1 h2))
        (Ok.mono ht.2 (fun _ hv => readsM_mono hv (le_trans h1 h2))) (hs.mono h2)) fun n3 h3 v hv =>
      Safe.pure (xorWord u v) fun _ h4 =>
        reads_xorWord (readsW_mono hu (le_trans h3 h4)) (readsW_mono hv h4)

private theorem pair_eval (x y a b : K) :
    (x + a * b) * (y + (a + a * b)) = x * y + a * (if b = 1 then y else x) := by
  rcases f2_cases b with h | h
  · rw [h, if_neg (by decide : (0 : K) ≠ 1), mul_zero, _root_.add_zero, _root_.add_zero, mul_add, mul_comm x a]
  · rw [h, if_pos rfl, mul_one, f2_add_self, _root_.add_zero, add_mul]

private theorem fork_eval (u v x y a b : K) :
    u + (a + a * b) * x + (v + a * b * y) = u + v + a * (if b = 1 then y else x) := by
  rcases f2_cases b with h | h
  · rw [h, if_neg (by decide : (0 : K) ≠ 1), mul_zero, _root_.add_zero, zero_mul, _root_.add_zero, add_right_comm]
  · rw [h, if_pos rfl, mul_one, f2_add_self, zero_mul, _root_.add_zero, _root_.add_assoc]

def WalkEq (e : Environment K) (d : ℕ → Wire) (t : PairTree) (en : Wire) (out : Word 509) : Prop :=
  ∀ i (hi : i < 509), out[i].eval e = t.key e i hi + en.eval e * (columns (t.pick e d))[i].eval e

theorem leaf_eq {e : Environment K} {d : ℕ → Wire} {a b : MontWire} {en sel : Wire}
    {out : Word 509} (hs : sel.eval e = en.eval e * (d 0).eval e)
    (ho : ∀ i (hi : i < 509), out[i].eval e = (broadcast (columns a) sel)[i].eval e *
      (broadcast (columns b) (en + sel))[i].eval e) :
    WalkEq e d (.leaf a b) en out := by
  intro i hi
  rw [ho i hi, key, pick]
  simp only [broadcast, Vector.getElem_ofFn, Expression.eval, hs]
  rw [pair_eval]
  split <;> rfl

theorem fork_eq {e : Environment K} {d : ℕ → Wire} {l r : PairTree} {k : ℕ} {en sel : Wire}
    {u v : Word 509} (hs : sel.eval e = en.eval e * (d k).eval e)
    (hu : WalkEq e d l (en + sel) u) (hv : WalkEq e d r sel v) :
    WalkEq e d (.node k l r) en (xorWord u v) := by
  intro i hi
  rw [key, pick]
  simp only [xorWord, Vector.getElem_ofFn, Expression.eval, hu i hi, hv i hi, hs]
  rw [fork_eval]
  split <;> rfl

theorem walk_sound (env : Environment K) (d : ℕ → Wire) (t : PairTree) (en : Wire) :
    soundJudge env (t.walk d en) (WalkEq env d t en) := by
  induction t generalizing en with
  | leaf a b =>
    exact soundJudge.bind (andGate_sound env en (d 0)) fun sel hs =>
      soundJudge.weaken (colAnd_sound env (broadcast (columns a) sel)
        (broadcast (columns b) (en + sel))) fun _ ho => leaf_eq hs ho
  | node k l r il ir =>
    exact soundJudge.bind (andGate_sound env en (d k)) fun sel hs =>
      soundJudge.bind (il (en + sel)) fun u hu =>
      soundJudge.bind (ir sel) fun v hv =>
      soundJudge.pure (xorWord u v) (fork_eq hs hu hv)

theorem walk_complete (env : ProverEnvironment K) (d : ℕ → Wire) (t : PairTree) (en : Wire) :
    completeJudge env (t.walk d en) (WalkEq env.toEnvironment d t en) := by
  induction t generalizing en with
  | leaf a b =>
    exact completeJudge.bind (andGate_complete env en (d 0)) fun sel hs =>
      completeJudge.weaken (colAnd_complete env (broadcast (columns a) sel)
        (broadcast (columns b) (en + sel))) fun _ ho => leaf_eq hs ho
  | node k l r il ir =>
    exact completeJudge.bind (andGate_complete env en (d k)) fun sel hs =>
      completeJudge.bind (il (en + sel)) fun u hu =>
      completeJudge.bind (ir sel) fun v hv =>
      completeJudge.pure (xorWord u v) (fork_eq hs hu hv)

end PairTree

open PairTree

def asTree (T : WeierTable17) : PairTree :=
  .node 3
    (.node 2
      (.node 1 (.leaf T.t16 T.base.t1) (.leaf T.base.t2 T.base.t3))
      (.node 1 (.leaf T.base.t4 T.base.t5) (.leaf T.base.t6 T.base.t7)))
    (.node 2
      (.node 1 (.leaf T.base.t8 T.base.t9) (.leaf T.base.t10 T.base.t11))
      (.node 1 (.leaf T.base.t12 T.base.t13) (.leaf T.base.t14 T.base.t15)))

theorem asTree_checked {T : WeierTable17} (h : AffineWT17 T) :
    (asTree T).Ok AffineM := by
  obtain ⟨⟨_, a, b, c, d, e, f, g, i, j, k, l, m, n, o, p⟩, q'⟩ := h
  exact ⟨⟨⟨⟨q', a⟩, ⟨b, c⟩⟩, ⟨⟨d, e⟩, ⟨f, g⟩⟩⟩, ⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, ⟨⟨m, n⟩, ⟨o, p⟩⟩⟩⟩

theorem asTree_reads {n : ℕ} {T : WeierTable17} (h : ReadsWT17 n T) :
    (asTree T).Ok (ReadsM n) := by
  obtain ⟨⟨_, a, b, c, d, e, f, g, i, j, k, l, m, n', o, p⟩, q'⟩ := h
  exact ⟨⟨⟨⟨q', a⟩, ⟨b, c⟩⟩, ⟨⟨d, e⟩, ⟨f, g⟩⟩⟩, ⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, ⟨⟨m, n'⟩, ⟨o, p⟩⟩⟩⟩

structure Cached17 where
  table : WeierTable17
  mask : Word 509

def AffineC17 (T : Cached17) : Prop := AffineWT17 T.table ∧ GF2Core.AffineW T.mask
def ReadsC17 (n : ℕ) (T : Cached17) : Prop := ReadsWT17 n T.table ∧ ReadsW n T.mask

theorem readsC17_mono {n m : ℕ} {T : Cached17} (h : ReadsC17 n T) (hn : n ≤ m) : ReadsC17 m T :=
  ⟨readsWT17_mono h.1 hn, readsW_mono h.2 hn⟩

def Cached17Valid (e : Environment K) (P : Point) (T : Cached17) : Prop :=
  WeierTable17Valid e P T.table ∧
  ∀ i (hi : i < 509), T.mask[i].eval e = (asTree T.table).key e i hi

def pairCharges : ℕ := 8 * 509 + 15





theorem asTree_count (T : WeierTable17) : (asTree T).count = pairCharges := by
  simp only [asTree, count, pairCharges]

theorem asTree_cost (d : ℕ → Wire) (T : WeierTable17) (en : Wire) :
    CostIs ((asTree T).walk d en) ⟨pairCharges, pairCharges⟩ :=
  costIs_eq (walk_cost d (asTree T) en) (by rw [asTree_count])

theorem asTree_elab (d : ℕ → Wire) (T : WeierTable17) (en : Wire) :
    ElabSpec ((asTree T).walk d en) pairCharges :=
  (walk_elab d (asTree T) en).eq (asTree_count T)









theorem key_eq {e : Environment K} {t : PairTree} {w : Word 509}
    (h : WalkEq e (fun _ => 0) t 0 w) (i : ℕ) (hi : i < 509) :
    w[i].eval e = t.key e i hi := by
  rw [h i hi]
  change _ + (0 : K) * _ = _
  rw [zero_mul, _root_.add_zero]





def digits4 (b0 b1 b2 b3 : Wire) : ℕ → Wire
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | _ => b3

theorem digits4_ok {Q : Wire → Prop} {a b c d : Wire}
    (ha : Q a) (hb : Q b) (hc : Q c) (hd : Q d) :
    ∀ k, Q (digits4 a b c d k)
  | 0 => ha
  | 1 => hb
  | 2 => hc
  | _ + 3 => hd

def five (a b c d e : Wire) : Word 5 := #v[a,b,c,d,e]

theorem five_ok {Q : Wire → Prop} {a b c d e : Wire}
    (ha : Q a) (hb : Q b) (hc : Q c) (hd : Q d) (he : Q e) :
    ∀ i (hi : i < 5), Q (five a b c d e)[i] := by
  intro i hi
  interval_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

theorem five_eq (d : Word 5) : five d[0] d[1] d[2] d[3] d[4] = d := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl

def fromColumns (w : Word 509) (flag : Wire) : MontWire :=
  (Vector.ofFn fun i => w[i.val]'(by omega),
   Vector.ofFn fun i => w[i.val + 254]'(by omega), flag)

theorem fromColumns_checked {w : Word 509} {f : Wire} (hw : GF2Core.AffineW w) (hf : Affine f) :
    AffineM (fromColumns w f) := by
  refine ⟨?_, ?_, hf⟩ <;> intro i hi <;>
    simp only [fromColumns, Vector.getElem_ofFn] <;> apply hw

theorem fromColumns_safe {k : ℕ} {w : Word 509} {f : Wire} (hw : ReadsW k w) (hf : Reads k f) :
    ReadsM k (fromColumns w f) := by
  refine ⟨?_, ?_, hf⟩ <;> intro i hi <;>
    simp only [fromColumns, Vector.getElem_ofFn] <;> apply hw

def muxCachedCost := pairCharges + 6

def muxCached (b0 b1 b2 b3 b4 : Wire) (T : Cached17) : Circuit K MontWire := do
  let w ← (asTree T.table).walk (digits4 b0 b1 b2 b3) 1
  let r := xorWord w T.mask
  let z ← isZeroWord (five b0 b1 b2 b3 b4)
  let f ← muxGate z T.table.base.t0.2.2 r[508]
  pure (fromColumns r f)

theorem muxCached_cost (b0 b1 b2 b3 b4 : Wire) (T : Cached17) :
    CostIs (muxCached b0 b1 b2 b3 b4 T) ⟨muxCachedCost, muxCachedCost⟩ :=
  CostIs.bind (asTree_cost (digits4 b0 b1 b2 b3) T.table 1) fun w =>
    CostIs.bind (isZeroWord_cost (five b0 b1 b2 b3 b4)) fun z =>
      CostIs.bind (muxGate_cost z T.table.base.t0.2.2 (xorWord w T.mask)[508]) fun f =>
        CostIs.pure (fromColumns (xorWord w T.mask) f)

theorem muxCached_elab (b0 b1 b2 b3 b4 : Wire) (T : Cached17) :
    ElabSpec (muxCached b0 b1 b2 b3 b4 T) muxCachedCost :=
  ElabSpec.bind (asTree_elab (digits4 b0 b1 b2 b3) T.table 1) fun w =>
    ElabSpec.bind (isZeroWord_elab (five b0 b1 b2 b3 b4)) fun z =>
      ElabSpec.bind (muxGate_elab z T.table.base.t0.2.2 (xorWord w T.mask)[508]) fun f =>
        ElabSpec.pure (fromColumns (xorWord w T.mask) f)

theorem muxCached_checked {aff : Prop} (b0 b1 b2 b3 b4 : Wire) (T : Cached17)
    (h0 : aff → Affine b0) (h1 : aff → Affine b1) (h2 : aff → Affine b2)
    (h3 : aff → Affine b3) (h4 : aff → Affine b4) (hT : aff → AffineC17 T) :
    Checked aff (muxCached b0 b1 b2 b3 b4 T) AffineM :=
  Checked.bind (walk_checked (digits4 b0 b1 b2 b3) (asTree T.table) 1
    (fun h => digits4_ok (h0 h) (h1 h) (h2 h) (h3 h))
    (fun h => asTree_checked (hT h).1) (fun _ => affine_const 1)) fun w hw =>
    let hr := fun h => affine_xorWord (hw h) (hT h).2
    Checked.bind (isZeroWord_checked (five b0 b1 b2 b3 b4)
      (fun h => five_ok (h0 h) (h1 h) (h2 h) (h3 h) (h4 h))) fun z hz =>
    Checked.bind (muxGate_checked z T.table.base.t0.2.2 (xorWord w T.mask)[508]
      hz (fun h => (hT h).1.1.1.2.2) (fun h => hr h 508 (by decide))) fun f hf =>
      Checked.pure (fromColumns (xorWord w T.mask) f) fun h => fromColumns_checked (hr h) (hf h)

theorem muxCached_safe {n : ℕ} (b0 b1 b2 b3 b4 : Wire) (T : Cached17)
    (h0 : Reads n b0) (h1 : Reads n b1) (h2 : Reads n b2) (h3 : Reads n b3) (h4 : Reads n b4)
    (hT : ReadsC17 n T) : Safe n (muxCached b0 b1 b2 b3 b4 T) ReadsM :=
  Safe.bind (walk_safe (digits4 b0 b1 b2 b3) (asTree T.table) 1 (digits4_ok h0 h1 h2 h3)
    (asTree_reads hT.1) (Reads.const n 1)) fun k1 hk1 w hw =>
    let hr := reads_xorWord hw (readsW_mono hT.2 hk1)
    Safe.bind (isZeroWord_safe (five b0 b1 b2 b3 b4) (readsW_mono (five_ok h0 h1 h2 h3 h4) hk1))
      fun k2 hk2 z hz =>
    Safe.bind (muxGate_safe z T.table.base.t0.2.2 (xorWord w T.mask)[508] hz
      (hT.1.1.1.2.2.mono (le_trans hk1 hk2)) ((hr 508 (by decide)).mono hk2)) fun k3 hk3 f hf =>
    Safe.pure (fromColumns (xorWord w T.mask) f) fun _ hk4 =>
      fromColumns_safe (readsW_mono hr (by omega)) (hf.mono hk4)

theorem unmask_eq {e : Environment K} {P : Point} {T : Cached17} {w : Word 509}
    {d : ℕ → Wire} (ht : Cached17Valid e P T) (hw : WalkEq e d (asTree T.table) 1 w)
    (i : ℕ) (hi : i < 509) :
    (xorWord w T.mask)[i].eval e = (columns ((asTree T.table).pick e d))[i].eval e := by
  simp only [xorWord, Vector.getElem_ofFn, Expression.eval, hw i hi, ht.2 i hi]
  rw [one_mul, add_right_comm, f2_add_self, _root_.zero_add]

theorem unpack_eq {e : Environment K} {p : MontWire} {r : Word 509} (f : Wire)
    (hr : ∀ i (hi : i < 509), r[i].eval e = (columns p)[i].eval e) :
    wordVal e (fromColumns r f).1 = wordVal e p.1 ∧
    wordVal e (fromColumns r f).2.1 = wordVal e p.2.1 ∧
    r[508].eval e = p.2.2.eval e := by
  refine ⟨wordVal_ext e ?_, wordVal_ext e ?_, ?_⟩
  · intro i hi
    simp only [fromColumns, Vector.getElem_ofFn, hr, columns, dif_pos hi]
  · intro i hi
    simp only [fromColumns, Vector.getElem_ofFn, hr, columns,
      dif_neg (show ¬ i + 254 < 254 by omega), dif_pos (show i + 254 < 508 by omega)]
    simp
  · rw [hr 508 (by decide)]; simp [columns]

def nibble (e : Environment K) (d : Word 5) : ℕ :=
  (d[0].eval e).val + 2 * (d[1].eval e).val + 4 * (d[2].eval e).val + 8 * (d[3].eval e).val

def lowDigits (d : Word 5) := digits4 d[0] d[1] d[2] d[3]

theorem pick_valid {e : Environment K} {P : Point} {T : WeierTable17}
    (d : Word 5) (hT : WeierTable17Valid e P T) :
    WeierWireValid e (smul (if nibble e d = 0 then 16 else nibble e d) P)
      ((asTree T).pick e (lowDigits d)) := by
  obtain ⟨⟨_, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15⟩, p16⟩ := hT
  simp only [nibble, asTree, pick, lowDigits, digits4]
  rcases f2_cases (d[3].eval e) with h3 | h3 <;>
    rcases f2_cases (d[2].eval e) with h2 | h2 <;>
    rcases f2_cases (d[1].eval e) with h1 | h1 <;>
    rcases f2_cases (d[0].eval e) with h0 | h0 <;>
    simp only [h0, h1, h2, h3, ZMod.val_zero, ZMod.val_one,
      if_pos rfl, if_neg (by decide : (0 : K) ≠ 1)]
  · exact p16
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14
  · exact p15

private theorem nibble_eq (e : Environment K) (d : Word 5) (hle : wordVal e d ≤ 16)
    (hne : wordVal e d ≠ 0) :
    (if nibble e d = 0 then 16 else nibble e d) = wordVal e d := by
  have hsum : wordVal e d = nibble e d + 16 * (d[4].eval e).val := by
    rw [wordVal_eq_sum]; simp [nibble, Finset.sum_range_succ]; omega
  have h0 := f2_val_lt (d[0].eval e)
  have h1 := f2_val_lt (d[1].eval e)
  have h2 := f2_val_lt (d[2].eval e)
  have h3 := f2_val_lt (d[3].eval e)
  unfold nibble at *
  split <;> omega

theorem selected_valid {e : Environment K} {P : Point} {T : Cached17} (d : Word 5)
    (ht : Cached17Valid e P T) (hle : wordVal e d ≤ 16) {w : Word 509} {f z : Wire}
    (hw : WalkEq e (lowDigits d) (asTree T.table) 1 w)
    (hz : z.eval e = 1 ↔ wordVal e d = 0)
    (hf : f.eval e = if z.eval e = 1 then T.table.base.t0.2.2.eval e
                     else (xorWord w T.mask)[508].eval e) :
    WeierWireValid e (smul (wordVal e d) P) (fromColumns (xorWord w T.mask) f) := by
  have hp := pick_valid d ht.1
  obtain ⟨hu, hv, hflag⟩ := unpack_eq f (unmask_eq ht hw)
  by_cases h0 : wordVal e d = 0
  · rw [if_pos (hz.mpr h0)] at hf
    rw [h0]
    refine ⟨by rw [hu]; exact hp.1, by rw [hv]; exact hp.2.1, ?_⟩
    have h := ht.1.1.1.2.2
    change WeierRepValid zero (montRepOfEnv e T.table.base.t0) at h
    change WeierRepValid zero (montRepOfEnv e (fromColumns (xorWord w T.mask) f))
    simp only [WeierRepValid, MontRepValid, if_true, montRepOfEnv, fromColumns, hf] at h ⊢
    exact h
  · rw [nibble_eq e d hle h0] at hp
    rw [if_neg (mt hz.mp h0), hflag] at hf
    refine ⟨by rw [hu]; exact hp.1, by rw [hv]; exact hp.2.1, ?_⟩
    unfold montRepOfEnv
    rw [hu, hv]
    simp only [fromColumns, hf]
    exact hp.2.2

theorem muxCached_sound (env : Environment K) (d : Word 5) (P : Point) (T : Cached17)
    (ht : Cached17Valid env P T) (hle : wordVal env d ≤ 16) :
    soundJudge env (muxCached d[0] d[1] d[2] d[3] d[4] T)
      (fun r => WeierWireValid env (smul (wordVal env d) P) r) := by
  unfold muxCached
  rw [five_eq d]
  exact soundJudge.bind (walk_sound env (lowDigits d) (asTree T.table) 1) fun w hw =>
    soundJudge.bind (isZeroWord_sound env d) fun z hz =>
    soundJudge.bind (muxGate_sound env z T.table.base.t0.2.2 (xorWord w T.mask)[508]) fun f hf =>
      soundJudge.pure (fromColumns (xorWord w T.mask) f) (selected_valid d ht hle hw hz hf)

theorem muxCached_complete (env : ProverEnvironment K) (d : Word 5) (P : Point) (T : Cached17)
    (ht : Cached17Valid env.toEnvironment P T) (hle : wordVal env.toEnvironment d ≤ 16) :
    completeJudge env (muxCached d[0] d[1] d[2] d[3] d[4] T)
      (fun r => WeierWireValid env.toEnvironment (smul (wordVal env.toEnvironment d) P) r) := by
  unfold muxCached
  rw [five_eq d]
  exact completeJudge.bind (walk_complete env (lowDigits d) (asTree T.table) 1) fun w hw =>
    completeJudge.bind (isZeroWord_complete env d) fun z hz =>
    completeJudge.bind (muxGate_complete env z T.table.base.t0.2.2 (xorWord w T.mask)[508]) fun f hf =>
      completeJudge.pure (fromColumns (xorWord w T.mask) f) (selected_valid d ht hle hw hz hf)

attribute [local irreducible] muxCached

end Solution.BabyJubJubScalarMulGF2.WeierTable17

end
