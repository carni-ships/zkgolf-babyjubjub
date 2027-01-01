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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.PointOps


section


namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open GF2Core WitgenBigNat MontIR MontFermat GF2Witgen GF2WitgenRns
open Montgomery.Native64x8

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/- A single quotient and two Montgomery products recover both canonical
affine coordinates. No special case is needed when the inverse is zero. -/

def EvalsRaw (S : Steps) (x : L8 K) (v : PE → Fq) : Prop :=
  ∃ X, EvalsL8 S x X ∧ ∀ env, Canon (X env) (v env)

abbrev ComputesRaw := Computes EvalsRaw

variable {S S' : Steps} {x y : L8 K} {u v : PE → Fq}

theorem EvalsRaw.mono (h : EvalsRaw S x u) (hs : S.toList <+: S'.toList) :
    EvalsRaw S' x u :=
  let ⟨X, hX, hx⟩ := h
  ⟨X, hX.mono hs, hx⟩

theorem canon_val {x : Limbs8} {v : Fq} (hb : x.Bounded) (hv : x.toNat = v.val) : Canon x v :=
  ⟨hb, by rw [hv]; exact ZMod.val_lt _, by rw [hv, ZMod.natCast_zmod_val]⟩

theorem canon_inv {n d : Limbs8} {a : Fq} (hn : Canon n (radix * 1))
    (hd : Canon d (radix * a)) : Canon (quotientLimbs n d) (a⁻¹) := by
  have he : (n.toNat : Fq) * (d.toNat : Fq)⁻¹ = a⁻¹ := by
    rw [hn.cast, hd.cast, mul_one, mul_inv_rev, mul_comm (_⁻¹) (radix⁻¹), ← mul_assoc,
      mul_inv_cancel₀ radix_ne, one_mul]
  have hs := quotientLimbs_spec n d hn.bounded hd.bounded
  exact canon_val hs.1 (hs.2.trans (congrArg ZMod.val he))

theorem computesRaw_inverse (hx : EvalsField S x u) :
    ComputesRaw S (quotientP (constant 1) x) (fun env => (u env)⁻¹) := by
  obtain ⟨X, hX, hx⟩ := hx
  have hn : EvalsL8 S (constant 1) (fun _ => fieldConst (radix * 1)) := evalsL8_const _
  have h := computesL8_quotientP hn hX
  refine ⟨h.1, ?_⟩
  refine ⟨fun env => quotientLimbs (fieldConst (radix * 1)) (X env), h.2, ?_⟩
  intro env
  exact canon_inv (canon_fieldConst (radix * 1)) (hx env)

theorem computesRaw_scale (hx : EvalsField S x u) (hy : EvalsRaw S y v) :
    ComputesRaw S (productP x y) (fun env => u env * v env) := by
  obtain ⟨X, hX, hx⟩ := hx
  obtain ⟨Y, hY, hy⟩ := hy
  have h := computesL8_montMulP qLimbs qNegInv hX hY
  exact ⟨h.1, _, h.2, fun env => (hx env).mulLeft (hy env).bounded (hy env).cast⟩

theorem evalsV_rawPair (hx : EvalsRaw S x u) (hy : EvalsRaw S y v) :
    EvalsV S (pairBitsOut510 x.toList y.toList)
      (fun env => pairBitsVec510 (u env).val (v env).val) := by
  obtain ⟨X, hX, hx⟩ := hx
  obtain ⟨Y, hY, hy⟩ := hy
  exact (evalsV_pairBitsOut510 (evalsBig_toList hX (fun env => (hx env).bounded))
    (evalsBig_toList hY (fun env => (hy env).bounded))).congr fun env => by
      rw [lval_digitsOfLimbs, lval_digitsOfLimbs, (hx env).val, (hy env).val]

def outputP (w : ExtIR) : M K (VExpr K 510) := do
  let inv ← quotientP (constant 1) w.Z
  let outX ← productP w.X inv
  let outY ← productP w.Y inv
  return pairBitsOut510 outX.toList outY.toList

def outputValue (w : Ext) : Vector K 510 :=
  pairBitsVec510 (affine w).x.val (affine w).y.val

theorem computesV_outputP {w : ExtIR} {p : PE → Ext} (h : EvalsExt S w p) :
    ComputesV S (outputP w) (fun env => outputValue (p env)) := by
  obtain ⟨hx, hy, hz, _⟩ := h
  refine Computes.bind (computesRaw_inverse hz) fun _ inv h1 hi => ?_
  refine Computes.bind (computesRaw_scale (hx.mono h1) hi) fun _ x h2 hx' => ?_
  refine Computes.bind (computesRaw_scale (hy.mono (h1.trans h2)) (hi.mono h2))
    fun _ y h3 hy' => ?_
  exact Computes.pure (evalsV_rawPair (hx'.mono h3) hy')

end Solution.BabyJubJubScalarMulGF2.Short

end

section


namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open GF2Core WitgenBigNat MontIR MontFermat GF2Witgen GF2WitgenRns
open Montgomery.Native64x8

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Specs.BabyJubJub (Point OnCurve)

variable {S : Steps} {w : ExtIR} {p : PE → Ext} {b : BaseIR} {t : PE → Base}

theorem evalsW_bitAt (k : Word 254) (i : ℕ) :
    EvalsW S (bitAtE (wordDigits k) i)
      (fun env => UInt64.ofNat (((wordVal env.toEnvironment k).testBit i).toNat)) := by
  apply EvalsW.ofEvalsU
  apply (evalsU_bitAtE (evalsBig_wordDigits k) i).congr
  intro env
  have h : wordVal env.toEnvironment k < WitgenNat.base ^ 8 :=
    (wordVal_lt env.toEnvironment k).trans_le (by decide)
  rw [WitgenNat.lval_bitAt _ (WitgenNat.bounded_ofNat _ _),
    WitgenNat.lval_ofNat_of_lt h, Nat.toNat_testBit]

def stepExtP (k : Word 254) (b : BaseIR) (acc : ExtIR) (i : ℕ) : M K ExtIR := do
  let dbl ← twiceP acc
  let added ← mixedP dbl b
  let bit ← letU (bitAtE (wordDigits k) i)
  selectP bit dbl added

theorem computesExt_stepP (k : Word 254) (i : ℕ) (hb : EvalsBase S b t) (hw : EvalsExt S w p) :
    ComputesExt S (stepExtP k b w i)
      (fun env => projectiveStep (wordVal env.toEnvironment k) (t env) (p env) i) := by
  refine Computes.bind (computesExt_twiceP hw) fun _ dbl h1 hd => ?_
  refine Computes.bind (computesExt_mixedP hd (hb.mono h1)) fun _ added h2 ha => ?_
  refine Computes.bind (ComputesW.letU (evalsW_bitAt k i)) fun _ bit h3 hbit => ?_
  have h := computesExt_selectP hbit (hd.mono (h2.trans h3)) (ha.mono h3)
  refine ⟨h.1, h.2.congr fun env => ?_⟩
  dsimp only [projectiveStep]
  cases (wordVal env.toEnvironment k).testBit i <;> rfl

def foldP (k : Word 254) (b : BaseIR) : List ℕ → ExtIR → M K ExtIR
  | [], w => pure w
  | i :: is, w => do foldP k b is (← stepExtP k b w i)

theorem computesExt_foldP (k : Word 254) (is : List ℕ) (hb : EvalsBase S b t) (hw : EvalsExt S w p) :
    ComputesExt S (foldP k b is w)
      (fun env => is.foldl (projectiveStep (wordVal env.toEnvironment k) (t env)) (p env)) := by
  induction is generalizing S w p with
  | nil => exact Computes.pure hw
  | cons i is ih =>
    refine Computes.bind (computesExt_stepP k i hb hw) fun _ w' hs hw' => ?_
    exact ih (hb.mono hs) hw'

def pointProgram (k x y : Word 254) : M K (VExpr K 510) := do
  let base ← prepareP x y
  let out ← foldP k base (List.range 254).reverse identityIR
  outputP out

def pointValue (k x y : Word 254) (env : PE) : Vector K 510 :=
  outputValue (projectiveMul (wordVal env.toEnvironment k) (inputPoint x y env))

theorem computesV_pointProgram (k x y : Word 254) :
    ComputesV #[] (pointProgram k x y) (pointValue k x y) := by
  refine Computes.bind (computesBase_prepareP (S := #[]) x y) fun _ base _ hb => ?_
  refine Computes.bind (computesExt_foldP k (List.range 254).reverse hb evalsExt_identityIR)
    fun _ out _ hout => ?_
  exact computesV_outputP hout

/-- Forward scalar multiplication for the witness side of a shorter simultaneous
scalar multiplication proof. It never branches on a witness during IR construction. -/
def pointIR (k x y : Word 254) : Witgen.WitgenIR K 510 := sealIR (pointProgram k x y)

theorem isIR_pointIR (k x y : Word 254) : Challenge.WitgenIR.IsIR (pointIR k x y) :=
  isIR_sealIR _

theorem eval_pointIR_value (k x y : Word 254) (env : ProverEnvironment K) :
    (pointIR k x y).eval env = pointValue k x y env := by
  rw [pointIR, sealIR_eq]
  exact (computesV_pointProgram k x y).toIR env

theorem eval_pointIR (k x y : Word 254) (env : ProverEnvironment K)
    (_hx : wordVal env.toEnvironment x < q) (_hy : wordVal env.toEnvironment y < q)
    (hp : OnCurve ⟨(wordVal env.toEnvironment x : Fq), (wordVal env.toEnvironment y : Fq)⟩) :
    let Q := Specs.BabyJubJub.mul (wordVal env.toEnvironment k)
      ⟨wordVal env.toEnvironment x, wordVal env.toEnvironment y⟩
    (pointIR k x y).eval env = pairBitsVec510 Q.x.val Q.y.val := by
  have hc : OnCurve (inputPoint x y env) := hp
  rw [eval_pointIR_value, pointValue, outputValue, affine_projectiveMul _ hc]
  rfl

theorem eval_pointIR_congr (k x y : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), k[i].eval env.toEnvironment = k[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x[i].eval env.toEnvironment = x[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), y[i].eval env.toEnvironment = y[i].eval env'.toEnvironment) :
    (pointIR k x y).eval env = (pointIR k x y).eval env' := by
  rw [eval_pointIR_value, eval_pointIR_value]
  simp only [pointValue, inputPoint, wordVal_congr k h1, wordVal_congr x h2, wordVal_congr y h3]

end Solution.BabyJubJubScalarMulGF2.Short

end
