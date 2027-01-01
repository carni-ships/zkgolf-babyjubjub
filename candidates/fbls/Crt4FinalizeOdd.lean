import Solution.BabyJubJubScalarMulFixedBaseBLS12381.WideDivide
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.ChunkCompare
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont

/-! Finalization circuit for the deferred-y Montgomery accumulator:
    after 20 steps (`step = 20`, `sign = +1`), uses the last chord directly for `v` and recovers
    Edwards `(x, y)` of `R` from `P = R + P4` with `0 ≤ x, y < q`. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4FinalizeOdd

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq Point OnCurve add a)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve


def finalV4Nat : ℕ := v4Nat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Witgen
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont

open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.ChunkCompare
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenNat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenBigNat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.IRLimbs
open Witgen

set_option exponentiation.threshold 1024

private theorem pow74_lt_p : 2 ^ 74 < scalarPrime := by decide
private theorem pow71_lt_p : 2 ^ 71 < scalarPrime := by decide

/-! Retain only the first field of a multi-output witness program. The
unused quotient limbs need no circuit cell. -/
def frontOut : {m : ℕ} → Witgen.VExpr Host m → Witgen.VExpr Host 1
  | m, .lit es => if h : 0 < m then .lit #v[es[0]] else .lit #v[.const 0]
  | _, .mapRange _ body => .mapRange 1 body
  | _, .envRange off => .envRange off
  | _, .bitsOf x => .bitsOf x
  | _, .append (m := m) a b => if m = 0 then frontOut b else frontOut a

theorem frontOut_eval (ctx : Witgen.Ctx Host) {m : ℕ} (o : Witgen.VExpr Host m) (h : 0 < m) :
    ((frontOut o).eval ctx)[0] = (o.eval ctx)[0] := by
  induction o with
  | lit es => simp [frontOut, h, Witgen.VExpr.eval]
  | mapRange n body => simp [frontOut, Witgen.VExpr.eval, Vector.getElem_mapRange]
  | envRange off => simp [frontOut, Witgen.VExpr.eval, Vector.getElem_mapRange]
  | bitsOf x => simp [frontOut, Witgen.VExpr.eval, Vector.getElem_mapRange]
  | @append m n a b ha hb =>
    by_cases hm : m = 0
    · simp only [frontOut, if_pos hm, Witgen.VExpr.eval]
      rw [Vector.getElem_append_right h (by omega : m ≤ 0)]
      simpa [hm] using hb (by omega)
    · simp only [frontOut, if_neg hm, Witgen.VExpr.eval]
      rw [Vector.getElem_append_left (by omega : 0 < m)]
      exact ha (by omega)

def frontIR {m : ℕ} (ir : Witgen.WitgenIR Host (m + 1)) (hir : IsIR ir) : Witgen.WitgenIR Host 1 :=
  match ir with
  | .ir steps out => .ir steps (frontOut out)
  | .native _ => False.elim hir

theorem frontIR_isIR {m : ℕ} (ir : Witgen.WitgenIR Host (m + 1)) (hir : IsIR ir) :
    IsIR (frontIR ir hir) := by
  cases ir with
  | ir steps out => exact isIR_ir _ _
  | native _ => exact False.elim hir

theorem frontIR_eval {m : ℕ} (ir : Witgen.WitgenIR Host (m + 1)) (hir : IsIR ir)
    (env : ProverEnvironment Host) :
    ((frontIR ir hir).eval env)[0] = (ir.eval env)[0] := by
  cases ir with
  | ir steps out => exact frontOut_eval _ _ (Nat.succ_pos _)
  | native _ => exact False.elim hir

theorem frontIR_congr {m : ℕ} (ir : Witgen.WitgenIR Host (m + 1)) (hir : IsIR ir)
    {env env' : ProverEnvironment Host} (h : ir.eval env = ir.eval env') :
    (frontIR ir hir).eval env = (frontIR ir hir).eval env' := by
  apply Vector.ext
  intro i hi
  obtain rfl : i = 0 := by omega
  rw [frontIR_eval, frontIR_eval, h]

attribute [irreducible] frontOut frontIR

/-! ### Fused final-y witness

The final `v = (y0 + S) mod q` is only used to derive `y = v4 * u / v`; no
constraint reads `v` directly. Computing `v` and `y` in one witness program
removes the separate `v` cell. -/

def crt4FinalYRaw (vy0 vs0u vs1u vsp vnum : ℕ) : ℕ :=
  let v := (crt4FinalVRaw vy0 vs0u vs1u vsp).1
  (crt4DivConstRaw finalV4Nat vnum v).1

def crt4FinalYProgram (y0P S0 S1 SP : Wire) (x : Fin 8 → Wire) : M Host (VExpr Host 1) := do
  let sU ← recoverSUProgram S0 S1 SP
  let tot ← addP (readBitsAt y0P 0 256) sU (uc 0)
  let totMod ← divmodP (constDigits q 8) tot 17 9 544
  let totPlus ← addP totMod.2 (constDigits q 8) (uc 0)
  let vRaw ← subP totPlus (constDigits shiftS516ModQ 8) (uc 0)
  let vMod ← divmodP (constDigits q 8) vRaw.1 9 9 288
  let numD ← recoverWideXProgram x
  let prod ← mulP (constDigits finalV4Nat 8) numD
  let numMod ← divmodP (constDigits q 8) prod 17 9 544
  let denD := resizeDigits vMod.2 8
  let denMod ← divmodP (constDigits q 8) denD 9 9 288
  let numL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits numMod.2 8))
  let denL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits denMod.2 8))
  let reso ← MontIR.quotientP numL8 denL8
  Pure.pure (.lit #v[limbF reso.toList 0 254])

def crt4FinalYValue (y0P S0 S1 SP : Wire) (x : Fin 8 → Wire) (env : ProverEnvironment Host) : Vector Host 1 :=
  let r := crt4FinalYRaw
    ((y0P.eval env.toEnvironment).val % 2 ^ 256)
    (((S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
    (((S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
    ((SP.eval env.toEnvironment).val % 2 ^ 256)
    (WitgenNat.lval (recoverWideXRawList (fun i => ((x i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96)))
  #v[((r % 2 ^ 254 : ℕ) : Host)]

private theorem qLimbs_bounded_ofNat (a b : ℕ) :
    (MontFermat.quotientLimbs (MontIR.limbsOfDigits (ofNat a 8))
      (MontIR.limbsOfDigits (ofNat b 8))).Bounded :=
  (MontFermat.quotientLimbs_spec _ _
    (MontIR.limbsOfDigits_spec (bounded_ofNat a 8) (length_ofNat a 8)).1
    (MontIR.limbsOfDigits_spec (bounded_ofNat b 8) (length_ofNat b 8)).1).1

theorem computesV_crt4FinalYProgram (y0P S0 S1 SP : Wire) (x : Fin 8 → Wire) :
    ComputesV #[] (crt4FinalYProgram y0P S0 S1 SP x)
      (crt4FinalYValue y0P S0 S1 SP x) := by
  refine Computes.bind (computesBig_recoverSUProgram S0 S1 SP) ?_
  intro S1' sU _ hsU
  refine Computes.bind (computesBig_addP _ _ _ (evalsBig_readBitsAt_F y0P 0 256) hsU
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S2 tot _ htot
  refine Computes.bind (computesPair_divmodP (constDigits q 8) tot 17 9 544
    (evalsBig_constDigits q 8) htot) ?_
  intro S3 totMod h3_pre htotMod
  refine Computes.bind (computesBig_addP _ _ _ htotMod.2 (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S4 totPlus h4_pre htotPlus
  refine Computes.bind (computesBigU_subP _ _ _ htotPlus (evalsBig_constDigits shiftS516ModQ 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S5 vRaw h5_pre hvRaw
  refine Computes.bind (computesPair_divmodP (constDigits q 8) vRaw.1 9 9 288
    (evalsBig_constDigits q 8) hvRaw.1) ?_
  intro S6 vMod h6_pre hvMod
  refine Computes.bind (computesBig_recoverWideXProgram x) ?_
  intro S6x numD h6x hnumD
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits finalV4Nat 8) hnumD) ?_
  intro S7 prod h7_pre hprod
  refine Computes.bind (computesPair_divmodP (constDigits q 8) prod 17 9 544
    (evalsBig_constDigits q 8) hprod) ?_
  intro S8 numMod h8_pre hnumMod
  have hdenD6 := evalsBig_resizeDigits hvMod.2 8
  refine Computes.bind (computesPair_divmodP (constDigits q 8) (resizeDigits vMod.2 8) 9 9 288
    (evalsBig_constDigits q 8) (hdenD6.mono (h6x.trans (h7_pre.trans h8_pre)))) ?_
  intro S9 denMod h9_pre hdenMod
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hnumMod.2.mono h9_pre) 8)
      (length_resizeDigits _ 8))) ?_
  intro S10 numL8 h10_pre hnumL8
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hdenMod.2.mono h10_pre) 8)
      (length_resizeDigits _ 8))) ?_
  intro S11 denL8 h11_pre hdenL8
  refine Computes.bind (MontIR.computesL8_quotientP (hnumL8.mono h11_pre) hdenL8) ?_
  intro S12 reso h12_pre hreso
  have hresBig := MontIR.evalsBig_toList hreso (fun env => qLimbs_bounded_ofNat _ _)
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hi1 : i = 0 := by omega
  subst hi1
  refine (evalsF_limbF hresBig 0 254).congr fun env => ?_
  unfold crt4FinalYValue crt4FinalYRaw crt4FinalVRaw crt4DivConstRaw
  have hnc : numChunks (0 + 256) = 8 := rfl
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.div_one, hnc]

def crt4FinalYIR (y0P S0 S1 SP : Wire) (x : Fin 8 → Wire) : Witgen.WitgenIR Host 1 :=
  sealIR (crt4FinalYProgram y0P S0 S1 SP x)

theorem crt4FinalYIR_eq (y0P S0 S1 SP : Wire) (x : Fin 8 → Wire) :
    crt4FinalYIR y0P S0 S1 SP x = (crt4FinalYProgram y0P S0 S1 SP x).toIR :=
  sealIR_eq _

theorem isIR_crt4FinalYIR (y0P S0 S1 SP : Wire) (x : Fin 8 → Wire) :
    Challenge.WitgenIR.IsIR (crt4FinalYIR y0P S0 S1 SP x) := isIR_sealIR _

theorem eval_crt4FinalYIR (y0P S0 S1 SP : Wire) (x : Fin 8 → Wire) (env : ProverEnvironment Host) :
    (crt4FinalYIR y0P S0 S1 SP x).eval env =
      crt4FinalYValue y0P S0 S1 SP x env :=
  eval_ir_of_eq_toIR (crt4FinalYIR_eq y0P S0 S1 SP x)
    (computesV_crt4FinalYProgram y0P S0 S1 SP x) env

theorem eval_crt4FinalYIR_congr (y0P S0 S1 SP : Wire) (x : Fin 8 → Wire) {env env' : ProverEnvironment Host}
    (h1 : y0P.eval env.toEnvironment = y0P.eval env'.toEnvironment)
    (h2 : S0.eval env.toEnvironment = S0.eval env'.toEnvironment)
    (h3 : S1.eval env.toEnvironment = S1.eval env'.toEnvironment)
    (h4 : SP.eval env.toEnvironment = SP.eval env'.toEnvironment)
    (h5 : ∀ i, (x i).eval env.toEnvironment = (x i).eval env'.toEnvironment) :
    (crt4FinalYIR y0P S0 S1 SP x).eval env =
      (crt4FinalYIR y0P S0 S1 SP x).eval env' := by
  rw [eval_crt4FinalYIR, eval_crt4FinalYIR]
  unfold crt4FinalYValue
  have hfn : (fun i => ((x i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96) =
      (fun i => ((x i + constWire (2 ^ 72)).eval env'.toEnvironment).val % 2 ^ 96) := by
    funext i; simp only [Expression.eval, constWire, h5 i]
  have hr : crt4FinalYRaw ((y0P.eval env.toEnvironment).val % 2 ^ 256)
      (((S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
      (((S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
      ((SP.eval env.toEnvironment).val % 2 ^ 256)
      (WitgenNat.lval (recoverWideXRawList (fun i => ((x i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96))) =
      crt4FinalYRaw ((y0P.eval env'.toEnvironment).val % 2 ^ 256)
      (((S0 + constWire (2 ^ 246)).eval env'.toEnvironment).val % 2 ^ 256)
      (((S1 + constWire (2 ^ 246)).eval env'.toEnvironment).val % 2 ^ 256)
      ((SP.eval env'.toEnvironment).val % 2 ^ 256)
      (WitgenNat.lval (recoverWideXRawList (fun i => ((x i + constWire (2 ^ 72)).eval env'.toEnvironment).val % 2 ^ 96))) := by
    rw [hfn]; simp only [Expression.eval, constWire, h1, h2, h3, h4]
  exact congrArg (fun r => #v[((r % 2 ^ 254 : ℕ) : Host)]) hr

attribute [irreducible] crt4FinalYRaw crt4FinalYProgram crt4FinalYIR


def crt4FinalXProgram (c_num : ℕ) (x : Fin 8 → Wire) : M Host (VExpr Host 1) := do
  let uD ← recoverWideXProgram x
  let uPlus ← addP uD (constDigits (q + 1) 8) (uc 0)
  let uQ ← addP uD (constDigits q 8) (uc 0)
  let uM1 ← subP uQ (constDigits 1 8) (uc 0)
  let prod ← mulP (constDigits c_num 8) uM1.1
  let numMod ← divmodP (constDigits q 8) prod 17 9 544
  let denMod ← divmodP (constDigits q 8) uPlus 10 9 320
  let numL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits numMod.2 8))
  let denL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits denMod.2 8))
  let reso ← MontIR.quotientP numL8 denL8
  Pure.pure (.lit #v[limbF reso.toList 0 254])

def crt4FinalXValue (c_num : ℕ) (x : Fin 8 → Wire) (env : ProverEnvironment Host) : Vector Host 1 :=
  let vx := WitgenNat.lval (recoverWideXRawList (fun i => ((x i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96))
  let r := crt4DivConstRaw c_num ((vx + q - 1) % q) ((vx + 1) % q)
  #v[((r.1 % 2 ^ 254 : ℕ) : Host)]

def crt4FinalXIR (c_num : ℕ) (x : Fin 8 → Wire) : Witgen.WitgenIR Host 1 :=
  sealIR (crt4FinalXProgram c_num x)

theorem crt4FinalXIR_eq (c_num : ℕ) (x : Fin 8 → Wire) :
    crt4FinalXIR c_num x = (crt4FinalXProgram c_num x).toIR := sealIR_eq _

theorem isIR_crt4FinalXIR (c_num : ℕ) (x : Fin 8 → Wire) :
    Challenge.WitgenIR.IsIR (crt4FinalXIR c_num x) := isIR_sealIR _

theorem computesV_crt4FinalXProgram (c_num : ℕ) (x : Fin 8 → Wire) :
    ComputesV #[] (crt4FinalXProgram c_num x) (crt4FinalXValue c_num x) := by
  unfold crt4FinalXProgram
  refine Computes.bind (computesBig_recoverWideXProgram x) ?_; intro S1 uD h1 huD
  refine Computes.bind (computesBig_addP _ _ _ huD (evalsBig_constDigits (q + 1) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_; intro S2 uPlus h2 huPlus
  refine Computes.bind (computesBig_addP _ _ _ (huD.mono h2) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_; intro S3 uQ h3 huQ
  refine Computes.bind (computesBigU_subP _ _ _ huQ (evalsBig_constDigits 1 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_; intro S4 uM1 h4 huM1
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits c_num 8) huM1.1) ?_; intro S5 prod h5 hprod
  refine Computes.bind (computesPair_divmodP (constDigits q 8) prod 17 9 544
    (evalsBig_constDigits q 8) hprod) ?_; intro S6 numMod h6 hnumMod
  refine Computes.bind (computesPair_divmodP (constDigits q 8) (huPlus.mono (h3.trans (h4.trans (h5.trans h6)))) 10 9 320
    (evalsBig_constDigits q 8) (huPlus.mono (h3.trans (h4.trans (h5.trans h6))))) ?_; intro S7 denMod h7 hdenMod
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hnumMod.2.mono h7) 8) (length_resizeDigits _ 8))) ?_; intro S8 numL8 h8 hnumL8
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hdenMod.2.mono h8) 8) (length_resizeDigits _ 8))) ?_; intro S9 denL8 h9 hdenL8
  refine Computes.bind (MontIR.computesL8_quotientP (hnumL8.mono h9) hdenL8) ?_; intro S10 reso h10 hreso
  have hresBig := MontIR.evalsBig_toList hreso (fun env => qLimbs_bounded_ofNat _ _)
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hi1 : i = 0 := by omega
  subst hi1
  refine (evalsF_limbF hresBig 0 254).congr fun env => ?_
  unfold crt4FinalXValue crt4DivConstRaw
  simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.div_one]

theorem eval_crt4FinalXIR (c_num : ℕ) (x : Fin 8 → Wire) (env : ProverEnvironment Host) :
    (crt4FinalXIR c_num x).eval env = crt4FinalXValue c_num x env :=
  eval_ir_of_eq_toIR (crt4FinalXIR_eq c_num x) (computesV_crt4FinalXProgram c_num x) env

theorem eval_crt4FinalXIR_congr (c_num : ℕ) (x : Fin 8 → Wire)
    {env env' : ProverEnvironment Host}
    (hx : ∀ i, (x i).eval env.toEnvironment = (x i).eval env'.toEnvironment) :
    (crt4FinalXIR c_num x).eval env = (crt4FinalXIR c_num x).eval env' := by
  rw [eval_crt4FinalXIR, eval_crt4FinalXIR]
  unfold crt4FinalXValue
  have hfn : (fun i => ((x i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96) =
      (fun i => ((x i + constWire (2 ^ 72)).eval env'.toEnvironment).val % 2 ^ 96) := by
    funext i; simp only [Expression.eval, constWire, hx i]
  rw [hfn]

/-- Finalize Montgomery accumulator after 20 steps (`step = 20`, `sign = +1`):
    recovers Edwards `(x, y)` of `R` from `P = R + P4` with `0 ≤ x, y < q`.
    Cost: `⟨1006, 1012⟩`. -/
def montFinalize (acc : WideAcc) (tube : Last.Twelve) : Circuit Host (Wire × Wire) := do
  -- 1. Compute x_final = (-x4) * (u - 1) / (u + 1) mod q
  let xW ← witnessIR (fields 1) (crt4FinalXIR negX4Nat acc.x)
  let xPair ← unpack4_16 xW[0]
  let xF := xPair.1
  wideDiv negX4Nat xPair.2 acc.x acc.x (lit4 1) xF
  canonical xPair.2.2
  -- 2. Compute y_final = v4 * u / v mod q, with v = (y0 + S) mod q fused in
  let yW ← witnessIR (fields 1) (crt4FinalYIR (pack2 acc.y0) acc.S0 acc.S1 acc.SP acc.x)
  let yPair ← unpack4_16 yW[0]
  let yF := yPair.1
  Last.finalDiv finalV4Nat yPair.2 tube acc.x
  canonical yPair.2.2
  return (pack4 xF, pack4 yF)

instance montFinalizeCost (acc : WideAcc) (tube : Last.Twelve) : Cost.HasCost (montFinalize acc tube) ⟨1006, 1012⟩ := by
  constructor
  unfold montFinalize; dsimp only
  refine CostIs.bind (K₁ := ⟨1, 0⟩) (K₂ := ⟨1005, 1012⟩) Cost.HasCost.count fun xW => ?_
  refine CostIs.bind (K₁ := ⟨253, 254⟩) (K₂ := ⟨752, 758⟩) Cost.HasCost.count fun xPair => ?_
  refine CostIs.bind (K₁ := ⟨180, 182⟩) (K₂ := ⟨572, 576⟩) Cost.HasCost.count fun _ => ?_
  refine CostIs.bind (K₁ := ⟨30, 31⟩) (K₂ := ⟨542, 545⟩) Cost.HasCost.count fun _ => ?_
  refine CostIs.bind (K₁ := ⟨1, 0⟩) (K₂ := ⟨541, 545⟩) Cost.HasCost.count fun yW => ?_
  refine CostIs.bind (K₁ := ⟨253, 254⟩) (K₂ := ⟨288, 291⟩) Cost.HasCost.count fun yPair => ?_
  refine CostIs.bind (K₁ := ⟨258, 260⟩) (K₂ := ⟨30, 31⟩) Cost.HasCost.count fun _ => ?_
  refine CostIs.bind (K₁ := ⟨30, 31⟩) (K₂ := ⟨0, 0⟩) Cost.HasCost.count fun _ => ?_
  exact CostIs.pure _

instance montFinalizeMeta (acc : WideAcc) (tube : Last.Twelve) : Metadata.Facts (montFinalize acc tube) := by
  unfold montFinalize; dsimp only
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  infer_instance

/-! ### Local Helpers -/

private theorem witnessIR1_checked' {aff : Prop} (ir : Witgen.WitgenIR Host 1) (h : Challenge.WitgenIR.IsIR ir) :
    Shape.Checked aff (witnessIR (fields 1) ir) (fun w => Affine w[0]) :=
  ⟨fun _ => IsR1CSCirc.witnessIR (fields 1) ir, UsesIRCirc.witnessIR (fields 1) ir h,
   fun n _ => Affine.var ⟨n⟩⟩

private theorem witnessIR1_safe' {n : Nat} (ir : Witgen.WitgenIR Host 1)
    (hcongr : ∀ k, n ≤ k → ∀ e e' : ProverEnvironment Host, e.AgreesBelow k e' → ir.eval e = ir.eval e') :
    Access.Safe n (witnessIR (fields 1) ir) (fun k w => Access.Reads k w[0]) := by
  intro k hk
  constructor
  · intro e e'; exact ⟨hcongr k hk e e', trivial⟩
  · intro e e' he
    change Expression.eval e.toEnvironment (var ⟨k⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨k⟩ : Wire)
    apply he; change k < k + 1; omega

private theorem witnessIR1_sound' (env : Environment Host) (ir : Witgen.WitgenIR Host 1) :
    soundJudge env (witnessIR (fields 1) ir) (fun _ => True) := by
  intro n _; trivial

private theorem witnessIR1_complete' (env : ProverEnvironment Host) (ir : Witgen.WitgenIR Host 1) :
    completeJudge env (witnessIR (fields 1) ir)
      (fun v => ∀ i : Fin 1, (v[i]).eval env.toEnvironment = (ir.eval env)[i]) := by
  intro n h; simp only [circuit_norm] at h ⊢; exact h

/-! ### Shape & Access Safety -/

theorem montFinalize_checked {aff : Prop} (acc : WideAcc) (tube : Last.Twelve) (hx : aff → ∀ i, Affine (acc.x i)) (ht : aff → ∀ i, Affine (tube i)) :
    Shape.Checked aff (montFinalize acc tube) (fun out => Affine out.1 ∧ Affine out.2) := by
  unfold montFinalize; dsimp only
  apply Shape.Checked.bind (witnessIR1_checked' _ (frontIR_isIR _ (isIR_crt4DivConstIR _ _ _)))
  intro xW hxW
  apply Shape.Checked.bind (unpack4_16_checked xW[0] (fun h => hxW h))
  intro xPair hxPair
  let xF := xPair.1
  have hxF : aff → Limb4Affine xF := fun h => (hxPair h).1
  apply Shape.Checked.bind (wideDiv_checked negX4Nat (fun h => (hxPair h).2)
    hx hx (fun _ => lit4_affine 1) hxF)
  intro _ _
  apply Shape.Checked.bind (canonical_checked xPair.2.2 (fun h => (hxPair h).2.2))
  intro _ _
  apply Shape.Checked.bind (witnessIR1_checked' _ (isIR_crt4FinalYIR _ _ _ _ _))
  intro yW hyW
  apply Shape.Checked.bind (unpack4_16_checked yW[0] (fun h => hyW h))
  intro yPair hyPair
  let yF := yPair.1
  have hyF : aff → Limb4Affine yF := fun h => (hyPair h).1
  apply Shape.Checked.bind (Last.finalDiv_checked finalV4Nat (fun h => (hyPair h).2) ht hx)
  intro _ _
  apply Shape.Checked.bind (canonical_checked yPair.2.2 (fun h => (hyPair h).2.2))
  intro _ _
  apply Shape.Checked.pure
  intro h
  exact ⟨pack4_affine xF (hxF h), pack4_affine yF (hyF h)⟩

theorem montFinalize_safe {n : Nat} {acc : WideAcc} {tube : Last.Twelve} (hacc : WideAccReads n acc) (ht : ∀ i, Access.Reads n (tube i)) :
    Access.Safe n (montFinalize acc tube) (fun k out => Access.Reads k out.1 ∧ Access.Reads k out.2) := by
  unfold montFinalize; dsimp only
  apply Access.Safe.bind (witnessIR1_safe' _ fun k hk e e' he =>
    frontIR_congr _ _ (eval_crt4DivConstIR_congr negX4Nat _ _
      (Access.readsLater (Access.minus hacc.1.2 (Access.constReads n 1)) hk e e' he)
      (Access.readsLater (Access.plus hacc.1.2 (Access.constReads n 1)) hk e e' he)))
  intro k6 hk6 xW hxW
  apply Access.Safe.bind (unpack4_16_safe hxW)
  intro k7 hk7 xPair hxPair
  let xF := xPair.1
  have hxF := hxPair.1
  have hx7 := (WideAccReads_later hacc (by omega : n ≤ k7)).1
  apply Access.Safe.bind (wideDiv_safe negX4Nat hxPair.2 hx7 hx7 (lit4_reads _ 1) hxF)
  intro k11 hk11 _ _
  apply Access.Safe.bind (canonical_safe (LamReads_later hxPair.2 (by omega : k7 ≤ k11)).2)
  intro k12 hk12 _ _
  have hacc12 := WideAccReads_later hacc (by omega : n ≤ k12)
  apply Access.Safe.bind (witnessIR1_safe' _ fun k hk e e' he =>
    eval_crt4FinalYIR_congr (pack2 acc.y0) acc.S0 acc.S1 acc.SP acc.x
      (Access.readsLater (pack2_reads hacc12.2.1) hk e e' he)
      (Access.readsLater hacc12.2.2.1 hk e e' he)
      (Access.readsLater hacc12.2.2.2.1 hk e e' he)
      (Access.readsLater hacc12.2.2.2.2 hk e e' he)
      (fun i => Access.readsLater (hacc12.1 i) hk e e' he))
  intro k13 hk13 yW hyW
  apply Access.Safe.bind (unpack4_16_safe hyW)
  intro k14 hk14 yPair hyPair
  let yF := yPair.1
  have hyF := hyPair.1
  have hx14 := (WideAccReads_later hacc (by omega : n ≤ k14)).1
  apply Access.Safe.bind (Last.finalDiv_safe finalV4Nat hyPair.2 (fun i => Access.readsLater (ht i) (by omega)) hx14)
  intro k18 hk18 _ _
  apply Access.Safe.bind (canonical_safe (LamReads_later hyPair.2 (by omega : k14 ≤ k18)).2)
  intro k19 hk19 _ _
  apply Access.Safe.pure
  intro k hk
  exact ⟨pack4_reads (Limb4Reads_later hxF (by omega : k7 ≤ k)),
         pack4_reads (Limb4Reads_later hyF (by omega : k14 ≤ k))⟩

/-! ### Arithmetic Bound Helpers -/

private theorem negX4Nat_lt_q : negX4Nat < q := by unfold negX4Nat x4Nat q; decide
private theorem finalV4Nat_lt_q : finalV4Nat < q := by unfold finalV4Nat q; decide

private theorem negX4Nat_fq : (negX4Nat : Fq) = -x4 := by
  unfold negX4Nat x4 x4Nat q; decide

private theorem finalV4Nat_fq : (finalV4Nat : Fq) = v4 := by
  rfl

private theorem shift259_mod_B4 :
    (2 ^ 264 : ℤ) ∣ (2 ^ 259 : ℤ) * (q : ℤ) - (2 ^ 132 : ℤ) * (2 ^ 127 : ℤ) := by
  have hd : (32 : ℤ) ∣ ((q : ℤ) - 1) := by decide
  obtain ⟨m, hm⟩ := hd
  refine ⟨m, ?_⟩
  have h1 : (2 ^ 259 : ℤ) * 32 = 2 ^ 264 := by norm_num
  have h2 : (2 ^ 132 : ℤ) * 2 ^ 127 = 2 ^ 259 := by norm_num
  nlinarith

private theorem shift255_mod_B4 :
    (2 ^ 264 : ℤ) ∣ (2 ^ 255 : ℤ) * (q : ℤ) - (2 ^ 132 : ℤ) * (2 ^ 123 : ℤ) := by
  have hd : (512 : ℤ) ∣ ((q : ℤ) - 1) := by decide
  obtain ⟨m, hm⟩ := hd
  refine ⟨m, ?_⟩
  have h1 : (2 ^ 255 : ℤ) * 512 = 2 ^ 264 := by norm_num
  have h2 : (2 ^ 132 : ℤ) * 2 ^ 123 = 2 ^ 255 := by norm_num
  nlinarith

private theorem mul4Ch0Z_comm (a0 a1 b0 b1 : ℤ) :
    mul4Ch0Z a0 a1 b0 b1 = mul4Ch0Z b0 b1 a0 a1 := by unfold mul4Ch0Z; ring

private theorem mul4Ch1Z_comm (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ) :
    mul4Ch1Z a0 a1 a2 a3 b0 b1 b2 b3 = mul4Ch1Z b0 b1 b2 b3 a0 a1 a2 a3 := by unfold mul4Ch1Z; ring

private theorem mul4Ch0Z_abs_lt_3 {a0 a1 b0 b1 : ℤ}
    (ha0 : 0 ≤ a0 ∧ a0 < 2 ^ 66) (ha1 : 0 ≤ a1 ∧ a1 < 2 ^ 66)
    (hb0 : |b0| ≤ 2 ^ 66) (hb1 : |b1| < 2 ^ 66) :
    |mul4Ch0Z a0 a1 b0 b1| < 3 * 2 ^ 198 := by
  unfold mul4Ch0Z
  have h0 : |a0 * b0| ≤ 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha0.1]
    have := mul_le_mul (le_of_lt ha0.2) hb0 (abs_nonneg _) (by positivity)
    linarith [show (2 ^ 66 : ℤ) * 2 ^ 66 = 2 ^ 132 by norm_num]
  have h1 : |a0 * b1| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha0.1]
    have := mul_lt_mul'' ha0.2 hb1 ha0.1 (abs_nonneg _)
    linarith [show (2 ^ 66 : ℤ) * 2 ^ 66 = 2 ^ 132 by norm_num]
  have h2 : |a1 * b0| ≤ 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha1.1]
    have := mul_le_mul (le_of_lt ha1.2) hb0 (abs_nonneg _) (by positivity)
    linarith [show (2 ^ 66 : ℤ) * 2 ^ 66 = 2 ^ 132 by norm_num]
  have htri1 := abs_add_le (a0 * b0) (2 ^ 66 * (a0 * b1 + a1 * b0))
  have htri2 := abs_add_le (a0 * b1) (a1 * b0)
  have hmul_abs : |2 ^ 66 * (a0 * b1 + a1 * b0)| = 2 ^ 66 * |a0 * b1 + a1 * b0| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ 66)]
  have h198 : (2 ^ 66 : ℤ) * (2 * 2 ^ 132) = 2 * 2 ^ 198 := by norm_num
  have h132_lt : (2 ^ 132 : ℤ) < 2 ^ 198 := by norm_num
  nlinarith

private theorem mul4Ch1Z_abs_lt_3 {a0 a1 a2 a3 b0 b1 b2 b3 : ℤ}
    (ha0 : 0 ≤ a0 ∧ a0 < 2 ^ 66) (ha1 : 0 ≤ a1 ∧ a1 < 2 ^ 66)
    (ha2 : 0 ≤ a2 ∧ a2 < 2 ^ 66) (ha3 : 0 ≤ a3 ∧ a3 < 2 ^ 62)
    (hb0 : |b0| ≤ 2 ^ 66) (hb1 : |b1| < 2 ^ 66)
    (hb2 : |b2| < 2 ^ 66) (hb3 : |b3| < 2 ^ 56) :
    |mul4Ch1Z a0 a1 a2 a3 b0 b1 b2 b3| < 3 * 2 ^ 198 := by
  unfold mul4Ch1Z
  have t1 : |a0 * b2| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha0.1]
    have := mul_lt_mul'' ha0.2 hb2 ha0.1 (abs_nonneg _)
    linarith [show (2 ^ 66 : ℤ) * 2 ^ 66 = 2 ^ 132 by norm_num]
  have t2 : |a1 * b1| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha1.1]
    have := mul_lt_mul'' ha1.2 hb1 ha1.1 (abs_nonneg _)
    linarith [show (2 ^ 66 : ℤ) * 2 ^ 66 = 2 ^ 132 by norm_num]
  have t3 : |a2 * b0| ≤ 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha2.1]
    have := mul_le_mul (le_of_lt ha2.2) hb0 (abs_nonneg _) (by positivity)
    linarith [show (2 ^ 66 : ℤ) * 2 ^ 66 = 2 ^ 132 by norm_num]
  have t4 : |a0 * b3| < 2 ^ 122 := by
    rw [abs_mul, abs_of_nonneg ha0.1]
    have := mul_lt_mul'' ha0.2 hb3 ha0.1 (abs_nonneg _)
    linarith [show (2 ^ 66 : ℤ) * 2 ^ 56 = 2 ^ 122 by norm_num]
  have t5 : |a1 * b2| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha1.1]
    have := mul_lt_mul'' ha1.2 hb2 ha1.1 (abs_nonneg _)
    linarith [show (2 ^ 66 : ℤ) * 2 ^ 66 = 2 ^ 132 by norm_num]
  have t6 : |a2 * b1| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha2.1]
    have := mul_lt_mul'' ha2.2 hb1 ha2.1 (abs_nonneg _)
    linarith [show (2 ^ 66 : ℤ) * 2 ^ 66 = 2 ^ 132 by norm_num]
  have t7 : |a3 * b0| ≤ 2 ^ 128 := by
    rw [abs_mul, abs_of_nonneg ha3.1]
    have := mul_le_mul (le_of_lt ha3.2) hb0 (abs_nonneg _) (by positivity)
    linarith [show (2 ^ 62 : ℤ) * 2 ^ 66 = 2 ^ 128 by norm_num]
  have hlo : |a0 * b2 + a1 * b1 + a2 * b0| < 3 * 2 ^ 132 := by
    have := abs_add_le (a0 * b2 + a1 * b1) (a2 * b0)
    have := abs_add_le (a0 * b2) (a1 * b1)
    linarith
  have hhi : |a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0| < 2 ^ 122 + 2 * 2 ^ 132 + 2 ^ 128 := by
    have := abs_add_le (a0 * b3 + a1 * b2 + a2 * b1) (a3 * b0)
    have := abs_add_le (a0 * b3 + a1 * b2) (a2 * b1)
    have := abs_add_le (a0 * b3) (a1 * b2)
    linarith
  have htri := abs_add_le (a0 * b2 + a1 * b1 + a2 * b0) (2 ^ 66 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0))
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ 66)] at htri
  have hnum : (3 : ℤ) * 2 ^ 132 + 2 ^ 66 * (2 ^ 122 + 2 * 2 ^ 132 + 2 ^ 128) < 3 * 2 ^ 198 := by norm_num
  nlinarith

private theorem constMul4Ch0Z_abs_lt_3 {c : ℕ} (_hc : c < 2 ^ 254) {b0 b1 : ℤ}
    (hb0 : |b0| ≤ 2 ^ 66) (hb1 : |b1| < 2 ^ 66) :
    |mul4Ch0Z (c % 2 ^ 66 : ℕ) (c / 2 ^ 66 % 2 ^ 66 : ℕ) b0 b1| < 3 * 2 ^ 198 := by
  have hc0 : (0 : ℤ) ≤ (c % 2 ^ 66 : ℕ) ∧ ((c % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt c (by positivity)⟩
  have hc1 : (0 : ℤ) ≤ (c / 2 ^ 66 % 2 ^ 66 : ℕ) ∧ ((c / 2 ^ 66 % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt (c / 2 ^ 66) (by positivity)⟩
  exact mul4Ch0Z_abs_lt_3 hc0 hc1 hb0 hb1

private theorem constMul4Ch1Z_abs_lt_3_wide {c : ℕ} (hc : c < 2 ^ 254) {b0 b1 b2 b3 : ℤ}
    (hb0 : 0 ≤ b0 ∧ b0 < 2 ^ 66) (hb1 : 0 ≤ b1 ∧ b1 < 2 ^ 66)
    (hb2 : 0 ≤ b2 ∧ b2 < 2 ^ 66) (hb3 : 0 ≤ b3 ∧ b3 < 2 ^ 62) :
    |mul4Ch1Z (c % 2 ^ 66 : ℕ) (c / 2 ^ 66 % 2 ^ 66 : ℕ)
      (c / 2 ^ 132 % 2 ^ 66 : ℕ) (c / 2 ^ 198 % 2 ^ 66 : ℕ) b0 b1 b2 b3| < 3 * 2 ^ 198 := by
  have hcomm : mul4Ch1Z (c % 2 ^ 66 : ℕ) (c / 2 ^ 66 % 2 ^ 66 : ℕ)
      (c / 2 ^ 132 % 2 ^ 66 : ℕ) (c / 2 ^ 198 % 2 ^ 66 : ℕ) b0 b1 b2 b3 =
      mul4Ch1Z b0 b1 b2 b3 (c % 2 ^ 66 : ℕ) (c / 2 ^ 66 % 2 ^ 66 : ℕ)
      (c / 2 ^ 132 % 2 ^ 66 : ℕ) (c / 2 ^ 198 % 2 ^ 66 : ℕ) := by unfold mul4Ch1Z; ring
  rw [hcomm]
  have hc0 : |((c % 2 ^ 66 : ℕ) : ℤ)| ≤ 2 ^ 66 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact le_of_lt (by exact_mod_cast Nat.mod_lt c (by positivity))
  have hc1 : |((c / 2 ^ 66 % 2 ^ 66 : ℕ) : ℤ)| < 2 ^ 66 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.mod_lt (c / 2 ^ 66) (by positivity)
  have hc2 : |((c / 2 ^ 132 % 2 ^ 66 : ℕ) : ℤ)| < 2 ^ 66 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.mod_lt (c / 2 ^ 132) (by positivity)
  have hc3 : |((c / 2 ^ 198 % 2 ^ 66 : ℕ) : ℤ)| < 2 ^ 56 := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hlt : c / 2 ^ 198 < 2 ^ 56 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hc
    rw [Nat.mod_eq_of_lt (lt_trans hlt (by norm_num))]; exact_mod_cast hlt
  exact mul4Ch1Z_abs_lt_3 hb0 hb1 hb2 hb3 hc0 hc1 hc2 hc3

private theorem constMul4Ch1Z_abs_lt_3_signed {c : ℕ} (hc : c < 2 ^ 254) {b0 b1 b2 b3 : ℤ}
    (hb0 : |b0| ≤ 2 ^ 66) (hb1 : |b1| < 2 ^ 66) (hb2 : |b2| < 2 ^ 66) (hb3 : |b3| < 2 ^ 56) :
    |mul4Ch1Z (c % 2 ^ 66 : ℕ) (c / 2 ^ 66 % 2 ^ 66 : ℕ)
      (c / 2 ^ 132 % 2 ^ 66 : ℕ) (c / 2 ^ 198 % 2 ^ 66 : ℕ) b0 b1 b2 b3| < 3 * 2 ^ 198 := by
  have hc0 : (0 : ℤ) ≤ (c % 2 ^ 66 : ℕ) ∧ ((c % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt c (by positivity)⟩
  have hc1 : (0 : ℤ) ≤ (c / 2 ^ 66 % 2 ^ 66 : ℕ) ∧ ((c / 2 ^ 66 % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt (c / 2 ^ 66) (by positivity)⟩
  have hc2 : (0 : ℤ) ≤ (c / 2 ^ 132 % 2 ^ 66 : ℕ) ∧ ((c / 2 ^ 132 % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt (c / 2 ^ 132) (by positivity)⟩
  have hc3 : (0 : ℤ) ≤ (c / 2 ^ 198 % 2 ^ 66 : ℕ) ∧ ((c / 2 ^ 198 % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 62 := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hlt56 : c / 2 ^ 198 < 2 ^ 56 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa using hc
    rw [Nat.mod_eq_of_lt (lt_trans hlt56 (by norm_num))]
    have hlt : ((c / 2 ^ 198 : ℕ) : ℤ) < 2 ^ 56 := by exact_mod_cast hlt56
    linarith [show (2 ^ 56 : ℤ) < 2 ^ 62 by norm_num]
  exact mul4Ch1Z_abs_lt_3 hc0 hc1 hc2 hc3 hb0 hb1 hb2 hb3

private theorem DV_abs_lt {y0_nat vv vkv : ℕ} {S_int : ℤ}
    (hy0 : y0_nat < q) (hS : |S_int| ≤ 22 * 2 ^ 508)
    (hvv : vv < 2 ^ 254) (hkv : vkv < 2 ^ 260) :
    |(y0_nat : ℤ) + S_int - (vv : ℤ) - ((vkv : ℤ) - 2 ^ 259) * (q : ℤ)| <
      (2 ^ 264 : ℤ) * (scalarPrime : ℤ) := by
  have hq : (q : ℤ) < 2 ^ 254 := by decide
  have hk_b : |((vkv : ℤ) - 2 ^ 259) * (q : ℤ)| < 32 * 2 ^ 508 := by
    rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ q)]
    have hk_r : |(vkv : ℤ) - 2 ^ 259| ≤ 2 ^ 259 := by rw [abs_le]; constructor <;> omega
    have h1 : |(vkv : ℤ) - 2 ^ 259| * (q : ℤ) ≤ 2 ^ 259 * (q : ℤ) :=
      mul_le_mul_of_nonneg_right hk_r (by decide)
    have h2 : (2 ^ 259 : ℤ) * (q : ℤ) < 2 ^ 259 * 2 ^ 254 :=
      mul_lt_mul_of_pos_left hq (by positivity)
    linarith [show (2 ^ 259 : ℤ) * 2 ^ 254 = 32 * 2 ^ 508 by norm_num]
  have htri1 := abs_sub ((y0_nat : ℤ) + S_int - (vv : ℤ)) (((vkv : ℤ) - 2 ^ 259) * (q : ℤ))
  have htri2 := abs_sub ((y0_nat : ℤ) + S_int) (vv : ℤ)
  have htri3 := abs_add_le (y0_nat : ℤ) S_int
  have hvv_a : |(vv : ℤ)| = (vv : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
  have hy0_a : |(y0_nat : ℤ)| = (y0_nat : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
  have h518 : (2 ^ 254 : ℤ) + 22 * 2 ^ 508 + 2 ^ 254 + 32 * 2 ^ 508 < (2 ^ 264 : ℤ) * (scalarPrime : ℤ) := by
    have hp : (2 ^ 254 : ℤ) < scalarPrime := by decide
    have hmul : (2 ^ 264 : ℤ) * 2 ^ 254 < (2 ^ 264 : ℤ) * (scalarPrime : ℤ) :=
      mul_lt_mul_of_pos_left hp (by positivity)
    have hnum : (2 ^ 254 : ℤ) + 22 * 2 ^ 508 + 2 ^ 254 + 32 * 2 ^ 508 < (2 ^ 264 : ℤ) * 2 ^ 254 := by norm_num
    linarith
  linarith

private theorem DDiv_abs_lt {vr vx vk c : ℕ} {dnum dden : ℤ}
    (hr : vr < 2 ^ 254) (hx : vx < 2 ^ 254) (hk : vk < 2 ^ 260) (hc : c < q)
    (hdnum : |dnum| ≤ 1) (hdden : |dden| ≤ 1) :
    |(vr : ℤ) * ((vx : ℤ) + dden) - ((vk : ℤ) - 2 ^ 255) * (q : ℤ) - (c : ℤ) * ((vx : ℤ) + dnum)| <
      (2 ^ 264 : ℤ) * (scalarPrime : ℤ) := by
  have hq : (q : ℤ) < 2 ^ 254 := by decide
  have h1 : |(vr : ℤ) * ((vx : ℤ) + dden)| ≤ 2 ^ 254 * (2 ^ 254 + 1) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hxd : |(vx : ℤ) + dden| ≤ 2 ^ 254 + 1 := by
      have h := abs_add_le (vx : ℤ) dden
      have hvxa : |(vx : ℤ)| = (vx : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
      linarith
    exact mul_le_mul (by exact_mod_cast le_of_lt hr) hxd (abs_nonneg _) (by positivity)
  have h2' : |((vk : ℤ) - 2 ^ 255) * (q : ℤ)| < 64 * 2 ^ 508 := by
    rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ q)]
    have hk_r2 : |(vk : ℤ) - 2 ^ 255| < 2 ^ 260 := by rw [abs_lt]; constructor <;> omega
    have := mul_lt_mul'' hk_r2 hq (abs_nonneg _) (by decide)
    linarith [show (2 ^ 260 : ℤ) * 2 ^ 254 = 64 * 2 ^ 508 by norm_num]
  have h3 : |(c : ℤ) * ((vx : ℤ) + dnum)| ≤ 2 ^ 254 * (2 ^ 254 + 1) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hxn : |(vx : ℤ) + dnum| ≤ 2 ^ 254 + 1 := by
      have h := abs_add_le (vx : ℤ) dnum
      have hvxa : |(vx : ℤ)| = (vx : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
      linarith
    have hc254 : (c : ℤ) ≤ 2 ^ 254 := by
      have hcq : (c : ℤ) < (q : ℤ) := by exact_mod_cast hc
      linarith
    exact mul_le_mul hc254 hxn (abs_nonneg _) (by positivity)
  have htri1 := abs_sub ((vr : ℤ) * ((vx : ℤ) + dden) - ((vk : ℤ) - 2 ^ 255) * (q : ℤ)) ((c : ℤ) * ((vx : ℤ) + dnum))
  have htri2 := abs_sub ((vr : ℤ) * ((vx : ℤ) + dden)) (((vk : ℤ) - 2 ^ 255) * (q : ℤ))
  have h518 : (2 : ℤ) * (2 ^ 254 * (2 ^ 254 + 1)) + 64 * 2 ^ 508 < (2 ^ 264 : ℤ) * (scalarPrime : ℤ) := by
    have hp : (2 ^ 254 : ℤ) < scalarPrime := by decide
    have hmul : (2 ^ 264 : ℤ) * 2 ^ 254 < (2 ^ 264 : ℤ) * (scalarPrime : ℤ) :=
      mul_lt_mul_of_pos_left hp (by positivity)
    have hnum : (2 : ℤ) * (2 ^ 254 * (2 ^ 254 + 1)) + 64 * 2 ^ 508 < (2 ^ 264 : ℤ) * 2 ^ 254 := by norm_num
    linarith
  linarith

private theorem divConst_k_spec {c vnum vden : ℕ}
    (hc : c < q) (hnum : vnum < 2 ^ 254) (hden : vden < 2 ^ 254)
    (hden_ne : (vden : Fq) ≠ 0) :
    let res := (((c * vnum : ℕ) : Fq) * ((vden : Fq)⁻¹)).val
    let k : ℕ := (res * vden + 2 ^ 255 * q - c * vnum) / q
    ((k : ℤ) - 2 ^ 255) * (q : ℤ) = (res : ℤ) * (vden : ℤ) - (c : ℤ) * (vnum : ℤ) ∧
    k < 2 ^ 260 := by
  dsimp only
  set res := (((c * vnum : ℕ) : Fq) * ((vden : Fq)⁻¹)).val
  have hres_lt : res < q := ZMod.val_lt _
  have hq254 : q < 2 ^ 254 := by decide
  have hq253 : 2 ^ 253 < q := by decide
  have hle : c * vnum ≤ res * vden + 2 ^ 255 * q := by
    have h1 : c * vnum < 2 ^ 508 := by
      have := Nat.mul_lt_mul_of_lt_of_lt (lt_trans hc hq254) hnum
      rwa [← pow_add] at this
    have h2 : 2 ^ 508 < 2 ^ 255 * q := by
      have : 2 ^ 508 = 2 ^ 255 * 2 ^ 253 := by rw [← pow_add]
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hq253 (by positivity)
    omega
  have hdvd : q ∣ (res * vden + 2 ^ 255 * q - c * vnum) := by
    have hfq : ((res * vden + 2 ^ 255 * q - c * vnum : ℕ) : Fq) = 0 := by
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        ZMod.natCast_self, mul_zero, add_zero]
      have hres_fq : (res : Fq) = ((c * vnum : ℕ) : Fq) * ((vden : Fq)⁻¹) := ZMod.natCast_zmod_val _
      rw [hres_fq, inv_mul_cancel_right₀ hden_ne]; push_cast; ring
    exact (ZMod.natCast_eq_zero_iff _ _).mp hfq
  constructor
  · have hmul : ((res * vden + 2 ^ 255 * q - c * vnum) / q) * q = res * vden + 2 ^ 255 * q - c * vnum :=
      Nat.div_mul_cancel hdvd
    have hmul_z : (((res * vden + 2 ^ 255 * q - c * vnum) / q : ℕ) : ℤ) * (q : ℤ) =
        (res : ℤ) * (vden : ℤ) + 2 ^ 255 * (q : ℤ) - (c : ℤ) * (vnum : ℤ) := by
      have h1 : (((res * vden + 2 ^ 255 * q - c * vnum) / q : ℕ) : ℤ) * (q : ℤ) =
          ((res * vden + 2 ^ 255 * q - c * vnum : ℕ) : ℤ) := by exact_mod_cast hmul
      rw [Nat.cast_sub hle] at h1
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
      exact h1
    linarith
  · rw [Nat.div_lt_iff_lt_mul (by decide)]
    have hrv : res * vden < 2 ^ 508 := by
      have := Nat.mul_lt_mul_of_lt_of_lt (lt_trans hres_lt hq254) hden
      rwa [← pow_add] at this
    have h255_1 : 2 ^ 508 < 2 ^ 255 * q := by
      have : 2 ^ 508 = 2 ^ 255 * 2 ^ 253 := by rw [← pow_add]
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hq253 (by positivity)
    have h260 : 2 ^ 255 * q + 2 ^ 255 * q < 2 ^ 260 * q := by
      have : 2 ^ 255 + 2 ^ 255 < 2 ^ 260 := by norm_num
      have := Nat.mul_lt_mul_of_pos_right this (by decide : 0 < q)
      linarith
    omega

private theorem limb4_lt_254 {env : Environment Host} {x : Limb4} {v : ℕ} (hx : Limb4At env x v) :
    v < 2 ^ 254 := by
  have h0 := hx.1; have h1 := hx.2.1; have h2 := hx.2.2.1; have h3 := hx.2.2.2.1; have hs := hx.2.2.2.2; omega

private theorem limb4Wide_lt_260 {env : Environment Host} {x : Limb4} {v : ℕ} (hx : Limb4AtWide env x v) :
    v < 2 ^ 260 := by
  have h0 := hx.1; have h1 := hx.2.1; have h2 := hx.2.2.1; have h3 := hx.2.2.2.1; have hs := hx.2.2.2.2; omega

private theorem limb4At_unique {env : Environment Host} {l : Limb4} {v1 v2 : ℕ}
    (h1 : Limb4At env l v1) (h2 : Limb4At env l v2) : v1 = v2 := by
  have hp1 := pack4_eval_of_at env l v1 h1
  have hp2 := pack4_eval_of_at env l v2 h2
  have heq : (v1 : Host) = (v2 : Host) := hp1.symm.trans hp2
  have h1lt : v1 < scalarPrime := lt_trans (limb4_lt_254 h1) (by decide)
  have h2lt : v2 < scalarPrime := lt_trans (limb4_lt_254 h2) (by decide)
  have := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at this

/-! ### Soundness -/

set_option maxHeartbeats 800000 in
theorem montFinalize_sound_le (env : Environment Host) (acc : WideAcc) (tube : Last.Twelve)
    (steps : ℕ) (hsteps : steps ≤ 22) (heven : steps % 2 = 0)
    (R : Point) (hR : InSubgroupG R) (y0_nat : ℕ) (S_int S0_int S1_int : ℤ)
    (hacc : WideAccAt env acc steps (add R P4) y0_nat S_int S0_int S1_int)
    (ht : Last.TAt env tube (edToMont (add R P4)).v) :
    soundJudge env (montFinalize acc tube) (fun out =>
      out.1.eval env = (R.x.val : Host) ∧ out.2.eval env = (R.y.val : Host)) := by
  obtain ⟨hP_coset, hx, hy0_lt, hy0_at, hvP_eq,
          hS_bound', hS0_bound', hS1_bound', hS_mod, hS0_eval, hS1_eval, hSP_eval⟩ := hacc
  have hsteps_le : (steps : ℤ) ≤ 22 := by exact_mod_cast hsteps
  have hS_bound : |S_int| ≤ 22 * 2 ^ 508 :=
    le_trans hS_bound' (mul_le_mul_of_nonneg_right hsteps_le (by positivity))
  have hSum := sum_at hsteps hS0_eval hS1_eval hS0_bound' hS1_bound' hS_mod
  have hy0At := hy0_at
  obtain ⟨y0_lo, y0_hi, hy0_lo_b, hy0_hi_b, hy0_sum, hy0_1, hy0_2⟩ := hy0_at
  have hfin := final_ed_coords hR
  dsimp only at hfin
  obtain ⟨hu1_ne, hv_ne, hRx_rel, hRy_rel_pos⟩ := hfin
  have hvP_eq' : (((y0_nat : ℤ) + S_int : ℤ) : Fq) = (edToMont (add R P4)).v := by
    simpa [heven] using hvP_eq
  let vx := (edToMont (add R P4)).u.val
  have hx_eq : (vx : Fq) = (edToMont (add R P4)).u := ZMod.natCast_zmod_val _
  rw [← hx_eq] at hx
  have hq254 : q < 2 ^ 254 := by decide
  unfold montFinalize; dsimp only
  -- 1. Compute x_final
  apply soundJudge.bind (witnessIR1_sound' env _)
  intro xW _
  apply soundJudge.bind (unpack4_16_sound env xW[0])
  intro xPair hxPair
  let xF := xPair.1
  have hxF := hxPair.1
  let vxF : ℕ := (xW[0].eval env).val
  have hvxF_lt : vxF < 2 ^ 254 := limb4_lt_254 hxF
  have hpack_xF := pack4_eval_of_at env xPair.1 vxF hxF
  apply soundJudge.bind (wideDiv_sound env negX4Nat hxPair.2 hx hx (lit4_at env 1 (by decide)) hxF hsteps hsteps)
  intro _ hdivX
  apply soundJudge.bind (lam_lt_sound env hxPair.2)
  intro _ hvxF_lt_q
  have hvxF_eq : vxF = R.x.val := by
    have hfq := hdivX
    rw [Nat.cast_one,hx_eq,negX4Nat_fq,← add_one_mul,mul_comm] at hfq
    have hxf_fq : (vxF : Fq) = R.x := mul_right_cancel₀ hu1_ne (hfq.trans hRx_rel.symm)
    have := congrArg ZMod.val hxf_fq
    rwa [ZMod.val_natCast_of_lt hvxF_lt_q] at this
  -- 3. Compute y_final
  apply soundJudge.bind (witnessIR1_sound' env _)
  intro yW _
  apply soundJudge.bind (unpack4_16_sound env yW[0])
  intro yPair hyPair
  let yF := yPair.1
  have hyF := hyPair.1
  let vyF : ℕ := (yW[0].eval env).val
  have hvyF_lt : vyF < 2 ^ 254 := limb4_lt_254 hyF
  have hpack_yF := pack4_eval_of_at env yPair.1 vyF hyF
  apply soundJudge.bind (Last.finalDiv_sound env finalV4Nat hyPair.2 ht hx hsteps)
  intro _ hdivY
  apply soundJudge.bind (lam_lt_sound env hyPair.2)
  intro _ hvyF_lt_q
  have hvyF_eq : vyF = R.y.val := by
    have hfq := hdivY
    rw [hx_eq,finalV4Nat_fq,mul_comm] at hfq
    have hyf_fq : (vyF : Fq) = R.y := mul_right_cancel₀ hv_ne (hfq.trans hRy_rel_pos.symm)
    have := congrArg ZMod.val hyf_fq
    rwa [ZMod.val_natCast_of_lt hvyF_lt_q] at this
  apply soundJudge.pure
  exact ⟨by rw [hpack_xF, hvxF_eq], by rw [hpack_yF, hvyF_eq]⟩

/-! ### Completeness -/

private theorem S_abs_lt_513_22 {S_int : ℤ} (hS : |S_int| ≤ 22 * (q : ℤ) * 2 ^ 254) :
    |S_int| < 2 ^ 513 := by
  have hq254 : (q : ℤ) < 2 ^ 254 := by decide
  have h1 : 22 * (q : ℤ) * 2 ^ 254 < 22 * 2 ^ 254 * 2 ^ 254 := by
    have := mul_lt_mul_of_pos_left hq254 (by positivity : (0 : ℤ) < 22)
    exact mul_lt_mul_of_pos_right this (by positivity)
  have h2 : (22 : ℤ) * 2 ^ 254 * 2 ^ 254 < 2 ^ 513 := by norm_num
  linarith

set_option maxHeartbeats 1600000 in
theorem montFinalize_complete_le (env : ProverEnvironment Host) (acc : WideAcc) (tube : Last.Twelve)
    (steps : ℕ) (hsteps : steps ≤ 22) (heven : steps % 2 = 0)
    (R : Point) (hR : InSubgroupG R) (y0_nat : ℕ) (S_int S0_int S1_int : ℤ)
    (hacc : WideAccAt env.toEnvironment acc steps (add R P4) y0_nat S_int S0_int S1_int)
    (hS_tight : |S_int| ≤ 22 * (q : ℤ) * 2 ^ 254)
    (hp : 0 < steps)
    (ht : Last.TAt env.toEnvironment tube (edToMont (add R P4)).v) :
    completeJudge env (montFinalize acc tube) (fun _ => True) := by
  obtain ⟨hP_coset, hx, hy0_lt, hy0_at, hvP_eq,
          hS_bound', hS0_bound', hS1_bound', hS_mod, hS0_eval, hS1_eval, hSP_eval⟩ := hacc
  have hsteps_le : (steps : ℤ) ≤ 22 := by exact_mod_cast hsteps
  have hS_bound : |S_int| ≤ 22 * 2 ^ 508 :=
    le_trans hS_bound' (mul_le_mul_of_nonneg_right hsteps_le (by positivity))
  have hSum := sum_at hsteps hS0_eval hS1_eval hS0_bound' hS1_bound' hS_mod
  have hy0At := hy0_at
  obtain ⟨vW, hvW_ev, hvW_b, hvW_fq⟩ := hx
  let vsW : Fin 8 → ℕ := fun i => ((acc.x i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96
  have hvW_72 : ∀ i, |vW i| < 2 ^ 72 := fun i => by
    have hb := hvW_b i; have hst : (steps : ℤ) ≤ 20 := by omega
    have : (2 ^ 66 + (steps : ℤ) * (2 ^ 67 + 2 ^ 66 + 2 ^ 33) : ℤ) < 2 ^ 72 := by nlinarith
    exact lt_trans hb this
  have hvsW : ∀ i, (vsW i : ℤ) = vW i + 2 ^ 72 := fun i => by
    have hlt := abs_lt.mp (hvW_72 i)
    have hnn : 0 ≤ vW i + 2 ^ 72 := by omega
    have hlt73 : vW i + 2 ^ 72 < 2 ^ 73 := by omega
    have hcast : (acc.x i + constWire (2 ^ 72)).eval env.toEnvironment = (((vW i + 2 ^ 72).toNat : ℕ) : Host) := by
      simp only [Expression.eval, constWire, hvW_ev i]
      have : ((vW i + 2 ^ 72).toNat : ℤ) = vW i + 2 ^ 72 := Int.toNat_of_nonneg hnn
      rw [← Int.cast_natCast (R := Host), this]; push_cast; ring
    dsimp only [vsW]
    rw [hcast, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact Int.toNat_of_nonneg hnn
  have hxRec := recoverWideXRawList_spec hvW_72 hvsW hvW_fq
  let vx : ℕ := WitgenNat.lval (recoverWideXRawList vsW)
  have hxq : vx < q := hxRec.2.2.1
  have hvx_lt : vx < 2 ^ 254 := lt_trans hxq hq254
  have hx_eq : (vx : Fq) = (edToMont (add R P4)).u := hxRec.2.2.2
  have hvx_lt_q := hxq hp
  rw [← hx_eq] at hx
  obtain ⟨y0_lo, y0_hi, hy0_lo_b, hy0_hi_b, hy0_sum, hy0_1, hy0_2⟩ := hy0_at
  have hfin := final_ed_coords hR
  dsimp only at hfin
  obtain ⟨hu1_ne, hv_ne, hRx_rel, hRy_rel_pos⟩ := hfin
  have hvP_eq' : (((y0_nat : ℤ) + S_int : ℤ) : Fq) = (edToMont (add R P4)).v := by
    simpa [heven] using hvP_eq
  have hpack_y0 : (pack2 acc.y0).eval env.toEnvironment = (y0_nat : Host) := by
    simp only [pack2, circuit_norm, constWire, hy0_1, hy0_2]
    have : ((y0_lo + (2 ^ 132 : ℤ) * y0_hi : ℤ) : Host) = (y0_nat : Host) := by rw [hy0_sum]; simp
    rw [← this]; push_cast; ring
  have hq254 : q < 2 ^ 254 := by decide
  have hvx_pos : 1 ≤ vx := by
    by_contra h0
    have hvx0 : vx = 0 := by omega
    rw [hvx0, Nat.cast_zero] at hx_eq
    exact coset_u_ne_zero hP_coset hx_eq.symm
  have hvx_p1_lt : vx + 1 < 2 ^ 254 := by
    have : q + 1 < 2 ^ 254 := by decide
    omega
  have hvx_m1_lt : vx - 1 < 2 ^ 254 := by omega
  have hq_decomp := nat_decomp4_of_lt (lt_trans hq254 (by norm_num : 2 ^ 254 < 2 ^ 264))
  have hnegX4_254 : negX4Nat < 2 ^ 254 := lt_trans negX4Nat_lt_q hq254
  have hv4_254 : finalV4Nat < 2 ^ 254 := lt_trans finalV4Nat_lt_q hq254
  have hnegX4_decomp := nat_decomp4_of_lt (lt_trans hnegX4_254 (by norm_num : 2 ^ 254 < 2 ^ 264))
  have hv4_decomp := nat_decomp4_of_lt (lt_trans hv4_254 (by norm_num : 2 ^ 254 < 2 ^ 264))
  unfold montFinalize; dsimp only
  -- v is computed inside the fused y witness below
  have hS0_abs_206 : |S0_int| < 2 ^ 246 := by omega
  have hS1_abs_206 : |S1_int| < 2 ^ 246 := by omega
  have hS0u_eq : ((((acc.S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256 : ℕ) : ℤ) = S0_int + 2 ^ 246 := by
    have hnn : 0 ≤ S0_int + 2 ^ 246 := by rw [abs_lt] at hS0_abs_206; linarith
    have hlt256 : (S0_int + 2 ^ 246).toNat < 2 ^ 256 := by
      rw [abs_lt] at hS0_abs_206
      have : S0_int + 2 ^ 246 < 2 ^ 256 := by linarith [show (2 : ℤ) * 2 ^ 246 < 2 ^ 256 by norm_num]
      omega
    have hltp : (S0_int + 2 ^ 246).toNat < scalarPrime := by
      rw [abs_lt] at hS0_abs_206
      have h206p : (2 : ℤ) * 2 ^ 246 < scalarPrime := by
        have h1 : (2 ^ 254 : ℤ) < scalarPrime := by decide
        have h2 : (2 : ℤ) * 2 ^ 246 < 2 ^ 254 := by norm_num
        linarith
      have hlt : S0_int + 2 ^ 246 < scalarPrime := by linarith
      omega
    have hev : (acc.S0 + constWire (2 ^ 246)).eval env.toEnvironment = (((S0_int + 2 ^ 246).toNat : ℕ) : Host) := by
      simp only [circuit_norm, constWire, hS0_eval]
      have hcast : (((S0_int + 2 ^ 246).toNat : ℕ) : ℤ) = S0_int + 2 ^ 246 := Int.toNat_of_nonneg hnn
      have hc := congrArg (fun z : ℤ => (z : Host)) hcast
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at hc
      have hpow : (((2 ^ 246 : ℕ) : ℕ) : Host) = (2 : Host) ^ 246 := by rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [hpow]; linear_combination -hc
    rw [hev, ZMod.val_natCast_of_lt hltp, Nat.mod_eq_of_lt hlt256]
    exact Int.toNat_of_nonneg hnn
  have hS1u_eq : ((((acc.S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256 : ℕ) : ℤ) = S1_int + 2 ^ 246 := by
    have hnn : 0 ≤ S1_int + 2 ^ 246 := by rw [abs_lt] at hS1_abs_206; linarith
    have hlt256 : (S1_int + 2 ^ 246).toNat < 2 ^ 256 := by
      rw [abs_lt] at hS1_abs_206
      have : S1_int + 2 ^ 246 < 2 ^ 256 := by linarith [show (2 : ℤ) * 2 ^ 246 < 2 ^ 256 by norm_num]
      omega
    have hltp : (S1_int + 2 ^ 246).toNat < scalarPrime := by
      rw [abs_lt] at hS1_abs_206
      have h206p : (2 : ℤ) * 2 ^ 246 < scalarPrime := by
        have h1 : (2 ^ 254 : ℤ) < scalarPrime := by decide
        have h2 : (2 : ℤ) * 2 ^ 246 < 2 ^ 254 := by norm_num
        linarith
      have hlt : S1_int + 2 ^ 246 < scalarPrime := by linarith
      omega
    have hev : (acc.S1 + constWire (2 ^ 246)).eval env.toEnvironment = (((S1_int + 2 ^ 246).toNat : ℕ) : Host) := by
      simp only [circuit_norm, constWire, hS1_eval]
      have hcast : (((S1_int + 2 ^ 246).toNat : ℕ) : ℤ) = S1_int + 2 ^ 246 := Int.toNat_of_nonneg hnn
      have hc := congrArg (fun z : ℤ => (z : Host)) hcast
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at hc
      have hpow : (((2 ^ 246 : ℕ) : ℕ) : Host) = (2 : Host) ^ 246 := by rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [hpow]; linear_combination -hc
    rw [hev, ZMod.val_natCast_of_lt hltp, Nat.mod_eq_of_lt hlt256]
    exact Int.toNat_of_nonneg hnn
  have hy0_arg : ((pack2 acc.y0).eval env.toEnvironment).val % 2 ^ 256 = y0_nat := by
    rw [hpack_y0, ZMod.val_natCast_of_lt (lt_trans hy0_lt (by decide)),
      Nat.mod_eq_of_lt (lt_trans (lt_trans hy0_lt hq254) (by norm_num : 2 ^ 254 < 2 ^ 256))]
  have hsp_lt : (acc.SP.eval env.toEnvironment).val < scalarPrime := ZMod.val_lt _
  have hsp_mod : (acc.SP.eval env.toEnvironment).val % 2 ^ 256 = (acc.SP.eval env.toEnvironment).val :=
    Nat.mod_eq_of_lt (lt_trans hsp_lt (by decide : scalarPrime < 2 ^ 256))
  have hsp_eq : (((acc.SP.eval env.toEnvironment).val % 2 ^ 256 : ℕ) : Host) = (S_int : Host) := by
    rw [hsp_mod, ZMod.natCast_zmod_val, hSP_eval]
  let rV := crt4FinalVRaw y0_nat
    (((acc.S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
    (((acc.S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
    ((acc.SP.eval env.toEnvironment).val % 2 ^ 256)
  have hrV_spec := crt4FinalVRaw_spec hy0_lt (S_abs_lt_513_22 hS_tight) hS_tight hS0_abs_206 hS1_abs_206
    (by rw [hS_mod, sub_self]; exact dvd_zero _) hS0u_eq hS1u_eq (by rw [hsp_mod]; exact hsp_lt) hsp_eq
  dsimp only at hrV_spec
  let vv : ℕ := rV.1
  let vkv : ℕ := rV.2
  have hvv_eq_val : vv = (((y0_nat : ℤ) + S_int : ℤ) : Fq).val := hrV_spec.1
  have hvv_lt_q : vv < q := by rw [hvv_eq_val]; exact ZMod.val_lt _
  have hvv_lt : vv < 2 ^ 254 := lt_trans hvv_lt_q hq254
  have hvv_fq : (vv : Fq) = (edToMont (add R P4)).v := by
    rw [hvv_eq_val, ZMod.natCast_zmod_val, hvP_eq']
  have hvkv_eq : ((vkv : ℤ) - 2 ^ 259) * (q : ℤ) = (y0_nat : ℤ) + S_int - (vv : ℤ) := by
    have := hrV_spec.2.1; rwa [← hvv_eq_val] at this
  have hvkv_lt : vkv < 2 ^ 260 := hrV_spec.2.2
  have hrV_eq : crt4FinalVRaw (((pack2 acc.y0).eval env.toEnvironment).val % 2 ^ 256)
      (((acc.S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
      (((acc.S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
      ((acc.SP.eval env.toEnvironment).val % 2 ^ 256) = rV := by
    dsimp only [rV]; rw [hy0_arg]
  -- 2. Compute x_final
  apply completeJudge.bind (witnessIR1_complete' env _)
  intro xW hxW
  have hxW_eval : (xW[0]).eval env.toEnvironment =
      (crt4FinalXValue negX4Nat acc.x env)[0] := by
    have h := hxW (0 : Fin 1)
    change Expression.eval env.toEnvironment xW[0] = ((crt4FinalXIR negX4Nat acc.x).eval env)[0] at h
    rw [eval_crt4FinalXIR] at h
    exact h
  have hrawX := crt4DivConstRaw_spec negX4Nat_lt_q hvx_m1_lt hvx_p1_lt
  dsimp only at hrawX
  have huP1_fq_ne : ((vx + 1 : ℕ) : Fq) ≠ 0 := by rw [Nat.cast_add, Nat.cast_one, hx_eq]; exact hu1_ne
  have hkX_spec := divConst_k_spec negX4Nat_lt_q hvx_m1_lt hvx_p1_lt huP1_fq_ne
  dsimp only at hkX_spec
  let vxF : ℕ := (((negX4Nat * (vx - 1) : ℕ) : Fq) * (((vx + 1 : ℕ) : Fq)⁻¹)).val
  let vkx : ℕ := (vxF * (vx + 1) + 2 ^ 255 * q - negX4Nat * (vx - 1)) / q
  have hvxF_lt_q : vxF < q := ZMod.val_lt _
  have hvxF_lt : vxF < 2 ^ 254 := lt_trans hvxF_lt_q hq254
  have hvkx_lt : vkx < 2 ^ 260 := hkX_spec.2
  have hvkx_eq : ((vkx : ℤ) - 2 ^ 255) * (q : ℤ) = (vxF : ℤ) * ((vx : ℤ) + 1) - (negX4Nat : ℤ) * ((vx : ℤ) - 1) := by
    have h := hkX_spec.1
    change ((vkx : ℤ) - 2 ^ 255) * (q : ℤ) = (vxF : ℤ) * ((vx + 1 : ℕ) : ℤ) - (negX4Nat : ℤ) * ((vx - 1 : ℕ) : ℤ) at h
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hvx_pos, Nat.cast_one] at h
    exact h
  have hrX_eq : crt4DivConstRaw negX4Nat ((vx + q - 1) % q) ((vx + 1) % q) = (vxF, vkx) := by
    have hm1 : (vx + q - 1) % q = vx - 1 := by omega
    have hp1 : (vx + 1) % q = vx + 1 := Nat.mod_eq_of_lt (by
      have hne : vx + 1 ≠ q := by
        intro heq; apply hu1_ne
        rw [← hx_eq, show (vx : Fq) + 1 = ((vx + 1 : ℕ) : Fq) by push_cast; rfl, heq, ZMod.natCast_self]
      omega)
    rw [hm1, hp1]; exact hrawX
  have hxW0_ev : (xW[0]).eval env.toEnvironment = (vxF : Host) := by
    have h0 := hxW_eval
    have hc := congrArg (fun p : ℕ × ℕ => ((p.1 % 2 ^ 254 : ℕ) : Host)) hrX_eq
    have h0' : (xW[0]).eval env.toEnvironment = ((vxF % 2 ^ 254 : ℕ) : Host) := h0.trans hc
    rw [h0', Nat.mod_eq_of_lt hvxF_lt]
  have hxW0_val : (xW[0].eval env.toEnvironment).val = vxF := by
    rw [hxW0_ev, ZMod.val_natCast_of_lt (lt_trans hvxF_lt (by decide))]
  apply completeJudge.bind (unpack4_16_complete env xW[0] (by rw [hxW0_val]; exact hvxF_lt))
  intro xPair hxPair
  let xF := xPair.1
  rw [hxW0_val] at hxPair
  have hxF : Limb4At env.toEnvironment xF vxF := hxPair.1
  have hpack_xF := pack4_eval_of_at env.toEnvironment xPair.1 vxF hxF
  apply completeJudge.bind (wideDiv_complete env negX4Nat hxPair.2 hx hx
    (lit4_at env.toEnvironment 1 (by decide)) hxF hsteps hsteps (by
      have h := congrArg (fun z : ℤ => (z : Fq)) hvkx_eq
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one] at h
      rw [ZMod.natCast_self, mul_zero] at h
      rw [Nat.cast_one]
      linear_combination -h))
  intro _ _
  apply completeJudge.bind (lam_lt_complete env hxPair.2 hvxF_lt_q)
  intro _ _
  -- 3. Compute y_final (v fused into the witness program)
  apply completeJudge.bind (witnessIR1_complete' env _)
  intro yW hyW
  have hyW_eval : (yW[0]).eval env.toEnvironment =
      (crt4FinalYValue (pack2 acc.y0) acc.S0 acc.S1 acc.SP acc.x env)[0] := by
    have h := hyW (0 : Fin 1)
    change Expression.eval env.toEnvironment yW[0] =
      ((crt4FinalYIR (pack2 acc.y0) acc.S0 acc.S1 acc.SP acc.x).eval env)[0] at h
    rw [eval_crt4FinalYIR] at h
    exact h
  have hrawY := crt4DivConstRaw_spec finalV4Nat_lt_q hvx_lt hvv_lt
  dsimp only at hrawY
  have hv_fq_ne : (vv : Fq) ≠ 0 := by rw [hvv_fq]; exact hv_ne
  have hkY_spec := divConst_k_spec finalV4Nat_lt_q hvx_lt hvv_lt hv_fq_ne
  dsimp only at hkY_spec
  let vyF : ℕ := (((finalV4Nat * vx : ℕ) : Fq) * ((vv : Fq)⁻¹)).val
  let vky : ℕ := (vyF * vv + 2 ^ 255 * q - finalV4Nat * vx) / q
  have hvyF_lt_q : vyF < q := ZMod.val_lt _
  have hvyF_lt : vyF < 2 ^ 254 := lt_trans hvyF_lt_q hq254
  have hvky_lt : vky < 2 ^ 260 := hkY_spec.2
  have hvky_eq : ((vky : ℤ) - 2 ^ 255) * (q : ℤ) = (vyF : ℤ) * (vv : ℤ) - (finalV4Nat : ℤ) * (vx : ℤ) := hkY_spec.1
  have hYValue : crt4FinalYValue (pack2 acc.y0) acc.S0 acc.S1 acc.SP acc.x env =
      #v[((vyF % 2 ^ 254 : ℕ) : Host)] := by
    unfold crt4FinalYValue
    dsimp only
    have hraw : crt4FinalYRaw (((pack2 acc.y0).eval env.toEnvironment).val % 2 ^ 256)
        (((acc.S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
        (((acc.S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
        ((acc.SP.eval env.toEnvironment).val % 2 ^ 256) vx = vyF := by
      unfold crt4FinalYRaw
      rw [hrV_eq]
      change (crt4DivConstRaw finalV4Nat vx vv).1 = vyF
      rw [hrawY]
    exact congrArg (fun r : ℕ => (#v[((r % 2 ^ 254 : ℕ) : Host)] : Vector Host 1)) hraw
  have hyW0_ev : (yW[0]).eval env.toEnvironment = (vyF : Host) := by
    have h0' : (yW[0]).eval env.toEnvironment = ((vyF % 2 ^ 254 : ℕ) : Host) := by
      rw [hyW_eval, hYValue]; rfl
    rw [h0', Nat.mod_eq_of_lt hvyF_lt]
  have hyW0_val : (yW[0].eval env.toEnvironment).val = vyF := by
    rw [hyW0_ev, ZMod.val_natCast_of_lt (lt_trans hvyF_lt (by decide))]
  apply completeJudge.bind (unpack4_16_complete env yW[0] (by rw [hyW0_val]; exact hvyF_lt))
  intro yPair hyPair
  let yF := yPair.1
  rw [hyW0_val] at hyPair
  have hyF : Limb4At env.toEnvironment yF vyF := hyPair.1
  have hpack_yF := pack4_eval_of_at env.toEnvironment yPair.1 vyF hyF
  apply completeJudge.bind (Last.finalDiv_complete env finalV4Nat hyPair.2 ht hx hsteps (by
      have h := congrArg (fun z : ℤ => (z : Fq)) hvky_eq
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one] at h
      rw [ZMod.natCast_self, mul_zero] at h
      rw [← hvv_fq]
      linear_combination -h))
  intro _ _
  apply completeJudge.bind (lam_lt_complete env hyPair.2 hvyF_lt_q)
  intro _ _
  exact completeJudge.pure _ trivial

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4FinalizeOdd
