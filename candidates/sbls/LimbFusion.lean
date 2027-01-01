import Solution.BabyJubJubScalarMulBLS12381.Crt4CompleteWitgen
import Solution.BabyJubJubScalarMulBLS12381.GreedyAdjusted

/-! Limb-level `M Host` fusion primitives eliminating the 7 internal
`witnessIR (fields 1)` forwarding wires (`tw`, `bx`, `bysh`, `mw`, `cx`, `cy`, `nw`)
across `GreedyTightTangent` and `GreedyTightAfter`. -/
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.LimbFusion
open Specs.BLS12381Fr
open Challenge.CostR1CS Challenge.WitgenIR
open Baseline BigIntShape CrtCore Crt4Core Crt4Witgen Crt4CompleteWitgen
open Witgen WitgenNat WitgenBigNat IRLimbs Dual
set_option maxRecDepth 4096

private theorem quotientLimbs_bounded_ofNat' (a b : ℕ) :
    (MontFermat.quotientLimbs (MontIR.limbsOfDigits (ofNat a 8)) (MontIR.limbsOfDigits (ofNat b 8))).Bounded :=
  (MontFermat.quotientLimbs_spec _ _
    (MontIR.limbsOfDigits_spec (bounded_ofNat a 8) (length_ofNat a 8)).1
    (MontIR.limbsOfDigits_spec (bounded_ofNat b 8) (length_ofNat b 8)).1).1

private def env0 : ProverEnvironment Host where
  get _ := 0
  data _ _ := #[]
  hint := default

/-- Compute `dblSlope mod Specs.BabyJubJub.q` directly on 8-limb 32-bit `U64Expr` lists without
    allocating an intermediate `Wire`. Matches `crt4DblSlopeRaw` verbatim. -/
def dblSlopeLimbs (uD vD actD : List (U64Expr Host)) : M Host (List (U64Expr Host)) := do
  let u2 ← mulP uD uD
  let u2_3 ← mulP (constDigits 3 1) u2
  let u_2A ← mulP (constDigits 337396 1) uD
  let s1 ← addP u2_3 u_2A (uc 0)
  let num ← addP s1 actD (uc 0)
  let den ← addP vD vD (uc 0)
  let numMod ← divmodP (constDigits Specs.BabyJubJub.q 8) num 17 9 544
  let denMod ← divmodP (constDigits Specs.BabyJubJub.q 8) den 9 9 288
  let numL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits numMod.2 8))
  let denL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits denMod.2 8))
  let lamo ← MontIR.quotientP numL8 denL8
  pure lamo.toList

/-- Compute `addSlope mod Specs.BabyJubJub.q` directly on 8-limb 32-bit `U64Expr` lists without
    allocating an intermediate `Wire`. Matches `crt4AddSlopeRaw` verbatim. -/
def addSlopeLimbs (u1D v1D u2D v2D cdD caD : List (U64Expr Host)) :
    M Host (List (U64Expr Host)) := do
  let u1Dbl ← mulP cdD u1D
  let u1Sq ← mulP u1Dbl u1Dbl
  let u1Sq3 ← mulP (constDigits 3 1) u1Sq
  let u1_2A ← mulP (constDigits 337396 1) u1Dbl
  let s1 ← addP u1Sq3 u1_2A (uc 0)
  let s2 ← addP s1 cdD (uc 0)
  let caV2 ← mulP caD v2D
  let numPos0 ← addP s2 caV2 (uc 0)
  let numPos ← addP numPos0 (constDigits (Crt4CompleteWitgen.shiftMontK * Specs.BabyJubJub.q) 17) (uc 0)
  let caV1 ← mulP caD v1D
  let numShift ← subP numPos caV1 (uc 0)
  let twoV1 ← addP v1D v1D (uc 0)
  let denDbl ← mulP cdD twoV1
  let caU2 ← mulP caD u2D
  let denPos0 ← addP denDbl caU2 (uc 0)
  let denPos ← addP denPos0 (constDigits (2 * Specs.BabyJubJub.q) 9) (uc 0)
  let caU1 ← mulP caD u1D
  let denShift ← subP denPos caU1 (uc 0)
  let numMod ← divmodP (constDigits Specs.BabyJubJub.q 8) numShift.1 17 9 544
  let denMod ← divmodP (constDigits Specs.BabyJubJub.q 8) denShift.1 10 9 320
  let numL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits numMod.2 8))
  let denL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits denMod.2 8))
  let lamo ← MontIR.quotientP numL8 denL8
  pure lamo.toList

/-- Compute `x3 = lam^2 - xPrev - xQ - A mod Specs.BabyJubJub.q` directly on 8-limb `U64Expr` lists.
    Matches `crt4X3Raw` verbatim. -/
def x3Limbs (lamD xPrevD xQD : List (U64Expr Host)) : M Host (List (U64Expr Host)) := do
  let sq ← mulP lamD lamD
  let num ← addP sq (constDigits (4 * Specs.BabyJubJub.q - 168698) 9) (uc 0)
  let sumX ← addP xPrevD xQD (uc 0)
  let diff ← subP num sumX (uc 0)
  let qr ← divmodP (constDigits Specs.BabyJubJub.q 8) diff.1 17 9 544
  pure (resizeDigits qr.2 8)

/-- Compute `v3 = lam * (u1 - u3) - v1 mod Specs.BabyJubJub.q` directly on 8-limb `U64Expr` lists.
    Matches `crt4V3Raw` verbatim. -/
def v3Limbs (lamD u1D u3D v1D : List (U64Expr Host)) : M Host (List (U64Expr Host)) := do
  let p1 ← mulP lamD u1D
  let p3 ← mulP lamD u3D
  let lhs ← addP p1 (constDigits (2 ^ 255 * Specs.BabyJubJub.q) 17) (uc 0)
  let rhs ← addP p3 v1D (uc 0)
  let diff ← subP lhs rhs (uc 0)
  let qr ← divmodP (constDigits Specs.BabyJubJub.q 8) diff.1 17 9 544
  pure (resizeDigits qr.2 8)

/-- Run `greedyAdjusted` directly on an 8-limb `U64Expr` list (offset added mod `2^256`)
    without allocating a `witnessIR (fields 1)` wire first. -/
def greedyAdjustedLimbs (curD : List (U64Expr Host)) : M Host (VExpr Host 254) := do
  let shifted ← addP curD (constDigits greedyOffsetNat 8) (uc 0)
  let next ← normalizeProgram greedyQ (resizeDigits shifted 8)
  let digits ← greedySteps greedyWeights.toList.reverse next
  pure (.lit (Vector.ofFn fun j => .ofU64 (digits.getD (253 - j.val) (uc 0))))

/-- Pure specification of `dblSlopeLimbs` returning an 8-limb list of `u32` digits. -/
def dblSlopeDigits (vu vv vact : ℕ) : List ℕ :=
  let uD := ofNat vu 8
  let vD := ofNat vv 8
  let actD := ofNat vact 1
  let num := addc (addc (WitgenNat.mul (ofNat 3 1) (WitgenNat.mul uD uD))
    (WitgenNat.mul (ofNat 337396 1) uD) 0) actD 0
  let den := addc vD vD 0
  let numMod := (divmod (ofNat Specs.BabyJubJub.q 8) num 17 9 544).2
  let denMod := (divmod (ofNat Specs.BabyJubJub.q 8) den 9 9 288).2
  MontIR.digitsOfLimbs (MontFermat.quotientLimbs
    (MontIR.limbsOfDigits (ofNat (lval numMod) 8))
    (MontIR.limbsOfDigits (ofNat (lval denMod) 8)))

theorem lval_dblSlopeDigits (vu vv vact : ℕ) :
    lval (dblSlopeDigits vu vv vact) = (crt4DblSlopeRaw vu vv vact).1 := by
  unfold dblSlopeDigits crt4DblSlopeRaw; rfl

theorem computesBig_dblSlopeLimbs {S : Array (Step Host)}
    {uD vD actD : List (U64Expr Host)} {vu vv vact : ProverEnvironment Host → ℕ}
    (hu : EvalsBig S uD (fun env => ofNat (vu env) 8))
    (hv : EvalsBig S vD (fun env => ofNat (vv env) 8))
    (hact : EvalsBig S actD (fun env => ofNat (vact env) 1)) :
    ComputesBig S (dblSlopeLimbs uD vD actD)
      (fun env => dblSlopeDigits (vu env) (vv env) (vact env)) := by
  unfold dblSlopeLimbs dblSlopeDigits
  refine Computes.bind (computesBig_mulP _ _ hu hu) ?_
  intro S1 u2 h1 hu2
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 3 1) hu2) ?_
  intro S2 u2_3 h2 hu2_3
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 337396 1) (hu.mono (h1.trans h2))) ?_
  intro S3 u2A h3 hu2A
  refine Computes.bind (computesBig_addP _ _ _ (hu2_3.mono h3) hu2A
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S4 s1 h4 hs1
  refine Computes.bind (computesBig_addP _ _ _ hs1 (hact.mono (h1.trans (h2.trans (h3.trans h4))))
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S5 num h5 hnum
  have hv5 := hv.mono (h1.trans (h2.trans (h3.trans (h4.trans h5))))
  refine Computes.bind (computesBig_addP _ _ _ hv5 hv5
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S6 den h6 hden
  refine Computes.bind (computesPair_divmodP (constDigits Specs.BabyJubJub.q 8) num 17 9 544
    (evalsBig_constDigits Specs.BabyJubJub.q 8) (hnum.mono h6)) ?_
  intro S7 numMod h7 hnumMod
  refine Computes.bind (computesPair_divmodP (constDigits Specs.BabyJubJub.q 8) den 9 9 288
    (evalsBig_constDigits Specs.BabyJubJub.q 8) (hden.mono h7)) ?_
  intro S8 denMod h8 hdenMod
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hnumMod.2.mono h8) 8) (length_resizeDigits _ 8))) ?_
  intro S9 numL8 h9 hnumL8
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hdenMod.2.mono h9) 8) (length_resizeDigits _ 8))) ?_
  intro S10 denL8 h10 hdenL8
  refine Computes.bind (MontIR.computesL8_quotientP (hnumL8.mono h10) hdenL8) ?_
  intro S11 lamo _ hlamo
  exact Computes.pure (MontIR.evalsBig_toList hlamo (fun _ => quotientLimbs_bounded_ofNat' _ _))

/-- Pure specification of `addSlopeLimbs` returning an 8-limb list of `u32` digits. -/
def addSlopeDigits (vu1 vv1 vu2 vv2 vcd vca : ℕ) : List ℕ :=
  let u1D := ofNat vu1 8
  let v1D := ofNat vv1 8
  let u2D := ofNat vu2 8
  let v2D := ofNat vv2 8
  let cdD := ofNat vcd 1
  let caD := ofNat vca 1
  let u1Dbl := WitgenNat.mul cdD u1D
  let numPos0 := addc (addc (addc (WitgenNat.mul (ofNat 3 1) (WitgenNat.mul u1Dbl u1Dbl))
    (WitgenNat.mul (ofNat 337396 1) u1Dbl) 0) cdD 0) (WitgenNat.mul caD v2D) 0
  let numPos := addc numPos0 (ofNat (Crt4CompleteWitgen.shiftMontK * Specs.BabyJubJub.q) 17) 0
  let caV1 := WitgenNat.mul caD v1D
  let numShift := subb numPos caV1 0
  let denPos0 := addc (WitgenNat.mul cdD (addc v1D v1D 0)) (WitgenNat.mul caD u2D) 0
  let denPos := addc denPos0 (ofNat (2 * Specs.BabyJubJub.q) 9) 0
  let caU1 := WitgenNat.mul caD u1D
  let denShift := subb denPos caU1 0
  let numMod := (divmod (ofNat Specs.BabyJubJub.q 8) numShift 17 9 544).2
  let denMod := (divmod (ofNat Specs.BabyJubJub.q 8) denShift 10 9 320).2
  MontIR.digitsOfLimbs (MontFermat.quotientLimbs
    (MontIR.limbsOfDigits (ofNat (lval numMod) 8))
    (MontIR.limbsOfDigits (ofNat (lval denMod) 8)))

theorem lval_addSlopeDigits (vu1 vv1 vu2 vv2 vcd vca : ℕ) :
    lval (addSlopeDigits vu1 vv1 vu2 vv2 vcd vca) = (crt4AddSlopeRaw vu1 vv1 vu2 vv2 vcd vca).1 := by
  unfold addSlopeDigits crt4AddSlopeRaw; rfl

theorem computesBig_addSlopeLimbs {S : Array (Step Host)}
    {u1D v1D u2D v2D cdD caD : List (U64Expr Host)}
    {vu1 vv1 vu2 vv2 vcd vca : ProverEnvironment Host → ℕ}
    (hu1 : EvalsBig S u1D (fun env => ofNat (vu1 env) 8))
    (hv1 : EvalsBig S v1D (fun env => ofNat (vv1 env) 8))
    (hu2 : EvalsBig S u2D (fun env => ofNat (vu2 env) 8))
    (hv2 : EvalsBig S v2D (fun env => ofNat (vv2 env) 8))
    (hcd : EvalsBig S cdD (fun env => ofNat (vcd env) 1))
    (hca : EvalsBig S caD (fun env => ofNat (vca env) 1)) :
    ComputesBig S (addSlopeLimbs u1D v1D u2D v2D cdD caD)
      (fun env => addSlopeDigits (vu1 env) (vv1 env) (vu2 env) (vv2 env) (vcd env) (vca env)) := by
  unfold addSlopeLimbs addSlopeDigits
  refine Computes.bind (computesBig_mulP _ _ hcd hu1) ?_
  intro S1 u1Dbl h1 hu1Dbl
  refine Computes.bind (computesBig_mulP _ _ hu1Dbl hu1Dbl) ?_
  intro S2 u1Sq h2 hu1Sq
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 3 1) hu1Sq) ?_
  intro S3 u1Sq3 h3 hu1Sq3
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 337396 1) (hu1Dbl.mono (h2.trans h3))) ?_
  intro S4 u1_2A h4 hu1_2A
  refine Computes.bind (computesBig_addP _ _ _ (hu1Sq3.mono h4) hu1_2A
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S5 s1 h5 hs1
  have h15 := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  refine Computes.bind (computesBig_addP _ _ _ hs1 (hcd.mono h15)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S6 s2 h6 hs2
  have h16 := h15.trans h6
  refine Computes.bind (computesBig_mulP _ _ (hca.mono h16) (hv2.mono h16)) ?_
  intro S7 caV2 h7 hcaV2
  refine Computes.bind (computesBig_addP _ _ _ (hs2.mono h7) hcaV2
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S8 numPos0 h8 hnumPos0
  refine Computes.bind (computesBig_addP _ _ _ hnumPos0 (evalsBig_constDigits (Crt4CompleteWitgen.shiftMontK * Specs.BabyJubJub.q) 17)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S9 numPos h9 hnumPos
  have h19 := h16.trans (h7.trans (h8.trans h9))
  refine Computes.bind (computesBig_mulP _ _ (hca.mono h19) (hv1.mono h19)) ?_
  intro S10 caV1 h10 hcaV1
  refine Computes.bind (computesBigU_subP _ _ _ (hnumPos.mono h10) hcaV1
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S11 numShift h11 hnumShift
  have h111 := h19.trans (h10.trans h11)
  refine Computes.bind (computesBig_addP _ _ _ (hv1.mono h111) (hv1.mono h111)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S12 twoV1 h12 htwoV1
  refine Computes.bind (computesBig_mulP _ _ (hcd.mono (h111.trans h12)) htwoV1) ?_
  intro S13 cd2V1 h13 hcd2V1
  have h113 := h111.trans (h12.trans h13)
  refine Computes.bind (computesBig_mulP _ _ (hca.mono h113) (hu2.mono h113)) ?_
  intro S14 caU2 h14 hcaU2
  refine Computes.bind (computesBig_addP _ _ _ (hcd2V1.mono h14) hcaU2
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S15 denPos0 h15 hdenPos0
  refine Computes.bind (computesBig_addP _ _ _ hdenPos0 (evalsBig_constDigits (2 * Specs.BabyJubJub.q) 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S16 denPos h16 hdenPos
  have h116 := h113.trans (h14.trans (h15.trans h16))
  refine Computes.bind (computesBig_mulP _ _ (hca.mono h116) (hu1.mono h116)) ?_
  intro S17 caU1 h17 hcaU1
  refine Computes.bind (computesBigU_subP _ _ _ (hdenPos.mono h17) hcaU1
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S18 denShift h18 hdenShift
  have hnumShift18 := hnumShift.1.mono (h12.trans (h13.trans (h14.trans (h15.trans (h16.trans (h17.trans h18))))))
  refine Computes.bind (computesPair_divmodP (constDigits Specs.BabyJubJub.q 8) numShift.1 17 9 544
    (evalsBig_constDigits Specs.BabyJubJub.q 8) hnumShift18) ?_
  intro S19 numMod h19 hnumMod
  refine Computes.bind (computesPair_divmodP (constDigits Specs.BabyJubJub.q 8) denShift.1 10 9 320
    (evalsBig_constDigits Specs.BabyJubJub.q 8) (hdenShift.1.mono h19)) ?_
  intro S20 denMod h20 hdenMod
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hnumMod.2.mono h20) 8) (length_resizeDigits _ 8))) ?_
  intro S21 numL8 h21 hnumL8
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hdenMod.2.mono h21) 8) (length_resizeDigits _ 8))) ?_
  intro S22 denL8 h22 hdenL8
  refine Computes.bind (MontIR.computesL8_quotientP (hnumL8.mono h22) hdenL8) ?_
  intro S23 lamo _ hlamo
  exact Computes.pure (MontIR.evalsBig_toList hlamo (fun _ => quotientLimbs_bounded_ofNat' _ _))

/-- Pure specification of `x3Limbs` matching `crt4X3Raw`. -/
def x3Digits (vlam vxP vxQ : ℕ) : List ℕ :=
  let num_l := addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * Specs.BabyJubJub.q - 168698) 9) 0
  let sumX_l := addc (ofNat vxP 8) (ofNat vxQ 8) 0
  let diff_l := subb num_l sumX_l 0
  let qr := divmod (ofNat Specs.BabyJubJub.q 8) diff_l 17 9 544
  ofNat (lval qr.2) 8

section
attribute [local irreducible] WitgenNat.divmod WitgenNat.mul WitgenNat.subb WitgenNat.ofNat WitgenNat.lval
theorem x3Digits_eq (vlam vxP vxQ : ℕ) :
    x3Digits vlam vxP vxQ = ofNat (crt4X3Raw vlam vxP vxQ).1 8 := by
  unfold x3Digits crt4X3Raw
  simp only [show q = Specs.BabyJubJub.q from rfl]
end

theorem computesBig_x3Limbs {S : Array (Step Host)}
    {lamD xPrevD xQD : List (U64Expr Host)}
    {vlam vxP vxQ : ProverEnvironment Host → ℕ}
    (hlam : EvalsBig S lamD (fun env => ofNat (vlam env) 8))
    (hxP : EvalsBig S xPrevD (fun env => ofNat (vxP env) 8))
    (hxQ : EvalsBig S xQD (fun env => ofNat (vxQ env) 8)) :
    ComputesBig S (x3Limbs lamD xPrevD xQD)
      (fun env => x3Digits (vlam env) (vxP env) (vxQ env)) := by
  unfold x3Limbs x3Digits
  refine Computes.bind (computesBig_mulP _ _ hlam hlam) ?_
  intro S1 sq h1 hsq
  refine Computes.bind (computesBig_addP _ _ _ hsq (evalsBig_constDigits (4 * Specs.BabyJubJub.q - 168698) 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S2 num h2 hnum
  have h12 := h1.trans h2
  refine Computes.bind (computesBig_addP _ _ _ (hxP.mono h12) (hxQ.mono h12)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S3 sumX h3 hsumX
  refine Computes.bind (computesBigU_subP _ _ _ (hnum.mono h3) hsumX
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S4 diff _ hdiff
  refine Computes.bind (computesPair_divmodP (constDigits Specs.BabyJubJub.q 8) diff.1 17 9 544
    (evalsBig_constDigits Specs.BabyJubJub.q 8) hdiff.1) ?_
  intro S5 qr _ hqr
  exact Computes.pure (evalsBig_resizeDigits hqr.2 8)

private theorem computesBig_x3Limbs_raw {S : Array (Step Host)}
    {lamD xPrevD xQD : List (U64Expr Host)}
    {vlam vxP vxQ : ProverEnvironment Host → ℕ}
    (hlam : EvalsBig S lamD (fun env => ofNat (vlam env) 8))
    (hxP : EvalsBig S xPrevD (fun env => ofNat (vxP env) 8))
    (hxQ : EvalsBig S xQD (fun env => ofNat (vxQ env) 8)) :
    ComputesBig S (x3Limbs lamD xPrevD xQD)
      (fun env => ofNat (crt4X3Raw (vlam env) (vxP env) (vxQ env)).1 8) :=
  (computesBig_x3Limbs hlam hxP hxQ).congr fun e => x3Digits_eq _ _ _

/-- Pure specification of `v3Limbs` matching `crt4V3Raw`. -/
def v3Digits (vlam vu1 vu3 vv1 : ℕ) : List ℕ :=
  let p1 := WitgenNat.mul (ofNat vlam 8) (ofNat vu1 8)
  let p3 := WitgenNat.mul (ofNat vlam 8) (ofNat vu3 8)
  let lhs := addc p1 (ofNat (2 ^ 255 * Specs.BabyJubJub.q) 17) 0
  let rhs := addc p3 (ofNat vv1 8) 0
  let diff := subb lhs rhs 0
  let qr := divmod (ofNat Specs.BabyJubJub.q 8) diff 17 9 544
  ofNat (lval qr.2) 8

section
attribute [local irreducible] WitgenNat.divmod WitgenNat.mul WitgenNat.subb WitgenNat.ofNat WitgenNat.lval
theorem v3Digits_eq (vlam vu1 vu3 vv1 : ℕ) :
    v3Digits vlam vu1 vu3 vv1 = ofNat (crt4V3Raw vlam vu1 vu3 vv1).1 8 := by
  unfold v3Digits crt4V3Raw
  simp only [show q = Specs.BabyJubJub.q from rfl]
end

theorem computesBig_v3Limbs {S : Array (Step Host)}
    {lamD u1D u3D v1D : List (U64Expr Host)}
    {vlam vu1 vu3 vv1 : ProverEnvironment Host → ℕ}
    (hlam : EvalsBig S lamD (fun env => ofNat (vlam env) 8))
    (hu1 : EvalsBig S u1D (fun env => ofNat (vu1 env) 8))
    (hu3 : EvalsBig S u3D (fun env => ofNat (vu3 env) 8))
    (hv1 : EvalsBig S v1D (fun env => ofNat (vv1 env) 8)) :
    ComputesBig S (v3Limbs lamD u1D u3D v1D)
      (fun env => v3Digits (vlam env) (vu1 env) (vu3 env) (vv1 env)) := by
  unfold v3Limbs v3Digits
  refine Computes.bind (computesBig_mulP _ _ hlam hu1) ?_
  intro S1 p1 h1 hp1
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono h1) (hu3.mono h1)) ?_
  intro S2 p3 h2 hp3
  refine Computes.bind (computesBig_addP _ _ _ (hp1.mono h2) (evalsBig_constDigits (2 ^ 255 * Specs.BabyJubJub.q) 17)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S3 lhs h3 hlhs
  refine Computes.bind (computesBig_addP _ _ _ (hp3.mono h3) (hv1.mono (h1.trans (h2.trans h3)))
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S4 rhs h4 hrhs
  refine Computes.bind (computesBigU_subP _ _ _ (hlhs.mono h4) hrhs
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S5 diff _ hdiff
  refine Computes.bind (computesPair_divmodP (constDigits Specs.BabyJubJub.q 8) diff.1 17 9 544
    (evalsBig_constDigits Specs.BabyJubJub.q 8) hdiff.1) ?_
  intro S6 qr _ hqr
  exact Computes.pure (evalsBig_resizeDigits hqr.2 8)

private theorem computesBig_v3Limbs_raw {S : Array (Step Host)}
    {lamD u1D u3D v1D : List (U64Expr Host)}
    {vlam vu1 vu3 vv1 : ProverEnvironment Host → ℕ}
    (hlam : EvalsBig S lamD (fun env => ofNat (vlam env) 8))
    (hu1 : EvalsBig S u1D (fun env => ofNat (vu1 env) 8))
    (hu3 : EvalsBig S u3D (fun env => ofNat (vu3 env) 8))
    (hv1 : EvalsBig S v1D (fun env => ofNat (vv1 env) 8)) :
    ComputesBig S (v3Limbs lamD u1D u3D v1D)
      (fun env => ofNat (crt4V3Raw (vlam env) (vu1 env) (vu3 env) (vv1 env)).1 8) :=
  (computesBig_v3Limbs hlam hu1 hu3 hv1).congr fun e => v3Digits_eq _ _ _ _

/-- Pure `greedyAdjusted` output for a natural number `n`. -/
def greedyAdjustedNatValue (n : ℕ) : Vector Host 254 :=
  Vector.ofFn fun j => FiniteField.fromNat
    ((greedyDigitChoices greedyWeights.toList.reverse
      (normalizeDigits greedyQ (ofNat (n + greedyOffsetNat) 8))).getD (253 - j.val) 0)

theorem computesV_greedyAdjustedLimbs {S : Array (Step Host)}
    {curD : List (U64Expr Host)} {dv : ProverEnvironment Host → List ℕ}
    (hcur : EvalsBig S curD dv) :
    ComputesV S (greedyAdjustedLimbs curD)
      (fun env => greedyAdjustedNatValue (lval (dv env))) := by
  unfold greedyAdjustedLimbs
  refine Computes.bind (computesBig_addP _ _ _ hcur (evalsBig_constDigits greedyOffsetNat 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S1 shifted _ hshifted
  have hcur8 : EvalsBig S1 (resizeDigits shifted 8)
      (fun env => ofNat (lval (dv env) + greedyOffsetNat) 8) :=
    (evalsBig_resizeDigits hshifted 8).congr fun env => by
      rw [lval_addc, lval_ofNat_of_lt (by decide : greedyOffsetNat < base ^ 8), Nat.add_zero]
  have hlen : (resizeDigits shifted 8).length = 8 := length_resizeDigits _ 8
  refine Computes.bind (computesBig_normalizeProgram greedyQ _ hcur8 hlen) ?_
  intro S2 next _ hn
  have hnext : next.length = 8 := by
    have h := hn.length_eq env0
    simp only [normalizeDigits] at h
    split at h <;> simp [length_subb, length_ofNat] at h ⊢ <;> omega
  refine Computes.bind (computesBig_greedySteps greedyWeights.toList.reverse next hn hnext) ?_
  intro S3 digits _ hdigits
  refine Computes.pure (EvalsV.lit ?_)
  intro k hk
  simpa only [Vector.getElem_ofFn, greedyAdjustedNatValue] using EvalsF.ofU64 (hdigits.getD (253 - k))


private theorem evalsBig_resize_dbl {S : Array (Step Host)} {twD : List (U64Expr Host)}
    {vu vv vact : ProverEnvironment Host → ℕ}
    (h : EvalsBig S twD (fun e => dblSlopeDigits (vu e) (vv e) (vact e))) :
    EvalsBig S (resizeDigits twD 8) (fun e => ofNat (crt4DblSlopeRaw (vu e) (vv e) (vact e)).1 8) :=
  (evalsBig_resizeDigits h 8).congr fun e => by rw [lval_dblSlopeDigits]

private theorem evalsBig_resize_add {S : Array (Step Host)} {mwD : List (U64Expr Host)}
    {vu1 vv1 vu2 vv2 vcd vca : ProverEnvironment Host → ℕ}
    (h : EvalsBig S mwD (fun e => addSlopeDigits (vu1 e) (vv1 e) (vu2 e) (vv2 e) (vcd e) (vca e))) :
    EvalsBig S (resizeDigits mwD 8) (fun e => ofNat (crt4AddSlopeRaw (vu1 e) (vv1 e) (vu2 e) (vv2 e) (vcd e) (vca e)).1 8) :=
  (evalsBig_resizeDigits h 8).congr fun e => by rw [lval_addSlopeDigits]

private theorem computesV_greedy_dbl {S : Array (Step Host)} {twD : List (U64Expr Host)}
    {vu vv vact : ProverEnvironment Host → ℕ}
    (h : EvalsBig S twD (fun e => dblSlopeDigits (vu e) (vv e) (vact e))) :
    ComputesV S (greedyAdjustedLimbs twD)
      (fun e => greedyAdjustedNatValue (crt4DblSlopeRaw (vu e) (vv e) (vact e)).1) :=
  (computesV_greedyAdjustedLimbs h).congr fun e =>
    congrArg greedyAdjustedNatValue (lval_dblSlopeDigits _ _ _)

private theorem computesV_greedy_add {S : Array (Step Host)} {mwD : List (U64Expr Host)}
    {vu1 vv1 vu2 vv2 vcd vca : ProverEnvironment Host → ℕ}
    (h : EvalsBig S mwD (fun e => addSlopeDigits (vu1 e) (vv1 e) (vu2 e) (vv2 e) (vcd e) (vca e))) :
    ComputesV S (greedyAdjustedLimbs mwD)
      (fun e => greedyAdjustedNatValue (crt4AddSlopeRaw (vu1 e) (vv1 e) (vu2 e) (vv2 e) (vcd e) (vca e)).1) :=
  (computesV_greedyAdjustedLimbs h).congr fun e =>
    congrArg greedyAdjustedNatValue (lval_addSlopeDigits _ _ _ _ _ _)

attribute [local irreducible] dblSlopeDigits addSlopeDigits x3Digits v3Digits

/-- Fused tangent slope `tw` → `greedyAdjustedBits` (saves 1 `witnessIR (fields 1)` per step). -/
def tangentAdjustedIR (u v active : Wire) : Witgen.WitgenIR Host 254 :=
  sealIR do
    let twD ← dblSlopeLimbs (readBitsAt u 0 256) (readBitsAt v 0 256) (readBitsAt active 0 32)
    greedyAdjustedLimbs twD

theorem isIR_tangentAdjustedIR (u v active : Wire) :
    Challenge.WitgenIR.IsIR (tangentAdjustedIR u v active) :=
  isIR_sealIR _

def tangentAdjustedValue (u v active : Wire) (env : ProverEnvironment Host) : Vector Host 254 :=
  greedyAdjustedNatValue (crt4DblSlopeRaw
    ((u.eval env.toEnvironment).val % 2 ^ 256)
    ((v.eval env.toEnvironment).val % 2 ^ 256)
    ((active.eval env.toEnvironment).val % 2 ^ 32)).1

private theorem computesV_tangentAdjusted (u v active : Wire) :
    ComputesV #[] (do
      let twD ← dblSlopeLimbs (readBitsAt u 0 256) (readBitsAt v 0 256) (readBitsAt active 0 32)
      greedyAdjustedLimbs twD) (tangentAdjustedValue u v active) := by
  have hu := evalsBig_readBitsAt_F (S := #[]) u 0 256
  have hv := evalsBig_readBitsAt_F (S := #[]) v 0 256
  have hact := evalsBig_readBitsAt_F (S := #[]) active 0 32
  simp only [zero_add, pow_zero, Nat.div_one, Nat.mul_one, numChunks, W] at hu hv hact
  refine Computes.bind (computesBig_dblSlopeLimbs hu hv hact) ?_
  intro S1 twD _ htwD
  exact computesV_greedy_dbl htwD

theorem eval_tangentAdjustedIR (u v active : Wire) (env : ProverEnvironment Host) :
    (tangentAdjustedIR u v active).eval env = tangentAdjustedValue u v active env := by
  unfold tangentAdjustedIR
  exact IRLimbs.eval_ir_of_eq_toIR (sealIR_eq _) (computesV_tangentAdjusted u v active) env

theorem eval_tangentAdjustedIR_congr (u v active : Wire) {env env' : ProverEnvironment Host}
    (hu : u.eval env.toEnvironment = u.eval env'.toEnvironment)
    (hv : v.eval env.toEnvironment = v.eval env'.toEnvironment)
    (hact : active.eval env.toEnvironment = active.eval env'.toEnvironment) :
    (tangentAdjustedIR u v active).eval env = (tangentAdjustedIR u v active).eval env' := by
  rw [eval_tangentAdjustedIR, eval_tangentAdjustedIR]
  unfold tangentAdjustedValue
  rw [hu, hv, hact]

/-- Fused `mw` (add slope from `bx`, `bysh` computed in `M Host`) → `greedyAdjustedBits`
    without allocating `tw`, `bx`, `bysh`, or `mw`. -/
def afterSlopeMAdjustedIR (accX accY xShadow yShadow : Wire) : Witgen.WitgenIR Host 254 :=
  sealIR do
    let axD := readBitsAt accX 0 256
    let ayD := readBitsAt accY 0 256
    let twD0 ← dblSlopeLimbs axD ayD (constDigits 1 1)
    let twD := resizeDigits twD0 8
    let bxD ← x3Limbs twD axD axD
    let byD ← v3Limbs twD axD bxD ayD
    let mwD ← addSlopeLimbs bxD byD (readBitsAt xShadow 0 256) (readBitsAt yShadow 0 256)
      (constDigits 0 1) (constDigits 1 1)
    greedyAdjustedLimbs mwD

theorem isIR_afterSlopeMAdjustedIR (accX accY xShadow yShadow : Wire) :
    Challenge.WitgenIR.IsIR (afterSlopeMAdjustedIR accX accY xShadow yShadow) :=
  isIR_sealIR _

def afterSlopeMAdjustedValue (accX accY xShadow yShadow : Wire) (env : ProverEnvironment Host) :
    Vector Host 254 :=
  let ax := (accX.eval env.toEnvironment).val % 2 ^ 256
  let ay := (accY.eval env.toEnvironment).val % 2 ^ 256
  let tw := (crt4DblSlopeRaw ax ay 1).1
  let bx := (crt4X3Raw tw ax ax).1
  let byv := (crt4V3Raw tw ax bx ay).1
  let xs := (xShadow.eval env.toEnvironment).val % 2 ^ 256
  let ys := (yShadow.eval env.toEnvironment).val % 2 ^ 256
  greedyAdjustedNatValue (crt4AddSlopeRaw bx byv xs ys 0 1).1

private theorem computesV_afterSlopeMAdjusted (accX accY xShadow yShadow : Wire) :
    ComputesV #[] (do
      let axD := readBitsAt accX 0 256
      let ayD := readBitsAt accY 0 256
      let twD0 ← dblSlopeLimbs axD ayD (constDigits 1 1)
      let twD := resizeDigits twD0 8
      let bxD ← x3Limbs twD axD axD
      let byD ← v3Limbs twD axD bxD ayD
      let mwD ← addSlopeLimbs bxD byD (readBitsAt xShadow 0 256) (readBitsAt yShadow 0 256)
        (constDigits 0 1) (constDigits 1 1)
      greedyAdjustedLimbs mwD) (afterSlopeMAdjustedValue accX accY xShadow yShadow) := by
  have hax := evalsBig_readBitsAt_F (S := #[]) accX 0 256
  have hay := evalsBig_readBitsAt_F (S := #[]) accY 0 256
  have hxs := evalsBig_readBitsAt_F (S := #[]) xShadow 0 256
  have hys := evalsBig_readBitsAt_F (S := #[]) yShadow 0 256
  simp only [zero_add, pow_zero, Nat.div_one, Nat.mul_one, numChunks, W] at hax hay hxs hys
  refine Computes.bind (computesBig_dblSlopeLimbs hax hay (evalsBig_constDigits 1 1)) ?_
  intro S1 twD h1 htwD
  have htw8 : EvalsBig S1 (resizeDigits twD 8) (fun e => ofNat (crt4DblSlopeRaw
      ((accX.eval e.toEnvironment).val % 2 ^ 256) ((accY.eval e.toEnvironment).val % 2 ^ 256) 1).1 8) :=
    evalsBig_resize_dbl htwD
  refine Computes.bind (computesBig_x3Limbs_raw htw8 (hax.mono h1) (hax.mono h1)) ?_
  intro S2 bxD h2 hbxD
  have h12 := h1.trans h2
  refine Computes.bind (computesBig_v3Limbs_raw (htw8.mono h2) (hax.mono h12) hbxD (hay.mono h12)) ?_
  intro S3 byD h3 hbyD
  have h13 := h12.trans h3
  refine Computes.bind (computesBig_addSlopeLimbs (hbxD.mono h3) hbyD
    (hxs.mono h13) (hys.mono h13) (evalsBig_constDigits 0 1) (evalsBig_constDigits 1 1)) ?_
  intro S4 mwD _ hmwD
  exact computesV_greedy_add hmwD

theorem eval_afterSlopeMAdjustedIR (accX accY xShadow yShadow : Wire) (env : ProverEnvironment Host) :
    (afterSlopeMAdjustedIR accX accY xShadow yShadow).eval env =
      afterSlopeMAdjustedValue accX accY xShadow yShadow env := by
  unfold afterSlopeMAdjustedIR
  exact IRLimbs.eval_ir_of_eq_toIR (sealIR_eq _)
    (computesV_afterSlopeMAdjusted accX accY xShadow yShadow) env

theorem eval_afterSlopeMAdjustedIR_congr (accX accY xShadow yShadow : Wire)
    {env env' : ProverEnvironment Host}
    (hax : accX.eval env.toEnvironment = accX.eval env'.toEnvironment)
    (hay : accY.eval env.toEnvironment = accY.eval env'.toEnvironment)
    (hxs : xShadow.eval env.toEnvironment = xShadow.eval env'.toEnvironment)
    (hys : yShadow.eval env.toEnvironment = yShadow.eval env'.toEnvironment) :
    (afterSlopeMAdjustedIR accX accY xShadow yShadow).eval env =
      (afterSlopeMAdjustedIR accX accY xShadow yShadow).eval env' := by
  rw [eval_afterSlopeMAdjustedIR, eval_afterSlopeMAdjustedIR]
  unfold afterSlopeMAdjustedValue
  rw [hax, hay, hxs, hys]

/-- Fused `nw` (from `cx`, `cy` computed in `M Host`) → `greedyAdjustedBits`
    without allocating `tw`, `bx`, `bysh`, `mw`, `cx`, `cy`, or `nw`. -/
def afterSlopeNAdjustedIR (accX accY xShadow yShadow : Wire) : Witgen.WitgenIR Host 254 :=
  sealIR do
    let axD := readBitsAt accX 0 256
    let ayD := readBitsAt accY 0 256
    let twD0 ← dblSlopeLimbs axD ayD (constDigits 1 1)
    let twD := resizeDigits twD0 8
    let bxD ← x3Limbs twD axD axD
    let byD ← v3Limbs twD axD bxD ayD
    let xsD := readBitsAt xShadow 0 256
    let ysD := readBitsAt yShadow 0 256
    let mwD0 ← addSlopeLimbs bxD byD xsD ysD (constDigits 0 1) (constDigits 1 1)
    let mwD := resizeDigits mwD0 8
    let cxD ← x3Limbs mwD bxD xsD
    let cyD ← v3Limbs mwD bxD cxD byD
    let nwD ← addSlopeLimbs bxD byD cxD cyD (constDigits 0 1) (constDigits 1 1)
    greedyAdjustedLimbs nwD

theorem isIR_afterSlopeNAdjustedIR (accX accY xShadow yShadow : Wire) :
    Challenge.WitgenIR.IsIR (afterSlopeNAdjustedIR accX accY xShadow yShadow) :=
  isIR_sealIR _

def afterSlopeNAdjustedValue (accX accY xShadow yShadow : Wire) (env : ProverEnvironment Host) :
    Vector Host 254 :=
  let ax := (accX.eval env.toEnvironment).val % 2 ^ 256
  let ay := (accY.eval env.toEnvironment).val % 2 ^ 256
  let tw := (crt4DblSlopeRaw ax ay 1).1
  let bx := (crt4X3Raw tw ax ax).1
  let byv := (crt4V3Raw tw ax bx ay).1
  let xs := (xShadow.eval env.toEnvironment).val % 2 ^ 256
  let ys := (yShadow.eval env.toEnvironment).val % 2 ^ 256
  let mw := (crt4AddSlopeRaw bx byv xs ys 0 1).1
  let cx := (crt4X3Raw mw bx xs).1
  let cy := (crt4V3Raw mw bx cx byv).1
  greedyAdjustedNatValue (crt4AddSlopeRaw bx byv cx cy 0 1).1

private theorem computesV_afterSlopeNAdjusted (accX accY xShadow yShadow : Wire) :
    ComputesV #[] (do
      let axD := readBitsAt accX 0 256
      let ayD := readBitsAt accY 0 256
      let twD0 ← dblSlopeLimbs axD ayD (constDigits 1 1)
      let twD := resizeDigits twD0 8
      let bxD ← x3Limbs twD axD axD
      let byD ← v3Limbs twD axD bxD ayD
      let xsD := readBitsAt xShadow 0 256
      let ysD := readBitsAt yShadow 0 256
      let mwD0 ← addSlopeLimbs bxD byD xsD ysD (constDigits 0 1) (constDigits 1 1)
      let mwD := resizeDigits mwD0 8
      let cxD ← x3Limbs mwD bxD xsD
      let cyD ← v3Limbs mwD bxD cxD byD
      let nwD ← addSlopeLimbs bxD byD cxD cyD (constDigits 0 1) (constDigits 1 1)
      greedyAdjustedLimbs nwD) (afterSlopeNAdjustedValue accX accY xShadow yShadow) := by
  have hax := evalsBig_readBitsAt_F (S := #[]) accX 0 256
  have hay := evalsBig_readBitsAt_F (S := #[]) accY 0 256
  have hxs := evalsBig_readBitsAt_F (S := #[]) xShadow 0 256
  have hys := evalsBig_readBitsAt_F (S := #[]) yShadow 0 256
  simp only [zero_add, pow_zero, Nat.div_one, Nat.mul_one, numChunks, W] at hax hay hxs hys
  refine Computes.bind (computesBig_dblSlopeLimbs hax hay (evalsBig_constDigits 1 1)) ?_
  intro S1 twD h1 htwD
  have htw8 : EvalsBig S1 (resizeDigits twD 8) (fun e => ofNat (crt4DblSlopeRaw
      ((accX.eval e.toEnvironment).val % 2 ^ 256) ((accY.eval e.toEnvironment).val % 2 ^ 256) 1).1 8) :=
    evalsBig_resize_dbl htwD
  refine Computes.bind (computesBig_x3Limbs_raw htw8 (hax.mono h1) (hax.mono h1)) ?_
  intro S2 bxD h2 hbxD
  have h12 := h1.trans h2
  refine Computes.bind (computesBig_v3Limbs_raw (htw8.mono h2) (hax.mono h12) hbxD (hay.mono h12)) ?_
  intro S3 byD h3 hbyD
  have h13 := h12.trans h3
  refine Computes.bind (computesBig_addSlopeLimbs (hbxD.mono h3) hbyD
    (hxs.mono h13) (hys.mono h13) (evalsBig_constDigits 0 1) (evalsBig_constDigits 1 1)) ?_
  intro S4 mwD h4 hmwD
  have hmw8 : EvalsBig S4 (resizeDigits mwD 8) (fun e => ofNat (crt4AddSlopeRaw
      (crt4X3Raw (crt4DblSlopeRaw ((accX.eval e.toEnvironment).val % 2 ^ 256)
        ((accY.eval e.toEnvironment).val % 2 ^ 256) 1).1
        ((accX.eval e.toEnvironment).val % 2 ^ 256) ((accX.eval e.toEnvironment).val % 2 ^ 256)).1
      (crt4V3Raw (crt4DblSlopeRaw ((accX.eval e.toEnvironment).val % 2 ^ 256)
        ((accY.eval e.toEnvironment).val % 2 ^ 256) 1).1
        ((accX.eval e.toEnvironment).val % 2 ^ 256)
        (crt4X3Raw (crt4DblSlopeRaw ((accX.eval e.toEnvironment).val % 2 ^ 256)
          ((accY.eval e.toEnvironment).val % 2 ^ 256) 1).1
          ((accX.eval e.toEnvironment).val % 2 ^ 256) ((accX.eval e.toEnvironment).val % 2 ^ 256)).1
        ((accY.eval e.toEnvironment).val % 2 ^ 256)).1
      ((xShadow.eval e.toEnvironment).val % 2 ^ 256)
      ((yShadow.eval e.toEnvironment).val % 2 ^ 256) 0 1).1 8) :=
    evalsBig_resize_add hmwD
  have h14 := h13.trans h4
  refine Computes.bind (computesBig_x3Limbs_raw hmw8 (hbxD.mono (h3.trans h4)) (hxs.mono h14)) ?_
  intro S5 cxD h5 hcxD
  have h15 := h14.trans h5
  refine Computes.bind (computesBig_v3Limbs_raw (hmw8.mono h5) (hbxD.mono (h3.trans (h4.trans h5))) hcxD (hbyD.mono (h4.trans h5))) ?_
  intro S6 cyD h6 hcyD
  refine Computes.bind (computesBig_addSlopeLimbs (hbxD.mono (h3.trans (h4.trans (h5.trans h6))))
    (hbyD.mono (h4.trans (h5.trans h6))) (hcxD.mono h6) hcyD
    (evalsBig_constDigits 0 1) (evalsBig_constDigits 1 1)) ?_
  intro S7 nwD _ hnwD
  exact computesV_greedy_add hnwD

theorem eval_afterSlopeNAdjustedIR (accX accY xShadow yShadow : Wire) (env : ProverEnvironment Host) :
    (afterSlopeNAdjustedIR accX accY xShadow yShadow).eval env =
      afterSlopeNAdjustedValue accX accY xShadow yShadow env := by
  unfold afterSlopeNAdjustedIR
  exact IRLimbs.eval_ir_of_eq_toIR (sealIR_eq _)
    (computesV_afterSlopeNAdjusted accX accY xShadow yShadow) env

theorem eval_afterSlopeNAdjustedIR_congr (accX accY xShadow yShadow : Wire)
    {env env' : ProverEnvironment Host}
    (hax : accX.eval env.toEnvironment = accX.eval env'.toEnvironment)
    (hay : accY.eval env.toEnvironment = accY.eval env'.toEnvironment)
    (hxs : xShadow.eval env.toEnvironment = xShadow.eval env'.toEnvironment)
    (hys : yShadow.eval env.toEnvironment = yShadow.eval env'.toEnvironment) :
    (afterSlopeNAdjustedIR accX accY xShadow yShadow).eval env =
      (afterSlopeNAdjustedIR accX accY xShadow yShadow).eval env' := by
  rw [eval_afterSlopeNAdjustedIR, eval_afterSlopeNAdjustedIR]
  unfold afterSlopeNAdjustedValue
  rw [hax, hay, hxs, hys]

/-- Fused next-state `dx` and `dy` directly from `(accX, accY, xShadow, yShadow)`. -/
private def afterNextXYProg (accX accY xShadow yShadow : Wire) :
    Witgen.M Host (Witgen.VExpr Host 2) := do
  let axD := readBitsAt accX 0 256
  let ayD := readBitsAt accY 0 256
  let twD0 ← dblSlopeLimbs axD ayD (constDigits 1 1)
  let twD := resizeDigits twD0 8
  let bxD ← x3Limbs twD axD axD
  let byD ← v3Limbs twD axD bxD ayD
  let xsD := readBitsAt xShadow 0 256
  let ysD := readBitsAt yShadow 0 256
  let mwD0 ← addSlopeLimbs bxD byD xsD ysD (constDigits 0 1) (constDigits 1 1)
  let mwD := resizeDigits mwD0 8
  let cxD ← x3Limbs mwD bxD xsD
  let cyD ← v3Limbs mwD bxD cxD byD
  let nwD0 ← addSlopeLimbs bxD byD cxD cyD (constDigits 0 1) (constDigits 1 1)
  let nwD := resizeDigits nwD0 8
  let dxD ← x3Limbs nwD bxD cxD
  let dyD ← v3Limbs nwD bxD dxD byD
  pure (.lit #v[limbF dxD 0 254, limbF dyD 0 254])

def afterNextXYIR (accX accY xShadow yShadow : Wire) : Witgen.WitgenIR Host 2 :=
  sealIR (afterNextXYProg accX accY xShadow yShadow)

theorem isIR_afterNextXYIR (accX accY xShadow yShadow : Wire) :
    Challenge.WitgenIR.IsIR (afterNextXYIR accX accY xShadow yShadow) :=
  isIR_sealIR _

def afterNextXYValue (accX accY xShadow yShadow : Wire) (env : ProverEnvironment Host) :
    Vector Host 2 :=
  let ax := (accX.eval env.toEnvironment).val % 2 ^ 256
  let ay := (accY.eval env.toEnvironment).val % 2 ^ 256
  let tw := (crt4DblSlopeRaw ax ay 1).1
  let bx := (crt4X3Raw tw ax ax).1
  let byv := (crt4V3Raw tw ax bx ay).1
  let xs := (xShadow.eval env.toEnvironment).val % 2 ^ 256
  let ys := (yShadow.eval env.toEnvironment).val % 2 ^ 256
  let mw := (crt4AddSlopeRaw bx byv xs ys 0 1).1
  let cx := (crt4X3Raw mw bx xs).1
  let cy := (crt4V3Raw mw bx cx byv).1
  let nw := (crt4AddSlopeRaw bx byv cx cy 0 1).1
  let dx := (crt4X3Raw nw bx cx).1
  let dy := (crt4V3Raw nw bx dx byv).1
  #v[((dx % 2 ^ 254 : ℕ) : Host), ((dy % 2 ^ 254 : ℕ) : Host)]

private theorem computesV_afterNextXY (accX accY xShadow yShadow : Wire) :
    ComputesV #[] (afterNextXYProg accX accY xShadow yShadow)
      (afterNextXYValue accX accY xShadow yShadow) := by
  unfold afterNextXYProg
  have hax := evalsBig_readBitsAt_F (S := #[]) accX 0 256
  have hay := evalsBig_readBitsAt_F (S := #[]) accY 0 256
  have hxs := evalsBig_readBitsAt_F (S := #[]) xShadow 0 256
  have hys := evalsBig_readBitsAt_F (S := #[]) yShadow 0 256
  simp only [zero_add, pow_zero, Nat.div_one, Nat.mul_one, numChunks, W] at hax hay hxs hys
  refine Computes.bind (computesBig_dblSlopeLimbs hax hay (evalsBig_constDigits 1 1)) ?_
  intro S1 twD h1 htwD
  have htw8 : EvalsBig S1 (resizeDigits twD 8) (fun e => ofNat (crt4DblSlopeRaw
      ((accX.eval e.toEnvironment).val % 2 ^ 256) ((accY.eval e.toEnvironment).val % 2 ^ 256) 1).1 8) :=
    evalsBig_resize_dbl htwD
  refine Computes.bind (computesBig_x3Limbs_raw htw8 (hax.mono h1) (hax.mono h1)) ?_
  intro S2 bxD h2 hbxD
  have h12 := h1.trans h2
  refine Computes.bind (computesBig_v3Limbs_raw (htw8.mono h2) (hax.mono h12) hbxD (hay.mono h12)) ?_
  intro S3 byD h3 hbyD
  have h13 := h12.trans h3
  refine Computes.bind (computesBig_addSlopeLimbs (hbxD.mono h3) hbyD
    (hxs.mono h13) (hys.mono h13) (evalsBig_constDigits 0 1) (evalsBig_constDigits 1 1)) ?_
  intro S4 mwD h4 hmwD
  have hmw8 : EvalsBig S4 (resizeDigits mwD 8) (fun e => ofNat (crt4AddSlopeRaw
      (crt4X3Raw (crt4DblSlopeRaw ((accX.eval e.toEnvironment).val % 2 ^ 256)
        ((accY.eval e.toEnvironment).val % 2 ^ 256) 1).1
        ((accX.eval e.toEnvironment).val % 2 ^ 256) ((accX.eval e.toEnvironment).val % 2 ^ 256)).1
      (crt4V3Raw (crt4DblSlopeRaw ((accX.eval e.toEnvironment).val % 2 ^ 256)
        ((accY.eval e.toEnvironment).val % 2 ^ 256) 1).1
        ((accX.eval e.toEnvironment).val % 2 ^ 256)
        (crt4X3Raw (crt4DblSlopeRaw ((accX.eval e.toEnvironment).val % 2 ^ 256)
          ((accY.eval e.toEnvironment).val % 2 ^ 256) 1).1
          ((accX.eval e.toEnvironment).val % 2 ^ 256) ((accX.eval e.toEnvironment).val % 2 ^ 256)).1
        ((accY.eval e.toEnvironment).val % 2 ^ 256)).1
      ((xShadow.eval e.toEnvironment).val % 2 ^ 256)
      ((yShadow.eval e.toEnvironment).val % 2 ^ 256) 0 1).1 8) :=
    evalsBig_resize_add hmwD
  have h14 := h13.trans h4
  refine Computes.bind (computesBig_x3Limbs_raw hmw8 (hbxD.mono (h3.trans h4)) (hxs.mono h14)) ?_
  intro S5 cxD h5 hcxD
  have h15 := h14.trans h5
  refine Computes.bind (computesBig_v3Limbs_raw (hmw8.mono h5) (hbxD.mono (h3.trans (h4.trans h5))) hcxD (hbyD.mono (h4.trans h5))) ?_
  intro S6 cyD h6 hcyD
  refine Computes.bind (computesBig_addSlopeLimbs (hbxD.mono (h3.trans (h4.trans (h5.trans h6))))
    (hbyD.mono (h4.trans (h5.trans h6))) (hcxD.mono h6) hcyD
    (evalsBig_constDigits 0 1) (evalsBig_constDigits 1 1)) ?_
  intro S7 nwD h7 hnwD
  have hnw8 : EvalsBig S7 (resizeDigits nwD 8) (fun e =>
      let ax := (accX.eval e.toEnvironment).val % 2 ^ 256
      let ay := (accY.eval e.toEnvironment).val % 2 ^ 256
      let tw := (crt4DblSlopeRaw ax ay 1).1
      let bx := (crt4X3Raw tw ax ax).1
      let byv := (crt4V3Raw tw ax bx ay).1
      let xs := (xShadow.eval e.toEnvironment).val % 2 ^ 256
      let ys := (yShadow.eval e.toEnvironment).val % 2 ^ 256
      let mw := (crt4AddSlopeRaw bx byv xs ys 0 1).1
      let cx := (crt4X3Raw mw bx xs).1
      let cy := (crt4V3Raw mw bx cx byv).1
      ofNat (crt4AddSlopeRaw bx byv cx cy 0 1).1 8) :=
    evalsBig_resize_add hnwD
  have hbx7 := hbxD.mono (h3.trans (h4.trans (h5.trans (h6.trans h7))))
  have hby7 := hbyD.mono (h4.trans (h5.trans (h6.trans h7)))
  refine Computes.bind (computesBig_x3Limbs_raw hnw8 hbx7 (hcxD.mono (h6.trans h7))) ?_
  intro S8 dxD h8 hdxD
  refine Computes.bind (computesBig_v3Limbs_raw (hnw8.mono h8) (hbx7.mono h8) hdxD (hby7.mono h8)) ?_
  intro S9 dyD h9 hdyD
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hi2 : i = 0 ∨ i = 1 := by omega
  rcases hi2 with rfl | rfl
  · exact (evalsF_limbF (hdxD.mono h9) 0 254).congr fun e => by
      simp only [afterNextXYValue, lval_ofNat, pow_zero, Nat.div_one, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero]
      have hdvd : (2 : ℕ) ^ 254 ∣ base ^ 8 := by
        rw [show base = 2 ^ 32 by simp [base, W], ← pow_mul]
        exact Nat.pow_dvd_pow 2 (by norm_num)
      rw [Nat.mod_mod_of_dvd _ hdvd]
  · exact (evalsF_limbF hdyD 0 254).congr fun e => by
      simp only [afterNextXYValue, lval_ofNat, pow_zero, Nat.div_one, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
      have hdvd : (2 : ℕ) ^ 254 ∣ base ^ 8 := by
        rw [show base = 2 ^ 32 by simp [base, W], ← pow_mul]
        exact Nat.pow_dvd_pow 2 (by norm_num)
      rw [Nat.mod_mod_of_dvd _ hdvd]

theorem eval_afterNextXYIR (accX accY xShadow yShadow : Wire) (env : ProverEnvironment Host) :
    (afterNextXYIR accX accY xShadow yShadow).eval env =
      afterNextXYValue accX accY xShadow yShadow env := by
  unfold afterNextXYIR
  exact IRLimbs.eval_ir_of_eq_toIR (sealIR_eq (afterNextXYProg accX accY xShadow yShadow))
    (computesV_afterNextXY accX accY xShadow yShadow) env

private def afterNextXYOf (ax ay xs ys : ℕ) : Vector Host 2 :=
  let tw := (crt4DblSlopeRaw ax ay 1).1
  let bx := (crt4X3Raw tw ax ax).1
  let byv := (crt4V3Raw tw ax bx ay).1
  let mw := (crt4AddSlopeRaw bx byv xs ys 0 1).1
  let cx := (crt4X3Raw mw bx xs).1
  let cy := (crt4V3Raw mw bx cx byv).1
  let nw := (crt4AddSlopeRaw bx byv cx cy 0 1).1
  let dx := (crt4X3Raw nw bx cx).1
  let dy := (crt4V3Raw nw bx dx byv).1
  #v[((dx % 2 ^ 254 : ℕ) : Host), ((dy % 2 ^ 254 : ℕ) : Host)]

private theorem afterNextXYValue_eq_of (accX accY xShadow yShadow : Wire)
    (env : ProverEnvironment Host) :
    afterNextXYValue accX accY xShadow yShadow env =
      afterNextXYOf
        ((accX.eval env.toEnvironment).val % 2 ^ 256)
        ((accY.eval env.toEnvironment).val % 2 ^ 256)
        ((xShadow.eval env.toEnvironment).val % 2 ^ 256)
        ((yShadow.eval env.toEnvironment).val % 2 ^ 256) := rfl

theorem eval_afterNextXYIR_congr (accX accY xShadow yShadow : Wire)
    {env env' : ProverEnvironment Host}
    (hax : accX.eval env.toEnvironment = accX.eval env'.toEnvironment)
    (hay : accY.eval env.toEnvironment = accY.eval env'.toEnvironment)
    (hxs : xShadow.eval env.toEnvironment = xShadow.eval env'.toEnvironment)
    (hys : yShadow.eval env.toEnvironment = yShadow.eval env'.toEnvironment) :
    (afterNextXYIR accX accY xShadow yShadow).eval env =
      (afterNextXYIR accX accY xShadow yShadow).eval env' := by
  rw [eval_afterNextXYIR, eval_afterNextXYIR, afterNextXYValue_eq_of, afterNextXYValue_eq_of,
    hax, hay, hxs, hys]


theorem greedyAdjustedNatValue_eq (env : ProverEnvironment Host) (L : ℕ) (hL : L < Dual.greedyQ) :
    greedyAdjustedNatValue L = Dual.greedyAdjustedValue (constWire L) env := by
  unfold greedyAdjustedNatValue Dual.greedyAdjustedValue Dual.adjustedDigits Dual.greedyAdjustedTarget
  have hlt_p : L + Dual.greedyOffsetNat < scalarPrime := by
    have : Dual.greedyQ + Dual.greedyOffsetNat < scalarPrime := by decide
    omega
  have hlt_256 : L + Dual.greedyOffsetNat < 2 ^ 256 := by
    have : Dual.greedyQ + Dual.greedyOffsetNat < 2 ^ 256 := by decide
    omega
  have hval : ((constWire L + constWire Dual.greedyOffsetNat).eval env.toEnvironment).val % 2 ^ 256 =
      L + Dual.greedyOffsetNat := by
    simp only [constWire, circuit_norm, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt_p]
    exact Nat.mod_eq_of_lt hlt_256
  rw [hval]

end Solution.BabyJubJubScalarMulBLS12381.Folding.LimbFusion
