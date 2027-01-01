import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenF

set_option maxRecDepth 4096

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.WitgenNat
open Solution.BabyJubJubScalarMulFixedBaseGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontFermat

def montY3TableSignedProgram (lam x2 x3 : Word 254) (sign : Wire) (v negV : Word 254) :
    M K (VExpr K 509) := do
  let lamD := wordDigits lam
  let x2D := wordDigits x2
  let x3D := wordDigits x3
  let y2D ← selectP (limbBitE 1 [sign] 0) (wordDigits v) (wordDigits negV)
  let p2 ← mulP lamD x2D
  let p3 ← mulP lamD x3D
  let num ← addP p2 (constDigits (baseOff * q) 16) (uc 0)
  let den ← addP p3 y2D (uc 0)
  let diffB ← subP num den (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return pairBitsOut qr.2 qr.1

def montY3TableSignedValue (lam x2 x3 : Word 254) (sign : Wire) (v negV : Word 254)
    (env : ProverEnvironment K) : Vector K 509 :=
  let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV
             else wordVal env.toEnvironment v
  let p := montY3TableSignedRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x2)
    (wordVal env.toEnvironment x3) vy2
  pairBitsVec p.1 p.2

theorem computesV_montY3TableSignedProgram (lam x2 x3 : Word 254) (sign : Wire) (v negV : Word 254) :
    ComputesV #[] (montY3TableSignedProgram lam x2 x3 sign v negV)
      (montY3TableSignedValue lam x2 x3 sign v negV) := by
  unfold montY3TableSignedProgram
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx2 := evalsBig_wordDigits (S := #[]) x2
  have hx3 := evalsBig_wordDigits (S := #[]) x3
  have hv := evalsBig_wordDigits (S := #[]) v
  have hnegV := evalsBig_wordDigits (S := #[]) negV
  have hsign : EvalsU #[] (limbBitE 1 [sign] 0) (fun env => (sign.eval env.toEnvironment).val) := by
    refine (evalsU_limbBitE 1 [sign] 0).congr fun env => ?_
    simp [limbBitN, limbVals, Nat.mod_eq_of_lt (f2_val_lt _)]
  refine Computes.bind (computesBig_selectP (wordDigits v) (limbBitE 1 [sign] 0) (wordDigits negV)
    hv hnegV hsign (by simp [wordDigits])) fun S0 y2D hS0 hy2 => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono hS0) (hx2.mono hS0)) fun S1 p2 hS1 hp2 => ?_
  have h01 := hS0.trans hS1
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono h01) (hx3.mono h01)) fun S2 p3 hS2 hp3 => ?_
  have h02 := h01.trans hS2
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp2.mono hS2) (evalsBig_constDigits (baseOff * q) 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S3 num hS3 hnum => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp3.mono hS3) (hy2.mono ((hS1.trans hS2).trans hS3))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S4 den hS4 hden => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hnum.mono hS4) hden
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  exact Computes.pure ((evalsV_pairBitsOut hqr.2 hqr.1).congr fun env => by
    simp only [montY3TableSignedValue, montY3TableSignedRaw]
    split_ifs <;> rfl)

def montY3TableSignedIR (lam x2 x3 : Word 254) (sign : Wire) (v negV : Word 254) :
    Witgen.WitgenIR K 509 := sealIR (montY3TableSignedProgram lam x2 x3 sign v negV)

theorem isIR_montY3TableSignedIR (lam x2 x3 : Word 254) (sign : Wire) (v negV : Word 254) :
    Challenge.WitgenIR.IsIR (montY3TableSignedIR lam x2 x3 sign v negV) := isIR_sealIR _

theorem eval_montY3TableSignedIR (lam x2 x3 : Word 254) (sign : Wire) (v negV : Word 254)
    (env : ProverEnvironment K) :
    (montY3TableSignedIR lam x2 x3 sign v negV).eval env =
      montY3TableSignedValue lam x2 x3 sign v negV env := by
  rw [montY3TableSignedIR, sealIR_eq]
  exact (computesV_montY3TableSignedProgram lam x2 x3 sign v negV).toIR env

theorem eval_montY3TableSignedIR_congr (lam x2 x3 : Word 254) (sign : Wire) (v negV : Word 254)
    {env env' : ProverEnvironment K}
    (hlam : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (hx2 : ∀ i (hi : i < 254), x2[i].eval env.toEnvironment = x2[i].eval env'.toEnvironment)
    (hx3 : ∀ i (hi : i < 254), x3[i].eval env.toEnvironment = x3[i].eval env'.toEnvironment)
    (hs : sign.eval env.toEnvironment = sign.eval env'.toEnvironment)
    (hv : ∀ i (hi : i < 254), v[i].eval env.toEnvironment = v[i].eval env'.toEnvironment)
    (hnegV : ∀ i (hi : i < 254), negV[i].eval env.toEnvironment = negV[i].eval env'.toEnvironment) :
    (montY3TableSignedIR lam x2 x3 sign v negV).eval env =
    (montY3TableSignedIR lam x2 x3 sign v negV).eval env' := by
  rw [eval_montY3TableSignedIR, eval_montY3TableSignedIR]
  have h := fun {w} (x : Word w) (hx : ∀ i (hi : i < w), x[i].eval env.toEnvironment = x[i].eval env'.toEnvironment) => wordVal_congr x hx
  simp only [montY3TableSignedValue, h lam hlam, h x2 hx2, h x3 hx3, hs, h v hv, h negV hnegV]

/-- The previous chord is available in prover expressions, so only its final
ordinate and quotient need dedicated witness allocations. -/
structure History where
  lam : Word 254
  x2 : Word 254
  sign : Wire
  v : Word 254
  negV : Word 254

def History.eval (p : History) (x1 : Word 254) (env : Environment K) : ℕ × ℕ :=
  let y := if (p.sign.eval env).val = 0 then wordVal env p.negV else wordVal env p.v
  montY3DeferredRaw (wordVal env p.lam) (wordVal env p.x2) (wordVal env x1) y qOff

def History.Reads (m : ℕ) (p : History) : Prop :=
  ReadsW m p.lam ∧ ReadsW m p.x2 ∧ GF2Core.Reads m p.sign ∧ ReadsW m p.v ∧ ReadsW m p.negV

theorem History.eval_congr (p : History) (x1 : Word 254) {m : ℕ} (hp : p.Reads m)
    (hx : ReadsW m x1) (env env' : ProverEnvironment K)
    (he : env.AgreesBelow m env') :
    p.eval x1 env.toEnvironment = p.eval x1 env'.toEnvironment := by
  have h := fun {w} (x : Word w) (h : ReadsW m x) =>
    wordVal_congr x (fun i hi => h i hi env env' he)
  simp only [History.eval, h p.lam hp.1, h p.x2 hp.2.1, h x1 hx, hp.2.2.1 env env' he,
    h p.v hp.2.2.2.1, h p.negV hp.2.2.2.2]

theorem History.Reads.mono {m n : ℕ} {p : History} (hp : p.Reads m) (h : m ≤ n) : p.Reads n :=
  ⟨hp.1.mono h, hp.2.1.mono h, hp.2.2.1.mono h, hp.2.2.2.1.mono h, hp.2.2.2.2.mono h⟩

def historySlopeProgram (x1 : Word 254) (prev : History) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) : M K (VExpr K 510) := do
  let lamD := wordDigits prev.lam
  let x2D := wordDigits prev.x2
  let x3D := wordDigits x1
  let y2D ← selectP (limbBitE 1 [prev.sign] 0) (wordDigits prev.v) (wordDigits prev.negV)
  let p2 ← mulP lamD x2D
  let p3 ← mulP lamD x3D
  let num ← addP p2 (constDigits (baseOff * q) 16) (uc 0)
  let den ← addP p3 y2D (uc 0)
  let diffB ← subP num den (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  let lhsQ ← addP (constDigits (2 * qOff) 9) qr.1 (uc 0)
  let rhsQ ← addP (constDigits baseOff 9) (constDigits qOff 9) (uc 0)
  let qNextB ← subP lhsQ rhsQ (uc 0)
  let x1D := wordDigits x1
  let y1D := resizeDigits qr.2 8
  let q1D := resizeDigits qNextB.1 9
  let x2D := wordDigits x2
  let y2D ← selectP (limbBitE 1 [sign] 0) (wordDigits v) (wordDigits negV)
  let dxD ← subModQProg x2D x1D
  let dyD ← subModQProg y2D y1D
  let lamL ← quotientP (L8.ofList dyD) (L8.ofList dxD)
  let lamD := lamL.toList
  let p2 ← mulP lamD x2D
  let p1 ← mulP lamD x1D
  let num1 ← addP p2 y1D (uc 0)
  let num ← addP num1 (constDigits (baseOff * q) 16) (uc 0)
  let den ← addP p1 y2D (uc 0)
  let diffB ← subP num den (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  let kSum ← addP qr.1 q1D (uc 0)
  let kCompB ← subP kSum (constDigits (qOff - baseOff) 9) (uc 0)
  return pairBitsOut510 lamD kCompB.1

def historySlopeValue (x1 : Word 254) (prev : History) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) (env : ProverEnvironment K) : Vector K 510 :=
  let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
  let p := divModQDeferredCompRaw (wordVal env.toEnvironment x1) (prev.eval x1 env.toEnvironment).1
    (prev.eval x1 env.toEnvironment).2 (wordVal env.toEnvironment x2) vy2
  pairBitsVec510 p.1 p.2

theorem computesV_historySlopeProgram (x1 : Word 254) (prev : History) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) :
    ComputesV #[] (historySlopeProgram x1 prev x2 sign v negV)
      (historySlopeValue x1 prev x2 sign v negV) := by
  unfold historySlopeProgram
  have hlam := evalsBig_wordDigits (S := #[]) prev.lam
  have hx2 := evalsBig_wordDigits (S := #[]) prev.x2
  have hx3 := evalsBig_wordDigits (S := #[]) x1
  have hv := evalsBig_wordDigits (S := #[]) prev.v
  have hnegV := evalsBig_wordDigits (S := #[]) prev.negV
  have hsign : EvalsU #[] (limbBitE 1 [prev.sign] 0) (fun env => (prev.sign.eval env.toEnvironment).val) := by
    refine (evalsU_limbBitE 1 [prev.sign] 0).congr fun env => ?_
    simp [limbBitN, limbVals, Nat.mod_eq_of_lt (f2_val_lt _)]
  refine Computes.bind (computesBig_selectP (wordDigits prev.v) (limbBitE 1 [prev.sign] 0) (wordDigits prev.negV)
    hv hnegV hsign (by simp [wordDigits])) fun S0 y2D hS0 hy2 => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono hS0) (hx2.mono hS0)) fun S1 p2 hS1 hp2 => ?_
  have h01 := hS0.trans hS1
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono h01) (hx3.mono h01)) fun S2 p3 hS2 hp3 => ?_
  have h02 := h01.trans hS2
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp2.mono hS2) (evalsBig_constDigits (baseOff * q) 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S3 num hS3 hnum => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp3.mono hS3) (hy2.mono ((hS1.trans hS2).trans hS3))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S4 den hS4 hden => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hnum.mono hS4) hden
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_constDigits (2 * qOff) 9) hqr.1
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S7 lhsQ hS7 hlhsQ => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_constDigits baseOff 9) (evalsBig_constDigits qOff 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S8 rhsQ hS8 hrhsQ => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hlhsQ.mono hS8) hrhsQ
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S9 qNextB hS9 hqNext => ?_
  have hy1 : EvalsBig S9 (resizeDigits qr.2 8)
      (fun env => ofNat (prev.eval x1 env.toEnvironment).1 8) :=
    (evalsBig_resizeDigits (hqr.2.mono ((hS7.trans hS8).trans hS9)) 8).congr fun env => by
      simp only [History.eval, montY3DeferredRaw]
      split_ifs <;> rfl
  have hq1 : EvalsBig S9 (resizeDigits qNextB.1 9)
      (fun env => ofNat (prev.eval x1 env.toEnvironment).2 9) :=
    (evalsBig_resizeDigits hqNext.1 9).congr fun env => by
      simp only [History.eval, montY3DeferredRaw]
      split_ifs <;> rfl
  have hx1 := evalsBig_wordDigits (S := S9) x1
  have hx2 := evalsBig_wordDigits (S := S9) x2
  have hv := evalsBig_wordDigits (S := S9) v
  have hnegV := evalsBig_wordDigits (S := S9) negV
  have hsign : EvalsU S9 (limbBitE 1 [sign] 0) (fun env => (sign.eval env.toEnvironment).val) := by
    refine (evalsU_limbBitE 1 [sign] 0).congr fun env => ?_
    simp [limbBitN, limbVals, Nat.mod_eq_of_lt (f2_val_lt _)]
  refine Computes.bind (computesBig_selectP (wordDigits v) (limbBitE 1 [sign] 0) (wordDigits negV)
    hv hnegV hsign (by simp [wordDigits])) fun S0 y2D hS0 hy2 => ?_
  have hx1' := hx1.mono hS0
  have hy1' := hy1.mono hS0
  have hq1' := hq1.mono hS0
  have hx2' := hx2.mono hS0
  refine Computes.bind (computesBig_subModQProg hx2' hx1') fun S1 dxD hS1 hdx => ?_
  refine Computes.bind (computesBig_subModQProg (hy2.mono hS1) (hy1'.mono hS1)) fun S2 dyD hS2 hdy => ?_
  have hdxLen : dxD.length = 8 := by
    rw [← hdx.1 dummyProverEnv]; exact (subModQRaw_bounded_len _ _).2
  have hdyLen : dyD.length = 8 := by
    rw [← hdy.1 dummyProverEnv]; exact (subModQRaw_bounded_len _ _).2
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList hdy hdyLen) (evalsL8_ofList (hdx.mono hS2) hdxLen))
    fun S3 lamL hS3 hlamL => ?_
  have hlamB : ∀ env : ProverEnvironment K,
      (quotientLimbs
        (limbsOfDigits (subModQRaw
          (if (sign.eval env.toEnvironment).val = 0 then ofNat (wordVal env.toEnvironment negV) 8
           else ofNat (wordVal env.toEnvironment v) 8)
          (ofNat (prev.eval x1 env.toEnvironment).1 8)))
        (limbsOfDigits (subModQRaw (ofNat (wordVal env.toEnvironment x2) 8) (ofNat (wordVal env.toEnvironment x1) 8)))).Bounded := by
    intro env
    have h1 : WitgenNat.Bounded (subModQRaw
          (if (sign.eval env.toEnvironment).val = 0 then ofNat (wordVal env.toEnvironment negV) 8
           else ofNat (wordVal env.toEnvironment v) 8)
          (ofNat (prev.eval x1 env.toEnvironment).1 8)) ∧
        (subModQRaw
          (if (sign.eval env.toEnvironment).val = 0 then ofNat (wordVal env.toEnvironment negV) 8
           else ofNat (wordVal env.toEnvironment v) 8)
          (ofNat (prev.eval x1 env.toEnvironment).1 8)).length = 8 := by
      split_ifs <;> exact subModQRaw_bounded_len _ _
    have h2 := subModQRaw_bounded_len (ofNat (wordVal env.toEnvironment x2) 8) (ofNat (wordVal env.toEnvironment x1) 8)
    exact (quotientLimbs_spec _ _ (limbsOfDigits_spec h1.1 h1.2).1 (limbsOfDigits_spec h2.1 h2.2).1).1
  have hlamBig := evalsBig_toList hlamL hlamB
  have h13 := (hS1.trans hS2).trans hS3
  refine Computes.bind (computesBig_mulP _ _ hlamBig (hx2'.mono h13)) fun S4 p2 hS4 hp2 => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlamBig.mono hS4) (hx1'.mono (h13.trans hS4))) fun S5 p1 hS5 hp1 => ?_
  have h15 := (h13.trans hS4).trans hS5
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp2.mono hS5) (hy1'.mono h15)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S6 num1 hS6 hnum1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hnum1 (evalsBig_constDigits (baseOff * q) 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S7 num hS7 hnum => ?_
  have h57 := hS6.trans hS7
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp1.mono h57) (hy2.mono (h15.trans h57))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S8 den hS8 hden => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hnum.mono hS8) hden
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S9 diffB hS9 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S10 qr hS10 hqr => ?_
  have h1_10 := (((h15.trans h57).trans hS8).trans hS9).trans hS10
  refine Computes.bind (computesBig_addP _ _ (uc 0) hqr.1 (hq1'.mono h1_10)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S11 kSum hS11 hkSum => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hkSum (evalsBig_constDigits (qOff - baseOff) 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S12 kCompB hS12 hkComp => ?_
  have h3_12 := (((((((hS4.trans hS5).trans h57).trans hS8).trans hS9).trans hS10).trans hS11).trans hS12)
  exact Computes.pure ((evalsV_pairBitsOut510 (hlamBig.mono h3_12) hkComp.1).congr fun env => by
    simp only [historySlopeValue, divModQDeferredCompRaw]
    split_ifs <;> rfl)

def historySlopeIR (x1 : Word 254) (prev : History) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) :
    Witgen.WitgenIR K 510 := sealIR (historySlopeProgram x1 prev x2 sign v negV)

theorem isIR_historySlopeIR (x1 : Word 254) (prev : History) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) :
    Challenge.WitgenIR.IsIR (historySlopeIR x1 prev x2 sign v negV) := isIR_sealIR _

theorem eval_historySlopeIR (x1 : Word 254) (prev : History) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) (env : ProverEnvironment K) :
    (historySlopeIR x1 prev x2 sign v negV).eval env =
      historySlopeValue x1 prev x2 sign v negV env := by
  rw [historySlopeIR, sealIR_eq]
  exact (computesV_historySlopeProgram x1 prev x2 sign v negV).toIR env

theorem eval_historySlopeIR_congr (x1 : Word 254) (prev : History) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254)
    {env env' : ProverEnvironment K}
    (hx1 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (hp : prev.eval x1 env.toEnvironment = prev.eval x1 env'.toEnvironment)
    (hx2 : ∀ i (hi : i < 254), x2[i].eval env.toEnvironment = x2[i].eval env'.toEnvironment)
    (hs : sign.eval env.toEnvironment = sign.eval env'.toEnvironment)
    (hv : ∀ i (hi : i < 254), v[i].eval env.toEnvironment = v[i].eval env'.toEnvironment)
    (hnegV : ∀ i (hi : i < 254), negV[i].eval env.toEnvironment = negV[i].eval env'.toEnvironment) :
    (historySlopeIR x1 prev x2 sign v negV).eval env =
    (historySlopeIR x1 prev x2 sign v negV).eval env' := by
  rw [eval_historySlopeIR, eval_historySlopeIR]
  simp only [historySlopeValue, wordVal_congr x1 hx1, hp, wordVal_congr x2 hx2, hs, wordVal_congr v hv, wordVal_congr negV hnegV]

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenF
