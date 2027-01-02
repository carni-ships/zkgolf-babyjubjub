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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.DoubleYHint
import Solution.BabyJubJubScalarMulGF2.ShadowSelectorReader

namespace GF2BatchTileTree.ShadowAddLamReader
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.MontIR
open Solution.BabyJubJubScalarMulGF2.MontFermat
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open GF2BatchTileTree.ShadowSelectorReader GF2OddTransfer
open Specs.BabyJubJub (q)
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000


private theorem length_addc : ∀ (a b : List ℕ) (c : ℕ),
    (addc a b c).length = max a.length b.length + 1
  | [], [], _ => by simp [addc]
  | [], _ :: bs, c => by simp [addc, length_addc [] bs _]
  | _ :: as, [], c => by simp [addc, length_addc as [] _]
  | _ :: as, _ :: bs, c => by simp only [addc, List.length_cons, length_addc as bs _]; omega

private theorem quotientLimbs_bounded_ofLen {a b : List ℕ}
    (ha : Bounded a) (hb : Bounded b) (hla : a.length = 8) (hlb : b.length = 8) :
    (quotientLimbs (limbsOfDigits a) (limbsOfDigits b)).Bounded :=
  (quotientLimbs_spec _ _
    (limbsOfDigits_spec ha hla).1 (limbsOfDigits_spec hb hlb).1).1

private theorem lval_lt_pow_base : ∀ {xs : List ℕ}, Bounded xs → lval xs < base ^ xs.length
  | [], _ => by simp [lval]
  | d :: ds, h => by
    have hd : d < base := h d List.mem_cons_self
    have hds : Bounded ds := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ih := lval_lt_pow_base hds
    simp only [lval, List.length_cons, pow_succ']
    have h1 : d + base * lval ds < base + base * lval ds := Nat.add_lt_add_right hd _
    have h2 : base + base * lval ds = base * (lval ds + 1) := by ring
    have h3 : base * (lval ds + 1) ≤ base * base ^ ds.length :=
      Nat.mul_le_mul_left base (Nat.succ_le_of_lt ih)
    exact lt_of_lt_of_le (h2 ▸ h1) h3

private theorem divmod_rem_take8_len_of_len' {xs : List ℕ} (hB : Bounded xs) (hle : xs.length ≤ 16) :
    ((divmod (ofNat q 8) xs 16 9 512).2.take 8).length = 8 := by
  have hlt := lval_lt_pow_base hB
  have hbp : base ^ 16 = 2 ^ 512 := by rw [base_pow]; simp [W]
  have hlt' : lval xs < 2 ^ 512 := lt_of_lt_of_le hlt (hbp ▸ Nat.pow_le_pow_right GF2Witgen.base_pos hle)
  have hdm := divmod_spec (ofNat q 8) xs 512 16 9 (bounded_ofNat q 8) hB
    (by rw [lval_ofNat_of_lt q_lt_base8]; exact q_pos)
    (by rw [length_ofNat]; norm_num) hlt' pow512_le_base16
  rw [List.length_take, hdm.2.2.2.1]; rfl

private theorem bounded_take {xs : List ℕ} (hB : Bounded xs) (k : ℕ) : Bounded (xs.take k) :=
  fun x hx => hB x (List.mem_of_mem_take hx)

private theorem evalsBig_take {S : Array (Step K)} {ds : List (U64Expr K)} {dv}
    (h : EvalsBig S ds dv) (k : ℕ) :
    EvalsBig S (ds.take k) (fun env => (dv env).take k) := by
  refine ⟨fun env => ?_, fun env => bounded_take (h.bounded env) k, fun i hi => ?_⟩
  · simp [List.length_take, h.length_eq env]
  · have hik : i < k := by simp [List.length_take] at hi; omega
    have hilen : i < ds.length := by simp [List.length_take] at hi; omega
    have hev := h.evals i hilen
    simpa [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hik] using hev

private theorem bounded_padNat {xs : List ℕ} (hB : Bounded xs) (k : ℕ) : Bounded (padNat xs k) := by
  intro d hd
  rw [padNat, List.mem_append] at hd
  rcases hd with h1 | h2
  · exact hB d h1
  · rw [List.mem_replicate] at h2; rw [h2.2]; exact WitgenNat.base_pos

private def dummyEnv : ProverEnvironment K :=
  ProverEnvironment.mk ⟨fun _ => 0, fun _ _ => #[]⟩ (ProverHint.empty K)

private theorem evalsBig_padDigits {S : Array (Step K)} {ds : List (U64Expr K)} {dv}
    (h : EvalsBig S ds dv) (k : ℕ) :
    EvalsBig S (padDigits ds k) (fun env => padNat (dv env) k) := by
  refine ⟨fun env => by simp [padDigits, padNat, h.length_eq env],
    fun env => bounded_padNat (h.bounded env) k, fun i hi => ?_⟩
  have hi' : i < ds.length + k := by simpa [padDigits] using hi
  by_cases hlt : i < ds.length
  · have hidx : (padDigits ds k)[i]'hi = ds[i]'hlt := by
      simp [padDigits, List.getElem_append_left hlt]
    rw [hidx]
    refine (h.evals i hlt).congr fun env => ?_
    have hlt' : i < (dv env).length := by rw [h.length_eq env]; exact hlt
    simp [padNat, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
  · have hge : ds.length ≤ i := Nat.le_of_not_lt hlt
    have hidx : (padDigits ds k)[i]'hi = uc 0 := by
      simp [padDigits, List.getElem_append_right hge]
    rw [hidx]
    refine (EvalsU.uc 0 (by norm_num)).congr fun env => ?_
    have hge' : (dv env).length ≤ i := by rw [h.length_eq env]; exact hge
    have hlt2 : i - (dv env).length < k := by rw [h.length_eq env]; omega
    simp [padNat, List.getD_eq_getElem?_getD, List.getElem?_append_right hge', hlt2]


/-- The live `isDbl = skipDiv = 0` witness computation, reading u2/v2 from selector expressions. -/
def selectedAddLamFirstProgram (u1 v1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (helper : Word 255) : M K (VExpr K 510) := do
  let u1D := wordDigits u1
  let v1D := wordDigits v1
  let u2D := selectedDigits flags sign rows 0
  let v2D := selectedDigits flags sign rows 254
  let v2q ← addP v2D qDigits (uc 0)
  let num ← subP v2q v1D (uc 0)
  let numQR ← divmodP qDigits (padDigits num.1 7) 16 9 512
  let u2q ← addP u2D qDigits (uc 0)
  let den ← subP u2q u1D (uc 0)
  let denQR ← divmodP qDigits den.1 16 9 512
  let lamL ← quotientP (L8.ofList (numQR.2.take 8)) (L8.ofList (denQR.2.take 8))
  let lamD := lamL.toList
  let lamU2 ← mulP lamD u2D
  let lhs0 ← addP (lamU2.take 16) v1D (uc 0)
  let lhs ← addP lhs0 (constDigits dblBiasQ 16) (uc 0)
  let lamU1 ← mulP lamD u1D
  let rhs ← addP (lamU1.take 16) (padDigits v2D 8) (uc 0)
  let diff ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diff.1 16 9 512
  let s1 ← addP qr.1 (CombinedWitness.digits helper) (uc 0)
  let s2 ← addP s1 (constDigits (3 * 2^254) 8) (uc 0)
  return pairBitsOut510 lamD s2

def selectedAddLamRaw (u1 v1 u2 v2 : List ℕ) : List ℕ × List ℕ :=
  let num := padNat (subb (addc v2 (ofNat q 8) 0) v1 0) 7
  let den := subb (addc u2 (ofNat q 8) 0) u1 0
  let nd := (divmod (ofNat q 8) num 16 9 512).2.take 8
  let dd := (divmod (ofNat q 8) den 16 9 512).2.take 8
  let lam := digitsOfLimbs (quotientLimbs (limbsOfDigits nd) (limbsOfDigits dd))
  let lhs := addc (addc ((WitgenNat.mul lam u2).take 16) v1 0) (ofNat dblBiasQ 16) 0
  let rhs := addc ((WitgenNat.mul lam u1).take 16) (padNat v2 8) 0
  (lam, (divmod (ofNat q 8) (subb lhs rhs 0) 16 9 512).1)

def selectedAddLamValue (u1 v1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (helper : Word 255) (env : ProverEnvironment K) : Vector K 510 :=
  let p := selectedAddLamRaw (ofNat (wordVal env.toEnvironment u1) 8) (ofNat (wordVal env.toEnvironment v1) 8)
    (selectedDigitValues flags sign rows 0 env) (selectedDigitValues flags sign rows 254 env)
  pairBitsVec510 (lval p.1) (lval (addc (addc p.2 (ofNat (wordVal env.toEnvironment helper) 8) 0) (ofNat (3 * 2^254) 8) 0))

set_option maxHeartbeats 500000 in
theorem computesV_selectedAddLamFirstProgram (u1 v1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (helper : Word 255) :
    ComputesV #[] (selectedAddLamFirstProgram u1 v1 flags sign rows helper)
      (selectedAddLamValue u1 v1 flags sign rows helper) := by
  unfold selectedAddLamFirstProgram selectedAddLamValue
  have hu1 := evalsBig_wordDigits (S := #[]) u1
  have hv1 := evalsBig_wordDigits (S := #[]) v1
  have hu2 := evalsBig_selectedDigits (S := #[]) flags sign rows 0
  have hv2 := evalsBig_selectedDigits (S := #[]) flags sign rows 254
  refine Computes.bind (computesBig_addP _ _ (uc 0) hv2 (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S1 v2q hS1 hv2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hv2q (hv1.mono hS1)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S2 num hS2 hnum => ?_
  have hnum16 := evalsBig_padDigits hnum.1 7
  refine Computes.bind (computesPair_divmodP qDigits (padDigits num.1 7) 16 9 512
    (evalsBig_constDigits q 8) hnum16) fun S3 numQR hS3 hnumQR => ?_
  have hnumModQ := evalsBig_take hnumQR.2 8
  have hS13 := hS1.trans (hS2.trans hS3)
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hu2.mono hS13) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S4 u2q hS4 hu2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hu2q (hu1.mono (hS13.trans hS4))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 den hS5 hden => ?_
  refine Computes.bind (computesPair_divmodP qDigits den.1 16 9 512
    (evalsBig_constDigits q 8) hden.1) fun S6 denQR hS6 hdenQR => ?_
  have hdenModQ := evalsBig_take hdenQR.2 8
  have hnumLen : (numQR.2.take 8).length = 8 := by
    have h1 := hnumModQ.length_eq dummyEnv
    rw [← h1]
    apply divmod_rem_take8_len_of_len' (hnum16.bounded dummyEnv)
    simp [padNat, length_subb, length_addc, length_ofNat, selectedDigitValues]
  have hdenLen : (denQR.2.take 8).length = 8 := by
    have h1 := hdenModQ.length_eq dummyEnv
    rw [← h1]
    apply divmod_rem_take8_len_of_len' (hden.1.bounded dummyEnv)
    simp [length_subb, length_addc, length_ofNat, selectedDigitValues]
  have hS46 := hS4.trans (hS5.trans hS6)
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList (hnumModQ.mono hS46) hnumLen)
    (evalsL8_ofList hdenModQ hdenLen)) fun S7 lamL hS7 hlamL => ?_
  have hlam := evalsBig_toList hlamL fun env =>
    quotientLimbs_bounded_ofLen
      ((hnumModQ.mono hS46).bounded env) (hdenModQ.bounded env)
      (by rw [(hnumModQ.mono hS46).length_eq env]; exact hnumLen)
      (by rw [hdenModQ.length_eq env]; exact hdenLen)
  have hS17 := hS13.trans (hS46.trans hS7)
  refine Computes.bind (computesBig_mulP _ _ hlam (hu2.mono hS17)) fun S8 lamU2 hS8 hlamU2 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_take hlamU2 16) (hv1.mono (hS17.trans hS8))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S9 lhs0 hS9 hlhs0 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlhs0 (evalsBig_constDigits dblBiasQ 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S10 lhs hS10 hlhs => ?_
  have hS8_10 := hS8.trans (hS9.trans hS10)
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono hS8_10) (hu1.mono (hS17.trans hS8_10)))
    fun S11 lamU1 hS11 hlamU1 => ?_
  have hS1_11 := hS17.trans (hS8_10.trans hS11)
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_take hlamU1 16)
    (evalsBig_padDigits (hv2.mono hS1_11) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S12 rhs hS12 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hlhs.mono (hS11.trans hS12)) hrhs
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S13 diff hS13' hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diff.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S14 qr hS14 hqr => ?_
  have hhelper := CombinedWitness.evalsBig_digits (S := S14) helper
  refine Computes.bind (computesBig_addP _ _ (uc 0) hqr.1 hhelper
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S15 s1 hS15 hs1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hs1 (evalsBig_constDigits (3 * 2^254) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S16 s2 hS16 hs2 => ?_
  refine Computes.pure ((evalsV_pairBitsOut510
    (hlam.mono (hS8_10.trans (hS11.trans (hS12.trans (hS13'.trans (hS14.trans (hS15.trans hS16))))))) hs2).congr fun env => ?_)
  simp only [selectedAddLamRaw]

private theorem pairBitsVec510_mod (a b : ℕ) :
    pairBitsVec510 a (b % 2^256) = pairBitsVec510 a b := by
  apply Vector.ext
  intro i hi
  simp only [pairBitsVec510, Vector.getElem_ofFn]
  split_ifs with hlt
  · rfl
  · have hk : i - 254 < 256 := by omega
    have hb : (b % 2^256).testBit (i - 254) = b.testBit (i - 254) := by
      rw [Nat.testBit_mod_two_pow]
      simp [hk]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_decide] at hb
    have h1 : (b % 2^256) / 2^(i - 254) % 2 < 2 := Nat.mod_lt _ (by omega)
    have h2 : b / 2^(i - 254) % 2 < 2 := Nat.mod_lt _ (by omega)
    congr 1
    omega

private theorem pairBitsVec510_addc_lval (L : ℕ) (X : List ℕ) (H C : ℕ)
    (hH : H < 2^256) (hC : C < 2^256) :
    pairBitsVec510 L (lval (addc (addc X (ofNat H 8) 0) (ofNat C 8) 0)) =
      pairBitsVec510 L ((lval X + H + C) % 2^256) := by
  rw [pairBitsVec510_mod]
  congr 1
  rw [lval_addc, lval_addc, lval_ofNat, lval_ofNat, Nat.add_zero]
  have hbase8 : base ^ 8 = 2^256 := by norm_num [base, W]
  rw [hbase8, Nat.mod_eq_of_lt hH, Nat.mod_eq_of_lt hC]
  omega


def selectedAddLamFirstIR (u1 v1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (helper : Word 255) : Witgen.WitgenIR K 510 :=
  sealIR (selectedAddLamFirstProgram u1 v1 flags sign rows helper)

theorem isIR_selectedAddLamFirstIR (u1 v1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (helper : Word 255) :
    IsIR (selectedAddLamFirstIR u1 v1 flags sign rows helper) := isIR_sealIR _

theorem eval_selectedAddLamFirstIR (u1 v1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (helper : Word 255) (env : ProverEnvironment K) :
    (selectedAddLamFirstIR u1 v1 flags sign rows helper).eval env =
      selectedAddLamValue u1 v1 flags sign rows helper env := by
  rw [selectedAddLamFirstIR, sealIR_eq]
  exact (computesV_selectedAddLamFirstProgram u1 v1 flags sign rows helper).toIR env

theorem eval_selectedAddLamFirstIR_agrees (u1 v1 u2 v2 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (helper : Word 255) (env : ProverEnvironment K)
    (hu : selectedDigitValues flags sign rows 0 env = ofNat (wordVal env.toEnvironment u2) 8)
    (hv : selectedDigitValues flags sign rows 254 env = ofNat (wordVal env.toEnvironment v2) 8) :
    (selectedAddLamFirstIR u1 v1 flags sign rows helper).eval env =
      (weierAddLamFirstIR u1 v1 u2 v2 0 0 helper).eval env := by
  rw [eval_selectedAddLamFirstIR, eval_weierAddLamFirstIR]
  simp only [selectedAddLamValue, hu, hv, weierAddLamFirstValue, weierAddLamRaw,
    selectedAddLamRaw, Expression.eval, ZMod.val_zero, if_true]
  apply pairBitsVec510_addc_lval
  · have h := wordVal_lt env.toEnvironment helper
    have h2 : (2:ℕ)^255 < (2:ℕ)^256 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  · norm_num

theorem eval_selectedAddLamFirstIR_agrees_pointwise (u1 v1 u2 v2 : Word 254)
    (flags : Word 8) (sign : Expression K) (rows : Vector (MontWire × MontWire) 8)
    (helper : Word 255) (env : ProverEnvironment K)
    (hu : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval env)[i] = u2[i].eval env.toEnvironment)
    (hv : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval env)[254+i] = v2[i].eval env.toEnvironment) :
    (selectedAddLamFirstIR u1 v1 flags sign rows helper).eval env =
      (weierAddLamFirstIR u1 v1 u2 v2 0 0 helper).eval env := by
  apply eval_selectedAddLamFirstIR_agrees
  · apply selectedDigitValues_eq_wordDigits flags sign rows 0 env u2 (by omega)
    simpa only [Nat.zero_add] using hu
  · exact selectedDigitValues_eq_wordDigits flags sign rows 254 env v2 (by omega) hv

theorem eval_selectedAddLamFirstIR_read_invariant {n : ℕ} (u1 v1 : Word 254)
    (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (helper : Word 255)
    (hu1 : ReadsW n u1) (hv1 : ReadsW n v1) (hhelper : ReadsW n helper)
    (hf : ReadsW n flags) (hs : Reads n sign)
    (hr : ∀ k (hk : k < 8), ReadsM n rows[k].1 ∧ ReadsM n rows[k].2)
    (env env' : ProverEnvironment K) (h : ProverEnvironment.AgreesBelow n env env') :
    (selectedAddLamFirstIR u1 v1 flags sign rows helper).eval env =
      (selectedAddLamFirstIR u1 v1 flags sign rows helper).eval env' := by
  rw [eval_selectedAddLamFirstIR, eval_selectedAddLamFirstIR]
  have h1 := wordVal_congr u1 (fun i hi => hu1 i hi env env' h)
  have h2 := wordVal_congr v1 (fun i hi => hv1 i hi env env' h)
  have h3 := wordVal_congr helper (fun i hi => hhelper i hi env env' h)
  have h4 := selectedDigitValues_read_invariant flags sign rows 0 hf hs hr env env' h
  have h5 := selectedDigitValues_read_invariant flags sign rows 254 hf hs hr env env' h
  simp only [selectedAddLamValue, h1, h2, h3, h4, h5]








/-- Hint-backed variant of `selectedAddLamFirstProgram`: reads `v1` and `helper`
    directly from `DoubleYHint.digitsProgram h` (zero extra allocations). -/
def selectedAddLamFirstHintProgram (u1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (h : Solution.BabyJubJubScalarMulGF2.DoubleYHint.Hint) :
    M K (VExpr K 510) := do
  let hqr ← Solution.BabyJubJubScalarMulGF2.DoubleYHint.digitsProgram h
  let v1D := hqr.2.take 8
  let helpD := hqr.1.take 8
  let u1D := wordDigits u1
  let u2D := selectedDigits flags sign rows 0
  let v2D := selectedDigits flags sign rows 254
  let v2q ← addP v2D qDigits (uc 0)
  let num ← subP v2q v1D (uc 0)
  let numQR ← divmodP qDigits (padDigits num.1 7) 16 9 512
  let u2q ← addP u2D qDigits (uc 0)
  let den ← subP u2q u1D (uc 0)
  let denQR ← divmodP qDigits den.1 16 9 512
  let lamL ← quotientP (L8.ofList (numQR.2.take 8)) (L8.ofList (denQR.2.take 8))
  let lamD := lamL.toList
  let lamU2 ← mulP lamD u2D
  let lhs0 ← addP (lamU2.take 16) v1D (uc 0)
  let lhs ← addP lhs0 (constDigits dblBiasQ 16) (uc 0)
  let lamU1 ← mulP lamD u1D
  let rhs ← addP (lamU1.take 16) (padDigits v2D 8) (uc 0)
  let diff ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diff.1 16 9 512
  let s1 ← addP qr.1 helpD (uc 0)
  let s2 ← addP s1 (constDigits (3 * 2^254) 8) (uc 0)
  return pairBitsOut510 lamD s2

def selectedAddLamHintValue (u1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (h : Solution.BabyJubJubScalarMulGF2.DoubleYHint.Hint)
    (env : ProverEnvironment K) : Vector K 510 :=
  let (hD, yD) := Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawDigits h env
  let p := selectedAddLamRaw (ofNat (wordVal env.toEnvironment u1) 8) (yD.take 8)
    (selectedDigitValues flags sign rows 0 env) (selectedDigitValues flags sign rows 254 env)
  pairBitsVec510 (lval p.1) (lval (addc (addc p.2 (hD.take 8) 0) (ofNat (3 * 2^254) 8) 0))

private theorem rawDigits_take8_len_sel (h : Solution.BabyJubJubScalarMulGF2.DoubleYHint.Hint)
    (e : ProverEnvironment K) :
    ((Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawDigits h e).2.take 8).length = 8 :=
  Solution.BabyJubJubScalarMulGF2.WeierWitgenHint.rawDigits_rem_len h e

set_option maxHeartbeats 600000 in
theorem computesV_selectedAddLamFirstHintProgram (u1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (h : Solution.BabyJubJubScalarMulGF2.DoubleYHint.Hint) :
    ComputesV #[] (selectedAddLamFirstHintProgram u1 flags sign rows h)
      (selectedAddLamHintValue u1 flags sign rows h) := by
  unfold selectedAddLamFirstHintProgram selectedAddLamHintValue
  refine Computes.bind (Solution.BabyJubJubScalarMulGF2.DoubleYHint.computes_digitsProgram #[] h)
    fun S0 hqr hS0 hhqr => ?_
  have hv1 := evalsBig_take hhqr.2 8
  have hhelp := evalsBig_take hhqr.1 8
  have hv1Len : (hqr.2.take 8).length = 8 := by
    rw [← hv1.length_eq dummyEnv]; exact rawDigits_take8_len_sel h dummyEnv
  have hu1 := (evalsBig_wordDigits (S := #[]) u1).mono hS0
  have hu2 := (evalsBig_selectedDigits (S := #[]) flags sign rows 0).mono hS0
  have hv2 := (evalsBig_selectedDigits (S := #[]) flags sign rows 254).mono hS0
  refine Computes.bind (computesBig_addP _ _ (uc 0) hv2 (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S1 v2q hS1 hv2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hv2q (hv1.mono hS1)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S2 num hS2 hnum => ?_
  have hnum16 := evalsBig_padDigits hnum.1 7
  refine Computes.bind (computesPair_divmodP qDigits (padDigits num.1 7) 16 9 512
    (evalsBig_constDigits q 8) hnum16) fun S3 numQR hS3 hnumQR => ?_
  have hnumModQ := evalsBig_take hnumQR.2 8
  have hS13 := hS1.trans (hS2.trans hS3)
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hu2.mono hS13) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S4 u2q hS4 hu2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hu2q (hu1.mono (hS13.trans hS4))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 den hS5 hden => ?_
  refine Computes.bind (computesPair_divmodP qDigits den.1 16 9 512
    (evalsBig_constDigits q 8) hden.1) fun S6 denQR hS6 hdenQR => ?_
  have hdenModQ := evalsBig_take hdenQR.2 8
  have hnumLen : (numQR.2.take 8).length = 8 := by
    have h1 := hnumModQ.length_eq dummyEnv
    rw [← h1]
    apply divmod_rem_take8_len_of_len' (hnum16.bounded dummyEnv)
    simp [padNat, length_subb, length_addc, length_ofNat, selectedDigitValues,
      rawDigits_take8_len_sel h dummyEnv]
  have hdenLen : (denQR.2.take 8).length = 8 := by
    have h1 := hdenModQ.length_eq dummyEnv
    rw [← h1]
    apply divmod_rem_take8_len_of_len' (hden.1.bounded dummyEnv)
    simp [length_subb, length_addc, length_ofNat, selectedDigitValues]
  have hS46 := hS4.trans (hS5.trans hS6)
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList (hnumModQ.mono hS46) hnumLen)
    (evalsL8_ofList hdenModQ hdenLen)) fun S7 lamL hS7 hlamL => ?_
  have hlam := evalsBig_toList hlamL fun env =>
    quotientLimbs_bounded_ofLen
      ((hnumModQ.mono hS46).bounded env) (hdenModQ.bounded env)
      (by rw [(hnumModQ.mono hS46).length_eq env]; exact hnumLen)
      (by rw [hdenModQ.length_eq env]; exact hdenLen)
  have hS17 := hS13.trans (hS46.trans hS7)
  refine Computes.bind (computesBig_mulP _ _ hlam (hu2.mono hS17)) fun S8 lamU2 hS8 hlamU2 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_take hlamU2 16) (hv1.mono (hS17.trans hS8))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S9 lhs0 hS9 hlhs0 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlhs0 (evalsBig_constDigits dblBiasQ 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S10 lhs hS10 hlhs => ?_
  have hS8_10 := hS8.trans (hS9.trans hS10)
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono hS8_10) (hu1.mono (hS17.trans hS8_10)))
    fun S11 lamU1 hS11 hlamU1 => ?_
  have hS1_11 := hS17.trans (hS8_10.trans hS11)
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_take hlamU1 16)
    (evalsBig_padDigits (hv2.mono hS1_11) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S12 rhs hS12 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hlhs.mono (hS11.trans hS12)) hrhs
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S13 diff hS13' hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diff.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S14 qr hS14 hqr => ?_
  have hS1_14 := hS1_11.trans (hS12.trans (hS13'.trans hS14))
  refine Computes.bind (computesBig_addP _ _ (uc 0) hqr.1 (hhelp.mono hS1_14)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S15 s1 hS15 hs1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hs1 (evalsBig_constDigits (3 * 2^254) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S16 s2 hS16 hs2 => ?_
  refine Computes.pure ((evalsV_pairBitsOut510
    (hlam.mono (hS8_10.trans (hS11.trans (hS12.trans (hS13'.trans (hS14.trans (hS15.trans hS16))))))) hs2).congr fun env => ?_)
  simp only [selectedAddLamRaw]

def selectedAddLamFirstHintIR (u1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (h : Solution.BabyJubJubScalarMulGF2.DoubleYHint.Hint) :
    Witgen.WitgenIR K 510 :=
  sealIR (selectedAddLamFirstHintProgram u1 flags sign rows h)

theorem isIR_selectedAddLamFirstHintIR (u1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (h : Solution.BabyJubJubScalarMulGF2.DoubleYHint.Hint) :
    IsIR (selectedAddLamFirstHintIR u1 flags sign rows h) := isIR_sealIR _

theorem eval_selectedAddLamFirstHintIR (u1 : Word 254) (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (h : Solution.BabyJubJubScalarMulGF2.DoubleYHint.Hint)
    (env : ProverEnvironment K) :
    (selectedAddLamFirstHintIR u1 flags sign rows h).eval env =
      selectedAddLamHintValue u1 flags sign rows h env := by
  rw [selectedAddLamFirstHintIR, sealIR_eq]
  exact (computesV_selectedAddLamFirstHintProgram u1 flags sign rows h).toIR env

attribute [local irreducible] Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawDigits
  Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawPair in
set_option maxHeartbeats 6000000 in
theorem eval_selectedAddLamFirstHintIR_agrees_pointwise (u1 u2 v2 : Word 254)
    (flags : Word 8) (sign : Expression K) (rows : Vector (MontWire × MontWire) 8)
    (h : Solution.BabyJubJubScalarMulGF2.DoubleYHint.Hint) (env : ProverEnvironment K)
    (hu : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval env)[i] = u2[i].eval env.toEnvironment)
    (hv : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval env)[254+i] = v2[i].eval env.toEnvironment) :
    (selectedAddLamFirstHintIR u1 flags sign rows h).eval env =
      (Solution.BabyJubJubScalarMulGF2.WeierWitgenHint.weierAddLamFirstHintIR u1 u2 v2 0 0 h).eval env := by
  have hu' := selectedDigitValues_eq_wordDigits flags sign rows 0 env u2 (by omega)
    (by simpa only [Nat.zero_add] using hu)
  have hv' := selectedDigitValues_eq_wordDigits flags sign rows 254 env v2 (by omega) hv
  rw [eval_selectedAddLamFirstHintIR,
      Solution.BabyJubJubScalarMulGF2.WeierWitgenHint.eval_weierAddLamFirstHintIR]
  simp only [selectedAddLamHintValue, hu', hv',
    Solution.BabyJubJubScalarMulGF2.WeierWitgenHint.weierAddLamFirstHintValue,
    weierAddLamRaw, selectedAddLamRaw, Expression.eval, ZMod.val_zero, if_true]
  apply pairBitsVec510_addc_lval
  · have hpair := Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawPair_spec h env
    rw [Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawDigits_lval]
    have : (2:ℕ)^255 < (2:ℕ)^256 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  · norm_num

theorem eval_selectedAddLamFirstHintIR_read_invariant {n : ℕ} (u1 : Word 254)
    (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8)
    (h : Solution.BabyJubJubScalarMulGF2.DoubleYHint.Hint)
    (hu1 : ReadsW n u1) (hh : h.Reads n)
    (hf : ReadsW n flags) (hs : Reads n sign)
    (hr : ∀ k (hk : k < 8), ReadsM n rows[k].1 ∧ ReadsM n rows[k].2)
    (env env' : ProverEnvironment K) (hag : ProverEnvironment.AgreesBelow n env env') :
    (selectedAddLamFirstHintIR u1 flags sign rows h).eval env =
      (selectedAddLamFirstHintIR u1 flags sign rows h).eval env' := by
  rw [eval_selectedAddLamFirstHintIR, eval_selectedAddLamFirstHintIR]
  have h1 := wordVal_congr u1 (fun i hi => hu1 i hi env env' hag)
  have h2 : Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawDigits h env =
      Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawDigits h env' := by
    simp only [Solution.BabyJubJubScalarMulGF2.DoubleYHint.rawDigits,
      wordVal_congr h.lam (fun i hi => hh.1 i hi env env' hag),
      wordVal_congr h.x (fun i hi => hh.2.1 i hi env env' hag),
      wordVal_congr h.x2 (fun i hi => hh.2.2.1 i hi env env' hag),
      wordVal_congr h.y (fun i hi => hh.2.2.2 i hi env env' hag)]
  have h4 := selectedDigitValues_read_invariant flags sign rows 0 hf hs hr env env' hag
  have h5 := selectedDigitValues_read_invariant flags sign rows 254 hf hs hr env env' hag
  simp only [selectedAddLamHintValue, h1, h2, h4, h5]

end GF2BatchTileTree.ShadowAddLamReader
