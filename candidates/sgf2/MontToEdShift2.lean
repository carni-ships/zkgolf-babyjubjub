import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.MontFermat
import Solution.BabyJubJubScalarMulGF2.MontIR

namespace OptOther21

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.MontIR
open Solution.BabyJubJubScalarMulGF2.MontFermat
open Montgomery.Native64x8


set_option maxRecDepth 8192
set_option exponentiation.threshold 600
set_option maxHeartbeats 4000000

private theorem base_pow8 : base ^ 8 = 2 ^ 256 := by
  simp [base, W]

private theorem q_lt_base8' : q < base ^ 8 := by
  rw [base_pow8]; exact lt_trans q_lt_2_254 (by norm_num)

private theorem base_pow16 : base ^ 16 = 2 ^ 512 := by
  simp [base, W]

private theorem q_pos' : 0 < q := q_pos

private theorem length_addc' : ∀ (a b : List ℕ) (c : ℕ),
    (addc a b c).length = max a.length b.length + 1
  | [], [], _ => by simp [addc]
  | [], _ :: bs, c => by simp [addc, length_addc' [] bs _]
  | _ :: as, [], c => by simp [addc, length_addc' as [] _]
  | _ :: as, _ :: bs, c => by simp only [addc, List.length_cons, length_addc' as bs _]; omega

private theorem bounded_take' {xs : List ℕ} (hB : Bounded xs) (k : ℕ) : Bounded (xs.take k) :=
  fun x hx => hB x (List.mem_of_mem_take hx)

private theorem lval_take_of_lt' : ∀ (k : ℕ) (xs : List ℕ),
    Bounded xs → lval xs < base ^ k → lval (xs.take k) = lval xs
  | 0, [], _, _ => rfl
  | 0, d :: ds, _, hlt => by
    simp only [List.take_zero, lval, pow_zero] at hlt ⊢
    omega
  | k + 1, [], _, _ => rfl
  | k + 1, d :: ds, hB, hlt => by
    simp only [List.take_succ_cons, lval] at hlt ⊢
    have hdsB : Bounded ds := fun x hx => hB x (List.mem_cons_of_mem d hx)
    have hdslt : lval ds < base ^ k := by
      rw [pow_succ'] at hlt
      have hb : 0 < base := WitgenNat.base_pos
      nlinarith
    rw [lval_take_of_lt' k ds hdsB hdslt]

private theorem evalsBig_take' {S : Array (Step K)} {ds : List (U64Expr K)} {dv}
    (h : EvalsBig S ds dv) (k : ℕ) :
    EvalsBig S (ds.take k) (fun env => (dv env).take k) := by
  refine ⟨fun env => ?_, fun env => bounded_take' (h.bounded env) k, fun i hi => ?_⟩
  · simp [List.length_take, h.length_eq env]
  · have hik : i < k := by simp [List.length_take] at hi; omega
    have hilen : i < ds.length := by simp [List.length_take] at hi; omega
    have hev := h.evals i hilen
    simpa [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hik] using hev

private theorem bounded_digitsOfLimbs' {x : Limbs8} (hx : x.Bounded) :
    Bounded (digitsOfLimbs x) := by
  intro d hd
  simp only [digitsOfLimbs, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2.1
  · exact hx.2.2.2.2.1
  · exact hx.2.2.2.2.2.1
  · exact hx.2.2.2.2.2.2.1
  · exact hx.2.2.2.2.2.2.2

private theorem limbsOfDigits_take8 {ds : List ℕ} (hB : Bounded ds) (hlen : 8 ≤ ds.length)
    (hlt : lval ds < base ^ 8) :
    limbsOfDigits (ds.take 8) = limbsOfDigits (ofNat (lval ds) 8) := by
  have hk : ∀ k < 8, (ds.take 8).getD k 0 = (ofNat (lval ds) 8).getD k 0 := by
    intro k hk
    have hlt8 : k < 8 := hk
    have hklen : k < ds.length := by omega
    have hleft : (ds.take 8).getD k 0 = ds.getD k 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hlt8]
    rw [hleft, ← digitAt, ← lval_digitAt ds hB k, getD_ofNat (lval ds) 8 k hlt8]
  simp only [limbsOfDigits, hk 0 (by norm_num), hk 1 (by norm_num), hk 2 (by norm_num),
    hk 3 (by norm_num), hk 4 (by norm_num), hk 5 (by norm_num), hk 6 (by norm_num),
    hk 7 (by norm_num)]

def divModQShift2Raw (vnum vden : ℕ) : ℕ × ℕ :=
  let nQ := (addc (ofNat vnum 8) (ofNat (q - 2) 8) 0).take 8
  let lamD := digitsOfLimbs (quotientLimbs (limbsOfDigits nQ) (limbsOfDigits (ofNat vden 8)))
  let prod := WitgenNat.mul lamD (ofNat vden 8)
  let p2 := addc prod (ofNat 2 8) 0
  let diff := subb p2 (ofNat vnum 8) 0
  (lval lamD, lval (divmod (ofNat q 8) diff 16 9 512).1)

def divModQShift2Value (num den : Word 254) (env : ProverEnvironment K) : Vector K 508 :=
  let p := divModQShift2Raw (wordVal env.toEnvironment num) (wordVal env.toEnvironment den)
  pairBitsVec508 p.1 p.2

def divModQShift2Program508 (num den : Word 254) : M K (VExpr K 508) := do
  let nD := wordDigits num
  let dD := wordDigits den
  let nQfull ← addP nD (constDigits (q - 2) 8) (uc 0)
  let lamL ← quotientP (L8.ofList (nQfull.take 8)) (L8.ofList dD)
  let lamD := lamL.toList
  let prod ← mulP lamD dD
  let p2 ← addP prod (constDigits 2 8) (uc 0)
  let diff ← subP p2 nD (uc 0)
  let (kD, _) ← divmodP qDigits diff.1 16 9 512
  return pairBitsOut508 lamD kD

private def dummyEnv : ProverEnvironment K :=
  ProverEnvironment.mk ⟨fun _ => 0, fun _ _ => #[]⟩ (ProverHint.empty K)

private theorem quotientLimbs_bounded_ofList {n d : Limbs8} (hn : n.Bounded) (hd : d.Bounded) :
    (quotientLimbs n d).Bounded := (quotientLimbs_spec n d hn hd).1

theorem computesV_divModQShift2Program508 (num den : Word 254) :
    ComputesV #[] (divModQShift2Program508 num den) (divModQShift2Value num den) := by
  unfold divModQShift2Program508 divModQShift2Value
  have hn := evalsBig_wordDigits (S := #[]) num
  have hd := evalsBig_wordDigits (S := #[]) den
  have hq := evalsBig_constDigits (K := K) (S := #[]) (q - 2) 8
  refine Computes.bind (computesBig_addP _ _ (uc 0) hn hq
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S1 nQfull hS1 hnQ => ?_
  have hnQ8 := evalsBig_take' hnQ 8
  have hnQfull_len : nQfull.length = 9 := by
    have hlen := hnQ.length_eq dummyEnv
    rw [← hlen]
    simp only [length_addc', length_ofNat]
    norm_num
  have hnQ8_len : (nQfull.take 8).length = 8 := by
    rw [List.length_take, hnQfull_len]
    norm_num
  have hlen8 : 8 ≤ nQfull.length := by omega
  -- value equality of take8 to ofNat
  have htakeVal : ∀ env : ProverEnvironment K, lval ((addc (ofNat (wordVal env.toEnvironment num) 8)
      (ofNat (q - 2) 8) 0).take 8) = wordVal env.toEnvironment num + (q - 2) := by
    intro env
    have hB : Bounded (addc (ofNat (wordVal env.toEnvironment num) 8) (ofNat (q - 2) 8) 0) :=
      bounded_addc _ _ 0 (bounded_ofNat _ 8) (bounded_ofNat _ 8) WitgenNat.base_pos
    have hlt : lval (addc (ofNat (wordVal env.toEnvironment num) 8) (ofNat (q - 2) 8) 0) < base ^ 8 := by
      rw [lval_addc, lval_ofNat_of_lt (lt_trans (wordVal_lt env.toEnvironment num) (by rw [base_pow8]; norm_num)),
        lval_ofNat_of_lt (lt_trans (by decide : q - 2 < q) q_lt_base8')]
      have hnum := wordVal_lt env.toEnvironment num
      have hq254 := q_lt_2_254
      have hqsub : q - 2 < 2 ^ 254 := lt_trans (by decide : q - 2 < q) hq254
      have hsum : wordVal env.toEnvironment num + (q - 2) < 2 ^ 255 := by omega
      have h255 : (2 : ℕ) ^ 255 < 2 ^ 256 := by norm_num
      rw [base_pow8]; omega
    rw [lval_take_of_lt' 8 _ hB hlt, lval_addc, lval_ofNat_of_lt (lt_trans (wordVal_lt env.toEnvironment num) (by rw [base_pow8]; norm_num)),
      lval_ofNat_of_lt (lt_trans (by decide : q - 2 < q) q_lt_base8')]
    omega
  have hnQ8L : EvalsBig S1 (nQfull.take 8) (fun env => ((addc (ofNat (wordVal env.toEnvironment num) 8)
      (ofNat (q - 2) 8) 0).take 8)) := hnQ8
  have hL8n : EvalsL8 S1 (L8.ofList (nQfull.take 8))
      (fun env => limbsOfDigits ((addc (ofNat (wordVal env.toEnvironment num) 8)
        (ofNat (q - 2) 8) 0).take 8)) := evalsL8_ofList hnQ8L hnQ8_len
  have hL8d : EvalsL8 S1 (L8.ofList (wordDigits den))
      (fun env => limbsOfDigits (ofNat (wordVal env.toEnvironment den) 8)) :=
    evalsL8_ofList (hd.mono hS1) (length_limbsDigits 1 den.toList 8)
  have hlimB : ∀ env : ProverEnvironment K, (quotientLimbs
      (limbsOfDigits ((addc (ofNat (wordVal env.toEnvironment num) 8) (ofNat (q - 2) 8) 0).take 8))
      (limbsOfDigits (ofNat (wordVal env.toEnvironment den) 8))).Bounded := by
    intro env
    refine quotientLimbs_bounded_ofList ?_ ?_
    · refine (limbsOfDigits_spec ?_ ?_).1
      · exact bounded_take' (bounded_addc _ _ 0 (bounded_ofNat _ 8) (bounded_ofNat _ 8) WitgenNat.base_pos) 8
      · rw [List.length_take, length_addc', length_ofNat, length_ofNat]; norm_num
    · exact (limbsOfDigits_spec (bounded_ofNat _ 8) (length_ofNat _ 8)).1
  refine Computes.bind (computesL8_quotientP hL8n hL8d) fun S2 lamL hS2 hlamL => ?_
  have hlamBig := evalsBig_toList hlamL hlimB
  refine Computes.bind (computesBig_mulP _ _ hlamBig (hd.mono (hS1.trans hS2))) fun S3 prod hS3 hprod => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hprod
    (evalsBig_constDigits (K := K) (S := S3) 2 8) (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos))
    fun S4 p2 hS4 hp2 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hp2 (hn.mono (hS1.trans (hS2.trans (hS3.trans hS4))))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 diff hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diff.1 16 9 512
    (evalsBig_constDigits (K := K) (S := S5) q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  refine Computes.pure ((evalsV_pairBitsOut508 (hlamBig.mono (hS3.trans (hS4.trans (hS5.trans hS6)))) hqr.1).congr fun env => ?_)
  simp only [divModQShift2Raw]

theorem divModQShift2Raw_spec {vnum vden : ℕ} (hnum : vnum < q) (hden : vden < q) (hne : vden ≠ 0) :
    let p := divModQShift2Raw vnum vden
    p.1 < q ∧ p.2 < 2 ^ 254 ∧ p.1 * vden + 2 = p.2 * q + vnum := by
  dsimp only [divModQShift2Raw]
  set nQ := (addc (ofNat vnum 8) (ofNat (q - 2) 8) 0).take 8
  set lamL := quotientLimbs (limbsOfDigits nQ) (limbsOfDigits (ofNat vden 8))
  set lamD := digitsOfLimbs lamL
  set prod := WitgenNat.mul lamD (ofNat vden 8)
  set p2 := addc prod (ofNat 2 8) 0
  set diff := subb p2 (ofNat vnum 8) 0
  have hn8 : Bounded (ofNat vnum 8) ∧ (ofNat vnum 8).length = 8 ∧ lval (ofNat vnum 8) = vnum :=
    ⟨bounded_ofNat vnum 8, length_ofNat vnum 8, lval_ofNat_of_lt (lt_trans hnum q_lt_base8')⟩
  have hd8 : Bounded (ofNat vden 8) ∧ (ofNat vden 8).length = 8 ∧ lval (ofNat vden 8) = vden :=
    ⟨bounded_ofNat vden 8, length_ofNat vden 8, lval_ofNat_of_lt (lt_trans hden q_lt_base8')⟩
  have hq8 : Bounded (ofNat q 8) ∧ (ofNat q 8).length = 8 ∧ lval (ofNat q 8) = q :=
    ⟨bounded_ofNat q 8, length_ofNat q 8, lval_ofNat_of_lt q_lt_base8'⟩
  have hqsub8 : Bounded (ofNat (q - 2) 8) ∧ (ofNat (q - 2) 8).length = 8 ∧
      lval (ofNat (q - 2) 8) = q - 2 :=
    ⟨bounded_ofNat (q - 2) 8, length_ofNat (q - 2) 8,
      lval_ofNat_of_lt (lt_trans (by decide : q - 2 < q) q_lt_base8')⟩
  have hnQfullB : Bounded (addc (ofNat vnum 8) (ofNat (q - 2) 8) 0) :=
    bounded_addc _ _ 0 hn8.1 hqsub8.1 WitgenNat.base_pos
  have hnQfullVal : lval (addc (ofNat vnum 8) (ofNat (q - 2) 8) 0) = vnum + (q - 2) := by
    rw [lval_addc, hn8.2.2, hqsub8.2.2]
    omega
  have hnQfullLt : lval (addc (ofNat vnum 8) (ofNat (q - 2) 8) 0) < base ^ 8 := by
    rw [hnQfullVal, base_pow8]
    have hq254 := q_lt_2_254
    have hqsub : q - 2 < 2 ^ 254 := lt_trans (by decide : q - 2 < q) hq254
    have hsum : vnum + (q - 2) < 2 ^ 255 := by omega
    have h255 : (2 : ℕ) ^ 255 < 2 ^ 256 := by norm_num
    omega
  have hnQ8Len : nQ.length = 8 := by
    simp only [nQ, List.length_take, length_addc', length_ofNat]; norm_num
  have hnQ8B : Bounded nQ := bounded_take' hnQfullB 8
  have hnQLimbsVal : (limbsOfDigits nQ).toNat = vnum + (q - 2) := by
    have hspec := (limbsOfDigits_spec hnQ8B hnQ8Len).2
    rw [hspec, lval_take_of_lt' 8 _ hnQfullB hnQfullLt, hnQfullVal]
  have hdLimbsVal : (limbsOfDigits (ofNat vden 8)).toNat = vden :=
    (limbsOfDigits_spec hd8.1 hd8.2.1).2.trans hd8.2.2
  have hlamSpec := quotientLimbs_spec (limbsOfDigits nQ) (limbsOfDigits (ofNat vden 8))
    (limbsOfDigits_spec hnQ8B hnQ8Len).1 (limbsOfDigits_spec hd8.1 hd8.2.1).1
  have hlamB : Bounded lamD := bounded_digitsOfLimbs' hlamSpec.1
  have hlamVal : lval lamD = lamL.toNat := lval_digitsOfLimbs lamL
  have hdenF_ne : (vden : F q) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hden, ZMod.val_zero] at hval
    exact hne hval
  have hlamEq : lamL.toNat = ((vnum + (q - 2) : ℕ) * (vden : F q)⁻¹).val := by
    rw [hlamSpec.2, hnQLimbsVal, hdLimbsVal]
  have hlamLt : lamL.toNat < q := by
    rw [hlamEq]; exact ZMod.val_lt _
  have hlamMod : (lamL.toNat * vden) % q = (vnum + (q - 2)) % q := by
    have hcast : ((lamL.toNat * vden : ℕ) : F q) = ((vnum + (q - 2) : ℕ) : F q) := by
      rw [Nat.cast_mul, Nat.cast_add]
      rw [hlamEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdenF_ne, mul_one]
      push_cast
      rfl
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact hval
  have hprodB : Bounded prod := bounded_mul lamD (ofNat vden 8) hlamB hd8.1
  have hprodVal : lval prod = lamL.toNat * vden := by
    rw [lval_mul lamD (ofNat vden 8), hlamVal, hd8.2.2]
  have hprodLt : lval prod < 2 ^ 512 := by
    rw [hprodVal]
    have h1 : lamL.toNat < 2 ^ 254 := lt_trans hlamLt q_lt_2_254
    have h2 : vden < 2 ^ 254 := lt_trans hden q_lt_2_254
    calc lamL.toNat * vden < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
      _ < 2 ^ 512 := by norm_num
  have hp2Val : lval p2 = lamL.toNat * vden + 2 := by
    rw [lval_addc, hprodVal]
    have h2 : lval (ofNat 2 8) = 2 := lval_ofNat_of_lt (by rw [base_pow8]; norm_num)
    rw [h2]
  have hp2B : Bounded p2 := bounded_addc _ _ 0 hprodB (bounded_ofNat 2 8) WitgenNat.base_pos
  have hmodcase : (lamL.toNat * vden) % q =
      (if 2 ≤ vnum then vnum - 2 else vnum + q - 2) := by
    rw [hlamMod]
    by_cases h2 : 2 ≤ vnum
    · rw [if_pos h2]
      have hEq : vnum + (q - 2) = (vnum - 2) + q := by omega
      rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg h2]
      have hlt : vnum + (q - 2) < q := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  have hge : vnum ≤ lamL.toNat * vden + 2 := by
    have hle := Nat.mod_le (lamL.toNat * vden) q
    by_cases h2 : 2 ≤ vnum <;> simp [h2] at hmodcase <;> omega
  have hlenDiff : (ofNat vnum 8).length ≤ p2.length := by
    change (ofNat vnum 8).length ≤ (addc prod (ofNat 2 8) 0).length
    rw [length_ofNat, length_addc', length_ofNat]
    omega
  have hdiffVal : lval diff = lamL.toNat * vden + 2 - vnum := by
    have hle : lval (ofNat vnum 8) ≤ lval p2 := by rw [hn8.2.2, hp2Val]; exact hge
    rw [lval_subb_of_le hp2B hn8.1 hlenDiff hle, hp2Val, hn8.2.2]
  have hdiffB : Bounded diff := bounded_subb p2 (ofNat vnum 8) 0 hp2B hn8.1 (by norm_num)
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiffVal]
    have haq : lamL.toNat * vden < q * q := Nat.mul_lt_mul'' hlamLt hden
    have hqq : q * q < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' q_lt_2_254 q_lt_2_254
    have hpow : (2 : ℕ) ^ 254 * 2 ^ 254 = 2 ^ 508 := by rw [← pow_add]
    have hgap : (2 : ℕ) ^ 508 + 2 < 2 ^ 512 := by norm_num
    omega
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiffB
    (by rw [hq8.2.2]; exact q_pos) (by rw [length_ofNat]; norm_num) hdiffLt (by rw [base_pow16])
  have hKval : lval (divmod (ofNat q 8) diff 16 9 512).1 = lval diff / q := by
    rw [hdm.2.2.2.2.1, hq8.2.2]
  have hdiffEq : lval diff = q * (lamL.toNat * vden / q) + (if 2 ≤ vnum then 0 else q) := by
    rw [hdiffVal]
    have hdm0 := Nat.div_add_mod (lamL.toNat * vden) q
    rw [hmodcase] at hdm0
    by_cases h2 : 2 ≤ vnum
    · simp only [h2, ↓reduceIte, add_zero] at hdm0 ⊢
      have hmul : (lamL.toNat * vden / q) * q = q * (lamL.toNat * vden / q) := Nat.mul_comm _ _
      omega
    · simp only [h2, ↓reduceIte] at hdm0 ⊢
      have hmul : (lamL.toNat * vden / q + 1) * q = q * (lamL.toNat * vden / q) + q := by ring
      omega
  have hK : lval (divmod (ofNat q 8) diff 16 9 512).1 =
      (if 2 ≤ vnum then lamL.toNat * vden / q else lamL.toNat * vden / q + 1) := by
    rw [hKval, hdiffEq]
    by_cases h2 : 2 ≤ vnum
    · simp only [h2, ↓reduceIte, add_zero]
      exact Nat.mul_div_cancel_left (lamL.toNat * vden / q) q_pos
    · simp only [h2, ↓reduceIte]
      rw [Nat.mul_add_div q_pos (lamL.toNat * vden / q) q, Nat.div_self q_pos]
  refine ⟨by rw [hlamVal]; exact hlamLt, ?_, ?_⟩
  · rw [hK]
    have haq : lamL.toNat * vden < q * q := Nat.mul_lt_mul'' hlamLt hden
    have hdivlt : lamL.toNat * vden / q < q := (Nat.div_lt_iff_lt_mul q_pos).mpr haq
    have hKlt : (if 2 ≤ vnum then lamL.toNat * vden / q else lamL.toNat * vden / q + 1) < q + 1 := by
      by_cases h2 : 2 ≤ vnum
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega
    have hq1 : q + 1 < 2 ^ 254 := by norm_num [Specs.BabyJubJub.q]
    omega
  · rw [hK, hlamVal]
    by_cases h2 : 2 ≤ vnum
    · rw [if_pos h2]
      have hdiffEq' : lval diff = q * (lamL.toNat * vden / q) := by
        simpa [h2] using hdiffEq
      have hvalEq : lamL.toNat * vden + 2 - vnum = q * (lamL.toNat * vden / q) := by
        rw [← hdiffVal, hdiffEq']
      have hsum : lamL.toNat * vden + 2 = q * (lamL.toNat * vden / q) + vnum := by omega
      rw [Nat.mul_comm (lamL.toNat * vden / q) q]
      exact hsum
    · rw [if_neg h2]
      have hdiffEq' : lval diff = q * (lamL.toNat * vden / q + 1) := by
        have hb : (if 2 ≤ vnum then (0 : ℕ) else q) = q := by simp [h2]
        rw [hb] at hdiffEq
        rw [hdiffEq]
        ring
      have hvalEq : lamL.toNat * vden + 2 - vnum = q * (lamL.toNat * vden / q + 1) := by
        rw [← hdiffVal, hdiffEq']
      have hsum : lamL.toNat * vden + 2 = q * (lamL.toNat * vden / q + 1) + vnum := by omega
      rw [Nat.mul_comm (lamL.toNat * vden / q + 1) q]
      exact hsum

def divModQShift2IR508 (num den : Word 254) : Witgen.WitgenIR K 508 :=
  sealIR (divModQShift2Program508 num den)

theorem isIR_divModQShift2IR508 (num den : Word 254) :
    Challenge.WitgenIR.IsIR (divModQShift2IR508 num den) := isIR_sealIR _

theorem eval_divModQShift2IR508 (num den : Word 254) (env : ProverEnvironment K) :
    (divModQShift2IR508 num den).eval env = divModQShift2Value num den env := by
  rw [divModQShift2IR508, sealIR_eq]
  exact (computesV_divModQShift2Program508 num den).toIR env

theorem eval_divModQShift2IR508_raw (num den : Word 254) (env : ProverEnvironment K) :
    (divModQShift2IR508 num den).eval env =
      pairBitsVec508 (divModQShift2Raw (wordVal env.toEnvironment num) (wordVal env.toEnvironment den)).1
                     (divModQShift2Raw (wordVal env.toEnvironment num) (wordVal env.toEnvironment den)).2 := by
  rw [eval_divModQShift2IR508]; simp only [divModQShift2Value]

theorem eval_divModQShift2IR508_congr (num den : Word 254) {env env' : ProverEnvironment K}
    (hn : ∀ i (hi : i < 254), num[i].eval env.toEnvironment = num[i].eval env'.toEnvironment)
    (hd : ∀ i (hi : i < 254), den[i].eval env.toEnvironment = den[i].eval env'.toEnvironment) :
    (divModQShift2IR508 num den).eval env = (divModQShift2IR508 num den).eval env' := by
  rw [eval_divModQShift2IR508, eval_divModQShift2IR508]
  simp only [divModQShift2Value, divModQShift2Raw, wordVal_congr num hn, wordVal_congr den hd]

end OptOther21
