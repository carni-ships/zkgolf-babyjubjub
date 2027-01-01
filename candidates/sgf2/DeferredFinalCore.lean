import Solution.BabyJubJubScalarMulGF2.DoubleYHint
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
import Solution.BabyJubJubScalarMulGF2.CombinedWitness
import Solution.BabyJubJubScalarMulGF2.DeferredFinalAssert
import Solution.BabyJubJubScalarMulGF2.DeferredGuard
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeCore
import Solution.BabyJubJubScalarMulGF2.FastRns
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SelectedCore

namespace Solution.BabyJubJubScalarMulGF2.DeferredFinalCore
open Challenge.F2Bits Challenge.WitgenIR Challenge.CostR1CS Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2MontRnsStep GF2RnsVec GF2RnsExtra GF2MontHelpers GF2MontHelpersRns WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def bits254 (a : List (U64Expr K)) : VExpr K 254 :=
  .lit (Vector.ofFn fun j : Fin 254 => limbF a j.val 1)

def bits254Value (a : ℕ) : Vector K 254 :=
  Vector.ofFn fun j : Fin 254 => ((a / 2 ^ j.val % 2 : ℕ) : K)

theorem evalsV_bits254 {S : Array (Step K)} {a : List (U64Expr K)} {av}
    (ha : EvalsBig S a av) :
    EvalsV S (bits254 a) (fun env => bits254Value (lval (av env))) :=
  EvalsV.lit fun k hk => by
    simpa [bits254Value, pow_one] using evalsF_limbF ha k 1

theorem bits254Value_nat (env : Environment K) (v : ℕ) :
    toNat (bits254Value v) = v % 2 ^ 254 := by
  have heq : bits254Value v = (constWord 254 v).map (Expression.eval env) := by
    apply Vector.ext
    intro i hi
    simp only [bits254Value, constWord, Vector.getElem_ofFn, Vector.getElem_map]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm : v / 2 ^ i % 2 = 0 ∨ v / 2 ^ i % 2 = 1 := by omega
    rcases hm with h | h <;> simp [h, constBit, Expression.eval]
  rw [heq]
  exact wordVal_constWord env 254 v

private theorem bpos_local : 0 < base := WitgenNat.base_pos

def montY3OutProgram (lam x1 x3 y1 : Word 254) : M K (VExpr K 254) := do
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x3D := wordDigits x3
  let y1D := wordDigits y1
  let lx1 ← mulP lamD x1D
  let lhs ← addP lx1 (constDigits y3Bias 16) (uc 0)
  let lx3 ← mulP lamD x3D
  let rhs ← addP lx3 y1D (uc 0)
  let diffB ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return bits254 qr.2

def montY3OutValue (lam x1 x3 y1 : Word 254) (env : ProverEnvironment K) : Vector K 254 :=
  bits254Value (montY3SubRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1)
    (wordVal env.toEnvironment x3) (wordVal env.toEnvironment y1)).1

theorem computesV_montY3OutProgram (lam x1 x3 y1 : Word 254) :
    ComputesV #[] (montY3OutProgram lam x1 x3 y1) (montY3OutValue lam x1 x3 y1) := by
  unfold montY3OutProgram
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hx3 := evalsBig_wordDigits (S := #[]) x3
  have hy1 := evalsBig_wordDigits (S := #[]) y1
  refine Computes.bind (computesBig_mulP _ _ hlam hx1) fun S1 lx1 hS1 hlx1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx1
    (evalsBig_constDigits y3Bias 16) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono (hS1.trans hS2)) (hx3.mono (hS1.trans hS2)))
    fun S3 lx3 hS3 hlx3 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx3
    (hy1.mono (hS1.trans (hS2.trans hS3))) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S4 rhs hS4 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono (hS3.trans hS4)) hrhs (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  exact Computes.pure ((evalsV_bits254 hqr.2).congr fun env => by
    simp only [montY3OutValue, montY3SubRaw])

def montY3OutIR (lam x1 x3 y1 : Word 254) : Witgen.WitgenIR K 254 :=
  sealIR (montY3OutProgram lam x1 x3 y1)

theorem isIR_montY3OutIR (lam x1 x3 y1 : Word 254) :
    Challenge.WitgenIR.IsIR (montY3OutIR lam x1 x3 y1) := isIR_sealIR _

theorem eval_montY3OutIR (lam x1 x3 y1 : Word 254) (env : ProverEnvironment K) :
    (montY3OutIR lam x1 x3 y1).eval env = montY3OutValue lam x1 x3 y1 env := by
  rw [montY3OutIR, sealIR_eq]
  exact (computesV_montY3OutProgram lam x1 x3 y1).toIR env

theorem eval_montY3OutIR_congr (lam x1 x3 y1 : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), x3[i].eval env.toEnvironment = x3[i].eval env'.toEnvironment)
    (h4 : ∀ i (hi : i < 254), y1[i].eval env.toEnvironment = y1[i].eval env'.toEnvironment) :
    (montY3OutIR lam x1 x3 y1).eval env = (montY3OutIR lam x1 x3 y1).eval env' := by
  rw [eval_montY3OutIR, eval_montY3OutIR]
  simp only [montY3OutValue, wordVal_congr lam h1, wordVal_congr x1 h2,
    wordVal_congr x3 h3, wordVal_congr y1 h4]

def finalNoOldKProgram (lam x1 x3 y1 : Word 254) (helper : Word 255) : M K (VExpr K 256) := do
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x3D := wordDigits x3
  let y1D := wordDigits y1
  let lx1 ← mulP lamD x1D
  let lhs ← addP lx1 (constDigits y3Bias 16) (uc 0)
  let lx3 ← mulP lamD x3D
  let rhs ← addP lx3 y1D (uc 0)
  let diffB ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  let s ← addP qr.1 (constDigits (6 * 2 ^ 254) 9) (uc 0)
  let d ← subP s (CombinedWitness.digits helper) (uc 0)
  return CombinedWitness.bits256 d.1

def finalNoOldKRaw (lam x1 x3 y1 : Word 254) (helper : Word 255) (env : ProverEnvironment K) : ℕ :=
  let lx1 := WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment x1) 8)
  let lhs := addc lx1 (ofNat y3Bias 16) 0
  let lx3 := WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment x3) 8)
  let rhs := addc lx3 (ofNat (wordVal env.toEnvironment y1) 8) 0
  let diff := subb lhs rhs 0
  let qk := (divmod (ofNat q 8) diff 16 9 512).1
  lval (subb (addc qk (ofNat (6 * 2 ^ 254) 9) 0) (ofNat (wordVal env.toEnvironment helper) 8) 0)

def finalNoOldKValue (lam x1 x3 y1 : Word 254) (helper : Word 255) (env : ProverEnvironment K) : Vector K 256 :=
  CombinedWitness.bits256Value (finalNoOldKRaw lam x1 x3 y1 helper env)

theorem computesV_finalNoOldKProgram (lam x1 x3 y1 : Word 254) (helper : Word 255) :
    ComputesV #[] (finalNoOldKProgram lam x1 x3 y1 helper) (finalNoOldKValue lam x1 x3 y1 helper) := by
  unfold finalNoOldKProgram
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hx3 := evalsBig_wordDigits (S := #[]) x3
  have hy1 := evalsBig_wordDigits (S := #[]) y1
  refine Computes.bind (computesBig_mulP _ _ hlam hx1) fun S1 lx1 hS1 hlx1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx1
    (evalsBig_constDigits y3Bias 16) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono (hS1.trans hS2)) (hx3.mono (hS1.trans hS2)))
    fun S3 lx3 hS3 hlx3 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx3
    (hy1.mono (hS1.trans (hS2.trans hS3))) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S4 rhs hS4 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono (hS3.trans hS4)) hrhs (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hqr.1
    (evalsBig_constDigits (6 * 2 ^ 254) 9) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S7 s hS7 hs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hs
    (CombinedWitness.evalsBig_digits (S := S7) helper) (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S8 d hS8 hd => ?_
  exact Computes.pure ((CombinedWitness.evalsV_bits256 hd.1).congr fun env => by
    simp only [finalNoOldKValue, finalNoOldKRaw])

def finalNoOldKIR (lam x1 x3 y1 : Word 254) (helper : Word 255) : Witgen.WitgenIR K 256 :=
  sealIR (finalNoOldKProgram lam x1 x3 y1 helper)

theorem isIR_finalNoOldKIR (lam x1 x3 y1 : Word 254) (helper : Word 255) :
    Challenge.WitgenIR.IsIR (finalNoOldKIR lam x1 x3 y1 helper) := isIR_sealIR _

theorem eval_finalNoOldKIR (lam x1 x3 y1 : Word 254) (helper : Word 255) (env : ProverEnvironment K) :
    (finalNoOldKIR lam x1 x3 y1 helper).eval env = finalNoOldKValue lam x1 x3 y1 helper env := by
  rw [finalNoOldKIR, sealIR_eq]
  exact (computesV_finalNoOldKProgram lam x1 x3 y1 helper).toIR env

theorem eval_finalNoOldKIR_congr (lam x1 x3 y1 : Word 254) (helper : Word 255) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), x3[i].eval env.toEnvironment = x3[i].eval env'.toEnvironment)
    (h4 : ∀ i (hi : i < 254), y1[i].eval env.toEnvironment = y1[i].eval env'.toEnvironment)
    (h5 : ∀ i (hi : i < 255), helper[i].eval env.toEnvironment = helper[i].eval env'.toEnvironment) :
    (finalNoOldKIR lam x1 x3 y1 helper).eval env = (finalNoOldKIR lam x1 x3 y1 helper).eval env' := by
  rw [eval_finalNoOldKIR, eval_finalNoOldKIR]
  simp only [finalNoOldKValue, finalNoOldKRaw, wordVal_congr lam h1, wordVal_congr x1 h2,
    wordVal_congr x3 h3, wordVal_congr y1 h4, wordVal_congr helper h5]

private theorem length_addc_local : ∀ (a b : List ℕ) (c : ℕ),
    (addc a b c).length = max a.length b.length + 1
  | [], [], _ => by simp [addc]
  | [], _ :: bs, c => by simp [addc, length_addc_local [] bs _]
  | _ :: as, [], c => by simp [addc, length_addc_local as [] _]
  | _ :: as, _ :: bs, c => by simp only [addc, List.length_cons, length_addc_local as bs _]; omega

private theorem ofNat_spec {v n : ℕ} (hv : v < base ^ n) :
    Bounded (ofNat v n) ∧ (ofNat v n).length = n ∧ lval (ofNat v n) = v :=
  ⟨bounded_ofNat v n, length_ofNat v n, lval_ofNat_of_lt hv⟩

private theorem length_mulAdd_local : ∀ (b : List ℕ) (x c : ℕ), (mulAdd b x c).length = b.length + 1
  | [], _, _ => rfl
  | _ :: bs, x, c => by simp only [mulAdd, List.length_cons, length_mulAdd_local bs _ _]

private theorem length_mul_eq_local : ∀ (a b : List ℕ), a ≠ [] →
    (WitgenNat.mul a b).length = 2 * a.length + b.length
  | [], _, h => absurd rfl h
  | [a], b, _ => by simp only [WitgenNat.mul, length_addc_local, length_mulAdd_local, List.length_cons, List.length_nil]; omega
  | _ :: a' :: as, b, _ => by
    have ih := length_mul_eq_local (a' :: as) b (List.cons_ne_nil _ _)
    conv_lhs => unfold WitgenNat.mul
    rw [length_addc_local, length_mulAdd_local, List.length_cons, ih]
    simp only [List.length_cons]
    omega

private theorem subb_exact {xs ys : List ℕ} (hx : Bounded xs) (hy : Bounded ys)
    (hge : lval ys ≤ lval xs) (hlen : ys.length ≤ xs.length) :
    Bounded (subb xs ys 0) ∧ lval (subb xs ys 0) = lval xs - lval ys :=
  ⟨bounded_subb xs ys 0 hx hy (by norm_num), lval_subb_of_le hx hy hlen hge⟩

set_option maxRecDepth 4096 in
theorem finalNoOldK_exact (lam x1 x3 y1 : Word 254) (helper : Word 255) (env : ProverEnvironment K)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hx3 : wordVal env.toEnvironment x3 < q)
    (hy1 : wordVal env.toEnvironment y1 < q) :
    toNat ((finalNoOldKIR lam x1 x3 y1 helper).eval env) =
      (montY3SubRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1)
        (wordVal env.toEnvironment x3) (wordVal env.toEnvironment y1)).2 + 2 * 2 ^ 254 -
        wordVal env.toEnvironment helper := by
  rw [eval_finalNoOldKIR, finalNoOldKValue, CombinedWitness.bits256Value_nat env.toEnvironment]
  set E := env.toEnvironment
  set lx1 := WitgenNat.mul (ofNat (wordVal E lam) 8) (ofNat (wordVal E x1) 8)
  set lhs := addc lx1 (ofNat y3Bias 16) 0
  set lx3 := WitgenNat.mul (ofNat (wordVal E lam) 8) (ofNat (wordVal E x3) 8)
  set rhs := addc lx3 (ofNat (wordVal E y1) 8) 0
  set diff := subb lhs rhs 0
  set qk := (divmod (ofNat q 8) diff 16 9 512).1
  have hspec := montY3SubRaw_spec hlam hx1 hx3 hy1
  have hlam8 := ofNat_spec (lt_trans hlam q_lt_base8)
  have hx18 := ofNat_spec (lt_trans hx1 q_lt_base8)
  have hx38 := ofNat_spec (lt_trans hx3 q_lt_base8)
  have hy18 := ofNat_spec (lt_trans hy1 q_lt_base8)
  have hbias16 := ofNat_spec y3Bias_lt_base16
  have hq8 := ofNat_spec q_lt_base8
  have hlhsB : Bounded lhs := bounded_addc _ _ 0 (bounded_mul _ _ hlam8.1 hx18.1) hbias16.1 bpos_local
  have hrhsB : Bounded rhs := bounded_addc _ _ 0 (bounded_mul _ _ hlam8.1 hx38.1) hy18.1 bpos_local
  have hlhsVal : lval lhs = wordVal E lam * wordVal E x1 + y3Bias := by
    rw [lval_addc, lval_mul, hlam8.2.2, hx18.2.2, hbias16.2.2, add_zero]
  have hrhsVal : lval rhs = wordVal E lam * wordVal E x3 + wordVal E y1 := by
    rw [lval_addc, lval_mul, hlam8.2.2, hx38.2.2, hy18.2.2, add_zero]
  have hge : lval rhs ≤ lval lhs := by
    rw [hrhsVal, hlhsVal]
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have h1 : wordVal E lam * wordVal E x3 + wordVal E y1 < q * q := by nlinarith
    have h2 : q * q < y3Bias := by unfold y3Bias; nlinarith [q_pos]
    omega
  have hlen : rhs.length ≤ lhs.length := by
    have hne : ofNat (wordVal E lam) 8 ≠ [] := by
      intro h; have := length_ofNat (wordVal E lam) 8; rw [h] at this; simp at this
    rw [length_addc_local, length_addc_local, length_mul_eq_local _ _ hne, length_mul_eq_local _ _ hne,
      hlam8.2.1, hx18.2.1, hx38.2.1, hy18.2.1, hbias16.2.1]
    omega
  have hdiff := subb_exact hlhsB hrhsB hge hlen
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2, hlhsVal, hrhsVal]
    have h1 : wordVal E lam * wordVal E x1 < 2 ^ 508 := by
      calc wordVal E lam * wordVal E x1 < 2 ^ 254 * 2 ^ 254 :=
            Nat.mul_lt_mul'' (lt_trans hlam q_lt_2_254) (lt_trans hx1 q_lt_2_254)
        _ = 2 ^ 508 := by rw [← pow_add]
    have h3 : y3Bias < 2 ^ 508 := by
      unfold y3Bias
      calc q * 2 ^ 254 < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul_of_pos_right q_lt_2_254 (by positivity)
        _ = 2 ^ 508 := by rw [← pow_add]
    have h512 : 2 ^ 508 + 2 ^ 508 < 2 ^ 512 := by
      have : 2 ^ 512 = 16 * 2 ^ 508 := by rw [show (512 : ℕ) = 4 + 508 by rfl, pow_add]; norm_num
      have : 0 < 2 ^ 508 := by positivity
      omega
    omega
  have hbase16 : 2 ^ 512 ≤ base ^ 16 := by
    rw [show base = 2 ^ 32 by simp [base, W], ← pow_mul]
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt hbase16
  have hqkB : Bounded qk := hdm.1
  have hqkLen : qk.length = 16 := hdm.2.2.1
  have hbias9 : Bounded (ofNat (6 * 2 ^ 254) 9) := bounded_ofNat _ _
  have hbias9Val : lval (ofNat (6 * 2 ^ 254) 9) = 6 * 2 ^ 254 :=
    lval_ofNat_of_lt (by norm_num [base, W])
  have hS := bounded_addc _ _ 0 hqkB hbias9 bpos_local
  have hSVal : lval (addc qk (ofNat (6 * 2 ^ 254) 9) 0) = lval qk + 6 * 2 ^ 254 := by
    rw [lval_addc, hbias9Val, Nat.add_zero]
  have hh8 : wordVal E helper < base ^ 8 := by
    have h1 := wordVal_lt E helper
    have h2 : 2 ^ 255 < base ^ 8 := by norm_num [base, W]
    omega
  have hH := bounded_ofNat (wordVal E helper) 8
  have hHVal : lval (ofNat (wordVal E helper) 8) = wordVal E helper := lval_ofNat_of_lt hh8
  have hlenSH : (ofNat (wordVal E helper) 8).length ≤ (addc qk (ofNat (6 * 2 ^ 254) 9) 0).length := by
    simp [length_addc_local, length_ofNat, hqkLen]
  have hgeSH : lval (ofNat (wordVal E helper) 8) ≤ lval (addc qk (ofNat (6 * 2 ^ 254) 9) 0) := by
    rw [hHVal, hSVal]
    have := wordVal_lt E helper
    have : 2 ^ 255 = 2 * 2 ^ 254 := by norm_num
    omega
  have hraw : finalNoOldKRaw lam x1 x3 y1 helper env = lval qk + 6 * 2 ^ 254 - wordVal E helper := by
    unfold finalNoOldKRaw
    rw [lval_subb_of_le hS hH hlenSH hgeSH, hSVal, hHVal]
  rw [hraw]
  have hfinish_mod : ∀ (m2 h : ℕ), m2 < 2 ^ 255 → h < 2 ^ 255 →
      (m2 + 6 * 2 ^ 254 - h) % 2 ^ 256 = m2 + 2 * 2 ^ 254 - h := by
    intro m2 h ho hh
    have p255 : 2 ^ 255 = 2 * 2 ^ 254 := by norm_num
    have p256 : 2 ^ 256 = 4 * 2 ^ 254 := by norm_num
    have hlt : m2 + 2 * 2 ^ 254 - h < 2 ^ 256 := by rw [p256]; omega
    have heq : m2 + 6 * 2 ^ 254 - h = (m2 + 2 * 2 ^ 254 - h) + 2 ^ 256 := by rw [p256]; omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hqk_eq : lval qk = (montY3SubRaw (wordVal E lam) (wordVal E x1) (wordVal E x3) (wordVal E y1)).2 := by
    simp only [qk, diff, lhs, rhs, lx1, lx3, montY3SubRaw]
  rw [hqk_eq]
  generalize montY3SubRaw (wordVal E lam) (wordVal E x1) (wordVal E x3) (wordVal E y1) = p at hspec ⊢
  exact hfinish_mod p.2 _ hspec.2.1 (wordVal_lt E helper)

attribute [local irreducible] DeferredFinalAssert.assertion fastToRns rnsSub montY3OutIR finalNoOldKIR allocWord


def montY3OutHintProgram (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) : M K (VExpr K 254) := do
  let hqr ← DoubleYHint.digitsProgram h
  let y1D := hqr.2.take 8
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x3D := wordDigits x3
  let lx1 ← mulP lamD x1D
  let lhs ← addP lx1 (constDigits y3Bias 16) (uc 0)
  let lx3 ← mulP lamD x3D
  let rhs ← addP lx3 y1D (uc 0)
  let diffB ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return bits254 qr.2

def montY3OutHintValue (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) (env : ProverEnvironment K) : Vector K 254 :=
  bits254Value (montY3SubRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1)
    (wordVal env.toEnvironment x3) (DoubleYHint.rawPair h env).1).1

def montY3OutHintIR (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) : Witgen.WitgenIR K 254 :=
  sealIR (montY3OutHintProgram lam x1 x3 h)

theorem isIR_montY3OutHintIR (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) :
    Challenge.WitgenIR.IsIR (montY3OutHintIR lam x1 x3 h) := isIR_sealIR _

def finalNoOldKHintProgram (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) : M K (VExpr K 256) := do
  let hqr ← DoubleYHint.digitsProgram h
  let y1D := hqr.2.take 8
  let helpD := hqr.1.take 8
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x3D := wordDigits x3
  let lx1 ← mulP lamD x1D
  let lhs ← addP lx1 (constDigits y3Bias 16) (uc 0)
  let lx3 ← mulP lamD x3D
  let rhs ← addP lx3 y1D (uc 0)
  let diffB ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  let s ← addP qr.1 (constDigits (6 * 2 ^ 254) 9) (uc 0)
  let d ← subP s helpD (uc 0)
  return CombinedWitness.bits256 d.1

def finalNoOldKHintIR (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) : Witgen.WitgenIR K 256 :=
  sealIR (finalNoOldKHintProgram lam x1 x3 h)

theorem isIR_finalNoOldKHintIR (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) :
    Challenge.WitgenIR.IsIR (finalNoOldKHintIR lam x1 x3 h) := isIR_sealIR _


private theorem evalsBig_take {S : Array (Step K)} {ds : List (U64Expr K)} {dv}
    (h : EvalsBig S ds dv) (k : ℕ) :
    EvalsBig S (ds.take k) (fun env => (dv env).take k) := by
  refine ⟨fun env => ?_, fun env x hx => h.bounded env x (List.mem_of_mem_take hx), fun i hi => ?_⟩
  · simp [List.length_take, h.length_eq env]
  · have hik : i < k := by simp [List.length_take] at hi; omega
    have hilen : i < ds.length := by simp [List.length_take] at hi; omega
    have hev := h.evals i hilen
    simpa [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hik] using hev

def montY3OutHintValueRaw (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) (env : ProverEnvironment K) : Vector K 254 :=
  let lx1 := WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment x1) 8)
  let lhs := addc lx1 (ofNat y3Bias 16) 0
  let lx3 := WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment x3) 8)
  let rhs := addc lx3 ((DoubleYHint.rawDigits h env).2.take 8) 0
  let diff := subb lhs rhs 0
  bits254Value (lval (divmod (ofNat q 8) diff 16 9 512).2)

theorem computesV_montY3OutHintProgramRaw (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) :
    ComputesV #[] (montY3OutHintProgram lam x1 x3 h) (montY3OutHintValueRaw lam x1 x3 h) := by
  unfold montY3OutHintProgram
  refine Computes.bind (DoubleYHint.computes_digitsProgram #[] h) fun S0 hqr0 hS0 hhqr => ?_
  have hy1 := evalsBig_take hhqr.2 8
  have hlam := (evalsBig_wordDigits (S := #[]) lam).mono hS0
  have hx1 := (evalsBig_wordDigits (S := #[]) x1).mono hS0
  have hx3 := (evalsBig_wordDigits (S := #[]) x3).mono hS0
  refine Computes.bind (computesBig_mulP _ _ hlam hx1) fun S1 lx1 hS1 hlx1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx1
    (evalsBig_constDigits y3Bias 16) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono (hS1.trans hS2)) (hx3.mono (hS1.trans hS2)))
    fun S3 lx3 hS3 hlx3 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx3
    (hy1.mono (hS1.trans (hS2.trans hS3))) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S4 rhs hS4 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono (hS3.trans hS4)) hrhs (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  exact Computes.pure (evalsV_bits254 hqr.2)

theorem eval_montY3OutHintIR_raw (lam x1 x3 : Word 254) (h : DoubleYHint.Hint)
    (env : ProverEnvironment K) :
    (montY3OutHintIR lam x1 x3 h).eval env = montY3OutHintValueRaw lam x1 x3 h env := by
  rw [montY3OutHintIR, sealIR_eq]
  exact (computesV_montY3OutHintProgramRaw lam x1 x3 h).toIR env

attribute [local irreducible] DoubleYHint.rawDigits DoubleYHint.rawPair

private theorem ofNat_lval_take8_dfc {xs : List ℕ} (hb : Bounded xs) (hlen : 8 ≤ xs.length) :
    ofNat (lval (xs.take 8)) 8 = xs.take 8 := by
  have hbt : Bounded (xs.take 8) := fun d hd => hb d (List.mem_of_mem_take hd)
  have ht := FusedDigits.ofNat_lval_take (xs.take 8) hbt 8 (by rw [List.length_take]; omega)
  rwa [List.take_take, Nat.min_self] at ht

private theorem rawDigits_take8_eq_ofNat_yp (h : DoubleYHint.Hint) (env : ProverEnvironment K)
    (hhq : h.LtQ env.toEnvironment) :
    (DoubleYHint.rawDigits h env).2.take 8 = ofNat (DoubleYHint.rawPair h env).1 8 := by
  have hb := DoubleYHint.rawDigits_bounded_and_lengths h env hhq.1 hhq.2.1 hhq.2.2.1 hhq.2.2.2
  have heq := DoubleYHint.rawDigits_take8_yp h env hhq.1 hhq.2.1 hhq.2.2.1 hhq.2.2.2
  have hlen : 8 ≤ (DoubleYHint.rawDigits h env).2.length := by rw [hb.2.2.2]; decide
  have hrev := ofNat_lval_take8_dfc hb.2.1 hlen
  rw [heq] at hrev
  exact hrev.symm

private theorem rawDigits_take8_eq_ofNat_helper (h : DoubleYHint.Hint) (env : ProverEnvironment K)
    (hhq : h.LtQ env.toEnvironment) :
    (DoubleYHint.rawDigits h env).1.take 8 = ofNat (DoubleYHint.rawPair h env).2 8 := by
  have hb := DoubleYHint.rawDigits_bounded_and_lengths h env hhq.1 hhq.2.1 hhq.2.2.1 hhq.2.2.2
  have heq := DoubleYHint.rawDigits_take8_helper h env hhq.1 hhq.2.1 hhq.2.2.1 hhq.2.2.2
  have hlen : 8 ≤ (DoubleYHint.rawDigits h env).1.length := by rw [hb.2.2.1]; decide
  have hrev := ofNat_lval_take8_dfc hb.1 hlen
  rw [heq] at hrev
  exact hrev.symm

set_option maxRecDepth 16384 in
theorem eval_montY3OutHintIR (lam x1 x3 : Word 254) (h : DoubleYHint.Hint)
    (env : ProverEnvironment K) (hhq : h.LtQ env.toEnvironment) :
    (montY3OutHintIR lam x1 x3 h).eval env = montY3OutHintValue lam x1 x3 h env := by
  rw [eval_montY3OutHintIR_raw]
  have htake := rawDigits_take8_eq_ofNat_yp h env hhq
  simp only [montY3OutHintValueRaw, montY3OutHintValue, montY3SubRaw, htake]

set_option maxRecDepth 16384 in
theorem eval_montY3OutHintIR_congr (lam x1 x3 : Word 254) (h : DoubleYHint.Hint)
    {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), x3[i].eval env.toEnvironment = x3[i].eval env'.toEnvironment)
    (hhl : ∀ i (hi : i < 254), h.lam[i].eval env.toEnvironment = h.lam[i].eval env'.toEnvironment)
    (hhx : ∀ i (hi : i < 254), h.x[i].eval env.toEnvironment = h.x[i].eval env'.toEnvironment)
    (hhx2 : ∀ i (hi : i < 254), h.x2[i].eval env.toEnvironment = h.x2[i].eval env'.toEnvironment)
    (hhy : ∀ i (hi : i < 254), h.y[i].eval env.toEnvironment = h.y[i].eval env'.toEnvironment) :
    (montY3OutHintIR lam x1 x3 h).eval env = (montY3OutHintIR lam x1 x3 h).eval env' := by
  rw [eval_montY3OutHintIR_raw lam x1 x3 h env, eval_montY3OutHintIR_raw lam x1 x3 h env']
  simp only [montY3OutHintValueRaw, DoubleYHint.rawDigits,
    wordVal_congr lam h1, wordVal_congr x1 h2, wordVal_congr x3 h3,
    wordVal_congr h.lam hhl, wordVal_congr h.x hhx,
    wordVal_congr h.x2 hhx2, wordVal_congr h.y hhy]

def finalNoOldKHintValue (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) (env : ProverEnvironment K) : Vector K 256 :=
  let (yp, hp) := DoubleYHint.rawPair h env
  let lx1 := WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment x1) 8)
  let lhs := addc lx1 (ofNat y3Bias 16) 0
  let lx3 := WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment x3) 8)
  let rhs := addc lx3 (ofNat yp 8) 0
  let diff := subb lhs rhs 0
  let qk := (divmod (ofNat q 8) diff 16 9 512).1
  CombinedWitness.bits256Value (lval (subb (addc qk (ofNat (6 * 2 ^ 254) 9) 0) (ofNat hp 8) 0))

def finalNoOldKHintValueRaw (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) (env : ProverEnvironment K) : Vector K 256 :=
  let lx1 := WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment x1) 8)
  let lhs := addc lx1 (ofNat y3Bias 16) 0
  let lx3 := WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment x3) 8)
  let rhs := addc lx3 ((DoubleYHint.rawDigits h env).2.take 8) 0
  let diff := subb lhs rhs 0
  let qk := (divmod (ofNat q 8) diff 16 9 512).1
  CombinedWitness.bits256Value (lval (subb (addc qk (ofNat (6 * 2 ^ 254) 9) 0) ((DoubleYHint.rawDigits h env).1.take 8) 0))

theorem computesV_finalNoOldKHintProgramRaw (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) :
    ComputesV #[] (finalNoOldKHintProgram lam x1 x3 h) (finalNoOldKHintValueRaw lam x1 x3 h) := by
  unfold finalNoOldKHintProgram
  refine Computes.bind (DoubleYHint.computes_digitsProgram #[] h) fun S0 hqr0 hS0 hhqr => ?_
  have hy1 := evalsBig_take hhqr.2 8
  have hhelp := evalsBig_take hhqr.1 8
  have hlam := (evalsBig_wordDigits (S := #[]) lam).mono hS0
  have hx1 := (evalsBig_wordDigits (S := #[]) x1).mono hS0
  have hx3 := (evalsBig_wordDigits (S := #[]) x3).mono hS0
  refine Computes.bind (computesBig_mulP _ _ hlam hx1) fun S1 lx1 hS1 hlx1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx1
    (evalsBig_constDigits y3Bias 16) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono (hS1.trans hS2)) (hx3.mono (hS1.trans hS2)))
    fun S3 lx3 hS3 hlx3 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx3
    (hy1.mono (hS1.trans (hS2.trans hS3))) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S4 rhs hS4 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono (hS3.trans hS4)) hrhs (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hqr.1
    (evalsBig_constDigits (6 * 2 ^ 254) 9) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S7 s hS7 hs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hs
    (hhelp.mono (hS1.trans (hS2.trans (hS3.trans (hS4.trans (hS5.trans (hS6.trans hS7)))))))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S8 d hS8 hd => ?_
  exact Computes.pure (CombinedWitness.evalsV_bits256 hd.1)

theorem eval_finalNoOldKHintIR_raw (lam x1 x3 : Word 254) (h : DoubleYHint.Hint)
    (env : ProverEnvironment K) :
    (finalNoOldKHintIR lam x1 x3 h).eval env = finalNoOldKHintValueRaw lam x1 x3 h env := by
  rw [finalNoOldKHintIR, sealIR_eq]
  exact (computesV_finalNoOldKHintProgramRaw lam x1 x3 h).toIR env

set_option maxRecDepth 16384 in
theorem eval_finalNoOldKHintIR (lam x1 x3 : Word 254) (h : DoubleYHint.Hint)
    (env : ProverEnvironment K) (hhq : h.LtQ env.toEnvironment) :
    (finalNoOldKHintIR lam x1 x3 h).eval env = finalNoOldKHintValue lam x1 x3 h env := by
  rw [eval_finalNoOldKHintIR_raw]
  have htake2 := rawDigits_take8_eq_ofNat_yp h env hhq
  have htake1 := rawDigits_take8_eq_ofNat_helper h env hhq
  simp only [finalNoOldKHintValueRaw, finalNoOldKHintValue, htake1, htake2]


theorem finalNoOldKHint_exact (lam x1 x3 : Word 254) (h : DoubleYHint.Hint) (env : ProverEnvironment K)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hx3 : wordVal env.toEnvironment x3 < q)
    (hhq : h.LtQ env.toEnvironment) :
    toNat ((finalNoOldKHintIR lam x1 x3 h).eval env) =
      (montY3SubRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1)
        (wordVal env.toEnvironment x3) (DoubleYHint.rawPair h env).1).2 + 2 * 2 ^ 254 -
        (DoubleYHint.rawPair h env).2 := by
  have hrawSpec := montY3SubRaw_spec hhq.1 hhq.2.1 hhq.2.2.1 hhq.2.2.2
  have hpb : (DoubleYHint.rawPair h env).1 < q ∧ (DoubleYHint.rawPair h env).2 < 2 ^ 255 := by
    unfold DoubleYHint.rawPair
    rcases hm : montY3SubRaw (wordVal env.toEnvironment h.lam) (wordVal env.toEnvironment h.x)
      (wordVal env.toEnvironment h.x2) (wordVal env.toEnvironment h.y) with ⟨a, b⟩
    rw [hm] at hrawSpec
    exact ⟨hrawSpec.1, hrawSpec.2.1⟩
  have hy1 : (DoubleYHint.rawPair h env).1 < q := hpb.1
  have hhp : (DoubleYHint.rawPair h env).2 < 2 ^ 255 := hpb.2
  rw [eval_finalNoOldKHintIR lam x1 x3 h env hhq, finalNoOldKHintValue, CombinedWitness.bits256Value_nat env.toEnvironment]
  set E := env.toEnvironment
  set yp := (DoubleYHint.rawPair h env).1
  set hp := (DoubleYHint.rawPair h env).2
  set lx1 := WitgenNat.mul (ofNat (wordVal E lam) 8) (ofNat (wordVal E x1) 8)
  set lhs := addc lx1 (ofNat y3Bias 16) 0
  set lx3 := WitgenNat.mul (ofNat (wordVal E lam) 8) (ofNat (wordVal E x3) 8)
  set rhs := addc lx3 (ofNat yp 8) 0
  set diff := subb lhs rhs 0
  set qk := (divmod (ofNat q 8) diff 16 9 512).1
  have hspec := montY3SubRaw_spec hlam hx1 hx3 hy1
  have hlam8 := ofNat_spec (lt_trans hlam q_lt_base8)
  have hx18 := ofNat_spec (lt_trans hx1 q_lt_base8)
  have hx38 := ofNat_spec (lt_trans hx3 q_lt_base8)
  have hy18 := ofNat_spec (lt_trans hy1 q_lt_base8)
  have hbias16 := ofNat_spec y3Bias_lt_base16
  have hq8 := ofNat_spec q_lt_base8
  have hlhsB : Bounded lhs := bounded_addc _ _ 0 (bounded_mul _ _ hlam8.1 hx18.1) hbias16.1 bpos_local
  have hrhsB : Bounded rhs := bounded_addc _ _ 0 (bounded_mul _ _ hlam8.1 hx38.1) hy18.1 bpos_local
  have hlhsVal : lval lhs = wordVal E lam * wordVal E x1 + y3Bias := by
    rw [lval_addc, lval_mul, hlam8.2.2, hx18.2.2, hbias16.2.2, add_zero]
  have hrhsVal : lval rhs = wordVal E lam * wordVal E x3 + yp := by
    rw [lval_addc, lval_mul, hlam8.2.2, hx38.2.2, hy18.2.2, add_zero]
  have hge : lval rhs ≤ lval lhs := by
    rw [hrhsVal, hlhsVal]
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have h1 : wordVal E lam * wordVal E x3 + yp < q * q := by nlinarith
    have h2 : q * q < y3Bias := by unfold y3Bias; nlinarith [q_pos]
    omega
  have hlen : rhs.length ≤ lhs.length := by
    have hne : ofNat (wordVal E lam) 8 ≠ [] := by
      intro hne'; have := length_ofNat (wordVal E lam) 8; rw [hne'] at this; simp at this
    rw [length_addc_local, length_addc_local, length_mul_eq_local _ _ hne, length_mul_eq_local _ _ hne,
      hlam8.2.1, hx18.2.1, hx38.2.1, hy18.2.1, hbias16.2.1]
    omega
  have hdiff := subb_exact hlhsB hrhsB hge hlen
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2, hlhsVal, hrhsVal]
    have h1 : wordVal E lam * wordVal E x1 < 2 ^ 508 := by
      calc wordVal E lam * wordVal E x1 < 2 ^ 254 * 2 ^ 254 :=
            Nat.mul_lt_mul'' (lt_trans hlam q_lt_2_254) (lt_trans hx1 q_lt_2_254)
        _ = 2 ^ 508 := by rw [← pow_add]
    have h3 : y3Bias < 2 ^ 508 := by
      unfold y3Bias
      calc q * 2 ^ 254 < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul_of_pos_right q_lt_2_254 (by positivity)
        _ = 2 ^ 508 := by rw [← pow_add]
    have h512 : 2 ^ 508 + 2 ^ 508 < 2 ^ 512 := by
      have : 2 ^ 512 = 16 * 2 ^ 508 := by rw [show (512 : ℕ) = 4 + 508 by rfl, pow_add]; norm_num
      have : 0 < 2 ^ 508 := by positivity
      omega
    omega
  have hbase16 : 2 ^ 512 ≤ base ^ 16 := by
    rw [show base = 2 ^ 32 by simp [base, W], ← pow_mul]
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt hbase16
  have hqkB : Bounded qk := hdm.1
  have hqkLen : qk.length = 16 := hdm.2.2.1
  have hbias9 : Bounded (ofNat (6 * 2 ^ 254) 9) := bounded_ofNat _ _
  have hbias9Val : lval (ofNat (6 * 2 ^ 254) 9) = 6 * 2 ^ 254 :=
    lval_ofNat_of_lt (by norm_num [base, W])
  have hS := bounded_addc _ _ 0 hqkB hbias9 bpos_local
  have hSVal : lval (addc qk (ofNat (6 * 2 ^ 254) 9) 0) = lval qk + 6 * 2 ^ 254 := by
    rw [lval_addc, hbias9Val, Nat.add_zero]
  have hh8 : hp < base ^ 8 := by
    have h2 : 2 ^ 255 < base ^ 8 := by norm_num [base, W]
    omega
  have hH := bounded_ofNat hp 8
  have hHVal : lval (ofNat hp 8) = hp := lval_ofNat_of_lt hh8
  have hlenSH : (ofNat hp 8).length ≤ (addc qk (ofNat (6 * 2 ^ 254) 9) 0).length := by
    simp [length_addc_local, length_ofNat, hqkLen]
  have hgeSH : lval (ofNat hp 8) ≤ lval (addc qk (ofNat (6 * 2 ^ 254) 9) 0) := by
    rw [hHVal, hSVal]
    have : 2 ^ 255 = 2 * 2 ^ 254 := by norm_num
    omega
  have hrawVal : lval (subb (addc qk (ofNat (6 * 2 ^ 254) 9) 0) (ofNat hp 8) 0) =
      lval qk + 6 * 2 ^ 254 - hp := by
    rw [lval_subb_of_le hS hH hlenSH hgeSH, hSVal, hHVal]
  rw [hrawVal]
  have hfinish_mod : ∀ (m2 hv : ℕ), m2 < 2 ^ 255 → hv < 2 ^ 255 →
      (m2 + 6 * 2 ^ 254 - hv) % 2 ^ 256 = m2 + 2 * 2 ^ 254 - hv := by
    intro m2 hv ho hh'
    have p255 : 2 ^ 255 = 2 * 2 ^ 254 := by norm_num
    have p256 : 2 ^ 256 = 4 * 2 ^ 254 := by norm_num
    have hlt : m2 + 2 * 2 ^ 254 - hv < 2 ^ 256 := by rw [p256]; omega
    have heq : m2 + 6 * 2 ^ 254 - hv = (m2 + 2 * 2 ^ 254 - hv) + 2 ^ 256 := by rw [p256]; omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hqk_eq : lval qk = (montY3SubRaw (wordVal E lam) (wordVal E x1) (wordVal E x3) yp).2 := by
    simp only [qk, diff, lhs, rhs, lx1, lx3, montY3SubRaw]
  rw [hqk_eq]
  generalize montY3SubRaw (wordVal E lam) (wordVal E x1) (wordVal E x3) yp = p at hspec ⊢
  exact hfinish_mod p.2 hp hspec.2.1 hhp

set_option maxRecDepth 16384 in
theorem eval_finalNoOldKHintIR_congr (lam x1 x3 : Word 254) (h : DoubleYHint.Hint)
    {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), x3[i].eval env.toEnvironment = x3[i].eval env'.toEnvironment)
    (hhl : ∀ i (hi : i < 254), h.lam[i].eval env.toEnvironment = h.lam[i].eval env'.toEnvironment)
    (hhx : ∀ i (hi : i < 254), h.x[i].eval env.toEnvironment = h.x[i].eval env'.toEnvironment)
    (hhx2 : ∀ i (hi : i < 254), h.x2[i].eval env.toEnvironment = h.x2[i].eval env'.toEnvironment)
    (hhy : ∀ i (hi : i < 254), h.y[i].eval env.toEnvironment = h.y[i].eval env'.toEnvironment) :
    (finalNoOldKHintIR lam x1 x3 h).eval env = (finalNoOldKHintIR lam x1 x3 h).eval env' := by
  rw [eval_finalNoOldKHintIR_raw lam x1 x3 h env,
      eval_finalNoOldKHintIR_raw lam x1 x3 h env']
  simp only [finalNoOldKHintValueRaw, DoubleYHint.rawDigits,
    wordVal_congr lam h1, wordVal_congr x1 h2, wordVal_congr x3 h3,
    wordVal_congr h.lam hhl, wordVal_congr h.x hhx,
    wordVal_congr h.x2 hhx2, wordVal_congr h.y hhy]

def circuit (lam x xd : Word 254) (h : DoubleYHint.Hint)
    (lamR xR xdR rawYR : RnsVal) : Circuit K (Word 254 × RnsVal) := do
  let dx ← rnsSub xR xdR
  let out ← allocWord 254 (montY3OutHintIR lam x xd h)
  let k ← allocWord 256 (finalNoOldKHintIR lam x xd h)
  DeferredGuard.guard k[252] k[253] k[254] k[255]
  let outR ← fastToRns out
  let kR ← fastToRns k
  DeferredFinalAssert.assertion lamR dx rawYR outR kR
  pure (out,outR)

def cost : Count := rnsSubCost + ⟨254,0⟩ + ⟨256,0⟩ + ⟨1,2⟩ + fastToRnsCost 254 + fastToRnsCost 256 + DeferredFinalAssert.cost
def elabCount : ℕ := rnsSubElab + 254 + 256 + 1 + fastToRnsElab 254 + fastToRnsElab 256 + DeferredFinalAssert.elabCount
private theorem assoc (a b c : Count) : (a+b)+c = a+(b+c) := by cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem add_zero (a : Count) : a + Count.zero = a := by cases a; rfl

theorem circuit_cost (lam x xd : Word 254) (h : DoubleYHint.Hint) (lamR xR xdR rawYR : RnsVal) :
    CostIs (circuit lam x xd h lamR xR xdR rawYR) cost := by
  unfold circuit
  refine costIs_eq (CostIs.bind (rnsSub_cost xR xdR) fun dx =>
    CostIs.bind (allocWord_cost 254 _) fun out =>
    CostIs.bind (allocWord_cost 256 _) fun k =>
    CostIs.bind (DeferredGuard.guard_cost _ _ _ _) fun _ =>
    CostIs.bind (fastToRns_cost out) fun outR =>
    CostIs.bind (fastToRns_cost k) fun kR =>
    CostIs.bind (DeferredFinalAssert.assertion_cost lamR dx rawYR outR kR) fun _ =>
    CostIs.pure (out,outR)) (by simp only [cost, assoc, add_zero])

theorem circuit_elab (lam x xd : Word 254) (h : DoubleYHint.Hint) (lamR xR xdR rawYR : RnsVal) :
    ElabSpec (circuit lam x xd h lamR xR xdR rawYR) elabCount := by
  unfold circuit
  refine ElabSpec.eq (ElabSpec.bind (rnsSub_elab xR xdR) fun dx =>
    ElabSpec.bind (allocWord_elab 254 _) fun out =>
    ElabSpec.bind (allocWord_elab 256 _) fun k =>
    ElabSpec.bind (DeferredGuard.guard_elab _ _ _ _) fun _ =>
    ElabSpec.bind (fastToRns_elab out) fun outR =>
    ElabSpec.bind (fastToRns_elab k) fun kR =>
    ElabSpec.bind (DeferredFinalAssert.assertion_elab lamR dx rawYR outR kR) fun _ =>
    ElabSpec.pure (out,outR)) (by simp only [elabCount, Nat.add_assoc, Nat.add_zero])

theorem circuit_checked {aff : Prop} (lam x xd : Word 254) (h : DoubleYHint.Hint)
    (lamR xR xdR rawYR : RnsVal)
    (hlamR : aff → RnsAffine lamR) (hxR : aff → RnsAffine xR)
    (hxdR : aff → RnsAffine xdR) (hyR : aff → RnsAffine rawYR) :
    Checked aff (circuit lam x xd h lamR xR xdR rawYR)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) := by
  unfold circuit
  refine Checked.bind (rnsSub_checked hxR hxdR) fun dx hdx => ?_
  refine Checked.bind (allocWord_checked 254 _ (isIR_montY3OutHintIR lam x xd h)) fun out hout => ?_
  refine Checked.bind (allocWord_checked 256 _ (isIR_finalNoOldKHintIR lam x xd h)) fun k hk => ?_
  refine Checked.bind (DeferredGuard.guard_checked _ _ _ _
    (fun h => (hk h) 252 (by decide)) (fun h => (hk h) 253 (by decide))
    (fun h => (hk h) 254 (by decide)) (fun h => (hk h) 255 (by decide))) fun _ _ => ?_
  refine Checked.bind (fastToRns_checked hout) fun outR houtR => ?_
  refine Checked.bind (fastToRns_checked hk) fun kR hkR => ?_
  refine Checked.bind (DeferredFinalAssert.assertion_checked lamR dx rawYR outR kR hlamR hdx hyR houtR hkR) fun _ _ => ?_
  exact Checked.pure (out,outR) (fun h => ⟨hout h, houtR h⟩)

private theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') : ReadsW m' w := fun i hi => (hw i hi).mono h

set_option maxRecDepth 16384 in
theorem circuit_safe {k : ℕ} (lam x xd : Word 254) (h : DoubleYHint.Hint)
    (lamR xR xdR rawYR : RnsVal)
    (hlam : ReadsW k lam) (hx : ReadsW k x) (hxd : ReadsW k xd) (hh : h.Reads k)
    (hlamR : RnsReads k lamR) (hxR : RnsReads k xR)
    (hxdR : RnsReads k xdR) (hyR : RnsReads k rawYR) :
    Safe k (circuit lam x xd h lamR xR xdR rawYR)
      (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) := by
  unfold circuit
  refine Safe.bind (rnsSub_safe hxR hxdR) fun k1 h1 dx hdx => ?_
  refine Safe.bind (allocWord_safe (montY3OutHintIR lam x xd h)
    (fun k' hk _ _ hag => eval_montY3OutHintIR_congr lam x xd h
      (fun i hi => (hlam i hi).mono (by omega) _ _ hag)
      (fun i hi => (hx i hi).mono (by omega) _ _ hag)
      (fun i hi => (hxd i hi).mono (by omega) _ _ hag)
      (fun i hi => (hh.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hh.2.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hh.2.2.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hh.2.2.2 i hi).mono (by omega) _ _ hag))) fun k2 h2 out hout => ?_
  refine Safe.bind (allocWord_safe (finalNoOldKHintIR lam x xd h)
    (fun k' hk _ _ hag => eval_finalNoOldKHintIR_congr lam x xd h
      (fun i hi => (hlam i hi).mono (by omega) _ _ hag)
      (fun i hi => (hx i hi).mono (by omega) _ _ hag)
      (fun i hi => (hxd i hi).mono (by omega) _ _ hag)
      (fun i hi => (hh.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hh.2.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hh.2.2.1 i hi).mono (by omega) _ _ hag)
      (fun i hi => (hh.2.2.2 i hi).mono (by omega) _ _ hag))) fun k3 h3 kw hkw => ?_
  refine Safe.bind (DeferredGuard.guard_safe _ _ _ _
    (hkw 252 (by decide)) (hkw 253 (by decide)) (hkw 254 (by decide)) (hkw 255 (by decide))) fun k3g h3g _ _ => ?_
  refine Safe.bind (fastToRns_safe (readsW_mono hout (by omega))) fun k4 h4 outR houtR => ?_
  refine Safe.bind (fastToRns_safe (readsW_mono hkw (by omega))) fun k5 h5 kR hkR => ?_
  refine Safe.bind (DeferredFinalAssert.assertion_safe lamR dx rawYR outR kR
    (rnsReads_mono (by omega) hlamR) (rnsReads_mono (by omega) hdx)
    (rnsReads_mono (by omega) hyR) (rnsReads_mono (by omega) houtR) hkR) fun k6 h6 _ _ => ?_
  exact Safe.pure (out,outR) fun _ hk =>
    ⟨readsW_mono hout (by omega), rnsReads_mono (by omega) houtR⟩

attribute [local irreducible] DeferredBounds.T DeferredBounds.B DeferredBounds.Q DeferredBounds.C31

theorem final_bound (env : Environment K) (lam x xd out : Word 254) (k : Word 256) (y : ℤ)
    (hy : |y| ≤ DeferredBounds.B + DeferredBounds.T)
    (hg : 2^252 ≤ wordVal env k ∧ wordVal env k < 15*2^252) :
    2 * |(wordVal env lam : ℤ) * ((wordVal env x : ℤ) - wordVal env xd) - (y + wordVal env out) -
      (Specs.BabyJubJub.q : ℤ) * wordVal env k + (2 * 2^254 * Specs.BabyJubJub.q : ℤ)| < (rnsLimitTrunc 31 : ℤ) := by
  have hl : (wordVal env lam : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr (wordVal_lt env lam))
  have hx : (wordVal env x : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr (wordVal_lt env x))
  have hd : (wordVal env xd : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr (wordVal_lt env xd))
  have ho : (wordVal env out : ℤ) < DeferredBounds.T := by
    simpa only [DeferredBounds.T, Nat.cast_pow, Nat.cast_ofNat] using (Int.ofNat_lt.mpr (wordVal_lt env out))
  have hk : (wordVal env k : ℤ) < 2^256 := by exact_mod_cast wordVal_lt env k
  have hl0 : 0 ≤ (wordVal env lam : ℤ) := Int.natCast_nonneg _
  have hx0 : 0 ≤ (wordVal env x : ℤ) := Int.natCast_nonneg _
  have hd0 : 0 ≤ (wordVal env xd : ℤ) := Int.natCast_nonneg _
  have ho0 : 0 ≤ (wordVal env out : ℤ) := Int.natCast_nonneg _
  have hk0 : 0 ≤ (wordVal env k : ℤ) := Int.natCast_nonneg _
  have ht : 0 ≤ DeferredBounds.T := by unfold DeferredBounds.T; positivity
  have hp : |(wordVal env lam : ℤ) * ((wordVal env x : ℤ) - wordVal env xd)| ≤ DeferredBounds.B := by
    unfold DeferredBounds.B
    rw [abs_le]; constructor <;> nlinarith
  have ho' : |(wordVal env out : ℤ)| ≤ DeferredBounds.T := by rw [abs_of_nonneg ho0]; linarith
  have hq0 : 0 ≤ DeferredBounds.Q := by unfold DeferredBounds.Q; positivity
  have hqk0 : DeferredBounds.Q * (2^252 : ℤ) ≤ DeferredBounds.Q * (wordVal env k : ℤ) := by
    have h := Int.ofNat_le.mpr hg.1
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    exact mul_le_mul_of_nonneg_left h hq0
  have hqk1 : DeferredBounds.Q * (wordVal env k : ℤ) ≤ DeferredBounds.Q * (15*2^252 - 1) := by
    have h := Int.ofNat_lt.mpr hg.2
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    have h1 : (wordVal env k : ℤ) ≤ 15*2^252 - 1 := by omega
    exact mul_le_mul_of_nonneg_left h1 hq0
  have h := DeferredBounds.final_guarded_interval _ _ _ _ hp hy ho' hqk0 hqk1
  unfold DeferredBounds.C31 DeferredBounds.Q DeferredBounds.T at h
  simpa only [rnsLimitTrunc, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, sub_add_eq_sub_sub] using
    (mul_lt_mul_of_pos_left h (show (0 : ℤ) < 2 by decide))

theorem circuit_sound (env : Environment K) (lam x xd : Word 254) (h : DoubleYHint.Hint)
    (lamR xR xdR rawYR : RnsVal) (y : ℤ)
    (hlam : RnsRepresents env lamR (wordVal env lam)) (hx : RnsRepresents env xR (wordVal env x))
    (hxd : RnsRepresents env xdR (wordVal env xd)) (hy : RnsRepresents env rawYR y)
    (hybound : |y| ≤ DeferredBounds.B + DeferredBounds.T) :
    soundJudge env (circuit lam x xd h lamR xR xdR rawYR) (fun r =>
      (∃ k : Word 256, (wordVal env lam : ℤ) * ((wordVal env x : ℤ) - wordVal env xd) -
        (y + wordVal env r.1) - (Specs.BabyJubJub.q : ℤ) * wordVal env k +
        (2 * 2^254 * Specs.BabyJubJub.q : ℤ) = 0) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold circuit
  refine soundJudge.bind (rnsSub_sound env hx hxd) fun dx hdx => ?_
  refine soundJudge.bind (allocWord_sound env 254 _) fun out _ => ?_
  refine soundJudge.bind (allocWord_sound env 256 _) fun k _ => ?_
  refine soundJudge.bind (DeferredGuard.guard_sound env k[252] k[253] k[254] k[255]) fun _ hg => ?_
  have hg' := (DeferredGuard.word_guard256_top_iff env k).mp hg
  refine soundJudge.bind (fastToRns_sound env (by simp [pow2W]) out) fun outR hout => ?_
  refine soundJudge.bind (fastToRns_sound env (by simp [pow2W]) k) fun kR hk => ?_
  refine soundJudge.bind (DeferredFinalAssert.assertion_sound env lamR dx rawYR outR kR _ _ _ _ _ hlam hdx hy hout hk
    (final_bound env lam x xd out k y hybound hg')) fun _ heq => ?_
  exact soundJudge.pure (out,outR) ⟨⟨k,heq⟩,hout⟩

end Solution.BabyJubJubScalarMulGF2.DeferredFinalCore
