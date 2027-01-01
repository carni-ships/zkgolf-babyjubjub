import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.CombinedWitness
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.WeierCurve

/-!
# WitgenIR Programs for Short Weierstrass Arithmetic (`WeierWitgen`)

Provides `weierX3IR`, `weierDblLamIR`, and `weierAddLamIR` with full `IsIR`,
`eval`, `eval_congr`, and `_spec` theorems.
-/

namespace Solution.BabyJubJubScalarMulGF2.WeierWitgen

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 600

open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.MontIR
open Solution.BabyJubJubScalarMulGF2.MontFermat
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.WeierCurve

private theorem q_cast_zero_F : (q : F q) = 0 := ZMod.natCast_self q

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

private theorem subb_exact {xs ys : List ℕ} (hx : Bounded xs) (hy : Bounded ys)
    (hge : lval ys ≤ lval xs) (hlen : ys.length ≤ xs.length) :
    Bounded (subb xs ys 0) ∧ lval (subb xs ys 0) = lval xs - lval ys :=
  ⟨bounded_subb xs ys 0 hx hy (by norm_num), lval_subb_of_le hx hy hlen hge⟩

private theorem length_addc : ∀ (a b : List ℕ) (c : ℕ),
    (addc a b c).length = max a.length b.length + 1
  | [], [], _ => by simp [addc]
  | [], _ :: bs, c => by simp [addc, length_addc [] bs _]
  | _ :: as, [], c => by simp [addc, length_addc as [] _]
  | _ :: as, _ :: bs, c => by simp only [addc, List.length_cons, length_addc as bs _]; omega

private theorem length_mulAdd : ∀ (b : List ℕ) (x c : ℕ), (mulAdd b x c).length = b.length + 1
  | [], _, _ => by simp [mulAdd]
  | _ :: bs, x, c => by simp only [mulAdd, List.length_cons, length_mulAdd bs _ _]

private theorem length_mul_eq : ∀ (a b : List ℕ), a ≠ [] →
    (WitgenNat.mul a b).length = 2 * a.length + b.length
  | [], _, h => absurd rfl h
  | [a], b, _ => by simp only [WitgenNat.mul, length_addc, length_mulAdd, List.length_cons, List.length_nil]; omega
  | a :: a' :: as, b, _ => by
    have ih := length_mul_eq (a' :: as) b (List.cons_ne_nil _ _)
    simp only [WitgenNat.mul, length_addc, length_mulAdd, List.length_cons] at ih ⊢; omega

private theorem length_digitsOfLimbs (x : Montgomery.Native64x8.Limbs8) : (digitsOfLimbs x).length = 8 := rfl

private theorem bounded_digitsOfLimbs {x : Montgomery.Native64x8.Limbs8} (hx : x.Bounded) :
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

private theorem quotientLimbs_bounded_ofLen {a b : List ℕ}
    (ha : Bounded a) (hb : Bounded b) (hla : a.length = 8) (hlb : b.length = 8) :
    (quotientLimbs (limbsOfDigits a) (limbsOfDigits b)).Bounded :=
  (quotientLimbs_spec _ _
    (limbsOfDigits_spec ha hla).1 (limbsOfDigits_spec hb hlb).1).1

private theorem length_subb : ∀ (xs ys : List ℕ) (b : ℕ), (subb xs ys b).length = xs.length
  | [], _, _ => rfl
  | _ :: xs, [], _ => by simp [subb, length_subb xs [] _]
  | _ :: xs, _ :: ys, _ => by simp [subb, length_subb xs ys _]

private theorem lval_take_of_lt : ∀ (k : ℕ) (xs : List ℕ),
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
    rw [lval_take_of_lt k ds hdsB hdslt]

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

private theorem lval_replicate_zero : ∀ k, lval (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, lval_replicate_zero k]

private theorem lval_append_replicate_zero : ∀ (xs : List ℕ) (k : ℕ),
    lval (xs ++ List.replicate k 0) = lval xs
  | [], k => by simp [lval_replicate_zero, lval]
  | x :: xs, k => by simp [lval, lval_append_replicate_zero xs k]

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

private theorem evalsU_wireU {S : Array (Step K)} (w : Wire) :
    EvalsU S (wireU w) (fun env => (w.eval env.toEnvironment).val) :=
  (EvalsU.bit w 0).congr fun env => by
    rcases f2_cases (w.eval env.toEnvironment) with h | h <;> rw [h] <;> decide

private theorem ofNat_spec {v n : ℕ} (hv : v < base ^ n) :
    Bounded (ofNat v n) ∧ (ofNat v n).length = n ∧ lval (ofNat v n) = v :=
  ⟨bounded_ofNat v n, length_ofNat v n, lval_ofNat_of_lt hv⟩

/-! ## 1. `weierX3IR`: `(x3, k)` with `lam^2 + 4*q = k*q + x3 + x1 + x2` -/

def weierX3Program (lam x1 x2 : Word 254) : M K (VExpr K 509) := do
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x2D := wordDigits x2
  let lam2 ← mulP lamD lamD
  let lhs ← addP lam2 (constDigits (4 * q) 8) (uc 0)
  let s2 ← addP x1D x2D (uc 0)
  let diffB ← subP lhs s2 (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return pairBitsOut qr.2 qr.1

def weierX3Raw (vlam vx1 vx2 : ℕ) : ℕ × ℕ :=
  let lamD := ofNat vlam 8
  let x1D := ofNat vx1 8
  let x2D := ofNat vx2 8
  let lhs := addc (WitgenNat.mul lamD lamD) (ofNat (4 * q) 8) 0
  let s2 := addc x1D x2D 0
  let diff := subb lhs s2 0
  let qr := divmod (ofNat q 8) diff 16 9 512
  (lval qr.2, lval qr.1)

def weierX3Value (lam x1 x2 : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  pairBitsVec
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (ofNat (wordVal env.toEnvironment x1) 8) (ofNat (wordVal env.toEnvironment x2) 8) 0) 0) 16 9 512).2)
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (ofNat (wordVal env.toEnvironment x1) 8) (ofNat (wordVal env.toEnvironment x2) 8) 0) 0) 16 9 512).1)

private theorem q_lt_base8' : q < base ^ 8 := q_lt_base8

private theorem four_q_lt_base8' : 4 * q < base ^ 8 := four_q_lt_base8

private theorem pow508_add_pow256_lt_pow512' : 2 ^ 508 + 2 ^ 256 < 2 ^ 512 := by
  have h1 : 2 ^ 256 < 2 ^ 508 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h2 : 2 ^ 508 + 2 ^ 508 = 2 ^ 509 := by rw [pow_succ']; omega
  have h3 : 2 ^ 509 < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  exact lt_trans (Nat.add_lt_add_left h1 _) (h2.symm ▸ h3)
private theorem pow512_le_base16' : 2 ^ 512 ≤ base ^ 16 := pow512_le_base16
private theorem base_pos' : 0 < base := WitgenNat.base_pos

theorem weierX3Raw_spec {vlam vx1 vx2 : ℕ} (hlam : vlam < q) (hx1 : vx1 < q) (hx2 : vx2 < q) :
    let (vx3, vk) := weierX3Raw vlam vx1 vx2
    vx3 < q ∧ vk < 2 ^ 255 ∧ vlam * vlam + 4 * q = vk * q + vx3 + vx1 + vx2 := by
  dsimp only [weierX3Raw]
  have hlam8 := ofNat_spec (lt_trans hlam q_lt_base8')
  have hx18 := ofNat_spec (lt_trans hx1 q_lt_base8')
  have hx28 := ofNat_spec (lt_trans hx2 q_lt_base8')
  have hq8 := ofNat_spec q_lt_base8'
  have h4q8 := ofNat_spec four_q_lt_base8'
  have hlam2B : Bounded (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) := bounded_mul _ _ hlam8.1 hlam8.1
  have hlam2Val : lval (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) = vlam * vlam := by
    rw [lval_mul, hlam8.2.2]
  have hlhsB : Bounded (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q) 8) 0) :=
    bounded_addc _ _ 0 hlam2B h4q8.1 base_pos'
  have hlhsVal : lval (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q) 8) 0) =
      vlam * vlam + 4 * q := by
    rw [lval_addc, hlam2Val, h4q8.2.2, add_zero]
  have hs2B : Bounded (addc (ofNat vx1 8) (ofNat vx2 8) 0) :=
    bounded_addc _ _ 0 hx18.1 hx28.1 base_pos'
  have hs2Val : lval (addc (ofNat vx1 8) (ofNat vx2 8) 0) = vx1 + vx2 := by
    rw [lval_addc, hx18.2.2, hx28.2.2, add_zero]
  have hge : lval (addc (ofNat vx1 8) (ofNat vx2 8) 0) ≤
      lval (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q) 8) 0) := by
    rw [hs2Val, hlhsVal]; omega
  have hlen : (addc (ofNat vx1 8) (ofNat vx2 8) 0).length ≤
      (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q) 8) 0).length := by
    have hne : ofNat vlam 8 ≠ [] := by
      intro h; have := length_ofNat vlam 8; rw [h] at this; simp at this
    rw [length_addc, length_addc, length_mul_eq _ _ hne, hx18.2.1, hx28.2.1, hlam8.2.1, h4q8.2.1]
    omega
  have hdiff := subb_exact hlhsB hs2B hge hlen
  rw [hlhsVal, hs2Val] at hdiff
  have hdiffLt : lval (subb (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q) 8) 0)
      (addc (ofNat vx1 8) (ofNat vx2 8) 0) 0) < 2 ^ 512 := by
    rw [hdiff.2]
    have h1 : vlam < 2 ^ 254 := lt_trans hlam q_lt_2_254
    have h2 : 4 * q < 2 ^ 256 := by norm_num [Specs.BabyJubJub.q]
    have hsq : vlam * vlam < 2 ^ 508 := by
      calc vlam * vlam < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h1
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans (Nat.add_lt_add hsq h2) pow508_add_pow256_lt_pow512')
  have hdm := divmod_spec (ofNat q 8) _ 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16'
  have hquotVal : lval (divmod (ofNat q 8) (subb (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q) 8) 0) (addc (ofNat vx1 8) (ofNat vx2 8) 0) 0) 16 9 512).1 =
      (vlam * vlam + 4 * q - (vx1 + vx2)) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hremVal : lval (divmod (ofNat q 8) (subb (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q) 8) 0) (addc (ofNat vx1 8) (ofNat vx2 8) 0) 0) 16 9 512).2 =
      (vlam * vlam + 4 * q - (vx1 + vx2)) % q := by
    rw [hdm.2.2.2.2.2, hdiff.2, hq8.2.2]
  refine ⟨by rw [hremVal]; exact Nat.mod_lt _ q_pos, ?_, ?_⟩
  · rw [hquotVal]
    have hdivLt : (vlam * vlam + 4 * q - (vx1 + vx2)) / q < q + 4 := by
      rw [Nat.div_lt_iff_lt_mul q_pos]
      have : vlam * vlam < q * q := Nat.mul_lt_mul'' hlam hlam
      have : vlam * vlam + 4 * q < (q + 4) * q := by nlinarith
      exact lt_of_le_of_lt (Nat.sub_le _ _) this
    have : q + 4 < 2 ^ 255 := by norm_num [Specs.BabyJubJub.q]
    exact lt_trans hdivLt this
  · rw [hquotVal, hremVal]
    have hdiv := Nat.div_add_mod (vlam * vlam + 4 * q - (vx1 + vx2)) q
    have hle : vx1 + vx2 ≤ vlam * vlam + 4 * q := by omega
    rw [Nat.mul_comm q _] at hdiv
    omega

theorem computesV_weierX3Program (lam x1 x2 : Word 254) :
    ComputesV #[] (weierX3Program lam x1 x2) (weierX3Value lam x1 x2) := by
  unfold weierX3Program weierX3Value
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hx2 := evalsBig_wordDigits (S := #[]) x2
  refine Computes.bind (computesBig_mulP _ _ hlam hlam) fun S1 lam2 hS1 hlam2 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlam2
    (evalsBig_constDigits (4 * q) 8) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos'))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0)
    (hx1.mono (hS1.trans hS2)) (hx2.mono (hS1.trans hS2))
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos'))
    fun S3 s2 hS3 hs2 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono hS3) hs2 (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S4 diffB hS4 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1)
    fun S5 qr hS5 hqr => ?_
  exact Computes.pure (evalsV_pairBitsOut hqr.2 hqr.1)

def weierX3IR (lam x1 x2 : Word 254) : Witgen.WitgenIR K 509 := sealIR (weierX3Program lam x1 x2)
theorem isIR_weierX3IR (lam x1 x2 : Word 254) : Challenge.WitgenIR.IsIR (weierX3IR lam x1 x2) := isIR_sealIR _

theorem eval_weierX3IR (lam x1 x2 : Word 254) (env : ProverEnvironment K) :
    (weierX3IR lam x1 x2).eval env = weierX3Value lam x1 x2 env := by
  rw [weierX3IR, sealIR_eq]
  exact (computesV_weierX3Program lam x1 x2).toIR env

theorem eval_weierX3IR_congr (lam x1 x2 : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), x2[i].eval env.toEnvironment = x2[i].eval env'.toEnvironment) :
    (weierX3IR lam x1 x2).eval env = (weierX3IR lam x1 x2).eval env' := by
  rw [eval_weierX3IR, eval_weierX3IR]
  simp only [weierX3Value, wordVal_congr lam h1, wordVal_congr x1 h2, wordVal_congr x2 h3]

def weierX3Program508 (lam x1 x2 : Word 254) : M K (VExpr K 508) := do
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x2D := wordDigits x2
  let lam2 ← mulP lamD lamD
  let lhs ← addP lam2 (constDigits (4 * q) 8) (uc 0)
  let s2 ← addP x1D x2D (uc 0)
  let diffB ← subP lhs s2 (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return pairBitsOut508 qr.2 qr.1

theorem weierX3Raw_quotient_lt254 {vlam vx1 vx2 : ℕ}
    (hlam : vlam < q) (hx1 : vx1 < q) (hx2 : vx2 < q) :
    (weierX3Raw vlam vx1 vx2).2 < 2 ^ 254 := by
  have hspec := weierX3Raw_spec hlam hx1 hx2
  rcases hp : weierX3Raw vlam vx1 vx2 with ⟨vx3, vk⟩
  rw [hp] at hspec
  dsimp only at hspec
  have hsq : vlam * vlam < q * q := Nat.mul_lt_mul'' hlam hlam
  have hle : vk * q ≤ vlam * vlam + 4 * q := by omega
  have hlt : vk * q < (q + 4) * q := by nlinarith
  have hk : vk < q + 4 := Nat.lt_of_mul_lt_mul_right hlt
  have hq4 : q + 4 < 2 ^ 254 := by norm_num [Specs.BabyJubJub.q]
  omega

def weierX3Value508 (lam x1 x2 : Word 254) (env : ProverEnvironment K) : Vector K 508 :=
  pairBitsVec508
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (ofNat (wordVal env.toEnvironment x1) 8) (ofNat (wordVal env.toEnvironment x2) 8) 0) 0) 16 9 512).2)
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (ofNat (wordVal env.toEnvironment x1) 8) (ofNat (wordVal env.toEnvironment x2) 8) 0) 0) 16 9 512).1)

theorem computesV_weierX3Program508 (lam x1 x2 : Word 254) :
    ComputesV #[] (weierX3Program508 lam x1 x2) (weierX3Value508 lam x1 x2) := by
  unfold weierX3Program508 weierX3Value508
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hx2 := evalsBig_wordDigits (S := #[]) x2
  refine Computes.bind (computesBig_mulP _ _ hlam hlam) fun S1 lam2 hS1 hlam2 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlam2
    (evalsBig_constDigits (4 * q) 8) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos'))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0)
    (hx1.mono (hS1.trans hS2)) (hx2.mono (hS1.trans hS2))
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos'))
    fun S3 s2 hS3 hs2 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono hS3) hs2 (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S4 diffB hS4 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1)
    fun S5 qr hS5 hqr => ?_
  exact Computes.pure (evalsV_pairBitsOut508 hqr.2 hqr.1)

def weierX3IR508 (lam x1 x2 : Word 254) : Witgen.WitgenIR K 508 := sealIR (weierX3Program508 lam x1 x2)
theorem isIR_weierX3IR508 (lam x1 x2 : Word 254) : Challenge.WitgenIR.IsIR (weierX3IR508 lam x1 x2) := isIR_sealIR _

theorem eval_weierX3IR508 (lam x1 x2 : Word 254) (env : ProverEnvironment K) :
    (weierX3IR508 lam x1 x2).eval env = weierX3Value508 lam x1 x2 env := by
  rw [weierX3IR508, sealIR_eq]
  exact (computesV_weierX3Program508 lam x1 x2).toIR env

theorem eval_weierX3IR508_congr (lam x1 x2 : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), x2[i].eval env.toEnvironment = x2[i].eval env'.toEnvironment) :
    (weierX3IR508 lam x1 x2).eval env = (weierX3IR508 lam x1 x2).eval env' := by
  rw [eval_weierX3IR508, eval_weierX3IR508]
  simp only [weierX3Value508, wordVal_congr lam h1, wordVal_congr x1 h2, wordVal_congr x2 h3]

theorem eval_weierX3IR508_raw (lam x1 x2 : Word 254) (env : ProverEnvironment K) :
    (weierX3IR508 lam x1 x2).eval env =
      pairBitsVec508 (weierX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).1
                     (weierX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).2 := by
  rw [eval_weierX3IR508]; simp only [weierX3Value508, weierX3Raw]

/-! ## 2. `weierDblLamIR`: `(lam, klam)` for Short Weierstrass RNS Doubling -/

private theorem aW_lt_base8 : aW_nat < base ^ 8 := lt_trans aW_nat_lt_q q_lt_base8'
private theorem three_lt_base8' : 3 < base ^ 8 := three_lt_base8
private theorem one_lt_base8' : 1 < base ^ 8 := one_lt_base8
private theorem q_lt_2_254' : q < 2 ^ 254 := q_lt_2_254

private theorem weier_numFull_lt_2_512 {vu : ℕ} (hu : vu < q) :
    3 * (vu * vu) + aW_nat < 2 ^ 512 := by
  have h1 : vu < 2 ^ 254 := lt_trans hu q_lt_2_254'
  have hsq : vu * vu < 2 ^ 508 := by
    calc vu * vu < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h1
      _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
  have haW : aW_nat < 2 ^ 254 := lt_trans aW_nat_lt_q q_lt_2_254'
  have h254 : 2 ^ 254 ≤ 2 ^ 508 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h4 : 4 * 2 ^ 508 ≤ 2 ^ 512 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

private theorem weier_numFull_lt_dblBiasQ {vu : ℕ} (hu : vu < q) :
    3 * (vu * vu) + aW_nat < dblBiasQ := by
  have h1 : 3 * (vu * vu) + aW_nat < 3 * (q * q) + q := by
    have hvu : vu * vu < q * q := Nat.mul_lt_mul'' hu hu
    have haW : aW_nat < q := aW_nat_lt_q
    omega
  have h2 : 3 * q + 1 ≤ dblBiasK := by
    unfold dblBiasK
    have hq254 : q < 2 ^ 254 := q_lt_2_254'
    omega
  have h3 : 3 * (q * q) + q = q * (3 * q + 1) := by ring
  exact lt_of_lt_of_le h1 (h3 ▸ Nat.mul_le_mul_left q h2)

private theorem weier_dbl_lhs_lt_2_512 {vlam vden : ℕ} (hlam : vlam < q) (hden : vden < 2 * q) :
    vlam * vden + dblBiasQ < 2 ^ 512 := by
  have h1 : vlam < 2 ^ 254 := lt_trans hlam q_lt_2_254'
  have h2 : vden < 2 * 2 ^ 254 := lt_trans hden (by linarith [q_lt_2_254'])
  have hmul : vlam * vden < 2 * 2 ^ 508 := by
    calc vlam * vden < 2 ^ 254 * (2 * 2 ^ 254) := Nat.mul_lt_mul'' h1 h2
      _ = 2 * (2 ^ 254 * 2 ^ 254) := by ring
      _ = 2 * 2 ^ (254 + 254) := by rw [← pow_add]
  have hbias : dblBiasQ < 4 * 2 ^ 508 := dblBiasQ_lt_4_508
  have h512 : 2 * 2 ^ 508 + 4 * 2 ^ 508 ≤ 2 ^ 512 := by
    have h8 : 8 * 2 ^ 508 = 2 ^ 511 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
    have hle : 2 ^ 511 ≤ 2 ^ 512 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  omega

private theorem weier_dbl_lhs_lt_q_2_256 {vlam vden : ℕ} (hlam : vlam < q) (hden : vden < 2 * q) :
    vlam * vden + dblBiasQ < 2 ^ 256 * q := by
  have hK : 2 * q + dblBiasK ≤ 2 ^ 256 := by
    have h := two_q_add_dblBiasK_le_256; omega
  have hmul : vlam * vden < (2 * q) * q := by
    calc vlam * vden < q * (2 * q) := Nat.mul_lt_mul'' hlam hden
      _ = (2 * q) * q := by ring
  unfold dblBiasQ
  calc vlam * vden + q * dblBiasK < (2 * q) * q + q * dblBiasK := by omega
    _ = (2 * q + dblBiasK) * q := by ring
    _ ≤ 2 ^ 256 * q := Nat.mul_le_mul_right q hK

private theorem dblBiasQ_lt_base16' : dblBiasQ < base ^ 16 := dblBiasQ_lt_base16

private theorem two_mul_254_lt_512' : 2 * 2 ^ 254 < 2 ^ 512 := by
  rw [(pow_succ' 2 254).symm]
  exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

private theorem dblBiasQ_cast_zero' : (dblBiasQ : F q) = 0 := dblBiasQ_cast_zero

private theorem divmod_rem_take8_len_of_len' {xs : List ℕ} (hB : Bounded xs) (hle : xs.length ≤ 16) :
    ((divmod (ofNat q 8) xs 16 9 512).2.take 8).length = 8 := by
  have hlt := lval_lt_pow_base hB
  have hbp : base ^ 16 = 2 ^ 512 := by rw [base_pow]; simp [W]
  have hlt' : lval xs < 2 ^ 512 := lt_of_lt_of_le hlt (hbp ▸ Nat.pow_le_pow_right base_pos' hle)
  have hdm := divmod_spec (ofNat q 8) xs 512 16 9 (bounded_ofNat q 8) hB
    (by rw [lval_ofNat_of_lt q_lt_base8']; exact q_pos)
    (by rw [length_ofNat]; norm_num) hlt' pow512_le_base16'
  rw [List.length_take, hdm.2.2.2.1]; rfl

def weierDblLamProgram (u v : Word 254) (outInf : Wire) : M K (VExpr K 510) := do
  let uD := wordDigits u
  let vD := wordDigits v
  let u2 ← mulP uD uD
  let u2x3 ← mulP (constDigits 3 8) u2
  let numFull ← addP u2x3 (constDigits aW_nat 8) (uc 0)
  let num16 := numFull.take 16
  let numQR ← divmodP qDigits num16 16 9 512
  let numModQ := numQR.2.take 8
  let twoV ← addP vD vD (uc 0)
  let denFull ← selectP (wireU outInf) (padDigits (constDigits 1 8) 1) twoV
  let denQR ← divmodP qDigits denFull 16 9 512
  let denModQ := denQR.2.take 8
  let lamL ← quotientP (L8.ofList numModQ) (L8.ofList denModQ)
  let lamD := lamL.toList
  let prod ← mulP lamD denFull
  let lhs ← addP prod (constDigits dblBiasQ 16) (uc 0)
  let diffB ← subP lhs num16 (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return pairBitsOut510 lamD qr.1

def weierDblLamRaw (vu vv vinf : ℕ) : ℕ × ℕ :=
  let uD := ofNat vu 8
  let vD := ofNat vv 8
  let num16 := (addc (WitgenNat.mul (ofNat 3 8) (WitgenNat.mul uD uD)) (ofNat aW_nat 8) 0).take 16
  let numModQ := (divmod (ofNat q 8) num16 16 9 512).2.take 8
  let denFull := if vinf = 0 then addc vD vD 0 else padNat (ofNat 1 8) 1
  let denModQ := (divmod (ofNat q 8) denFull 16 9 512).2.take 8
  let lamD := digitsOfLimbs (quotientLimbs (limbsOfDigits numModQ) (limbsOfDigits denModQ))
  let lhs := addc (WitgenNat.mul lamD denFull) (ofNat dblBiasQ 16) 0
  let diff := subb lhs num16 0
  (lval lamD, lval (divmod (ofNat q 8) diff 16 9 512).1)

def weierDblLamValue (u v : Word 254) (outInf : Wire) (env : ProverEnvironment K) : Vector K 510 :=
  let p := weierDblLamRaw (wordVal env.toEnvironment u) (wordVal env.toEnvironment v)
    (outInf.eval env.toEnvironment).val
  pairBitsVec510 p.1 p.2

theorem weierDblLamRaw_spec {vu vv vinf : ℕ}
    (hu : vu < q) (hv : vv < q) (hden_ne : vinf = 0 → vv ≠ 0) :
    let (vlam, vk) := weierDblLamRaw vu vv vinf
    let denVal := if vinf = 0 then 2 * vv else 1
    vlam < q ∧ vk < 2 ^ 256 ∧
      vlam * denVal + dblBiasQ = vk * q + (3 * (vu * vu) + aW_nat) := by
  dsimp only [weierDblLamRaw]
  set uD := ofNat vu 8
  set vD := ofNat vv 8
  set u2 := WitgenNat.mul uD uD
  set u2x3 := WitgenNat.mul (ofNat 3 8) u2
  set numFull := addc u2x3 (ofNat aW_nat 8) 0
  set num16 := numFull.take 16
  set numDM := divmod (ofNat q 8) num16 16 9 512
  set numModQ := numDM.2.take 8
  set twoV := addc vD vD 0
  set denFull := if vinf = 0 then twoV else padNat (ofNat 1 8) 1
  set denDM := divmod (ofNat q 8) denFull 16 9 512
  set denModQ := denDM.2.take 8
  set lamL := quotientLimbs (limbsOfDigits numModQ) (limbsOfDigits denModQ)
  set lamD := digitsOfLimbs lamL
  set prod := WitgenNat.mul lamD denFull
  set lhs := addc prod (ofNat dblBiasQ 16) 0
  set diff := subb lhs num16 0
  set denVal := if vinf = 0 then 2 * vv else 1
  have hu8 := ofNat_spec (lt_trans hu q_lt_base8')
  have hv8 := ofNat_spec (lt_trans hv q_lt_base8')
  have h38 := ofNat_spec three_lt_base8'
  have haW8 := ofNat_spec aW_lt_base8
  have h18 := ofNat_spec one_lt_base8'
  have hq8 := ofNat_spec q_lt_base8'
  have hbias16 := ofNat_spec dblBiasQ_lt_base16'
  have hu2B : Bounded u2 := bounded_mul _ _ hu8.1 hu8.1
  have hu2Val : lval u2 = vu * vu := by rw [lval_mul, hu8.2.2]
  have hu2x3B : Bounded u2x3 := bounded_mul _ _ h38.1 hu2B
  have hu2x3Val : lval u2x3 = 3 * (vu * vu) := by rw [lval_mul, h38.2.2, hu2Val]
  have hnumFullB : Bounded numFull := bounded_addc _ _ 0 hu2x3B haW8.1 base_pos'
  have hnumFullVal : lval numFull = 3 * (vu * vu) + aW_nat := by
    rw [lval_addc, hu2x3Val, haW8.2.2, add_zero]
  have hnum16B : Bounded num16 := bounded_take hnumFullB 16
  have hnum16Val : lval num16 = 3 * (vu * vu) + aW_nat := by
    rw [← hnumFullVal]
    exact lval_take_of_lt 16 numFull hnumFullB
      (lt_of_lt_of_le (by rw [hnumFullVal]; exact weier_numFull_lt_2_512 hu) pow512_le_base16')
  have hnumDM := divmod_spec (ofNat q 8) num16 512 16 9 hq8.1 hnum16B
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num)
    (by rw [hnum16Val]; exact weier_numFull_lt_2_512 hu) pow512_le_base16'
  have hnumModB : Bounded numModQ := bounded_take hnumDM.2.1 8
  have hnumModLen : numModQ.length = 8 := by
    show (numDM.2.take 8).length = 8
    rw [List.length_take, hnumDM.2.2.2.1]; rfl
  have hnumModVal : lval numModQ = lval num16 % q := by
    have hlt : lval numDM.2 < base ^ 8 := by
      rw [hnumDM.2.2.2.2.2, hq8.2.2]
      exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8'
    rw [lval_take_of_lt 8 numDM.2 hnumDM.2.1 hlt, hnumDM.2.2.2.2.2, hq8.2.2]
  have hdenFullB : Bounded denFull := by
    dsimp only [denFull]; split_ifs
    · exact bounded_addc _ _ 0 hv8.1 hv8.1 base_pos'
    · exact bounded_padNat h18.1 1
  have hdenFullLen : denFull.length = 9 := by
    dsimp only [denFull]; split_ifs
    · rw [length_addc, hv8.2.1]; simp
    · simp [padNat, h18.2.1]
  have hdenFullVal : lval denFull = denVal := by
    dsimp only [denFull, denVal]; split_ifs
    · rw [lval_addc, hv8.2.2]; omega
    · rw [padNat, lval_append_replicate_zero, h18.2.2]
  have hdenValLt : denVal < 2 * q := by
    dsimp only [denVal]; split_ifs
    · omega
    · have : 1 < q := by norm_num [Specs.BabyJubJub.q]
      omega
  have hdenFullLt : lval denFull < 2 ^ 512 := by
    rw [hdenFullVal]
    have hq254 : q < 2 ^ 254 := q_lt_2_254'
    have h255 := two_mul_254_lt_512'
    omega
  have hdenDM := divmod_spec (ofNat q 8) denFull 512 16 9 hq8.1 hdenFullB
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdenFullLt pow512_le_base16'
  have hdenModB : Bounded denModQ := bounded_take hdenDM.2.1 8
  have hdenModLen : denModQ.length = 8 := by
    show (denDM.2.take 8).length = 8
    rw [List.length_take, hdenDM.2.2.2.1]; rfl
  have hdenModVal : lval denModQ = denVal % q := by
    have hlt : lval denDM.2 < base ^ 8 := by
      rw [hdenDM.2.2.2.2.2, hq8.2.2]
      exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8'
    rw [lval_take_of_lt 8 denDM.2 hdenDM.2.1 hlt, hdenDM.2.2.2.2.2, hq8.2.2, hdenFullVal]
  have hdenModNz : lval denModQ ≠ 0 := by
    rw [hdenModVal]
    dsimp only [denVal]
    split_ifs with h0
    · have hvv := hden_ne h0
      intro hmod
      have hdvd : q ∣ 2 * vv := Nat.dvd_of_mod_eq_zero hmod
      have hcop : Nat.Coprime q 2 := by norm_num [Specs.BabyJubJub.q]
      have hqvv : q ∣ vv := hcop.dvd_of_dvd_mul_left hdvd
      exact hvv (Nat.eq_zero_of_dvd_of_lt hqvv hv)
    · norm_num [Specs.BabyJubJub.q]
  have hnL := limbsOfDigits_spec hnumModB hnumModLen
  have hdL := limbsOfDigits_spec hdenModB hdenModLen
  have hqSpec := quotientLimbs_spec _ _ hnL.1 hdL.1
  have hlamB : Bounded lamD := bounded_digitsOfLimbs hqSpec.1
  have hlamLen : lamD.length = 8 := length_digitsOfLimbs lamL
  have hlamVal : lval lamD = lamL.toNat := lval_digitsOfLimbs lamL
  have hlamEq : lamL.toNat = ((lval num16 : F q) * (denVal : F q)⁻¹).val := by
    rw [hqSpec.2, hnL.2, hdL.2, hnumModVal, hdenModVal]
    simp [ZMod.natCast_mod]
  have hlamLt : lamL.toNat < q := by rw [hlamEq]; exact ZMod.val_lt _
  have hdenF_ne : (denVal : F q) ≠ 0 := by
    intro h0; apply hdenModNz; rw [hdenModVal, ← ZMod.val_natCast (n := q) denVal, h0]; simp
  have hlamMod : (lamL.toNat : F q) * (denVal : F q) = (lval num16 : F q) := by
    rw [hlamEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdenF_ne, mul_one]
  have hprodB : Bounded prod := bounded_mul _ _ hlamB hdenFullB
  have hprodVal : lval prod = lamL.toNat * denVal := by
    rw [lval_mul, hlamVal, hdenFullVal]
  have hlhsB : Bounded lhs := bounded_addc _ _ 0 hprodB hbias16.1 base_pos'
  have hlhsVal : lval lhs = lamL.toNat * denVal + dblBiasQ := by
    rw [lval_addc, hprodVal, hbias16.2.2, add_zero]
  have hge : lval num16 ≤ lval lhs := by
    rw [hlhsVal, hnum16Val]
    have := weier_numFull_lt_dblBiasQ hu
    omega
  have hlen : num16.length ≤ lhs.length := by
    have hnum16Len : num16.length = 16 := by
      show (numFull.take 16).length = 16
      rw [List.length_take]
      have : numFull.length ≥ 16 := by
        rw [length_addc]
        have : u2x3.length ≥ 16 := by
          have h3ne : ofNat 3 8 ≠ [] := by intro h; have := h38.2.1; rw [h] at this; simp at this
          have hune : uD ≠ [] := by
            intro h'; change ofNat vu 8 = [] at h'; have := hu8.2.1; rw [h'] at this; simp at this
          rw [length_mul_eq _ _ h3ne, length_mul_eq _ _ hune, h38.2.1, hu8.2.1]; omega
        omega
      omega
    have hlhsLen : lhs.length ≥ 16 := by
      rw [length_addc, hbias16.2.1]; omega
    omega
  have hdiff := subb_exact hlhsB hnum16B hge hlen
  rw [hlhsVal] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (weier_dbl_lhs_lt_2_512 hlamLt hdenValLt)
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16'
  have hquotVal : lval (divmod (ofNat q 8) diff 16 9 512).1 =
      (lamL.toNat * denVal + dblBiasQ - lval num16) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hremZero : (lamL.toNat * denVal + dblBiasQ - lval num16) % q = 0 := by
    have hle : lval num16 ≤ lamL.toNat * denVal + dblBiasQ := by rw [← hlhsVal]; exact hge
    have hcast : (((lamL.toNat * denVal + dblBiasQ - lval num16 : ℕ)) : F q) = 0 := by
      have hadd : (lamL.toNat * denVal + dblBiasQ - lval num16) + lval num16 =
          lamL.toNat * denVal + dblBiasQ := Nat.sub_add_cancel hle
      have hc := congrArg (Nat.cast : ℕ → F q) hadd
      push_cast at hc
      rw [dblBiasQ_cast_zero', add_zero] at hc
      linear_combination hc + hlamMod
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact hval
  refine ⟨by rw [hlamVal]; exact hlamLt, ?_, ?_⟩
  · rw [hquotVal]
    rw [Nat.div_lt_iff_lt_mul q_pos]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (weier_dbl_lhs_lt_q_2_256 hlamLt hdenValLt)
  · rw [hlamVal, hquotVal, ← hnum16Val]
    have hle : lval num16 ≤ lamL.toNat * denVal + dblBiasQ := by rw [← hlhsVal]; exact hge
    have hdiv := Nat.div_add_mod (lamL.toNat * denVal + dblBiasQ - lval num16) q
    rw [hremZero, add_zero, Nat.mul_comm q _] at hdiv
    omega

theorem computesV_weierDblLamProgram (u v : Word 254) (outInf : Wire) :
    ComputesV #[] (weierDblLamProgram u v outInf) (weierDblLamValue u v outInf) := by
  unfold weierDblLamProgram
  have hu := evalsBig_wordDigits (S := #[]) u
  have hv := evalsBig_wordDigits (S := #[]) v
  refine Computes.bind (computesBig_mulP _ _ hu hu) fun S1 u2 hS1 hu2 => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 3 8) hu2) fun S2 u2x3 hS2 hu2x3 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hu2x3 (evalsBig_constDigits aW_nat 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S3 numFull hS3 hnumFull => ?_
  have hnum16 := evalsBig_take hnumFull 16
  refine Computes.bind (computesPair_divmodP qDigits (numFull.take 16) 16 9 512
    (evalsBig_constDigits q 8) hnum16) fun S4 numQR hS4 hnumQR => ?_
  have hnumModQ := evalsBig_take hnumQR.2 8
  have hS14 := hS1.trans (hS2.trans (hS3.trans hS4))
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hv.mono hS14) (hv.mono hS14)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S5 twoV hS5 htwoV => ?_
  have htwoV_len : twoV.length = 9 := by
    have h1 := htwoV.length_eq dummyEnv
    rw [length_addc, length_ofNat] at h1
    omega
  refine Computes.bind (computesBig_selectP (padDigits (constDigits 1 8) 1) (wireU outInf) twoV
    (evalsBig_padDigits (evalsBig_constDigits 1 8) 1) htwoV (evalsU_wireU outInf)
    (by simp [padDigits, constDigits, htwoV_len])) fun S6 denFull hS6 hdenFull => ?_
  refine Computes.bind (computesPair_divmodP qDigits denFull 16 9 512
    (evalsBig_constDigits q 8) hdenFull) fun S7 denQR hS7 hdenQR => ?_
  have hdenModQ := evalsBig_take hdenQR.2 8
  have hnumModQ_len : (numQR.2.take 8).length = 8 := by
    have h1 := hnumModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len' (hnum16.bounded dummyEnv) (List.length_take_le 16 _)
  have hdenModQ_len : (denQR.2.take 8).length = 8 := by
    have h1 := hdenModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len' (hdenFull.bounded dummyEnv) (by
      split_ifs <;> simp [length_addc, padNat, length_ofNat])
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList (hnumModQ.mono (hS5.trans (hS6.trans hS7))) hnumModQ_len)
    (evalsL8_ofList hdenModQ hdenModQ_len)) fun S8 lamL hS8 hlamL => ?_
  have hlamBig := evalsBig_toList hlamL fun env =>
    quotientLimbs_bounded_ofLen
      ((hnumModQ.mono (hS5.trans (hS6.trans hS7))).bounded env)
      (hdenModQ.bounded env)
      (by rw [(hnumModQ.mono (hS5.trans (hS6.trans hS7))).length_eq env]; exact hnumModQ_len)
      (by rw [hdenModQ.length_eq env]; exact hdenModQ_len)
  refine Computes.bind (computesBig_mulP _ _ hlamBig (hdenFull.mono (hS7.trans hS8)))
    fun S9 prod hS9 hprod => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hprod (evalsBig_constDigits dblBiasQ 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S10 lhs hS10 hlhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hlhs
    (hnum16.mono (hS4.trans (hS5.trans (hS6.trans (hS7.trans (hS8.trans (hS9.trans hS10)))))))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S11 diffB hS11 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S12 qr hS12 hqr => ?_
  exact Computes.pure ((evalsV_pairBitsOut510
    (hlamBig.mono (hS9.trans (hS10.trans (hS11.trans hS12)))) hqr.1).congr fun env => by
    simp only [weierDblLamValue, weierDblLamRaw])

def weierDblLamIR (u v : Word 254) (outInf : Wire) : Witgen.WitgenIR K 510 :=
  sealIR (weierDblLamProgram u v outInf)

theorem isIR_weierDblLamIR (u v : Word 254) (outInf : Wire) :
    Challenge.WitgenIR.IsIR (weierDblLamIR u v outInf) := isIR_sealIR _

theorem eval_weierDblLamIR (u v : Word 254) (outInf : Wire) (env : ProverEnvironment K) :
    (weierDblLamIR u v outInf).eval env = weierDblLamValue u v outInf env := by
  rw [weierDblLamIR, sealIR_eq]
  exact (computesV_weierDblLamProgram u v outInf).toIR env

theorem eval_weierDblLamIR_congr (u v : Word 254) (outInf : Wire) {env env' : ProverEnvironment K}
    (hu : ∀ i (hi : i < 254), u[i].eval env.toEnvironment = u[i].eval env'.toEnvironment)
    (hv : ∀ i (hi : i < 254), v[i].eval env.toEnvironment = v[i].eval env'.toEnvironment)
    (hinf : outInf.eval env.toEnvironment = outInf.eval env'.toEnvironment) :
    (weierDblLamIR u v outInf).eval env = (weierDblLamIR u v outInf).eval env' := by
  rw [eval_weierDblLamIR, eval_weierDblLamIR]
  simp only [weierDblLamValue, wordVal_congr u hu, wordVal_congr v hv, hinf]

/-! ## 3. `weierAddLamIR`: `(lam, klam)` for Unified Short Weierstrass Addition/Doubling -/

def weierAddLamProgram (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) : M K (VExpr K 510) := do
  let u1D := wordDigits u1
  let v1D := wordDigits v1
  let u2D := wordDigits u2
  let v2D := wordDigits v2
  let u1Sq ← mulP u1D u1D
  let u1Sq3 ← mulP (constDigits 3 8) u1Sq
  let dNumFull ← addP u1Sq3 (constDigits aW_nat 8) (uc 0)
  let dNum16 := dNumFull.take 16
  let v2q ← addP v2D qDigits (uc 0)
  let aNumSub ← subP v2q v1D (uc 0)
  let aNum16 := padDigits aNumSub.1 7
  let numForQ ← selectP (wireU isDbl) dNum16 aNum16
  let numQR ← divmodP qDigits numForQ 16 9 512
  let numModQ := numQR.2.take 8
  let dDen ← addP v1D v1D (uc 0)
  let u2q ← addP u2D qDigits (uc 0)
  let aDenSub ← subP u2q u1D (uc 0)
  let denPre ← selectP (wireU isDbl) dDen aDenSub.1
  let denForQ ← selectP (wireU skipDiv) (padDigits (constDigits 1 8) 1) denPre
  let denQR ← divmodP qDigits denForQ 16 9 512
  let denModQ := denQR.2.take 8
  let lamL ← quotientP (L8.ofList numModQ) (L8.ofList denModQ)
  let lamD := lamL.toList
  let lamTwoV ← mulP lamD dDen
  let lamU2 ← mulP lamD u2D
  let lhsDen1 ← selectP (wireU isDbl) (lamTwoV.take 16) (lamU2.take 16)
  let lhsDenPos ← selectP (wireU skipDiv) (padDigits lamD 8) lhsDen1
  let lhsNumNeg ← selectP (wireU isDbl) (constDigits 0 8) v1D
  let lhs0 ← addP lhsDenPos lhsNumNeg (uc 0)
  let lhs ← addP lhs0 (constDigits dblBiasQ 16) (uc 0)
  let lamU1 ← mulP lamD u1D
  let rhsDen1 ← selectP (wireU isDbl) (constDigits 0 16) (lamU1.take 16)
  let rhsDenNeg ← selectP (wireU skipDiv) (constDigits 0 16) rhsDen1
  let rhsNumPos ← selectP (wireU isDbl) dNum16 (padDigits v2D 8)
  let rhs ← addP rhsDenNeg rhsNumPos (uc 0)
  let diffB ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return pairBitsOut510 lamD qr.1

def weierAddLamRaw (vu1 vv1 vu2 vv2 visDbl vskipDiv : ℕ) : ℕ × ℕ :=
  let u1D := ofNat vu1 8
  let v1D := ofNat vv1 8
  let u2D := ofNat vu2 8
  let v2D := ofNat vv2 8
  let dNum16 := (addc (WitgenNat.mul (ofNat 3 8) (WitgenNat.mul u1D u1D)) (ofNat aW_nat 8) 0).take 16
  let aNum16 := padNat (subb (addc v2D (ofNat q 8) 0) v1D 0) 7
  let numForQ := if visDbl = 0 then aNum16 else dNum16
  let numModQ := (divmod (ofNat q 8) numForQ 16 9 512).2.take 8
  let dDen := addc v1D v1D 0
  let aDen := subb (addc u2D (ofNat q 8) 0) u1D 0
  let denPre := if visDbl = 0 then aDen else dDen
  let denForQ := if vskipDiv = 0 then denPre else padNat (ofNat 1 8) 1
  let denModQ := (divmod (ofNat q 8) denForQ 16 9 512).2.take 8
  let lamD := digitsOfLimbs (quotientLimbs (limbsOfDigits numModQ) (limbsOfDigits denModQ))
  let lamTwoV := (WitgenNat.mul lamD dDen).take 16
  let lamU2 := (WitgenNat.mul lamD u2D).take 16
  let lhsDen1 := if visDbl = 0 then lamU2 else lamTwoV
  let lhsDenPos := if vskipDiv = 0 then lhsDen1 else padNat lamD 8
  let lhsNumNeg := if visDbl = 0 then v1D else ofNat 0 8
  let lhs := addc (addc lhsDenPos lhsNumNeg 0) (ofNat dblBiasQ 16) 0
  let lamU1 := (WitgenNat.mul lamD u1D).take 16
  let rhsDen1 := if visDbl = 0 then lamU1 else ofNat 0 16
  let rhsDenNeg := if vskipDiv = 0 then rhsDen1 else ofNat 0 16
  let rhsNumPos := if visDbl = 0 then padNat v2D 8 else dNum16
  let rhs := addc rhsDenNeg rhsNumPos 0
  let diff := subb lhs rhs 0
  (lval lamD, lval (divmod (ofNat q 8) diff 16 9 512).1)

def weierAddLamValue (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire)
    (env : ProverEnvironment K) : Vector K 510 :=
  let p := weierAddLamRaw (wordVal env.toEnvironment u1) (wordVal env.toEnvironment v1)
    (wordVal env.toEnvironment u2) (wordVal env.toEnvironment v2)
    (isDbl.eval env.toEnvironment).val (skipDiv.eval env.toEnvironment).val
  pairBitsVec510 p.1 p.2

private theorem nat_sub_add_q_cast' {a b : ℕ} (hb : b < q) :
    ((a + q - b : ℕ) : F q) = (a : F q) - (b : F q) := by
  have hsub : a + q - b + b = a + q := Nat.sub_add_cancel (by omega)
  have hc := congrArg (Nat.cast : ℕ → F q) hsub
  rw [Nat.cast_add, Nat.cast_add, q_cast_zero_F, add_zero] at hc
  linear_combination hc

private theorem lam_u_add_v_lt_dblBiasQ' {a b c : ℕ} (ha : a < q) (hb : b < q) (hc : c < q) :
    a * b + c < dblBiasQ := by
  unfold dblBiasQ dblBiasK
  have hq254 : q < 2 ^ 254 := q_lt_2_254'
  nlinarith [q_pos]

private theorem add_lhs_lt_q_2_256' {dp nn : ℕ} (hdp : dp < 2 * q * q) (hnn : nn < q) :
    dp + nn + dblBiasQ < 2 ^ 256 * q := by
  have hK : 2 * q + 1 + dblBiasK ≤ 2 ^ 256 := two_q_add_dblBiasK_le_256
  have hdp_bound : dp + nn < (2 * q + 1) * q := by
    calc dp + nn < 2 * q * q + q := Nat.add_lt_add hdp hnn
      _ = (2 * q + 1) * q := by ring
  unfold dblBiasQ
  calc dp + nn + q * dblBiasK < (2 * q + 1) * q + q * dblBiasK := by omega
    _ = (2 * q + 1 + dblBiasK) * q := by ring
    _ ≤ 2 ^ 256 * q := Nat.mul_le_mul_right q hK

private theorem add_lhs_lt_2_512' {dp nn : ℕ} (hdp : dp < 2 * q * q) (hnn : nn < q) :
    dp + nn + dblBiasQ < 2 ^ 512 := by
  have hq254 : q < 2 ^ 254 := q_lt_2_254'
  have hdp' : dp < 2 * 2 ^ 508 := by
    have hsq : q * q < 2 ^ 508 := by
      calc q * q < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' hq254 hq254
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    calc dp < 2 * q * q := hdp
      _ = 2 * (q * q) := by ring
      _ < 2 * 2 ^ 508 := by omega
  have hnn' : nn < 2 ^ 254 := lt_trans hnn hq254
  have hbias : dblBiasQ < 4 * 2 ^ 508 := dblBiasQ_lt_4_508
  have h254 : 2 ^ 254 < 2 ^ 508 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h512 : 7 * 2 ^ 508 ≤ 2 ^ 512 := by
    have h8 : 8 * 2 ^ 508 = 2 ^ 511 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
    have hle : 2 ^ 511 ≤ 2 ^ 512 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  omega

theorem weierAddLamRaw_spec {vu1 vv1 vu2 vv2 visDbl vskipDiv : ℕ}
    (hu1 : vu1 < q) (hv1 : vv1 < q) (hu2 : vu2 < q) (hv2 : vv2 < q)
    (hden_ne : vskipDiv = 0 →
      (if visDbl = 0 then (vu2 : F q) - (vu1 : F q) else (2 * vv1 : F q)) ≠ 0) :
    let (vlam, vk) := weierAddLamRaw vu1 vv1 vu2 vv2 visDbl vskipDiv
    let dDenVal := 2 * vv1
    let dNumVal := 3 * (vu1 * vu1) + aW_nat
    let denPos := if vskipDiv = 0 then (if visDbl = 0 then vu2 else dDenVal) else 1
    let numNeg := if visDbl = 0 then vv1 else 0
    let denNeg := if vskipDiv = 0 then (if visDbl = 0 then vu1 else 0) else 0
    let numPos := if visDbl = 0 then vv2 else dNumVal
    vlam < q ∧ vk < 2 ^ 256 ∧
      vlam * denPos + numNeg + dblBiasQ = vk * q + (vlam * denNeg + numPos) := by
  dsimp only [weierAddLamRaw]
  set u1D := ofNat vu1 8
  set v1D := ofNat vv1 8
  set u2D := ofNat vu2 8
  set v2D := ofNat vv2 8
  set u1Sq := WitgenNat.mul u1D u1D
  set u1Sq3 := WitgenNat.mul (ofNat 3 8) u1Sq
  set dNumFull := addc u1Sq3 (ofNat aW_nat 8) 0
  set dNum16 := dNumFull.take 16
  set v2q := addc v2D (ofNat q 8) 0
  set aNumSub := subb v2q v1D 0
  set aNum16 := padNat aNumSub 7
  set numForQ := if visDbl = 0 then aNum16 else dNum16
  set numDM := divmod (ofNat q 8) numForQ 16 9 512
  set numModQ := numDM.2.take 8
  set dDen := addc v1D v1D 0
  set u2q := addc u2D (ofNat q 8) 0
  set aDen := subb u2q u1D 0
  set denPre := if visDbl = 0 then aDen else dDen
  set denForQ := if vskipDiv = 0 then denPre else padNat (ofNat 1 8) 1
  set denDM := divmod (ofNat q 8) denForQ 16 9 512
  set denModQ := denDM.2.take 8
  set lamL := quotientLimbs (limbsOfDigits numModQ) (limbsOfDigits denModQ)
  set lamD := digitsOfLimbs lamL
  set lamTwoV := (WitgenNat.mul lamD dDen).take 16
  set lamU2 := (WitgenNat.mul lamD u2D).take 16
  set lhsDen1 := if visDbl = 0 then lamU2 else lamTwoV
  set lhsDenPos := if vskipDiv = 0 then lhsDen1 else padNat lamD 8
  set lhsNumNeg := if visDbl = 0 then v1D else ofNat 0 8
  set lhs0 := addc lhsDenPos lhsNumNeg 0
  set lhs := addc lhs0 (ofNat dblBiasQ 16) 0
  set lamU1 := (WitgenNat.mul lamD u1D).take 16
  set rhsDen1 := if visDbl = 0 then lamU1 else ofNat 0 16
  set rhsDenNeg := if vskipDiv = 0 then rhsDen1 else ofNat 0 16
  set rhsNumPos := if visDbl = 0 then padNat v2D 8 else dNum16
  set rhs := addc rhsDenNeg rhsNumPos 0
  set diff := subb lhs rhs 0
  have hu1_8 := ofNat_spec (lt_trans hu1 q_lt_base8')
  have hv1_8 := ofNat_spec (lt_trans hv1 q_lt_base8')
  have hu2_8 := ofNat_spec (lt_trans hu2 q_lt_base8')
  have hv2_8 := ofNat_spec (lt_trans hv2 q_lt_base8')
  have h3_8 := ofNat_spec three_lt_base8'
  have haW_8 := ofNat_spec aW_lt_base8
  have h1_8 := ofNat_spec one_lt_base8'
  have h0_8 := ofNat_spec zero_lt_base8
  have h0_16 := ofNat_spec (lt_trans zero_lt_base8 (Nat.pow_lt_pow_right (by simp [base, W]) (by decide : 8 < 16)))
  have hq8 := ofNat_spec q_lt_base8'
  have hbias16 := ofNat_spec dblBiasQ_lt_base16'
  have hu1SqB : Bounded u1Sq := bounded_mul _ _ hu1_8.1 hu1_8.1
  have hu1Sq3B : Bounded u1Sq3 := bounded_mul _ _ h3_8.1 hu1SqB
  have hdNumFullB : Bounded dNumFull := bounded_addc _ _ 0 hu1Sq3B haW_8.1 base_pos'
  have hdNumFullVal : lval dNumFull = 3 * (vu1 * vu1) + aW_nat := by
    rw [lval_addc, lval_mul, h3_8.2.2, lval_mul, hu1_8.2.2, haW_8.2.2, add_zero]
  have hdNum16B : Bounded dNum16 := bounded_take hdNumFullB 16
  have hdNum16Val : lval dNum16 = 3 * (vu1 * vu1) + aW_nat := by
    rw [← hdNumFullVal]
    exact lval_take_of_lt 16 dNumFull hdNumFullB
      (lt_of_lt_of_le (by rw [hdNumFullVal]; exact weier_numFull_lt_2_512 hu1) pow512_le_base16')
  have hdNum16Len : dNum16.length = 16 := by
    show (dNumFull.take 16).length = 16
    rw [List.length_take]
    have : dNumFull.length ≥ 16 := by
      rw [length_addc]
      have : u1Sq3.length ≥ 16 := by
        have h3ne : ofNat 3 8 ≠ [] := by intro h; have := h3_8.2.1; rw [h] at this; simp at this
        have hu1ne : u1D ≠ [] := by
          intro h; change ofNat vu1 8 = [] at h; have := hu1_8.2.1; rw [h] at this; simp at this

        rw [length_mul_eq _ _ h3ne, length_mul_eq _ _ hu1ne, h3_8.2.1, hu1_8.2.1]; omega
      omega
    omega
  have hv2qB : Bounded v2q := bounded_addc _ _ 0 hv2_8.1 hq8.1 base_pos'
  have hv2qVal : lval v2q = vv2 + q := by rw [lval_addc, hv2_8.2.2, hq8.2.2, add_zero]
  have hv2qLen : v2q.length = 9 := by rw [length_addc, hv2_8.2.1]; simp
  have haNumSub := subb_exact hv2qB hv1_8.1 (by rw [hv2qVal, hv1_8.2.2]; omega)
    (by rw [hv2qLen, hv1_8.2.1]; omega)
  have haNumVal : lval aNumSub = vv2 + q - vv1 := by rw [haNumSub.2, hv2qVal, hv1_8.2.2]
  have haNumLen : aNumSub.length = 9 := by
    show (subb v2q v1D 0).length = 9
    rw [length_subb, hv2qLen]
  have haNum16B : Bounded aNum16 := bounded_padNat haNumSub.1 7
  have haNum16Val : lval aNum16 = vv2 + q - vv1 := by
    show lval (padNat aNumSub 7) = vv2 + q - vv1
    rw [padNat, lval_append_replicate_zero, haNumVal]
  have haNum16Len : aNum16.length = 16 := by
    show (padNat aNumSub 7).length = 16
    simp [padNat, haNumLen]
  have hnumForQB : Bounded numForQ := by dsimp only [numForQ]; split_ifs <;> assumption
  have hnumForQLen : numForQ.length = 16 := by dsimp only [numForQ]; split_ifs <;> assumption
  have hnumForQLt : lval numForQ < 2 ^ 512 := by
    dsimp only [numForQ]; split_ifs
    · rw [haNum16Val]; have := q_lt_2_254'; omega
    · rw [hdNum16Val]; exact weier_numFull_lt_2_512 hu1
  have hnumDM := divmod_spec (ofNat q 8) numForQ 512 16 9 hq8.1 hnumForQB
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hnumForQLt pow512_le_base16'
  have hnumModB : Bounded numModQ := bounded_take hnumDM.2.1 8
  have hnumModLen : numModQ.length = 8 := by
    show (numDM.2.take 8).length = 8; rw [List.length_take, hnumDM.2.2.2.1]; rfl
  have hnumModVal : lval numModQ = lval numForQ % q := by
    have hlt : lval numDM.2 < base ^ 8 := by
      rw [hnumDM.2.2.2.2.2, hq8.2.2]; exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8'
    rw [lval_take_of_lt 8 numDM.2 hnumDM.2.1 hlt, hnumDM.2.2.2.2.2, hq8.2.2]
  have hdDenB : Bounded dDen := bounded_addc _ _ 0 hv1_8.1 hv1_8.1 base_pos'
  have hdDenVal : lval dDen = 2 * vv1 := by rw [lval_addc, hv1_8.2.2]; omega
  have hdDenLen : dDen.length = 9 := by rw [length_addc, hv1_8.2.1]; simp
  have hu2qB : Bounded u2q := bounded_addc _ _ 0 hu2_8.1 hq8.1 base_pos'
  have hu2qVal : lval u2q = vu2 + q := by rw [lval_addc, hu2_8.2.2, hq8.2.2, add_zero]
  have hu2qLen : u2q.length = 9 := by rw [length_addc, hu2_8.2.1]; simp
  have haDen := subb_exact hu2qB hu1_8.1 (by rw [hu2qVal, hu1_8.2.2]; omega)
    (by rw [hu2qLen, hu1_8.2.1]; omega)
  have haDenVal : lval aDen = vu2 + q - vu1 := by rw [haDen.2, hu2qVal, hu1_8.2.2]
  have haDenLen : aDen.length = 9 := by
    show (subb u2q u1D 0).length = 9; rw [length_subb, hu2qLen]
  have hdenPreB : Bounded denPre := by
    dsimp only [denPre]; by_cases h : visDbl = 0
    · rw [if_pos h]; exact haDen.1
    · rw [if_neg h]; exact hdDenB
  have hdenPreLen : denPre.length = 9 := by
    dsimp only [denPre]; by_cases h : visDbl = 0
    · rw [if_pos h]; exact haDenLen
    · rw [if_neg h]; exact hdDenLen
  have hdenForQB : Bounded denForQ := by
    dsimp only [denForQ]; split_ifs
    · exact hdenPreB
    · exact bounded_padNat h1_8.1 1
  have hdenForQLen : denForQ.length = 9 := by
    dsimp only [denForQ]; split_ifs
    · exact hdenPreLen
    · simp [padNat, h1_8.2.1]
  have hdenForQLt : lval denForQ < 2 ^ 512 := by
    dsimp only [denForQ, denPre]; split_ifs
    · rw [haDenVal]; have := q_lt_2_254'; omega
    · rw [hdDenVal]; have := q_lt_2_254'; omega
    · rw [padNat, lval_append_replicate_zero, h1_8.2.2]; decide
  have hdenDM := divmod_spec (ofNat q 8) denForQ 512 16 9 hq8.1 hdenForQB
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdenForQLt pow512_le_base16'
  have hdenModB : Bounded denModQ := bounded_take hdenDM.2.1 8
  have hdenModLen : denModQ.length = 8 := by
    show (denDM.2.take 8).length = 8; rw [List.length_take, hdenDM.2.2.2.1]; rfl
  have hdenModVal : lval denModQ = lval denForQ % q := by
    have hlt : lval denDM.2 < base ^ 8 := by
      rw [hdenDM.2.2.2.2.2, hq8.2.2]; exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8'
    rw [lval_take_of_lt 8 denDM.2 hdenDM.2.1 hlt, hdenDM.2.2.2.2.2, hq8.2.2]
  have hdenForQCast : (lval denForQ : F q) =
      if vskipDiv = 0 then (if visDbl = 0 then (vu2 : F q) - (vu1 : F q) else (2 * vv1 : F q)) else 1 := by
    dsimp only [denForQ, denPre]; split_ifs
    · rw [haDenVal]; exact nat_sub_add_q_cast' hu1
    · rw [hdDenVal]; push_cast; ring
    · rw [padNat, lval_append_replicate_zero, h1_8.2.2]; simp
  have hdenModNz : lval denModQ ≠ 0 := by
    rw [hdenModVal]
    intro hmod
    have hcast : ((lval denForQ % q : ℕ) : F q) = 0 := by rw [hmod]; simp
    rw [ZMod.natCast_mod, hdenForQCast] at hcast
    by_cases hsk : vskipDiv = 0
    · rw [if_pos hsk] at hcast; exact hden_ne hsk hcast
    · rw [if_neg hsk] at hcast; exact one_ne_zero hcast
  have hnL := limbsOfDigits_spec hnumModB hnumModLen
  have hdL := limbsOfDigits_spec hdenModB hdenModLen
  have hqSpec := quotientLimbs_spec _ _ hnL.1 hdL.1
  have hlamB : Bounded lamD := bounded_digitsOfLimbs hqSpec.1
  have hlamLen : lamD.length = 8 := length_digitsOfLimbs lamL
  have hlamVal : lval lamD = lamL.toNat := lval_digitsOfLimbs lamL
  have hlamEq : lamL.toNat = ((lval numForQ : F q) * (lval denForQ : F q)⁻¹).val := by
    rw [hqSpec.2, hnL.2, hdL.2, hnumModVal, hdenModVal]
    simp [ZMod.natCast_mod]
  have hlamLt : lamL.toNat < q := by rw [hlamEq]; exact ZMod.val_lt _
  have hdenF_ne : (lval denForQ : F q) ≠ 0 := by
    intro h0; apply hdenModNz; rw [hdenModVal, ← ZMod.val_natCast (n := q) (lval denForQ), h0]; simp
  have hnumForQCast : (lval numForQ : F q) =
      if visDbl = 0 then (vv2 : F q) - (vv1 : F q) else ((3 * (vu1 * vu1) + aW_nat : ℕ) : F q) := by
    dsimp only [numForQ]; split_ifs
    · rw [haNum16Val]; exact nat_sub_add_q_cast' hv1
    · rw [hdNum16Val]
  have hlamMod : (lamL.toNat : F q) * (lval denForQ : F q) = (lval numForQ : F q) := by
    rw [hlamEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdenF_ne, mul_one]
  have hbp16 : base ^ 16 = 2 ^ 512 := by rw [base_pow]; simp [W]
  have h2q2_lt : 2 * q * q < 2 ^ 512 := by
    have hq254 := q_lt_2_254'
    have hsq : q * q < 2 ^ 508 := by
      calc q * q < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' hq254 hq254
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    have h4 : 4 * 2 ^ 508 ≤ 2 ^ 512 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have h2 : 2 * q * q < 2 * 2 ^ 508 := by
      calc 2 * q * q = 2 * (q * q) := by ring
        _ < 2 * 2 ^ 508 := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
    omega
  have hlamTwoVB : Bounded lamTwoV := bounded_take (bounded_mul _ _ hlamB hdDenB) 16
  have hlamTwoVVal : lval lamTwoV = lamL.toNat * (2 * vv1) := by
    have hlt : lval (WitgenNat.mul lamD dDen) < base ^ 16 := by
      rw [lval_mul, hlamVal, hdDenVal, hbp16]
      have : lamL.toNat * (2 * vv1) < 2 * q * q := by
        calc lamL.toNat * (2 * vv1) < q * (2 * q) := Nat.mul_lt_mul'' hlamLt (by omega)
          _ = 2 * q * q := by ring
      exact lt_trans this h2q2_lt
    rw [lval_take_of_lt 16 _ (bounded_mul _ _ hlamB hdDenB) hlt, lval_mul, hlamVal, hdDenVal]
  have hlamTwoVLen : lamTwoV.length = 16 := by
    show ((WitgenNat.mul lamD dDen).take 16).length = 16
    rw [List.length_take, length_mul_eq _ _ (by intro h; rw [h] at hlamLen; simp at hlamLen),
      hlamLen, hdDenLen]; omega
  have hlamU2B : Bounded lamU2 := bounded_take (bounded_mul _ _ hlamB hu2_8.1) 16
  have hlamU2Val : lval lamU2 = lamL.toNat * vu2 := by
    have hlt : lval (WitgenNat.mul lamD u2D) < base ^ 16 := by
      rw [lval_mul, hlamVal, hu2_8.2.2, hbp16]
      have hq2lt : q * q < 2 * q * q := by
        calc q * q = 1 * (q * q) := by ring
          _ < 2 * (q * q) := Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.mul_pos q_pos q_pos)
          _ = 2 * q * q := by ring
      have : lamL.toNat * vu2 < 2 * q * q := lt_trans (Nat.mul_lt_mul'' hlamLt hu2) hq2lt
      exact lt_trans this h2q2_lt
    rw [lval_take_of_lt 16 _ (bounded_mul _ _ hlamB hu2_8.1) hlt, lval_mul, hlamVal, hu2_8.2.2]
  have hlamU2Len : lamU2.length = 16 := by
    show ((WitgenNat.mul lamD u2D).take 16).length = 16
    rw [List.length_take, length_mul_eq _ _ (by intro h; rw [h] at hlamLen; simp at hlamLen),
      hlamLen, hu2_8.2.1]; omega
  have hlamU1B : Bounded lamU1 := bounded_take (bounded_mul _ _ hlamB hu1_8.1) 16
  have hlamU1Val : lval lamU1 = lamL.toNat * vu1 := by
    have hlt : lval (WitgenNat.mul lamD u1D) < base ^ 16 := by
      rw [lval_mul, hlamVal, hu1_8.2.2, hbp16]
      have hq2lt : q * q < 2 * q * q := by
        calc q * q = 1 * (q * q) := by ring
          _ < 2 * (q * q) := Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.mul_pos q_pos q_pos)
          _ = 2 * q * q := by ring
      have : lamL.toNat * vu1 < 2 * q * q := lt_trans (Nat.mul_lt_mul'' hlamLt hu1) hq2lt
      exact lt_trans this h2q2_lt
    rw [lval_take_of_lt 16 _ (bounded_mul _ _ hlamB hu1_8.1) hlt, lval_mul, hlamVal, hu1_8.2.2]
  have hlamU1Len : lamU1.length = 16 := by
    show ((WitgenNat.mul lamD u1D).take 16).length = 16
    rw [List.length_take, length_mul_eq _ _ (by intro h; rw [h] at hlamLen; simp at hlamLen),
      hlamLen, hu1_8.2.1]; omega
  set denPos := if vskipDiv = 0 then (if visDbl = 0 then vu2 else 2 * vv1) else 1
  set numNeg := if visDbl = 0 then vv1 else 0
  set denNeg := if vskipDiv = 0 then (if visDbl = 0 then vu1 else 0) else 0
  set numPos := if visDbl = 0 then vv2 else 3 * (vu1 * vu1) + aW_nat
  have hlhsDenPosB : Bounded lhsDenPos := by
    dsimp only [lhsDenPos, lhsDen1]; split_ifs
    · exact hlamU2B
    · exact hlamTwoVB
    · exact bounded_padNat hlamB 8
  have hlhsDenPosLen : lhsDenPos.length = 16 := by
    dsimp only [lhsDenPos, lhsDen1]; split_ifs
    · exact hlamU2Len
    · exact hlamTwoVLen
    · simp [padNat, hlamLen]
  have hlhsDenPosVal : lval lhsDenPos = lamL.toNat * denPos := by
    dsimp only [lhsDenPos, lhsDen1, denPos]; split_ifs
    · exact hlamU2Val
    · exact hlamTwoVVal
    · rw [padNat, lval_append_replicate_zero, hlamVal, mul_one]
  have hlhsNumNegB : Bounded lhsNumNeg := by
    dsimp only [lhsNumNeg]; split_ifs; exact hv1_8.1; exact h0_8.1
  have hlhsNumNegVal : lval lhsNumNeg = numNeg := by
    dsimp only [lhsNumNeg, numNeg]; split_ifs; exact hv1_8.2.2; exact h0_8.2.2
  have hlhs0B : Bounded lhs0 := bounded_addc _ _ 0 hlhsDenPosB hlhsNumNegB base_pos'
  have hlhs0Val : lval lhs0 = lamL.toNat * denPos + numNeg := by
    rw [lval_addc, hlhsDenPosVal, hlhsNumNegVal, add_zero]
  have hlhsB : Bounded lhs := bounded_addc _ _ 0 hlhs0B hbias16.1 base_pos'
  have hlhsVal : lval lhs = lamL.toNat * denPos + numNeg + dblBiasQ := by
    rw [lval_addc, hlhs0Val, hbias16.2.2, add_zero]
  have hlhsLen : lhs.length ≥ 16 := by rw [length_addc, hbias16.2.1]; omega
  have hrhsDenNegB : Bounded rhsDenNeg := by
    dsimp only [rhsDenNeg, rhsDen1]; split_ifs
    · exact hlamU1B
    · exact h0_16.1
    · exact h0_16.1
  have hrhsDenNegLen : rhsDenNeg.length = 16 := by
    dsimp only [rhsDenNeg, rhsDen1]; split_ifs
    · exact hlamU1Len
    · exact h0_16.2.1
    · exact h0_16.2.1
  have hrhsDenNegVal : lval rhsDenNeg = lamL.toNat * denNeg := by
    dsimp only [rhsDenNeg, rhsDen1, denNeg]; split_ifs
    · exact hlamU1Val
    · rw [h0_16.2.2, mul_zero]
    · rw [h0_16.2.2, mul_zero]
  have hrhsNumPosB : Bounded rhsNumPos := by
    dsimp only [rhsNumPos]; by_cases h : visDbl = 0
    · rw [if_pos h]; exact bounded_padNat hv2_8.1 8
    · rw [if_neg h]; exact hdNum16B
  have hrhsNumPosLen : rhsNumPos.length = 16 := by
    dsimp only [rhsNumPos]; by_cases h : visDbl = 0
    · rw [if_pos h]; show (padNat (ofNat vv2 8) 8).length = 16; simp [padNat, hv2_8.2.1]
    · rw [if_neg h]; exact hdNum16Len
  have hrhsNumPosVal : lval rhsNumPos = numPos := by
    dsimp only [rhsNumPos, numPos]; by_cases h : visDbl = 0
    · rw [if_pos h, if_pos h, padNat, lval_append_replicate_zero, hv2_8.2.2]
    · rw [if_neg h, if_neg h]; exact hdNum16Val
  have hrhsB : Bounded rhs := bounded_addc _ _ 0 hrhsDenNegB hrhsNumPosB base_pos'
  have hrhsVal : lval rhs = lamL.toNat * denNeg + numPos := by
    rw [lval_addc, hrhsDenNegVal, hrhsNumPosVal, add_zero]
  have hrhsLen : rhs.length = 17 := by
    rw [length_addc, hrhsDenNegLen, hrhsNumPosLen]; simp
  have hrhs_lt_dblBiasQ : lval rhs < dblBiasQ := by
    rw [hrhsVal]
    dsimp only [denNeg, numPos]
    by_cases hsk : vskipDiv = 0 <;> by_cases hdbl : visDbl = 0
    · simp only [if_pos hsk, if_pos hdbl]
      have h1 : lamL.toNat * vu1 + vv2 < q * q + q := by
        have := Nat.mul_lt_mul'' hlamLt hu1; omega
      have h2 : q + 1 ≤ dblBiasK := by
        unfold dblBiasK; have := q_lt_2_254'; omega
      have h3 : q * q + q = q * (q + 1) := by ring
      exact lt_of_lt_of_le h1 (h3 ▸ Nat.mul_le_mul_left q h2)
    · simp only [if_pos hsk, if_neg hdbl, mul_zero, zero_add]
      exact weier_numFull_lt_dblBiasQ hu1
    · simp only [if_neg hsk, if_pos hdbl, mul_zero, zero_add]
      have h2 : q ≤ dblBiasQ := by
        unfold dblBiasQ dblBiasK; exact Nat.le_mul_of_pos_right q (by omega)
      omega
    · simp only [if_neg hsk, if_neg hdbl, mul_zero, zero_add]
      exact weier_numFull_lt_dblBiasQ hu1
  have hge : lval rhs ≤ lval lhs := by rw [hlhsVal]; omega
  have hlhsLen_ge17 : lhs.length ≥ 17 := by
    have hlhs0Len : lhs0.length = 17 := by
      have : lhsNumNeg.length = 8 := by dsimp only [lhsNumNeg]; split_ifs; exact hv1_8.2.1; exact h0_8.2.1
      rw [length_addc, hlhsDenPosLen, this]; simp
    rw [length_addc, hlhs0Len, hbias16.2.1]; simp
  have hdiff := subb_exact hlhsB hrhsB hge (by omega)
  rw [hlhsVal, hrhsVal] at hdiff
  have hdpLt : lamL.toNat * denPos < 2 * q * q := by
    dsimp only [denPos]; split_ifs
    · have h1 : lamL.toNat * vu2 < q * q := Nat.mul_lt_mul'' hlamLt hu2
      have h2 : q * q < 2 * q * q := by
        calc q * q = 1 * (q * q) := by ring
          _ < 2 * (q * q) := Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.mul_pos q_pos q_pos)
          _ = 2 * q * q := by ring
      exact lt_trans h1 h2
    · calc lamL.toNat * (2 * vv1) < q * (2 * q) := Nat.mul_lt_mul'' hlamLt (by omega)
        _ = 2 * q * q := by ring
    · have h1q : 1 < q := by norm_num [Specs.BabyJubJub.q]
      calc lamL.toNat * 1 < q * q := by
            have := Nat.mul_lt_mul'' hlamLt h1q; simpa using this
        _ < 2 * q * q := by
            calc q * q = 1 * (q * q) := by ring
              _ < 2 * (q * q) := Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.mul_pos q_pos q_pos)
              _ = 2 * q * q := by ring
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    have hnnLt : numNeg < q := by dsimp only [numNeg]; split_ifs; exact hv1; exact q_pos
    exact lt_of_le_of_lt (Nat.sub_le _ _) (add_lhs_lt_2_512' hdpLt hnnLt)
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16'
  have hquotVal : lval (divmod (ofNat q 8) diff 16 9 512).1 =
      (lamL.toNat * denPos + numNeg + dblBiasQ - (lamL.toNat * denNeg + numPos)) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hremZero : (lamL.toNat * denPos + numNeg + dblBiasQ - (lamL.toNat * denNeg + numPos)) % q = 0 := by
    have hle : lamL.toNat * denNeg + numPos ≤ lamL.toNat * denPos + numNeg + dblBiasQ := by
      rw [← hlhsVal, ← hrhsVal]; exact hge
    have hcast : (((lamL.toNat * denPos + numNeg + dblBiasQ - (lamL.toNat * denNeg + numPos) : ℕ)) : F q) = 0 := by
      have hadd : (lamL.toNat * denPos + numNeg + dblBiasQ - (lamL.toNat * denNeg + numPos)) +
          (lamL.toNat * denNeg + numPos) = lamL.toNat * denPos + numNeg + dblBiasQ :=
        Nat.sub_add_cancel hle
      have hc := congrArg (Nat.cast : ℕ → F q) hadd
      push_cast at hc
      rw [dblBiasQ_cast_zero', add_zero] at hc
      rw [hdenForQCast, hnumForQCast] at hlamMod
      dsimp only [denPos, numNeg, denNeg, numPos] at hc ⊢
      by_cases hsk : vskipDiv = 0 <;> by_cases hdbl : visDbl = 0
      · simp only [if_pos hsk, if_pos hdbl] at hc hlamMod ⊢
        push_cast at hc hlamMod ⊢; linear_combination hc + hlamMod
      · simp only [if_pos hsk, if_neg hdbl] at hc hlamMod ⊢
        push_cast at hc hlamMod ⊢; linear_combination hc + hlamMod
      · simp only [if_neg hsk, if_pos hdbl] at hc hlamMod ⊢
        push_cast at hc hlamMod ⊢; linear_combination hc + hlamMod
      · simp only [if_neg hsk, if_neg hdbl] at hc hlamMod ⊢
        push_cast at hc hlamMod ⊢; linear_combination hc + hlamMod
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact hval
  refine ⟨by rw [hlamVal]; exact hlamLt, ?_, ?_⟩
  · rw [hquotVal, Nat.div_lt_iff_lt_mul q_pos]
    have hnnLt : numNeg < q := by dsimp only [numNeg]; split_ifs; exact hv1; exact q_pos
    exact lt_of_le_of_lt (Nat.sub_le _ _) (add_lhs_lt_q_2_256' hdpLt hnnLt)
  · rw [hlamVal, hquotVal]
    have hle : lamL.toNat * denNeg + numPos ≤ lamL.toNat * denPos + numNeg + dblBiasQ := by
      rw [← hlhsVal, ← hrhsVal]; exact hge
    have hdiv := Nat.div_add_mod (lamL.toNat * denPos + numNeg + dblBiasQ - (lamL.toNat * denNeg + numPos)) q
    rw [hremZero, add_zero, Nat.mul_comm q _] at hdiv
    omega

theorem computesV_weierAddLamProgram (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) :
    ComputesV #[] (weierAddLamProgram u1 v1 u2 v2 isDbl skipDiv)
      (weierAddLamValue u1 v1 u2 v2 isDbl skipDiv) := by
  unfold weierAddLamProgram
  have hu1 := evalsBig_wordDigits (S := #[]) u1
  have hv1 := evalsBig_wordDigits (S := #[]) v1
  have hu2 := evalsBig_wordDigits (S := #[]) u2
  have hv2 := evalsBig_wordDigits (S := #[]) v2
  refine Computes.bind (computesBig_mulP _ _ hu1 hu1) fun S1 u1Sq hS1 hu1Sq => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 3 8) hu1Sq) fun S2 u1Sq3 hS2 hu1Sq3 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hu1Sq3 (evalsBig_constDigits aW_nat 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S3 dNumFull hS3 hdNumFull => ?_
  have hdNum16 := evalsBig_take hdNumFull 16
  have hS13 := hS1.trans (hS2.trans hS3)
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hv2.mono hS13) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S4 v2q hS4 hv2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hv2q (hv1.mono (hS13.trans hS4))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 aNumSub hS5 haNumSub => ?_
  have haNum16 := evalsBig_padDigits haNumSub.1 7
  have hdNum16_len : (dNumFull.take 16).length = 16 := by
    have h1 := hdNum16.length_eq dummyEnv
    have hne3 : ofNat 3 8 ≠ [] := by intro h; have := length_ofNat 3 8; rw [h] at this; simp at this
    have hneu : ofNat (wordVal dummyEnv.toEnvironment u1) 8 ≠ [] := by
      intro h; have := length_ofNat (wordVal dummyEnv.toEnvironment u1) 8; rw [h] at this; simp at this
    rw [List.length_take, length_addc, length_mul_eq _ _ hne3, length_mul_eq _ _ hneu,
      length_ofNat, length_ofNat, length_ofNat] at h1
    omega
  have haNum16_len : (padDigits aNumSub.1 7).length = 16 := by
    have h1 := haNum16.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, length_subb, length_addc, length_ofNat] at h1
    omega
  refine Computes.bind (computesBig_selectP (dNumFull.take 16) (wireU isDbl) (padDigits aNumSub.1 7)
    (hdNum16.mono (hS4.trans hS5)) haNum16 (evalsU_wireU isDbl)
    (by rw [hdNum16_len, haNum16_len])) fun S6 numForQ hS6 hnumForQ => ?_
  refine Computes.bind (computesPair_divmodP qDigits numForQ 16 9 512
    (evalsBig_constDigits q 8) hnumForQ) fun S7 numQR hS7 hnumQR => ?_
  have hnumModQ := evalsBig_take hnumQR.2 8
  have hS17 := hS13.trans (hS4.trans (hS5.trans (hS6.trans hS7)))
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hv1.mono hS17) (hv1.mono hS17)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S8 dDen hS8 hdDen => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hu2.mono (hS17.trans hS8)) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S9 u2q hS9 hu2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hu2q (hu1.mono (hS17.trans (hS8.trans hS9)))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S10 aDenSub hS10 haDenSub => ?_
  have hdDen_len : dDen.length = 9 := by
    have h1 := hdDen.length_eq dummyEnv
    rw [length_addc, length_ofNat] at h1; omega
  have haDen_len : aDenSub.1.length = 9 := by
    have h1 := haDenSub.1.length_eq dummyEnv
    rw [length_subb, length_addc, length_ofNat, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP dDen (wireU isDbl) aDenSub.1
    (hdDen.mono (hS9.trans hS10)) haDenSub.1 (evalsU_wireU isDbl)
    (by rw [hdDen_len, haDen_len])) fun S11 denPre hS11 hdenPre => ?_
  have hdenPre_len : denPre.length = 9 := by
    have h1 := hdenPre.length_eq dummyEnv
    split_ifs at h1
    · rw [length_subb, length_addc, length_ofNat, length_ofNat] at h1; omega
    · rw [length_addc, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (padDigits (constDigits 1 8) 1) (wireU skipDiv) denPre
    (evalsBig_padDigits (evalsBig_constDigits 1 8) 1) hdenPre (evalsU_wireU skipDiv)
    (by simp [padDigits, constDigits, hdenPre_len])) fun S12 denForQ hS12 hdenForQ => ?_
  refine Computes.bind (computesPair_divmodP qDigits denForQ 16 9 512
    (evalsBig_constDigits q 8) hdenForQ) fun S13 denQR hS13 hdenQR => ?_
  have hdenModQ := evalsBig_take hdenQR.2 8
  have hnumModQ_len : (numQR.2.take 8).length = 8 := by
    have h1 := hnumModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len' (hnumForQ.bounded dummyEnv) (by
      split_ifs
      · simp [padNat, length_subb, length_addc, length_ofNat]
      · exact List.length_take_le 16 _)
  have hdenModQ_len : (denQR.2.take 8).length = 8 := by
    have h1 := hdenModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len' (hdenForQ.bounded dummyEnv) (by
      split_ifs <;> simp [length_subb, length_addc, padNat, length_ofNat])
  have hS8_13 := hS8.trans (hS9.trans (hS10.trans (hS11.trans (hS12.trans hS13))))
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList (hnumModQ.mono hS8_13) hnumModQ_len)
    (evalsL8_ofList hdenModQ hdenModQ_len)) fun S14 lamL hS14 hlamL => ?_
  have hlamBig := evalsBig_toList hlamL fun env =>
    quotientLimbs_bounded_ofLen
      ((hnumModQ.mono hS8_13).bounded env) (hdenModQ.bounded env)
      (by rw [(hnumModQ.mono hS8_13).length_eq env]; exact hnumModQ_len)
      (by rw [hdenModQ.length_eq env]; exact hdenModQ_len)
  have hS1_14 := hS17.trans (hS8_13.trans hS14)
  refine Computes.bind (computesBig_mulP _ _ hlamBig (hdDen.mono (hS9.trans (hS10.trans (hS11.trans (hS12.trans (hS13.trans hS14)))))))
    fun S15 lamTwoV hS15 hlamTwoV => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlamBig.mono hS15) (hu2.mono (hS1_14.trans hS15)))
    fun S16 lamU2 hS16 hlamU2 => ?_
  have hlamTwoV16 := evalsBig_take hlamTwoV 16
  have hlamU2_16 := evalsBig_take hlamU2 16
  have hlamD_len : lamL.toList.length = 8 := by
    have h1 := hlamBig.length_eq dummyEnv; rw [← h1]; exact length_digitsOfLimbs _
  have hlamTwoV16Len : (lamTwoV.take 16).length = 16 := by
    have h1 := (hlamTwoV16.mono hS16).length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_addc, length_ofNat] at h1
    omega
  have hlamU2_16Len : (lamU2.take 16).length = 16 := by
    have h1 := hlamU2_16.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1
    omega
  refine Computes.bind (computesBig_selectP (lamTwoV.take 16) (wireU isDbl) (lamU2.take 16)
    (hlamTwoV16.mono hS16) hlamU2_16 (evalsU_wireU isDbl)
    (by rw [hlamTwoV16Len, hlamU2_16Len])) fun S17 lhsDen1 hS17 hlhsDen1 => ?_
  have hlhsDen1_len : lhsDen1.length = 16 := by
    have h1 := hlhsDen1.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    split_ifs at h1
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_addc, length_ofNat] at h1; omega
  have hpadLam := evalsBig_padDigits (hlamBig.mono (hS15.trans (hS16.trans hS17))) 8
  have hpadLam_len : (padDigits lamL.toList 8).length = 16 := by
    have h1 := hpadLam.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, digitsOfLimbs, List.length_cons, List.length_nil] at h1
    omega
  refine Computes.bind (computesBig_selectP (padDigits lamL.toList 8) (wireU skipDiv) lhsDen1
    hpadLam hlhsDen1 (evalsU_wireU skipDiv)
    (by rw [hpadLam_len, hlhsDen1_len])) fun S18 lhsDenPos hS18 hlhsDenPos => ?_
  have hS1_18 := hS1_14.trans (hS15.trans (hS16.trans (hS17.trans hS18)))
  refine Computes.bind (computesBig_selectP (constDigits 0 8) (wireU isDbl) (wordDigits v1)
    (evalsBig_constDigits 0 8) (hv1.mono hS1_18) (evalsU_wireU isDbl)
    (by simp [constDigits, wordDigits, length_limbsDigits])) fun S19 lhsNumNeg hS19 hlhsNumNeg => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hlhsDenPos.mono hS19) hlhsNumNeg
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S20 lhs0 hS20 hlhs0 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlhs0 (evalsBig_constDigits dblBiasQ 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S21 lhs hS21 hlhs => ?_
  have hS15_21 := hS15.trans (hS16.trans (hS17.trans (hS18.trans (hS19.trans (hS20.trans hS21)))))
  refine Computes.bind (computesBig_mulP _ _ (hlamBig.mono hS15_21) (hu1.mono (hS1_14.trans hS15_21)))
    fun S22 lamU1 hS22 hlamU1 => ?_
  have hlamU1_16 := evalsBig_take hlamU1 16
  have hlamU1_16Len : (lamU1.take 16).length = 16 := by
    have h1 := hlamU1_16.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (constDigits 0 16) (wireU isDbl) (lamU1.take 16)
    (evalsBig_constDigits 0 16) hlamU1_16 (evalsU_wireU isDbl)
    (by simp [constDigits, hlamU1_16Len])) fun S23 rhsDen1 hS23 hrhsDen1 => ?_
  have hrhsDen1_len : rhsDen1.length = 16 := by
    have h1 := hrhsDen1.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    split_ifs at h1
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
    · rw [length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (constDigits 0 16) (wireU skipDiv) rhsDen1
    (evalsBig_constDigits 0 16) hrhsDen1 (evalsU_wireU skipDiv)
    (by simp [constDigits, hrhsDen1_len])) fun S24 rhsDenNeg hS24 hrhsDenNeg => ?_
  have hS4_24 := hS4.trans (hS5.trans (hS6.trans (hS7.trans (hS8_13.trans (hS14.trans (hS15_21.trans (hS22.trans (hS23.trans hS24))))))))
  have hS1_24 := hS1_14.trans (hS15_21.trans (hS22.trans (hS23.trans hS24)))
  have hpadV2 := evalsBig_padDigits (hv2.mono hS1_24) 8
  have hpadV2_len : (padDigits (wordDigits v2) 8).length = 16 := by
    have h1 := hpadV2.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (dNumFull.take 16) (wireU isDbl) (padDigits (wordDigits v2) 8)
    (hdNum16.mono hS4_24) hpadV2 (evalsU_wireU isDbl)
    (by rw [hdNum16_len, hpadV2_len])) fun S25 rhsNumPos hS25 hrhsNumPos => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hrhsDenNeg.mono hS25) hrhsNumPos
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S26 rhs hS26 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono (hS22.trans (hS23.trans (hS24.trans (hS25.trans hS26))))) hrhs
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S27 diffB hS27 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S28 qr hS28 hqr => ?_
  exact Computes.pure ((evalsV_pairBitsOut510
    (hlamBig.mono (hS15_21.trans (hS22.trans (hS23.trans (hS24.trans (hS25.trans (hS26.trans (hS27.trans hS28)))))))) hqr.1).congr fun env => by
    simp only [weierAddLamValue, weierAddLamRaw])

def weierAddLamFirstProgram (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (helper : Word 255) : M K (VExpr K 510) := do
  let u1D := wordDigits u1
  let v1D := wordDigits v1
  let u2D := wordDigits u2
  let v2D := wordDigits v2
  let u1Sq ← mulP u1D u1D
  let u1Sq3 ← mulP (constDigits 3 8) u1Sq
  let dNumFull ← addP u1Sq3 (constDigits aW_nat 8) (uc 0)
  let dNum16 := dNumFull.take 16
  let v2q ← addP v2D qDigits (uc 0)
  let aNumSub ← subP v2q v1D (uc 0)
  let aNum16 := padDigits aNumSub.1 7
  let numForQ ← selectP (wireU isDbl) dNum16 aNum16
  let numQR ← divmodP qDigits numForQ 16 9 512
  let numModQ := numQR.2.take 8
  let dDen ← addP v1D v1D (uc 0)
  let u2q ← addP u2D qDigits (uc 0)
  let aDenSub ← subP u2q u1D (uc 0)
  let denPre ← selectP (wireU isDbl) dDen aDenSub.1
  let denForQ ← selectP (wireU skipDiv) (padDigits (constDigits 1 8) 1) denPre
  let denQR ← divmodP qDigits denForQ 16 9 512
  let denModQ := denQR.2.take 8
  let lamL ← quotientP (L8.ofList numModQ) (L8.ofList denModQ)
  let lamD := lamL.toList
  let lamTwoV ← mulP lamD dDen
  let lamU2 ← mulP lamD u2D
  let lhsDen1 ← selectP (wireU isDbl) (lamTwoV.take 16) (lamU2.take 16)
  let lhsDenPos ← selectP (wireU skipDiv) (padDigits lamD 8) lhsDen1
  let lhsNumNeg ← selectP (wireU isDbl) (constDigits 0 8) v1D
  let lhs0 ← addP lhsDenPos lhsNumNeg (uc 0)
  let lhs ← addP lhs0 (constDigits dblBiasQ 16) (uc 0)
  let lamU1 ← mulP lamD u1D
  let rhsDen1 ← selectP (wireU isDbl) (constDigits 0 16) (lamU1.take 16)
  let rhsDenNeg ← selectP (wireU skipDiv) (constDigits 0 16) rhsDen1
  let rhsNumPos ← selectP (wireU isDbl) dNum16 (padDigits v2D 8)
  let rhs ← addP rhsDenNeg rhsNumPos (uc 0)
  let diffB ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  let s1 ← addP qr.1 (CombinedWitness.digits helper) (uc 0)
  let s2 ← addP s1 (constDigits (3 * 2^254) 8) (uc 0)
  return pairBitsOut510 lamD s2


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

def weierAddLamFirstValue (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire)
    (helper : Word 255) (env : ProverEnvironment K) : Vector K 510 :=
  let p := weierAddLamRaw (wordVal env.toEnvironment u1) (wordVal env.toEnvironment v1)
    (wordVal env.toEnvironment u2) (wordVal env.toEnvironment v2)
    (isDbl.eval env.toEnvironment).val (skipDiv.eval env.toEnvironment).val
  pairBitsVec510 p.1 ((p.2 + wordVal env.toEnvironment helper + 3 * 2^254) % 2^256)

set_option maxHeartbeats 2500000 in
theorem computesV_weierAddLamFirstProgram (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (helper : Word 255) :
    ComputesV #[] (weierAddLamFirstProgram u1 v1 u2 v2 isDbl skipDiv helper)
      (weierAddLamFirstValue u1 v1 u2 v2 isDbl skipDiv helper) := by
  unfold weierAddLamFirstProgram
  have hu1 := evalsBig_wordDigits (S := #[]) u1
  have hv1 := evalsBig_wordDigits (S := #[]) v1
  have hu2 := evalsBig_wordDigits (S := #[]) u2
  have hv2 := evalsBig_wordDigits (S := #[]) v2
  refine Computes.bind (computesBig_mulP _ _ hu1 hu1) fun S1 u1Sq hS1 hu1Sq => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 3 8) hu1Sq) fun S2 u1Sq3 hS2 hu1Sq3 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hu1Sq3 (evalsBig_constDigits aW_nat 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S3 dNumFull hS3 hdNumFull => ?_
  have hdNum16 := evalsBig_take hdNumFull 16
  have hS13 := hS1.trans (hS2.trans hS3)
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hv2.mono hS13) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S4 v2q hS4 hv2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hv2q (hv1.mono (hS13.trans hS4))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 aNumSub hS5 haNumSub => ?_
  have haNum16 := evalsBig_padDigits haNumSub.1 7
  have hdNum16_len : (dNumFull.take 16).length = 16 := by
    have h1 := hdNum16.length_eq dummyEnv
    have hne3 : ofNat 3 8 ≠ [] := by intro h; have := length_ofNat 3 8; rw [h] at this; simp at this
    have hneu : ofNat (wordVal dummyEnv.toEnvironment u1) 8 ≠ [] := by
      intro h; have := length_ofNat (wordVal dummyEnv.toEnvironment u1) 8; rw [h] at this; simp at this
    rw [List.length_take, length_addc, length_mul_eq _ _ hne3, length_mul_eq _ _ hneu,
      length_ofNat, length_ofNat, length_ofNat] at h1
    omega
  have haNum16_len : (padDigits aNumSub.1 7).length = 16 := by
    have h1 := haNum16.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, length_subb, length_addc, length_ofNat] at h1
    omega
  refine Computes.bind (computesBig_selectP (dNumFull.take 16) (wireU isDbl) (padDigits aNumSub.1 7)
    (hdNum16.mono (hS4.trans hS5)) haNum16 (evalsU_wireU isDbl)
    (by rw [hdNum16_len, haNum16_len])) fun S6 numForQ hS6 hnumForQ => ?_
  refine Computes.bind (computesPair_divmodP qDigits numForQ 16 9 512
    (evalsBig_constDigits q 8) hnumForQ) fun S7 numQR hS7 hnumQR => ?_
  have hnumModQ := evalsBig_take hnumQR.2 8
  have hS17 := hS13.trans (hS4.trans (hS5.trans (hS6.trans hS7)))
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hv1.mono hS17) (hv1.mono hS17)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S8 dDen hS8 hdDen => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hu2.mono (hS17.trans hS8)) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S9 u2q hS9 hu2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hu2q (hu1.mono (hS17.trans (hS8.trans hS9)))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S10 aDenSub hS10 haDenSub => ?_
  have hdDen_len : dDen.length = 9 := by
    have h1 := hdDen.length_eq dummyEnv
    rw [length_addc, length_ofNat] at h1; omega
  have haDen_len : aDenSub.1.length = 9 := by
    have h1 := haDenSub.1.length_eq dummyEnv
    rw [length_subb, length_addc, length_ofNat, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP dDen (wireU isDbl) aDenSub.1
    (hdDen.mono (hS9.trans hS10)) haDenSub.1 (evalsU_wireU isDbl)
    (by rw [hdDen_len, haDen_len])) fun S11 denPre hS11 hdenPre => ?_
  have hdenPre_len : denPre.length = 9 := by
    have h1 := hdenPre.length_eq dummyEnv
    split_ifs at h1
    · rw [length_subb, length_addc, length_ofNat, length_ofNat] at h1; omega
    · rw [length_addc, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (padDigits (constDigits 1 8) 1) (wireU skipDiv) denPre
    (evalsBig_padDigits (evalsBig_constDigits 1 8) 1) hdenPre (evalsU_wireU skipDiv)
    (by simp [padDigits, constDigits, hdenPre_len])) fun S12 denForQ hS12 hdenForQ => ?_
  refine Computes.bind (computesPair_divmodP qDigits denForQ 16 9 512
    (evalsBig_constDigits q 8) hdenForQ) fun S13 denQR hS13 hdenQR => ?_
  have hdenModQ := evalsBig_take hdenQR.2 8
  have hnumModQ_len : (numQR.2.take 8).length = 8 := by
    have h1 := hnumModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len' (hnumForQ.bounded dummyEnv) (by
      split_ifs
      · simp [padNat, length_subb, length_addc, length_ofNat]
      · exact List.length_take_le 16 _)
  have hdenModQ_len : (denQR.2.take 8).length = 8 := by
    have h1 := hdenModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len' (hdenForQ.bounded dummyEnv) (by
      split_ifs <;> simp [length_subb, length_addc, padNat, length_ofNat])
  have hS8_13 := hS8.trans (hS9.trans (hS10.trans (hS11.trans (hS12.trans hS13))))
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList (hnumModQ.mono hS8_13) hnumModQ_len)
    (evalsL8_ofList hdenModQ hdenModQ_len)) fun S14 lamL hS14 hlamL => ?_
  have hlamBig := evalsBig_toList hlamL fun env =>
    quotientLimbs_bounded_ofLen
      ((hnumModQ.mono hS8_13).bounded env) (hdenModQ.bounded env)
      (by rw [(hnumModQ.mono hS8_13).length_eq env]; exact hnumModQ_len)
      (by rw [hdenModQ.length_eq env]; exact hdenModQ_len)
  have hS1_14 := hS17.trans (hS8_13.trans hS14)
  refine Computes.bind (computesBig_mulP _ _ hlamBig (hdDen.mono (hS9.trans (hS10.trans (hS11.trans (hS12.trans (hS13.trans hS14)))))))
    fun S15 lamTwoV hS15 hlamTwoV => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlamBig.mono hS15) (hu2.mono (hS1_14.trans hS15)))
    fun S16 lamU2 hS16 hlamU2 => ?_
  have hlamTwoV16 := evalsBig_take hlamTwoV 16
  have hlamU2_16 := evalsBig_take hlamU2 16
  have hlamD_len : lamL.toList.length = 8 := by
    have h1 := hlamBig.length_eq dummyEnv; rw [← h1]; exact length_digitsOfLimbs _
  have hlamTwoV16Len : (lamTwoV.take 16).length = 16 := by
    have h1 := (hlamTwoV16.mono hS16).length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_addc, length_ofNat] at h1
    omega
  have hlamU2_16Len : (lamU2.take 16).length = 16 := by
    have h1 := hlamU2_16.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1
    omega
  refine Computes.bind (computesBig_selectP (lamTwoV.take 16) (wireU isDbl) (lamU2.take 16)
    (hlamTwoV16.mono hS16) hlamU2_16 (evalsU_wireU isDbl)
    (by rw [hlamTwoV16Len, hlamU2_16Len])) fun S17 lhsDen1 hS17 hlhsDen1 => ?_
  have hlhsDen1_len : lhsDen1.length = 16 := by
    have h1 := hlhsDen1.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    split_ifs at h1
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_addc, length_ofNat] at h1; omega
  have hpadLam := evalsBig_padDigits (hlamBig.mono (hS15.trans (hS16.trans hS17))) 8
  have hpadLam_len : (padDigits lamL.toList 8).length = 16 := by
    have h1 := hpadLam.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, digitsOfLimbs, List.length_cons, List.length_nil] at h1
    omega
  refine Computes.bind (computesBig_selectP (padDigits lamL.toList 8) (wireU skipDiv) lhsDen1
    hpadLam hlhsDen1 (evalsU_wireU skipDiv)
    (by rw [hpadLam_len, hlhsDen1_len])) fun S18 lhsDenPos hS18 hlhsDenPos => ?_
  have hS1_18 := hS1_14.trans (hS15.trans (hS16.trans (hS17.trans hS18)))
  refine Computes.bind (computesBig_selectP (constDigits 0 8) (wireU isDbl) (wordDigits v1)
    (evalsBig_constDigits 0 8) (hv1.mono hS1_18) (evalsU_wireU isDbl)
    (by simp [constDigits, wordDigits, length_limbsDigits])) fun S19 lhsNumNeg hS19 hlhsNumNeg => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hlhsDenPos.mono hS19) hlhsNumNeg
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S20 lhs0 hS20 hlhs0 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlhs0 (evalsBig_constDigits dblBiasQ 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S21 lhs hS21 hlhs => ?_
  have hS15_21 := hS15.trans (hS16.trans (hS17.trans (hS18.trans (hS19.trans (hS20.trans hS21)))))
  refine Computes.bind (computesBig_mulP _ _ (hlamBig.mono hS15_21) (hu1.mono (hS1_14.trans hS15_21)))
    fun S22 lamU1 hS22 hlamU1 => ?_
  have hlamU1_16 := evalsBig_take hlamU1 16
  have hlamU1_16Len : (lamU1.take 16).length = 16 := by
    have h1 := hlamU1_16.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (constDigits 0 16) (wireU isDbl) (lamU1.take 16)
    (evalsBig_constDigits 0 16) hlamU1_16 (evalsU_wireU isDbl)
    (by simp [constDigits, hlamU1_16Len])) fun S23 rhsDen1 hS23 hrhsDen1 => ?_
  have hrhsDen1_len : rhsDen1.length = 16 := by
    have h1 := hrhsDen1.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    split_ifs at h1
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
    · rw [length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (constDigits 0 16) (wireU skipDiv) rhsDen1
    (evalsBig_constDigits 0 16) hrhsDen1 (evalsU_wireU skipDiv)
    (by simp [constDigits, hrhsDen1_len])) fun S24 rhsDenNeg hS24 hrhsDenNeg => ?_
  have hS4_24 := hS4.trans (hS5.trans (hS6.trans (hS7.trans (hS8_13.trans (hS14.trans (hS15_21.trans (hS22.trans (hS23.trans hS24))))))))
  have hS1_24 := hS1_14.trans (hS15_21.trans (hS22.trans (hS23.trans hS24)))
  have hpadV2 := evalsBig_padDigits (hv2.mono hS1_24) 8
  have hpadV2_len : (padDigits (wordDigits v2) 8).length = 16 := by
    have h1 := hpadV2.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (dNumFull.take 16) (wireU isDbl) (padDigits (wordDigits v2) 8)
    (hdNum16.mono hS4_24) hpadV2 (evalsU_wireU isDbl)
    (by rw [hdNum16_len, hpadV2_len])) fun S25 rhsNumPos hS25 hrhsNumPos => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hrhsDenNeg.mono hS25) hrhsNumPos
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S26 rhs hS26 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono (hS22.trans (hS23.trans (hS24.trans (hS25.trans hS26))))) hrhs
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S27 diffB hS27 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S28 qr hS28 hqr => ?_
  have hhelper := CombinedWitness.evalsBig_digits (S := S28) helper
  refine Computes.bind (computesBig_addP _ _ (uc 0) hqr.1 hhelper
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S29 s1 hS29 hs1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hs1 (evalsBig_constDigits (3 * 2^254) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S30 s2 hS30 hs2 => ?_
  refine Computes.pure ((evalsV_pairBitsOut510
    (hlamBig.mono (hS15_21.trans (hS22.trans (hS23.trans (hS24.trans (hS25.trans (hS26.trans (hS27.trans (hS28.trans (hS29.trans hS30)))))))))) hs2).congr fun env => ?_)
  simp only [weierAddLamFirstValue, weierAddLamRaw]
  apply pairBitsVec510_addc_lval
  · have h := wordVal_lt env.toEnvironment helper
    have h256 : (2:ℕ)^256 = 2^256 := rfl
    have h255lt : wordVal env.toEnvironment helper < 2^255 := h
    have h2 : (2:ℕ)^255 < (2:ℕ)^256 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  · norm_num

def weierAddLamIR (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) : Witgen.WitgenIR K 510 :=
  sealIR (weierAddLamProgram u1 v1 u2 v2 isDbl skipDiv)

theorem isIR_weierAddLamIR (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) :
    Challenge.WitgenIR.IsIR (weierAddLamIR u1 v1 u2 v2 isDbl skipDiv) := isIR_sealIR _

theorem eval_weierAddLamIR (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (env : ProverEnvironment K) :
    (weierAddLamIR u1 v1 u2 v2 isDbl skipDiv).eval env = weierAddLamValue u1 v1 u2 v2 isDbl skipDiv env := by
  rw [weierAddLamIR, sealIR_eq]
  exact (computesV_weierAddLamProgram u1 v1 u2 v2 isDbl skipDiv).toIR env

theorem eval_weierAddLamIR_congr (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire)
    {env env' : ProverEnvironment K}
    (hu1 : ∀ i (hi : i < 254), u1[i].eval env.toEnvironment = u1[i].eval env'.toEnvironment)
    (hv1 : ∀ i (hi : i < 254), v1[i].eval env.toEnvironment = v1[i].eval env'.toEnvironment)
    (hu2 : ∀ i (hi : i < 254), u2[i].eval env.toEnvironment = u2[i].eval env'.toEnvironment)
    (hv2 : ∀ i (hi : i < 254), v2[i].eval env.toEnvironment = v2[i].eval env'.toEnvironment)
    (hdbl : isDbl.eval env.toEnvironment = isDbl.eval env'.toEnvironment)
    (hskip : skipDiv.eval env.toEnvironment = skipDiv.eval env'.toEnvironment) :
    (weierAddLamIR u1 v1 u2 v2 isDbl skipDiv).eval env =
      (weierAddLamIR u1 v1 u2 v2 isDbl skipDiv).eval env' := by
  rw [eval_weierAddLamIR, eval_weierAddLamIR]
  simp only [weierAddLamValue, wordVal_congr u1 hu1, wordVal_congr v1 hv1,
    wordVal_congr u2 hu2, wordVal_congr v2 hv2, hdbl, hskip]


def weierAddLamFirstIR (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (helper : Word 255) :
    Witgen.WitgenIR K 510 :=
  sealIR (weierAddLamFirstProgram u1 v1 u2 v2 isDbl skipDiv helper)

theorem isIR_weierAddLamFirstIR (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (helper : Word 255) :
    Challenge.WitgenIR.IsIR (weierAddLamFirstIR u1 v1 u2 v2 isDbl skipDiv helper) := isIR_sealIR _

theorem eval_weierAddLamFirstIR (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (helper : Word 255)
    (env : ProverEnvironment K) :
    (weierAddLamFirstIR u1 v1 u2 v2 isDbl skipDiv helper).eval env =
      weierAddLamFirstValue u1 v1 u2 v2 isDbl skipDiv helper env := by
  rw [weierAddLamFirstIR, sealIR_eq]
  exact (computesV_weierAddLamFirstProgram u1 v1 u2 v2 isDbl skipDiv helper).toIR env

theorem eval_weierAddLamFirstIR_congr (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire)
    (helper : Word 255) {env env' : ProverEnvironment K}
    (hu1 : ∀ i (hi : i < 254), u1[i].eval env.toEnvironment = u1[i].eval env'.toEnvironment)
    (hv1 : ∀ i (hi : i < 254), v1[i].eval env.toEnvironment = v1[i].eval env'.toEnvironment)
    (hu2 : ∀ i (hi : i < 254), u2[i].eval env.toEnvironment = u2[i].eval env'.toEnvironment)
    (hv2 : ∀ i (hi : i < 254), v2[i].eval env.toEnvironment = v2[i].eval env'.toEnvironment)
    (hdbl : isDbl.eval env.toEnvironment = isDbl.eval env'.toEnvironment)
    (hskip : skipDiv.eval env.toEnvironment = skipDiv.eval env'.toEnvironment)
    (hh : ∀ i (hi : i < 255), helper[i].eval env.toEnvironment = helper[i].eval env'.toEnvironment) :
    (weierAddLamFirstIR u1 v1 u2 v2 isDbl skipDiv helper).eval env =
      (weierAddLamFirstIR u1 v1 u2 v2 isDbl skipDiv helper).eval env' := by
  rw [eval_weierAddLamFirstIR, eval_weierAddLamFirstIR]
  simp only [weierAddLamFirstValue, wordVal_congr u1 hu1, wordVal_congr v1 hv1,
    wordVal_congr u2 hu2, wordVal_congr v2 hv2, hdbl, hskip, wordVal_congr helper hh]

end Solution.BabyJubJubScalarMulGF2.WeierWitgen
