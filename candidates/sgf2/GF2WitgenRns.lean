import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# RNS-Compatible Witness Generators (`GF2WitgenRns`)

Provides three sealed `WitgenIR` programs for Tier-2 RNS-carried Montgomery operations:
- `montY3SubIR lam x1 x3 y1 : WitgenIR K 509`:
  computes `(y3 < q, k3 < 2^255)` with `lam * x1 + q * 2^254 = lam * x3 + y1 + k3 * q + y3`.
- `montDblLamIR u v outInf : WitgenIR K 511`:
  computes `(lam < q, klam < 2^257)` with
  `lam * (if outInf = 1 then 1 else 2*v) + q * dblBiasK = (3*u^2 + 2*A*u + 1) + klam * q`.
- `montAddLamIR u1 v1 u2 v2 isDbl skipDiv : WitgenIR K 511`:
  computes `(lam < q, klam < 2^257)` for unified RNS addition/doubling.
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2WitgenRns

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.MontIR
open Solution.BabyJubJubScalarMulGF2.MontFermat
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.GF2Witgen

/-! ## 0. Constants and List Helpers -/

def y3Bias : ℕ := q * 2 ^ 254
def dblBiasK : ℕ := 3 * q + 2 * montANat + 1
def dblBiasQ : ℕ := q * dblBiasK

private theorem bpos : 0 < base := WitgenNat.base_pos
private theorem q_cast_zero_F : (q : F q) = 0 := ZMod.natCast_self q

theorem y3Bias_lt_base16 : y3Bias < base ^ 16 := by
  have h1 : q < 2 ^ 254 := q_lt_2_254
  have h2 : y3Bias < 2 ^ 508 := by
    unfold y3Bias
    calc q * 2 ^ 254 < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
  have h3 : 2 ^ 508 < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (lt_trans h2 h3) pow512_le_base16

theorem dblBiasK_lt_4_254 : dblBiasK < 4 * 2 ^ 254 := by
  unfold dblBiasK montANat; decide

theorem two_q_add_dblBiasK_le_256 : 2 * q + 1 + dblBiasK ≤ 2 ^ 256 := by
  unfold dblBiasK montANat; decide

theorem dblBiasQ_lt_4_508 : dblBiasQ < 4 * 2 ^ 508 := by
  unfold dblBiasQ
  calc q * dblBiasK < 2 ^ 254 * (4 * 2 ^ 254) := Nat.mul_lt_mul'' q_lt_2_254 dblBiasK_lt_4_254
    _ = 4 * (2 ^ 254 * 2 ^ 254) := by ring
    _ = 4 * 2 ^ (254 + 254) := by rw [← pow_add]

theorem dblBiasQ_lt_base16 : dblBiasQ < base ^ 16 := by
  have h1 : 4 * 2 ^ 508 = 2 ^ 510 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
  have h2 : 2 ^ 510 < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (lt_trans (h1 ▸ dblBiasQ_lt_4_508) h2) pow512_le_base16

theorem dblBiasQ_cast_zero : (dblBiasQ : F q) = 0 := by
  unfold dblBiasQ; rw [Nat.cast_mul, q_cast_zero_F, zero_mul]

theorem three_lt_base8 : 3 < base ^ 8 := by rw [base_pow]; decide
theorem twoA_lt_base8 : 2 * montANat < base ^ 8 := by rw [base_pow]; decide
theorem one_lt_base8 : 1 < base ^ 8 := by rw [base_pow]; decide
theorem zero_lt_base8 : 0 < base ^ 8 := by rw [base_pow]; decide

private theorem pow508_add_pow508_lt_512 : 2 ^ 508 + 2 ^ 508 < 2 ^ 512 := by
  rw [← two_mul, (pow_succ' 2 508).symm]
  exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

private theorem two_mul_254_lt_512 : 2 * 2 ^ 254 < 2 ^ 512 := by
  rw [(pow_succ' 2 254).symm]
  exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

private theorem six_mul_508_add_254_le_512 : 2 * 2 ^ 508 + 2 ^ 254 + 4 * 2 ^ 508 ≤ 2 ^ 512 := by
  have h1 : 2 ^ 254 ≤ 2 ^ 508 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2 : 8 * 2 ^ 508 = 2 ^ 511 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
  have h3 : 2 ^ 511 ≤ 2 ^ 512 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h4 : 2 * 2 ^ 508 + 2 ^ 254 + 4 * 2 ^ 508 ≤ 8 * 2 ^ 508 := by
    have ha : 2 * 2 ^ 508 + 2 ^ 254 ≤ 2 * 2 ^ 508 + 2 ^ 508 := Nat.add_le_add_left h1 _
    have hb : 2 * 2 ^ 508 + 2 ^ 254 + 4 * 2 ^ 508 ≤ 2 * 2 ^ 508 + 2 ^ 508 + 4 * 2 ^ 508 :=
      Nat.add_le_add_right ha _
    have hc : 2 * 2 ^ 508 + 2 ^ 508 + 4 * 2 ^ 508 = 7 * 2 ^ 508 := by ring
    have hd : 7 * 2 ^ 508 ≤ 8 * 2 ^ 508 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans hb (hc ▸ hd)
  exact le_trans h4 (h2 ▸ h3)

private theorem two_254_add_dblBiasK_le_257 : 2 * 2 ^ 254 + 1 + dblBiasK ≤ 2 ^ 257 := by
  have h1 : dblBiasK ≤ 4 * 2 ^ 254 := Nat.le_of_lt dblBiasK_lt_4_254
  have h2 : 8 * 2 ^ 254 = 2 ^ 257 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
  have h3 : 1 ≤ 2 ^ 254 := Nat.one_le_pow 254 2 (by norm_num)
  have h4 : 2 * 2 ^ 254 + 1 + dblBiasK ≤ 2 * 2 ^ 254 + 2 ^ 254 + 4 * 2 ^ 254 :=
    Nat.add_le_add (Nat.add_le_add_left h3 _) h1
  have h5 : 2 * 2 ^ 254 + 2 ^ 254 + 4 * 2 ^ 254 = 7 * 2 ^ 254 := by ring
  have h6 : 7 * 2 ^ 254 ≤ 8 * 2 ^ 254 := Nat.mul_le_mul_right _ (by decide)
  exact le_trans h4 (h5 ▸ le_trans h6 (le_of_eq h2))

private def dummyEnv : ProverEnvironment K :=
  ProverEnvironment.mk ⟨fun _ => 0, fun _ _ => #[]⟩ (ProverHint.empty K)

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

private theorem ofNat_spec {v n : ℕ} (hv : v < base ^ n) :
    Bounded (ofNat v n) ∧ (ofNat v n).length = n ∧ lval (ofNat v n) = v :=
  ⟨bounded_ofNat v n, length_ofNat v n, lval_ofNat_of_lt hv⟩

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

private theorem length_subb : ∀ (xs ys : List ℕ) (b : ℕ), (subb xs ys b).length = xs.length
  | [], _, _ => rfl
  | _ :: xs, [], _ => by simp [subb, length_subb xs [] _]
  | _ :: xs, _ :: ys, _ => by simp [subb, length_subb xs ys _]

/-- Truncating a bounded limb list whose value is `< base^k` preserves `lval`. -/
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
      have hb : 0 < base := bpos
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

/-- Pad a digit list on the right with `k` zero limbs. -/
def padDigits (ds : List (U64Expr K)) (k : ℕ) : List (U64Expr K) :=
  ds ++ List.replicate k (uc 0)

def padNat (ds : List ℕ) (k : ℕ) : List ℕ :=
  ds ++ List.replicate k 0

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
  · rw [List.mem_replicate] at h2; rw [h2.2]; exact bpos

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

/-- Evaluate a GF(2) `Wire` as a `U64Expr K` (`0` or `1`). -/
def wireU (w : Wire) : U64Expr K := .ite (.bit (.expr w) 0) (uc 1) (uc 0)

private theorem evalsU_wireU {S : Array (Step K)} (w : Wire) :
    EvalsU S (wireU w) (fun env => (w.eval env.toEnvironment).val) :=
  (EvalsU.bit w 0).congr fun env => by
    rcases f2_cases (w.eval env.toEnvironment) with h | h <;> rw [h] <;> decide

/-! ## 1. 511-bit Pair Output (`Word 254 × Word 257`) -/

def pairBitsOut511 (a b : List (U64Expr K)) : VExpr K 511 :=
  .lit (Vector.ofFn fun j : Fin 511 =>
    if j.val < 254 then limbF a j.val 1 else limbF b (j.val - 254) 1)

def pairBitsVec511 (va vb : ℕ) : Vector K 511 :=
  Vector.ofFn fun j : Fin 511 =>
    if j.val < 254 then ((va / 2 ^ j.val % 2 : ℕ) : K)
    else ((vb / 2 ^ (j.val - 254) % 2 : ℕ) : K)

theorem evalsV_pairBitsOut511 {S : Array (Step K)} {a b : List (U64Expr K)} {av bv}
    (ha : EvalsBig S a av) (hb : EvalsBig S b bv) :
    EvalsV S (pairBitsOut511 a b) (fun env => pairBitsVec511 (lval (av env)) (lval (bv env))) :=
  EvalsV.lit fun k hk => by
    simp only [pairBitsVec511, Vector.getElem_ofFn]
    split_ifs with hlt
    · simpa [pow_one] using evalsF_limbF ha k 1
    · simpa [pow_one] using evalsF_limbF hb (k - 254) 1

theorem wordVal_pairBits511_fst (env : Environment K) {w : Word 511} {va vb : ℕ}
    (hva : va < 2 ^ 254)
    (hw : ∀ i (hi : i < 511), w[i].eval env = (pairBitsVec511 va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega)) = va := by
  rw [← Nat.mod_eq_of_lt hva, ← wordVal_constWord env 254 va]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw i (by omega), pairBitsVec511, hi, ↓reduceIte,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : va / 2 ^ i % 2 = 0 ∨ va / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

theorem wordVal_pairBits511_snd (env : Environment K) {w : Word 511} {va vb : ℕ}
    (hvb : vb < 2 ^ 257)
    (hw : ∀ i (hi : i < 511), w[i].eval env = (pairBitsVec511 va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 257 => w[254 + i.val]'(by omega)) = vb := by
  rw [← Nat.mod_eq_of_lt hvb, ← wordVal_constWord env 257 vb]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw (254 + i) (by omega), pairBitsVec511,
    show ¬ (254 + i < 254) by omega, ↓reduceIte, show 254 + i - 254 = i by omega,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : vb / 2 ^ i % 2 = 0 ∨ vb / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

theorem wordVal_pairBits511_snd256 (env : Environment K) {w : Word 511} {va vb : ℕ}
    (hvb : vb < 2 ^ 256)
    (hw : ∀ i (hi : i < 511), w[i].eval env = (pairBitsVec511 va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 256 => w[254 + i.val]'(by omega)) = vb := by
  rw [← Nat.mod_eq_of_lt hvb, ← wordVal_constWord env 256 vb]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw (254 + i) (by omega), pairBitsVec511,
    show ¬ (254 + i < 254) by omega, ↓reduceIte, show 254 + i - 254 = i by omega,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : vb / 2 ^ i % 2 = 0 ∨ vb / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]


/-! ## 1b. 510-bit Pair Output (`Word 254 × Word 256`) -/

def pairBitsOut510 (a b : List (U64Expr K)) : VExpr K 510 :=
  .lit (Vector.ofFn fun j : Fin 510 =>
    if j.val < 254 then limbF a j.val 1 else limbF b (j.val - 254) 1)

def pairBitsVec510 (va vb : ℕ) : Vector K 510 :=
  Vector.ofFn fun j : Fin 510 =>
    if j.val < 254 then ((va / 2 ^ j.val % 2 : ℕ) : K)
    else ((vb / 2 ^ (j.val - 254) % 2 : ℕ) : K)

theorem evalsV_pairBitsOut510 {S : Array (Step K)} {a b : List (U64Expr K)} {av bv}
    (ha : EvalsBig S a av) (hb : EvalsBig S b bv) :
    EvalsV S (pairBitsOut510 a b) (fun env => pairBitsVec510 (lval (av env)) (lval (bv env))) :=
  EvalsV.lit fun k hk => by
    simp only [pairBitsVec510, Vector.getElem_ofFn]
    split_ifs with hlt
    · simpa [pow_one] using evalsF_limbF ha k 1
    · simpa [pow_one] using evalsF_limbF hb (k - 254) 1

theorem wordVal_pairBits510_fst (env : Environment K) {w : Word 510} {va vb : ℕ}
    (hva : va < 2 ^ 254)
    (hw : ∀ i (hi : i < 510), w[i].eval env = (pairBitsVec510 va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega)) = va := by
  rw [← Nat.mod_eq_of_lt hva, ← wordVal_constWord env 254 va]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw i (by omega), pairBitsVec510, hi, ↓reduceIte,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : va / 2 ^ i % 2 = 0 ∨ va / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

theorem wordVal_pairBits510_snd (env : Environment K) {w : Word 510} {va vb : ℕ}
    (hvb : vb < 2 ^ 256)
    (hw : ∀ i (hi : i < 510), w[i].eval env = (pairBitsVec510 va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 256 => w[254 + i.val]'(by omega)) = vb := by
  rw [← Nat.mod_eq_of_lt hvb, ← wordVal_constWord env 256 vb]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw (254 + i) (by omega), pairBitsVec510,
    show ¬ (254 + i < 254) by omega, ↓reduceIte, show 254 + i - 254 = i by omega,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : vb / 2 ^ i % 2 = 0 ∨ vb / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

/-! ## 2. `montY3SubIR`: `(y3, k3)` with `lam * x1 + q * 2^254 = lam * x3 + y1 + k3 * q + y3` -/

def montY3SubProgram (lam x1 x3 y1 : Word 254) : M K (VExpr K 509) := do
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
  return pairBitsOut qr.2 qr.1

def montY3SubRaw (vlam vx1 vx3 vy1 : ℕ) : ℕ × ℕ :=
  let lx1 := WitgenNat.mul (ofNat vlam 8) (ofNat vx1 8)
  let lhs := addc lx1 (ofNat y3Bias 16) 0
  let lx3 := WitgenNat.mul (ofNat vlam 8) (ofNat vx3 8)
  let rhs := addc lx3 (ofNat vy1 8) 0
  let diff := subb lhs rhs 0
  (lval (divmod (ofNat q 8) diff 16 9 512).2, lval (divmod (ofNat q 8) diff 16 9 512).1)

def montY3SubValue (lam x1 x3 y1 : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  let p := montY3SubRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1)
    (wordVal env.toEnvironment x3) (wordVal env.toEnvironment y1)
  pairBitsVec p.1 p.2

theorem montY3SubRaw_spec {vlam vx1 vx3 vy1 : ℕ}
    (hlam : vlam < q) (hx1 : vx1 < q) (hx3 : vx3 < q) (hy1 : vy1 < q) :
    let (vy3, vk) := montY3SubRaw vlam vx1 vx3 vy1
    vy3 < q ∧ vk < 2 ^ 255 ∧ vlam * vx1 + y3Bias = vlam * vx3 + vy1 + vk * q + vy3 := by
  dsimp only [montY3SubRaw]
  set lx1 := WitgenNat.mul (ofNat vlam 8) (ofNat vx1 8)
  set lhs := addc lx1 (ofNat y3Bias 16) 0
  set lx3 := WitgenNat.mul (ofNat vlam 8) (ofNat vx3 8)
  set rhs := addc lx3 (ofNat vy1 8) 0
  set diff := subb lhs rhs 0
  have hlam8 := ofNat_spec (lt_trans hlam q_lt_base8)
  have hx18 := ofNat_spec (lt_trans hx1 q_lt_base8)
  have hx38 := ofNat_spec (lt_trans hx3 q_lt_base8)
  have hy18 := ofNat_spec (lt_trans hy1 q_lt_base8)
  have hbias16 := ofNat_spec y3Bias_lt_base16
  have hq8 := ofNat_spec q_lt_base8
  have hlx1B : Bounded lx1 := bounded_mul _ _ hlam8.1 hx18.1
  have hlx1Val : lval lx1 = vlam * vx1 := by rw [lval_mul, hlam8.2.2, hx18.2.2]
  have hlhsB : Bounded lhs := bounded_addc _ _ 0 hlx1B hbias16.1 bpos
  have hlhsVal : lval lhs = vlam * vx1 + y3Bias := by rw [lval_addc, hlx1Val, hbias16.2.2, add_zero]
  have hlx3B : Bounded lx3 := bounded_mul _ _ hlam8.1 hx38.1
  have hlx3Val : lval lx3 = vlam * vx3 := by rw [lval_mul, hlam8.2.2, hx38.2.2]
  have hrhsB : Bounded rhs := bounded_addc _ _ 0 hlx3B hy18.1 bpos
  have hrhsVal : lval rhs = vlam * vx3 + vy1 := by rw [lval_addc, hlx3Val, hy18.2.2, add_zero]
  have hge : lval rhs ≤ lval lhs := by
    rw [hrhsVal, hlhsVal]
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have h1 : vlam * vx3 + vy1 < q * q := by nlinarith
    have h2 : q * q < y3Bias := by unfold y3Bias; nlinarith [q_pos]
    omega
  have hlen : rhs.length ≤ lhs.length := by
    have hne : ofNat vlam 8 ≠ [] := by
      intro h; have := length_ofNat vlam 8; rw [h] at this; simp at this
    rw [length_addc, length_addc, length_mul_eq _ _ hne, length_mul_eq _ _ hne,
      hlam8.2.1, hx18.2.1, hx38.2.1, hy18.2.1, hbias16.2.1]
    omega
  have hdiff := subb_exact hlhsB hrhsB hge hlen
  rw [hlhsVal, hrhsVal] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    have h1 : vlam < 2 ^ 254 := lt_trans hlam q_lt_2_254
    have h2 : vx1 < 2 ^ 254 := lt_trans hx1 q_lt_2_254
    have h3 : y3Bias < 2 ^ 508 := by
      unfold y3Bias
      calc q * 2 ^ 254 < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul_of_pos_right q_lt_2_254 (by positivity)
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    have hmul : vlam * vx1 < 2 ^ 508 := by
      calc vlam * vx1 < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans (Nat.add_lt_add hmul h3) pow508_add_pow508_lt_512)
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
  have hquotVal : lval (divmod (ofNat q 8) diff 16 9 512).1 =
      (vlam * vx1 + y3Bias - (vlam * vx3 + vy1)) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hremVal : lval (divmod (ofNat q 8) diff 16 9 512).2 =
      (vlam * vx1 + y3Bias - (vlam * vx3 + vy1)) % q := by
    rw [hdm.2.2.2.2.2, hdiff.2, hq8.2.2]
  refine ⟨by rw [hremVal]; exact Nat.mod_lt _ q_pos, ?_, ?_⟩
  · rw [hquotVal]
    rw [Nat.div_lt_iff_lt_mul q_pos]
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have h1 : vlam * vx1 < q * 2 ^ 254 := by nlinarith
    have h2 : vlam * vx1 + y3Bias < 2 ^ 255 * q := by
      unfold y3Bias
      have hpow : 2 ^ 255 = 2 * 2 ^ 254 := by rw [pow_succ']
      rw [hpow]; nlinarith
    exact lt_of_le_of_lt (Nat.sub_le _ _) h2
  · rw [hquotVal, hremVal]
    have hdiv := Nat.div_add_mod (vlam * vx1 + y3Bias - (vlam * vx3 + vy1)) q
    have hle : vlam * vx3 + vy1 ≤ vlam * vx1 + y3Bias := by rw [← hlhsVal, ← hrhsVal]; exact hge
    rw [Nat.mul_comm q _] at hdiv
    omega

theorem computesV_montY3SubProgram (lam x1 x3 y1 : Word 254) :
    ComputesV #[] (montY3SubProgram lam x1 x3 y1) (montY3SubValue lam x1 x3 y1) := by
  unfold montY3SubProgram
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hx3 := evalsBig_wordDigits (S := #[]) x3
  have hy1 := evalsBig_wordDigits (S := #[]) y1
  refine Computes.bind (computesBig_mulP _ _ hlam hx1) fun S1 lx1 hS1 hlx1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx1
    (evalsBig_constDigits y3Bias 16) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono (hS1.trans hS2)) (hx3.mono (hS1.trans hS2)))
    fun S3 lx3 hS3 hlx3 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlx3
    (hy1.mono (hS1.trans (hS2.trans hS3))) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos))
    fun S4 rhs hS4 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono (hS3.trans hS4)) hrhs (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  exact Computes.pure ((evalsV_pairBitsOut hqr.2 hqr.1).congr fun env => by
    simp only [montY3SubValue, montY3SubRaw])

def montY3SubIR (lam x1 x3 y1 : Word 254) : Witgen.WitgenIR K 509 :=
  sealIR (montY3SubProgram lam x1 x3 y1)

theorem isIR_montY3SubIR (lam x1 x3 y1 : Word 254) :
    Challenge.WitgenIR.IsIR (montY3SubIR lam x1 x3 y1) := isIR_sealIR _

theorem eval_montY3SubIR (lam x1 x3 y1 : Word 254) (env : ProverEnvironment K) :
    (montY3SubIR lam x1 x3 y1).eval env = montY3SubValue lam x1 x3 y1 env := by
  rw [montY3SubIR, sealIR_eq]
  exact (computesV_montY3SubProgram lam x1 x3 y1).toIR env

theorem eval_montY3SubIR_congr (lam x1 x3 y1 : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), x3[i].eval env.toEnvironment = x3[i].eval env'.toEnvironment)
    (h4 : ∀ i (hi : i < 254), y1[i].eval env.toEnvironment = y1[i].eval env'.toEnvironment) :
    (montY3SubIR lam x1 x3 y1).eval env = (montY3SubIR lam x1 x3 y1).eval env' := by
  rw [eval_montY3SubIR, eval_montY3SubIR]
  simp only [montY3SubValue, wordVal_congr lam h1, wordVal_congr x1 h2,
    wordVal_congr x3 h3, wordVal_congr y1 h4]

/-! ## 3. `montDblLamIR`: `(lam, klam)` for RNS Doubling -/

def montDblLamProgram (u v : Word 254) (outInf : Wire) : M K (VExpr K 511) := do
  let uD := wordDigits u
  let vD := wordDigits v
  let u2 ← mulP uD uD
  let u2x3 ← mulP (constDigits 3 8) u2
  let t2Au ← mulP (constDigits (2 * montANat) 8) uD
  let num0 ← addP u2x3 t2Au (uc 0)
  let numFull ← addP num0 (constDigits 1 8) (uc 0)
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
  return pairBitsOut511 lamD qr.1

def montDblLamRaw (vu vv : ℕ) (vinf : ℕ) : ℕ × ℕ :=
  let uD := ofNat vu 8
  let vD := ofNat vv 8
  let u2 := WitgenNat.mul uD uD
  let u2x3 := WitgenNat.mul (ofNat 3 8) u2
  let t2Au := WitgenNat.mul (ofNat (2 * montANat) 8) uD
  let num0 := addc u2x3 t2Au 0
  let num16 := (addc num0 (ofNat 1 8) 0).take 16
  let numModQ := (divmod (ofNat q 8) num16 16 9 512).2.take 8
  let twoV := addc vD vD 0
  let denFull := if vinf = 0 then twoV else padNat (ofNat 1 8) 1
  let denModQ := (divmod (ofNat q 8) denFull 16 9 512).2.take 8
  let lamD := digitsOfLimbs (quotientLimbs (limbsOfDigits numModQ) (limbsOfDigits denModQ))
  let prod := WitgenNat.mul lamD denFull
  let lhs := addc prod (ofNat dblBiasQ 16) 0
  let diff := subb lhs num16 0
  (lval lamD, lval (divmod (ofNat q 8) diff 16 9 512).1)

def montDblLamValue (u v : Word 254) (outInf : Wire) (env : ProverEnvironment K) : Vector K 511 :=
  let p := montDblLamRaw (wordVal env.toEnvironment u) (wordVal env.toEnvironment v)
    (outInf.eval env.toEnvironment).val
  pairBitsVec511 p.1 p.2

private theorem numFull_lt_2_512 {vu : ℕ} (hu : vu < q) :
    3 * (vu * vu) + 2 * montANat * vu + 1 < 2 ^ 512 := by
  have h1 : vu < 2 ^ 254 := lt_trans hu q_lt_2_254
  have hsq : vu * vu < 2 ^ 508 := by
    calc vu * vu < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h1
      _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
  have hA : 2 * montANat * vu < 2 ^ 274 := by
    have : 2 * montANat < 2 ^ 20 := by decide
    calc 2 * montANat * vu < 2 ^ 20 * 2 ^ 254 := Nat.mul_lt_mul'' this h1
      _ = 2 ^ (20 + 254) := (pow_add 2 20 254).symm
  have h274 : 2 ^ 274 + 1 ≤ 2 ^ 508 := by
    have h2 : 2 ^ 274 < 2 ^ 508 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    omega
  have h4 : 4 * 2 ^ 508 ≤ 2 ^ 512 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

private theorem numFull_lt_dblBiasQ {vu : ℕ} (hu : vu < q) :
    3 * (vu * vu) + 2 * montANat * vu + 1 < dblBiasQ := by
  unfold dblBiasQ dblBiasK
  have h1 : 3 * (vu * vu) < 3 * (q * q) := by nlinarith
  have h2 : 2 * montANat * vu < 2 * montANat * q := by
    exact Nat.mul_lt_mul_of_pos_left hu (by decide : 0 < 2 * montANat)
  have h3 : 1 ≤ q := q_pos
  nlinarith

private theorem dbl_lhs_lt_2_512 {vlam vden : ℕ} (hlam : vlam < q) (hden : vden < 2 * q) :
    vlam * vden + dblBiasQ < 2 ^ 512 := by
  have h1 : vlam < 2 ^ 254 := lt_trans hlam q_lt_2_254
  have h2 : vden < 2 * 2 ^ 254 := lt_trans hden (by linarith [q_lt_2_254])
  have hmul : vlam * vden < 2 * 2 ^ 508 := by
    calc vlam * vden < 2 ^ 254 * (2 * 2 ^ 254) := Nat.mul_lt_mul'' h1 h2
      _ = 2 * (2 ^ 254 * 2 ^ 254) := by ring
      _ = 2 * 2 ^ (254 + 254) := by rw [← pow_add]
  have hbias := dblBiasQ_lt_4_508
  have h512 : 2 * 2 ^ 508 + 4 * 2 ^ 508 ≤ 2 ^ 512 := by
    have h8 : 8 * 2 ^ 508 = 2 ^ 511 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
    have hle : 2 ^ 511 ≤ 2 ^ 512 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    omega
  omega

private theorem dbl_lhs_lt_q_2_256 {vlam vden : ℕ} (hlam : vlam < q) (hden : vden < 2 * q) :
    vlam * vden + dblBiasQ < 2 ^ 256 * q := by
  have hqpos : 0 < q := q_pos
  have h2q : 0 < 2 * q := by omega
  have h1 : vlam * vden < q * (2 * q) := by
    calc vlam * vden ≤ vlam * (2 * q) := Nat.mul_le_mul_left _ (le_of_lt hden)
      _ < q * (2 * q) := Nat.mul_lt_mul_of_pos_right hlam h2q
  have hK := two_q_add_dblBiasK_le_256
  unfold dblBiasQ
  calc vlam * vden + q * dblBiasK
      < q * (2 * q) + q * dblBiasK := Nat.add_lt_add_right h1 _
    _ = q * (2 * q + dblBiasK) := by ring
    _ < q * 2 ^ 256 := Nat.mul_lt_mul_of_pos_left (by omega) hqpos
    _ = 2 ^ 256 * q := by ring

private theorem min_8_9 : min 8 9 = 8 := rfl

theorem montDblLamRaw_spec {vu vv vinf : ℕ}
    (hu : vu < q) (hv : vv < q) (hden_ne : vinf = 0 → vv ≠ 0) :
    let (vlam, vk) := montDblLamRaw vu vv vinf
    let denVal := if vinf = 0 then 2 * vv else 1
    vlam < q ∧ vk < 2 ^ 256 ∧
      vlam * denVal + dblBiasQ = vk * q + (3 * (vu * vu) + 2 * montANat * vu + 1) := by
  dsimp only [montDblLamRaw]
  set uD := ofNat vu 8
  set vD := ofNat vv 8
  set u2 := WitgenNat.mul uD uD
  set u2x3 := WitgenNat.mul (ofNat 3 8) u2
  set t2Au := WitgenNat.mul (ofNat (2 * montANat) 8) uD
  set num0 := addc u2x3 t2Au 0
  set numFull := addc num0 (ofNat 1 8) 0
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
  have hu8 := ofNat_spec (lt_trans hu q_lt_base8)
  have hv8 := ofNat_spec (lt_trans hv q_lt_base8)
  have h38 := ofNat_spec three_lt_base8
  have h2A8 := ofNat_spec twoA_lt_base8
  have h18 := ofNat_spec one_lt_base8
  have hq8 := ofNat_spec q_lt_base8
  have hbias16 := ofNat_spec dblBiasQ_lt_base16
  have hu2B : Bounded u2 := bounded_mul _ _ hu8.1 hu8.1
  have hu2Val : lval u2 = vu * vu := by rw [lval_mul, hu8.2.2]
  have hu2x3B : Bounded u2x3 := bounded_mul _ _ h38.1 hu2B
  have hu2x3Val : lval u2x3 = 3 * (vu * vu) := by rw [lval_mul, h38.2.2, hu2Val]
  have ht2AuB : Bounded t2Au := bounded_mul _ _ h2A8.1 hu8.1
  have ht2AuVal : lval t2Au = 2 * montANat * vu := by rw [lval_mul, h2A8.2.2, hu8.2.2]
  have hnum0B : Bounded num0 := bounded_addc _ _ 0 hu2x3B ht2AuB bpos
  have hnum0Val : lval num0 = 3 * (vu * vu) + 2 * montANat * vu := by
    rw [lval_addc, hu2x3Val, ht2AuVal, add_zero]
  have hnumFullB : Bounded numFull := bounded_addc _ _ 0 hnum0B h18.1 bpos
  have hnumFullVal : lval numFull = 3 * (vu * vu) + 2 * montANat * vu + 1 := by
    rw [lval_addc, hnum0Val, h18.2.2, add_zero]
  have hnum16B : Bounded num16 := bounded_take hnumFullB 16
  have hnum16Val : lval num16 = 3 * (vu * vu) + 2 * montANat * vu + 1 := by
    rw [← hnumFullVal]
    exact lval_take_of_lt 16 numFull hnumFullB
      (lt_of_lt_of_le (by rw [hnumFullVal]; exact numFull_lt_2_512 hu) pow512_le_base16)
  have hnumDM := divmod_spec (ofNat q 8) num16 512 16 9 hq8.1 hnum16B
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num)
    (by rw [hnum16Val]; exact numFull_lt_2_512 hu) pow512_le_base16
  have hnumModB : Bounded numModQ := bounded_take hnumDM.2.1 8
  have hnumModLen : numModQ.length = 8 := by
    show (numDM.2.take 8).length = 8
    rw [List.length_take, hnumDM.2.2.2.1]; rfl
  have hnumModVal : lval numModQ = lval num16 % q := by
    have hlt : lval numDM.2 < base ^ 8 := by
      rw [hnumDM.2.2.2.2.2, hq8.2.2]
      exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8
    rw [lval_take_of_lt 8 numDM.2 hnumDM.2.1 hlt, hnumDM.2.2.2.2.2, hq8.2.2]
  have hdenFullB : Bounded denFull := by
    dsimp only [denFull]; split_ifs
    · exact bounded_addc _ _ 0 hv8.1 hv8.1 bpos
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
    · have : 1 < q := by decide
      omega
  have hdenFullLt : lval denFull < 2 ^ 512 := by
    rw [hdenFullVal]
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have h255 := two_mul_254_lt_512
    omega
  have hdenDM := divmod_spec (ofNat q 8) denFull 512 16 9 hq8.1 hdenFullB
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdenFullLt pow512_le_base16
  have hdenModB : Bounded denModQ := bounded_take hdenDM.2.1 8
  have hdenModLen : denModQ.length = 8 := by
    show (denDM.2.take 8).length = 8
    rw [List.length_take, hdenDM.2.2.2.1]; rfl
  have hdenModVal : lval denModQ = denVal % q := by
    have hlt : lval denDM.2 < base ^ 8 := by
      rw [hdenDM.2.2.2.2.2, hq8.2.2]
      exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8
    rw [lval_take_of_lt 8 denDM.2 hdenDM.2.1 hlt, hdenDM.2.2.2.2.2, hq8.2.2, hdenFullVal]
  have hnL := limbsOfDigits_spec hnumModB hnumModLen
  have hdL := limbsOfDigits_spec hdenModB hdenModLen
  have hqSpec := quotientLimbs_spec _ _ hnL.1 hdL.1
  have hlamB : Bounded lamD := bounded_digitsOfLimbs hqSpec.1
  have hlamVal : lval lamD = lamL.toNat := lval_digitsOfLimbs lamL
  have hlamEq : lamL.toNat = ((lval num16 : F q) * (denVal : F q)⁻¹).val := by
    rw [hqSpec.2, hnL.2, hdL.2, hnumModVal, hdenModVal]
    simp [ZMod.natCast_mod]
  have hlamLt : lamL.toNat < q := by rw [hlamEq]; exact ZMod.val_lt _
  have hdenF_ne : (denVal : F q) ≠ 0 := by
    dsimp only [denVal]; split_ifs with h0
    · have hvne := hden_ne h0
      have h2ne : (2 : F q) ≠ 0 := by decide
      have hvF : (vv : F q) ≠ 0 := by
        intro hz
        have := congrArg ZMod.val hz
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv, ZMod.val_zero] at this
        exact hvne this
      push_cast; exact mul_ne_zero h2ne hvF
    · simp
  have hlamMod : (lamL.toNat : F q) * (denVal : F q) = (lval num16 : F q) := by
    rw [hlamEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdenF_ne, mul_one]
  have hprodB : Bounded prod := bounded_mul _ _ hlamB hdenFullB
  have hprodVal : lval prod = lamL.toNat * denVal := by rw [lval_mul, hlamVal, hdenFullVal]
  have hlhsB : Bounded lhs := bounded_addc _ _ 0 hprodB hbias16.1 bpos
  have hlhsVal : lval lhs = lamL.toNat * denVal + dblBiasQ := by
    rw [lval_addc, hprodVal, hbias16.2.2, add_zero]
  have hge : lval num16 ≤ lval lhs := by
    rw [hnum16Val, hlhsVal]
    exact le_of_lt (lt_of_lt_of_le (numFull_lt_dblBiasQ hu) (Nat.le_add_left _ _))
  have hlen : num16.length ≤ lhs.length := by
    have hnelam : lamD ≠ [] := by simp [lamD, digitsOfLimbs]
    have hlamLen : lamD.length = 8 := by simp [lamD, digitsOfLimbs]
    have hlhsLen : lhs.length = 26 := by
      rw [length_addc, length_mul_eq _ _ hnelam, hlamLen, hdenFullLen, hbias16.2.1]
      rfl
    have hnum16Len : num16.length ≤ 16 := List.length_take_le 16 numFull
    omega
  have hdiff := subb_exact hlhsB hnum16B hge hlen
  rw [hlhsVal] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (dbl_lhs_lt_2_512 hlamLt hdenValLt)
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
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
      rw [dblBiasQ_cast_zero, add_zero] at hc
      linear_combination hc + hlamMod
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact hval
  refine ⟨by rw [hlamVal]; exact hlamLt, ?_, ?_⟩
  · rw [hquotVal]
    rw [Nat.div_lt_iff_lt_mul q_pos]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (dbl_lhs_lt_q_2_256 hlamLt hdenValLt)
  · rw [hlamVal, hquotVal, ← hnum16Val]
    have hle : lval num16 ≤ lamL.toNat * denVal + dblBiasQ := by rw [← hlhsVal]; exact hge
    have hdiv := Nat.div_add_mod (lamL.toNat * denVal + dblBiasQ - lval num16) q
    rw [hremZero, add_zero, Nat.mul_comm q _] at hdiv
    omega

private theorem divmod_rem_take8_len {xs : List ℕ} (hB : Bounded xs) (hlt : lval xs < 2 ^ 512) :
    ((divmod (ofNat q 8) xs 16 9 512).2.take 8).length = 8 := by
  have hdm := divmod_spec (ofNat q 8) xs 512 16 9 (bounded_ofNat q 8) hB
    (by rw [lval_ofNat_of_lt q_lt_base8]; exact q_pos)
    (by rw [length_ofNat]; norm_num) hlt pow512_le_base16
  rw [List.length_take, hdm.2.2.2.1]; rfl

private theorem divmod_rem_take8_len_of_len {xs : List ℕ} (hB : Bounded xs) (hle : xs.length ≤ 16) :
    ((divmod (ofNat q 8) xs 16 9 512).2.take 8).length = 8 := by
  have hlt := lval_lt_pow_base hB
  have hbp : base ^ 16 = 2 ^ 512 := by rw [base_pow]; simp [W]
  exact divmod_rem_take8_len hB (lt_of_lt_of_le hlt (hbp ▸ Nat.pow_le_pow_right bpos hle))

theorem computesV_montDblLamProgram (u v : Word 254) (outInf : Wire) :
    ComputesV #[] (montDblLamProgram u v outInf) (montDblLamValue u v outInf) := by
  unfold montDblLamProgram
  have hu := evalsBig_wordDigits (S := #[]) u
  have hv := evalsBig_wordDigits (S := #[]) v
  refine Computes.bind (computesBig_mulP _ _ hu hu) fun S1 u2 hS1 hu2 => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 3 8) hu2) fun S2 u2x3 hS2 hu2x3 => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits (2 * montANat) 8)
    (hu.mono (hS1.trans hS2))) fun S3 t2Au hS3 ht2Au => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hu2x3.mono hS3) ht2Au
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S4 num0 hS4 hnum0 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hnum0 (evalsBig_constDigits 1 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S5 numFull hS5 hnumFull => ?_
  have hnum16 := evalsBig_take hnumFull 16
  refine Computes.bind (computesPair_divmodP qDigits (numFull.take 16) 16 9 512
    (evalsBig_constDigits q 8) hnum16) fun S6 numQR hS6 hnumQR => ?_
  have hnumModQ := evalsBig_take hnumQR.2 8
  have hS16 := hS1.trans (hS2.trans (hS3.trans (hS4.trans (hS5.trans hS6))))
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hv.mono hS16) (hv.mono hS16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S7 twoV hS7 htwoV => ?_
  have htwoV_len : twoV.length = 9 := by
    have h1 := htwoV.length_eq dummyEnv
    rw [length_addc, length_ofNat] at h1
    omega
  refine Computes.bind (computesBig_selectP (padDigits (constDigits 1 8) 1) (wireU outInf) twoV
    (evalsBig_padDigits (evalsBig_constDigits 1 8) 1) htwoV (evalsU_wireU outInf)
    (by simp [padDigits, constDigits, htwoV_len])) fun S8 denFull hS8 hdenFull => ?_
  refine Computes.bind (computesPair_divmodP qDigits denFull 16 9 512
    (evalsBig_constDigits q 8) hdenFull) fun S9 denQR hS9 hdenQR => ?_
  have hdenModQ := evalsBig_take hdenQR.2 8
  have hnumModQ_len : (numQR.2.take 8).length = 8 := by
    have h1 := hnumModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len (hnum16.bounded dummyEnv) (List.length_take_le 16 _)
  have hdenModQ_len : (denQR.2.take 8).length = 8 := by
    have h1 := hdenModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len (hdenFull.bounded dummyEnv) (by
      split_ifs <;> simp [length_addc, padNat, length_ofNat])
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList (hnumModQ.mono (hS7.trans (hS8.trans hS9))) hnumModQ_len)
    (evalsL8_ofList hdenModQ hdenModQ_len)) fun S10 lamL hS10 hlamL => ?_
  have hlamBig := evalsBig_toList hlamL fun env =>
    quotientLimbs_bounded_ofLen
      ((hnumModQ.mono (hS7.trans (hS8.trans hS9))).bounded env)
      (hdenModQ.bounded env)
      (by rw [(hnumModQ.mono (hS7.trans (hS8.trans hS9))).length_eq env]; exact hnumModQ_len)
      (by rw [hdenModQ.length_eq env]; exact hdenModQ_len)
  refine Computes.bind (computesBig_mulP _ _ hlamBig (hdenFull.mono (hS9.trans hS10)))
    fun S11 prod hS11 hprod => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hprod (evalsBig_constDigits dblBiasQ 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S12 lhs hS12 hlhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hlhs
    (hnum16.mono (hS6.trans (hS7.trans (hS8.trans (hS9.trans (hS10.trans (hS11.trans hS12)))))))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S13 diffB hS13 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S14 qr hS14 hqr => ?_
  exact Computes.pure ((evalsV_pairBitsOut511
    (hlamBig.mono (hS11.trans (hS12.trans (hS13.trans hS14)))) hqr.1).congr fun env => by
    simp only [montDblLamValue, montDblLamRaw])

def montDblLamIR (u v : Word 254) (outInf : Wire) : Witgen.WitgenIR K 511 :=
  sealIR (montDblLamProgram u v outInf)

theorem isIR_montDblLamIR (u v : Word 254) (outInf : Wire) :
    Challenge.WitgenIR.IsIR (montDblLamIR u v outInf) := isIR_sealIR _

theorem eval_montDblLamIR (u v : Word 254) (outInf : Wire) (env : ProverEnvironment K) :
    (montDblLamIR u v outInf).eval env = montDblLamValue u v outInf env := by
  rw [montDblLamIR, sealIR_eq]
  exact (computesV_montDblLamProgram u v outInf).toIR env

theorem eval_montDblLamIR_congr (u v : Word 254) (outInf : Wire) {env env' : ProverEnvironment K}
    (hu : ∀ i (hi : i < 254), u[i].eval env.toEnvironment = u[i].eval env'.toEnvironment)
    (hv : ∀ i (hi : i < 254), v[i].eval env.toEnvironment = v[i].eval env'.toEnvironment)
    (hinf : outInf.eval env.toEnvironment = outInf.eval env'.toEnvironment) :
    (montDblLamIR u v outInf).eval env = (montDblLamIR u v outInf).eval env' := by
  rw [eval_montDblLamIR, eval_montDblLamIR]
  simp only [montDblLamValue, wordVal_congr u hu, wordVal_congr v hv, hinf]

/-! ## 4. `montAddLamIR`: `(lam, klam)` for Unified RNS Addition/Doubling -/

def montAddLamProgram (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) : M K (VExpr K 511) := do
  let u1D := wordDigits u1
  let v1D := wordDigits v1
  let u2D := wordDigits u2
  let v2D := wordDigits v2
  let u1Sq ← mulP u1D u1D
  let u1Sq3 ← mulP (constDigits 3 8) u1Sq
  let t2Au1 ← mulP (constDigits (2 * montANat) 8) u1D
  let dNum0 ← addP u1Sq3 t2Au1 (uc 0)
  let dNumFull ← addP dNum0 (constDigits 1 8) (uc 0)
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
  return pairBitsOut511 lamD qr.1

def montAddLamRaw (vu1 vv1 vu2 vv2 visDbl vskipDiv : ℕ) : ℕ × ℕ :=
  let u1D := ofNat vu1 8
  let v1D := ofNat vv1 8
  let u2D := ofNat vu2 8
  let v2D := ofNat vv2 8
  let dNum16 := (addc (addc (WitgenNat.mul (ofNat 3 8) (WitgenNat.mul u1D u1D))
    (WitgenNat.mul (ofNat (2 * montANat) 8) u1D) 0) (ofNat 1 8) 0).take 16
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

def montAddLamValue (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire)
    (env : ProverEnvironment K) : Vector K 511 :=
  let p := montAddLamRaw (wordVal env.toEnvironment u1) (wordVal env.toEnvironment v1)
    (wordVal env.toEnvironment u2) (wordVal env.toEnvironment v2)
    (isDbl.eval env.toEnvironment).val (skipDiv.eval env.toEnvironment).val
  pairBitsVec511 p.1 p.2

private theorem nat_sub_add_q_cast {a b : ℕ} (hb : b < q) :
    ((a + q - b : ℕ) : F q) = (a : F q) - (b : F q) := by
  have hsub : a + q - b + b = a + q := Nat.sub_add_cancel (by omega)
  have hc := congrArg (Nat.cast : ℕ → F q) hsub
  rw [Nat.cast_add, Nat.cast_add, q_cast_zero_F, add_zero] at hc
  linear_combination hc

private theorem lam_u_add_v_lt_dblBiasQ {a b c : ℕ} (ha : a < q) (hb : b < q) (hc : c < q) :
    a * b + c < dblBiasQ := by
  unfold dblBiasQ dblBiasK
  nlinarith [q_pos]

private theorem add_lhs_lt_q_2_257 {dp nn : ℕ} (hdp : dp < 2 * q * q) (hnn : nn < q) :
    dp + nn + dblBiasQ < 2 ^ 257 * q := by
  have hq254 : q < 2 ^ 254 := q_lt_2_254
  have hK := two_254_add_dblBiasK_le_257
  unfold dblBiasQ
  nlinarith

attribute [local irreducible] dblBiasK dblBiasQ

theorem montAddLamRaw_spec {vu1 vv1 vu2 vv2 visDbl vskipDiv : ℕ}
    (hu1 : vu1 < q) (hv1 : vv1 < q) (hu2 : vu2 < q) (hv2 : vv2 < q)
    (hden_ne : vskipDiv = 0 →
      (if visDbl = 0 then ((vu2 : F q) - (vu1 : F q)) else 2 * (vv1 : F q)) ≠ 0) :
    let (vlam, vk) := montAddLamRaw vu1 vv1 vu2 vv2 visDbl vskipDiv
    let numZ : ℤ := if visDbl = 0 then (vv2 : ℤ) - (vv1 : ℤ)
      else 3 * ((vu1 : ℤ) * (vu1 : ℤ)) + 2 * (montANat : ℤ) * (vu1 : ℤ) + 1
    let denZ : ℤ := if vskipDiv = 0 then
      (if visDbl = 0 then (vu2 : ℤ) - (vu1 : ℤ) else 2 * (vv1 : ℤ)) else 1
    vlam < q ∧ vk < 2 ^ 257 ∧
      (vlam : ℤ) * denZ - numZ - (q : ℤ) * (vk : ℤ) + (dblBiasQ : ℤ) = 0 := by
  dsimp only [montAddLamRaw]
  set u1D := ofNat vu1 8
  set v1D := ofNat vv1 8
  set u2D := ofNat vu2 8
  set v2D := ofNat vv2 8
  set dNumFull := addc (addc (WitgenNat.mul (ofNat 3 8) (WitgenNat.mul u1D u1D))
    (WitgenNat.mul (ofNat (2 * montANat) 8) u1D) 0) (ofNat 1 8) 0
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
  set lhs := addc (addc lhsDenPos lhsNumNeg 0) (ofNat dblBiasQ 16) 0
  set lamU1 := (WitgenNat.mul lamD u1D).take 16
  set rhsDen1 := if visDbl = 0 then lamU1 else ofNat 0 16
  set rhsDenNeg := if vskipDiv = 0 then rhsDen1 else ofNat 0 16
  set rhsNumPos := if visDbl = 0 then padNat v2D 8 else dNum16
  set rhs := addc rhsDenNeg rhsNumPos 0
  set diff := subb lhs rhs 0
  have hu1_8 := ofNat_spec (lt_trans hu1 q_lt_base8)
  have hv1_8 := ofNat_spec (lt_trans hv1 q_lt_base8)
  have hu2_8 := ofNat_spec (lt_trans hu2 q_lt_base8)
  have hv2_8 := ofNat_spec (lt_trans hv2 q_lt_base8)
  have h3_8 := ofNat_spec three_lt_base8
  have h2A_8 := ofNat_spec twoA_lt_base8
  have h1_8 := ofNat_spec one_lt_base8
  have h0_8 := ofNat_spec zero_lt_base8
  have h0_16 := ofNat_spec (lt_trans zero_lt_base8 (Nat.pow_lt_pow_right (by simp [base, W]) (by decide : 8 < 16)))
  have hq_8 := ofNat_spec q_lt_base8
  have hbias16 := ofNat_spec dblBiasQ_lt_base16
  -- dNum16
  have hdNumFullB : Bounded dNumFull :=
    bounded_addc _ _ 0 (bounded_addc _ _ 0 (bounded_mul _ _ h3_8.1 (bounded_mul _ _ hu1_8.1 hu1_8.1))
      (bounded_mul _ _ h2A_8.1 hu1_8.1) bpos) h1_8.1 bpos
  have hdNumFullVal : lval dNumFull = 3 * (vu1 * vu1) + 2 * montANat * vu1 + 1 := by
    simp only [dNumFull, u1D, lval_addc, lval_mul, h3_8.2.2, hu1_8.2.2, h2A_8.2.2, h1_8.2.2, add_zero]
  have hdNum16B : Bounded dNum16 := bounded_take hdNumFullB 16
  have hdNum16Val : lval dNum16 = 3 * (vu1 * vu1) + 2 * montANat * vu1 + 1 := by
    rw [← hdNumFullVal]
    exact lval_take_of_lt 16 dNumFull hdNumFullB
      (lt_of_lt_of_le (by rw [hdNumFullVal]; exact numFull_lt_2_512 hu1) pow512_le_base16)
  -- aNum16
  have hv2qB : Bounded v2q := bounded_addc _ _ 0 hv2_8.1 hq_8.1 bpos
  have hv2qVal : lval v2q = vv2 + q := by rw [lval_addc, hv2_8.2.2, hq_8.2.2, add_zero]
  have haNumSub := subb_exact hv2qB hv1_8.1 (by rw [hv2qVal, hv1_8.2.2]; omega)
    (by rw [length_addc, hv2_8.2.1, hq_8.2.1, hv1_8.2.1]; omega)
  rw [hv2qVal, hv1_8.2.2] at haNumSub
  have haNum16B : Bounded aNum16 := bounded_padNat haNumSub.1 7
  have haNum16Val : lval aNum16 = vv2 + q - vv1 := by
    show lval (padNat aNumSub 7) = vv2 + q - vv1
    rw [padNat, lval_append_replicate_zero, haNumSub.2]
  -- numForQ
  have hnumForQB : Bounded numForQ := by dsimp only [numForQ]; split_ifs <;> assumption
  have hnumForQLt : lval numForQ < 2 ^ 512 := by
    dsimp only [numForQ]; split_ifs
    · rw [haNum16Val]
      have hq254 : q < 2 ^ 254 := q_lt_2_254
      have h255 := two_mul_254_lt_512
      omega
    · rw [hdNum16Val]; exact numFull_lt_2_512 hu1
  have hnumDM := divmod_spec (ofNat q 8) numForQ 512 16 9 hq_8.1 hnumForQB
    (by rw [hq_8.2.2]; exact q_pos) (by rw [hq_8.2.1]; norm_num) hnumForQLt pow512_le_base16
  have hnumModB : Bounded numModQ := bounded_take hnumDM.2.1 8
  have hnumModLen : numModQ.length = 8 := by
    show (numDM.2.take 8).length = 8
    rw [List.length_take, hnumDM.2.2.2.1]; rfl
  have hnumModVal : lval numModQ = lval numForQ % q := by
    have hlt : lval numDM.2 < base ^ 8 := by
      rw [hnumDM.2.2.2.2.2, hq_8.2.2]
      exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8
    rw [lval_take_of_lt 8 numDM.2 hnumDM.2.1 hlt, hnumDM.2.2.2.2.2, hq_8.2.2]
  -- denForQ
  have hdDenB : Bounded dDen := bounded_addc _ _ 0 hv1_8.1 hv1_8.1 bpos
  have hdDenVal : lval dDen = 2 * vv1 := by rw [lval_addc, hv1_8.2.2]; omega
  have hu2qB : Bounded u2q := bounded_addc _ _ 0 hu2_8.1 hq_8.1 bpos
  have hu2qVal : lval u2q = vu2 + q := by rw [lval_addc, hu2_8.2.2, hq_8.2.2, add_zero]
  have haDen := subb_exact hu2qB hu1_8.1 (by rw [hu2qVal, hu1_8.2.2]; omega)
    (by rw [length_addc, hu2_8.2.1, hq_8.2.1, hu1_8.2.1]; omega)
  rw [hu2qVal, hu1_8.2.2] at haDen
  have hdenForQB : Bounded denForQ := by
    dsimp only [denForQ, denPre]; split_ifs
    · exact haDen.1
    · exact hdDenB
    · exact bounded_padNat h1_8.1 1
  have hdenForQVal : lval denForQ =
      if vskipDiv = 0 then (if visDbl = 0 then vu2 + q - vu1 else 2 * vv1) else 1 := by
    dsimp only [denForQ, denPre]; split_ifs
    · exact haDen.2
    · exact hdDenVal
    · rw [padNat, lval_append_replicate_zero, h1_8.2.2]
  have hdenForQLt : lval denForQ < 2 ^ 512 := by
    rw [hdenForQVal]
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have h255 := two_mul_254_lt_512
    split_ifs <;> omega
  have hdenDM := divmod_spec (ofNat q 8) denForQ 512 16 9 hq_8.1 hdenForQB
    (by rw [hq_8.2.2]; exact q_pos) (by rw [hq_8.2.1]; norm_num) hdenForQLt pow512_le_base16
  have hdenModB : Bounded denModQ := bounded_take hdenDM.2.1 8
  have hdenModLen : denModQ.length = 8 := by
    show (denDM.2.take 8).length = 8
    rw [List.length_take, hdenDM.2.2.2.1]; rfl
  have hdenModVal : lval denModQ = lval denForQ % q := by
    have hlt : lval denDM.2 < base ^ 8 := by
      rw [hdenDM.2.2.2.2.2, hq_8.2.2]
      exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8
    rw [lval_take_of_lt 8 denDM.2 hdenDM.2.1 hlt, hdenDM.2.2.2.2.2, hq_8.2.2]
  -- quotientP
  have hnL := limbsOfDigits_spec hnumModB hnumModLen
  have hdL := limbsOfDigits_spec hdenModB hdenModLen
  have hqSpec := quotientLimbs_spec _ _ hnL.1 hdL.1
  have hlamB : Bounded lamD := bounded_digitsOfLimbs hqSpec.1
  have hlamVal : lval lamD = lamL.toNat := lval_digitsOfLimbs lamL
  have hlamEq : lamL.toNat = ((lval numForQ : F q) * (lval denForQ : F q)⁻¹).val := by
    rw [hqSpec.2, hnL.2, hdL.2, hnumModVal, hdenModVal]
    simp [ZMod.natCast_mod]
  have hlamLt : lamL.toNat < q := by rw [hlamEq]; exact ZMod.val_lt _
  -- Casts of numForQ and denForQ in F q
  set numZ : ℤ := if visDbl = 0 then (vv2 : ℤ) - (vv1 : ℤ)
    else 3 * ((vu1 : ℤ) * (vu1 : ℤ)) + 2 * (montANat : ℤ) * (vu1 : ℤ) + 1
  set denZ : ℤ := if vskipDiv = 0 then
    (if visDbl = 0 then (vu2 : ℤ) - (vu1 : ℤ) else 2 * (vv1 : ℤ)) else 1
  have hdenForQ_F : (lval denForQ : F q) = (denZ : F q) := by
    rw [hdenForQVal]; dsimp only [denZ]
    split_ifs with hs hd
    · rw [nat_sub_add_q_cast hu1]; push_cast; rfl
    · push_cast; rfl
    · push_cast; rfl
  have hnumForQ_F : (lval numForQ : F q) = (numZ : F q) := by
    dsimp only [numForQ, numZ]
    split_ifs with hd
    · rw [haNum16Val, nat_sub_add_q_cast hv1]; push_cast; rfl
    · rw [hdNum16Val]; push_cast; rfl
  have hdenF_ne : (lval denForQ : F q) ≠ 0 := by
    rw [hdenForQ_F]; dsimp only [denZ]
    split_ifs with hs hd
    · simpa [hd] using hden_ne hs
    · simpa [hd] using hden_ne hs
    · simp
  have hlamMod_F : (lamL.toNat : F q) * (denZ : F q) = (numZ : F q) := by
    rw [← hdenForQ_F, ← hnumForQ_F, hlamEq, ZMod.natCast_zmod_val, mul_assoc,
      inv_mul_cancel₀ hdenF_ne, mul_one]
  -- Now lhs and rhs
  have hlamTwoV_lt : lamL.toNat * (2 * vv1) < base ^ 16 := by
    have h1 : lamL.toNat < 2 ^ 254 := lt_trans hlamLt q_lt_2_254
    have h2 : 2 * vv1 < 2 * 2 ^ 254 := by linarith [q_lt_2_254]
    have h3 : lamL.toNat * (2 * vv1) < 2 ^ 512 := by
      calc lamL.toNat * (2 * vv1) < 2 ^ 254 * (2 * 2 ^ 254) := Nat.mul_lt_mul'' h1 h2
        _ = 2 * (2 ^ 254 * 2 ^ 254) := by ring
        _ = 2 * 2 ^ (254 + 254) := by rw [← pow_add]
        _ = 2 ^ 509 := (pow_succ' 2 508).symm
        _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    exact lt_of_lt_of_le h3 pow512_le_base16
  have hlamU2_lt : lamL.toNat * vu2 < base ^ 16 := by
    have h1 : lamL.toNat < 2 ^ 254 := lt_trans hlamLt q_lt_2_254
    have h2 : vu2 < 2 ^ 254 := lt_trans hu2 q_lt_2_254
    have h3 : lamL.toNat * vu2 < 2 ^ 512 := by
      calc lamL.toNat * vu2 < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
        _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    exact lt_of_lt_of_le h3 pow512_le_base16
  have hlamU1_lt : lamL.toNat * vu1 < base ^ 16 := by
    have h1 : lamL.toNat < 2 ^ 254 := lt_trans hlamLt q_lt_2_254
    have h2 : vu1 < 2 ^ 254 := lt_trans hu1 q_lt_2_254
    have h3 : lamL.toNat * vu1 < 2 ^ 512 := by
      calc lamL.toNat * vu1 < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
        _ < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    exact lt_of_lt_of_le h3 pow512_le_base16
  have hlamTwoVB : Bounded lamTwoV := bounded_take (bounded_mul _ _ hlamB hdDenB) 16
  have hlamTwoVVal : lval lamTwoV = lamL.toNat * (2 * vv1) := by
    have hval : lval (WitgenNat.mul lamD dDen) = lamL.toNat * (2 * vv1) := by
      rw [lval_mul, hlamVal, hdDenVal]
    rw [← hval]
    exact lval_take_of_lt 16 _ (bounded_mul _ _ hlamB hdDenB) (by rw [hval]; exact hlamTwoV_lt)
  have hlamU2B : Bounded lamU2 := bounded_take (bounded_mul _ _ hlamB hu2_8.1) 16
  have hlamU2Val : lval lamU2 = lamL.toNat * vu2 := by
    have hval : lval (WitgenNat.mul lamD u2D) = lamL.toNat * vu2 := by
      rw [lval_mul, hlamVal, hu2_8.2.2]
    rw [← hval]
    exact lval_take_of_lt 16 _ (bounded_mul _ _ hlamB hu2_8.1) (by rw [hval]; exact hlamU2_lt)
  have hlamU1B : Bounded lamU1 := bounded_take (bounded_mul _ _ hlamB hu1_8.1) 16
  have hlamU1Val : lval lamU1 = lamL.toNat * vu1 := by
    have hval : lval (WitgenNat.mul lamD u1D) = lamL.toNat * vu1 := by
      rw [lval_mul, hlamVal, hu1_8.2.2]
    rw [← hval]
    exact lval_take_of_lt 16 _ (bounded_mul _ _ hlamB hu1_8.1) (by rw [hval]; exact hlamU1_lt)
  have hlhsDenPosB : Bounded lhsDenPos := by
    dsimp only [lhsDenPos, lhsDen1]; split_ifs
    · exact hlamU2B
    · exact hlamTwoVB
    · exact bounded_padNat hlamB 8
  have hlhsNumNegB : Bounded lhsNumNeg := by
    dsimp only [lhsNumNeg]; split_ifs
    · exact hv1_8.1
    · exact h0_8.1
  have hlhsB : Bounded lhs :=
    bounded_addc _ _ 0 (bounded_addc _ _ 0 hlhsDenPosB hlhsNumNegB bpos) hbias16.1 bpos
  have hrhsDenNegB : Bounded rhsDenNeg := by
    dsimp only [rhsDenNeg, rhsDen1]; split_ifs
    · exact hlamU1B
    · exact h0_16.1
    · exact h0_16.1
  have hrhsNumPosB : Bounded rhsNumPos := by
    dsimp only [rhsNumPos]; split_ifs
    · exact bounded_padNat hv2_8.1 8
    · exact hdNum16B
  have hrhsB : Bounded rhs := bounded_addc _ _ 0 hrhsDenNegB hrhsNumPosB bpos
  -- Exact lengths of lhs and rhs
  have hlamLen : lamD.length = 8 := by simp [lamD, digitsOfLimbs]
  have hnelam : lamD ≠ [] := by simp [lamD, digitsOfLimbs]
  have hlhsDenLen : lhsDenPos.length = 16 := by
    dsimp only [lhsDenPos, lhsDen1]; split_ifs
    · rw [List.length_take, length_mul_eq _ _ hnelam, hlamLen, hu2_8.2.1]; simp
    · rw [List.length_take, length_mul_eq _ _ hnelam, hlamLen, length_addc, hv1_8.2.1]; simp
    · simp [padNat, hlamLen]
  have hrhsDenLen : rhsDenNeg.length = 16 := by
    dsimp only [rhsDenNeg, rhsDen1]; split_ifs
    · rw [List.length_take, length_mul_eq _ _ hnelam, hlamLen, hu1_8.2.1]; simp
    · exact h0_16.2.1
    · exact h0_16.2.1
  have hrhsNumLen : rhsNumPos.length ≤ 16 := by
    dsimp only [rhsNumPos]; split_ifs
    · simp [padNat, v2D, hv2_8.2.1]
    · exact List.length_take_le 16 dNumFull
  have hlen : rhs.length ≤ lhs.length := by
    have h2 : lhsNumNeg.length = 8 := by
      dsimp only [lhsNumNeg]; split_ifs
      · exact hv1_8.2.1
      · exact h0_8.2.1
    have h1 : lhs.length = 18 := by
      rw [length_addc, length_addc, hlhsDenLen, h2, hbias16.2.1]; rfl
    have h3 : rhs.length = 17 := by
      rw [length_addc, hrhsDenLen]; omega
    omega
  -- Exact values of lhs and rhs
  have hlhsV : lval lhs = lval lhsDenPos + lval lhsNumNeg + dblBiasQ := by
    simp only [lhs, lval_addc, hbias16.2.2, add_zero]
  have hrhsV : lval rhs = lval rhsDenNeg + lval rhsNumPos := by
    simp only [rhs, lval_addc, add_zero]
  have hlhs_sub_rhs_Z : (lval lhs : ℤ) - (lval rhs : ℤ) =
      (lamL.toNat : ℤ) * denZ - numZ + (dblBiasQ : ℤ) := by
    rw [hlhsV, hrhsV]
    dsimp only [lhsDenPos, lhsDen1, lhsNumNeg, rhsDenNeg, rhsDen1, rhsNumPos, denZ, numZ]
    split_ifs
    · rw [hlamU2Val, hv1_8.2.2, hlamU1Val, padNat, lval_append_replicate_zero, hv2_8.2.2]
      push_cast; ring
    · rw [hlamTwoVVal, h0_8.2.2, h0_16.2.2, hdNum16Val]
      push_cast; ring
    · rw [padNat, lval_append_replicate_zero, hlamVal, hv1_8.2.2, h0_16.2.2,
        padNat, lval_append_replicate_zero, hv2_8.2.2]
      push_cast; ring
    · rw [padNat, lval_append_replicate_zero, hlamVal, h0_8.2.2, h0_16.2.2, hdNum16Val]
      push_cast; ring
  have hrhsLtBias : lval rhs < dblBiasQ := by
    rw [hrhsV]
    dsimp only [rhsDenNeg, rhsDen1, rhsNumPos]
    split_ifs
    · rw [hlamU1Val, padNat, lval_append_replicate_zero, hv2_8.2.2]
      exact lam_u_add_v_lt_dblBiasQ hlamLt hu1 hv2
    · rw [h0_16.2.2, hdNum16Val, zero_add]; exact numFull_lt_dblBiasQ hu1
    · rw [h0_16.2.2, padNat, lval_append_replicate_zero, hv2_8.2.2, zero_add]
      have h0 := lam_u_add_v_lt_dblBiasQ hlamLt hu1 hv2; omega
    · rw [h0_16.2.2, hdNum16Val, zero_add]; exact numFull_lt_dblBiasQ hu1
  have hge : lval rhs ≤ lval lhs := by rw [hlhsV]; omega
  have hdiff := subb_exact hlhsB hrhsB hge hlen
  have hdenPosLt : lval lhsDenPos < 2 * q * q := by
    dsimp only [lhsDenPos, lhsDen1]; split_ifs
    · rw [hlamU2Val]
      have hqq : lamL.toNat * vu2 < q * q := Nat.mul_lt_mul'' hlamLt hu2
      calc lamL.toNat * vu2 < q * q := hqq
        _ ≤ 2 * q * q := by
          have : 1 * (q * q) ≤ 2 * (q * q) := Nat.mul_le_mul_right (q * q) (by decide)
          linarith
    · rw [hlamTwoVVal]
      have h2v : 2 * vv1 < 2 * q := Nat.mul_lt_mul_of_pos_left hv1 (by decide)
      calc lamL.toNat * (2 * vv1) < q * (2 * q) := Nat.mul_lt_mul'' hlamLt h2v
        _ = 2 * q * q := by ring
    · rw [padNat, lval_append_replicate_zero, hlamVal]
      have hq1 : 1 ≤ 2 * q := by have := q_pos; omega
      calc lamL.toNat < q := hlamLt
        _ = 1 * q := (one_mul q).symm
        _ ≤ (2 * q) * q := Nat.mul_le_mul_right q hq1
  have hnumNegLt : lval lhsNumNeg < q := by
    dsimp only [lhsNumNeg]; split_ifs
    · rw [hv1_8.2.2]; exact hv1
    · rw [h0_8.2.2]; exact q_pos
  have hlhsLt512 : lval lhs < 2 ^ 512 := by
    rw [hlhsV]
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have h1 : 2 * q * q < 2 * 2 ^ 508 := by
      have hqq : q * q < 2 ^ 508 := by
        calc q * q < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' q_lt_2_254 q_lt_2_254
          _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hqq (by decide)
    have hbias := dblBiasQ_lt_4_508
    have h512 := six_mul_508_add_254_le_512
    omega
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]; exact lt_of_le_of_lt (Nat.sub_le _ _) hlhsLt512
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq_8.1 hdiff.1
    (by rw [hq_8.2.2]; exact q_pos) (by rw [hq_8.2.1]; norm_num) hdiffLt pow512_le_base16
  have hquotVal : lval (divmod (ofNat q 8) diff 16 9 512).1 = (lval lhs - lval rhs) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq_8.2.2]
  have hremZero : (lval lhs - lval rhs) % q = 0 := by
    have hdiffZ : ((lval lhs - lval rhs : ℕ) : ℤ) = (lamL.toNat : ℤ) * denZ - numZ + (dblBiasQ : ℤ) := by
      rw [Nat.cast_sub hge, hlhs_sub_rhs_Z]
    have hcast : (((lval lhs - lval rhs : ℕ)) : F q) = 0 := by
      have hc := congrArg (Int.cast : ℤ → F q) hdiffZ
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul] at hc
      rw [dblBiasQ_cast_zero, add_zero] at hc
      rw [hc]
      linear_combination hlamMod_F
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact hval
  refine ⟨by rw [hlamVal]; exact hlamLt, ?_, ?_⟩
  · rw [hquotVal]
    rw [Nat.div_lt_iff_lt_mul q_pos]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by rw [hlhsV]; exact add_lhs_lt_q_2_257 hdenPosLt hnumNegLt)
  · rw [hlamVal, hquotVal]
    have hdiv := Nat.div_add_mod (lval lhs - lval rhs) q
    rw [hremZero, add_zero] at hdiv
    have hdivZ : (q : ℤ) * (((lval lhs - lval rhs) / q : ℕ) : ℤ) = ((lval lhs - lval rhs : ℕ) : ℤ) := by
      exact_mod_cast hdiv
    rw [Nat.cast_sub hge, hlhs_sub_rhs_Z] at hdivZ
    linarith

theorem computesV_montAddLamProgram (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) :
    ComputesV #[] (montAddLamProgram u1 v1 u2 v2 isDbl skipDiv)
      (montAddLamValue u1 v1 u2 v2 isDbl skipDiv) := by
  unfold montAddLamProgram
  have hu1 := evalsBig_wordDigits (S := #[]) u1
  have hv1 := evalsBig_wordDigits (S := #[]) v1
  have hu2 := evalsBig_wordDigits (S := #[]) u2
  have hv2 := evalsBig_wordDigits (S := #[]) v2
  refine Computes.bind (computesBig_mulP _ _ hu1 hu1) fun S1 u1Sq hS1 hu1Sq => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 3 8) hu1Sq) fun S2 u1Sq3 hS2 hu1Sq3 => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits (2 * montANat) 8)
    (hu1.mono (hS1.trans hS2))) fun S3 t2Au1 hS3 ht2Au1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hu1Sq3.mono hS3) ht2Au1
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S4 dNum0 hS4 hdNum0 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hdNum0 (evalsBig_constDigits 1 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S5 dNumFull hS5 hdNumFull => ?_
  have hdNum16 := evalsBig_take hdNumFull 16
  have hS15 := hS1.trans (hS2.trans (hS3.trans (hS4.trans hS5)))
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hv2.mono hS15) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S6 v2q hS6 hv2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hv2q (hv1.mono (hS15.trans hS6))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S7 aNumSub hS7 haNumSub => ?_
  have haNum16 := evalsBig_padDigits haNumSub.1 7
  have hdNum16_len : (dNumFull.take 16).length = 16 := by
    have h1 := hdNum16.length_eq dummyEnv
    have hne3 : ofNat 3 8 ≠ [] := by intro h; have := length_ofNat 3 8; rw [h] at this; simp at this
    have hneu : ofNat (wordVal dummyEnv.toEnvironment u1) 8 ≠ [] := by
      intro h; have := length_ofNat (wordVal dummyEnv.toEnvironment u1) 8; rw [h] at this; simp at this
    have hne2A : ofNat (2 * montANat) 8 ≠ [] := by
      intro h; have := length_ofNat (2 * montANat) 8; rw [h] at this; simp at this
    rw [List.length_take, length_addc, length_addc, length_mul_eq _ _ hne3, length_mul_eq _ _ hneu,
      length_mul_eq _ _ hne2A, length_ofNat, length_ofNat, length_ofNat, length_ofNat] at h1
    omega
  have haNum16_len : (padDigits aNumSub.1 7).length = 16 := by
    have h1 := haNum16.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, length_subb, length_addc, length_ofNat] at h1
    omega
  refine Computes.bind (computesBig_selectP (dNumFull.take 16) (wireU isDbl) (padDigits aNumSub.1 7)
    (hdNum16.mono (hS6.trans hS7)) haNum16 (evalsU_wireU isDbl)
    (by rw [hdNum16_len, haNum16_len])) fun S8 numForQ hS8 hnumForQ => ?_
  refine Computes.bind (computesPair_divmodP qDigits numForQ 16 9 512
    (evalsBig_constDigits q 8) hnumForQ) fun S9 numQR hS9 hnumQR => ?_
  have hnumModQ := evalsBig_take hnumQR.2 8
  have hS19 := hS15.trans (hS6.trans (hS7.trans (hS8.trans hS9)))
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hv1.mono hS19) (hv1.mono hS19)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S10 dDen hS10 hdDen => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hu2.mono (hS19.trans hS10)) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S11 u2q hS11 hu2q => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hu2q (hu1.mono (hS19.trans (hS10.trans hS11)))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S12 aDenSub hS12 haDenSub => ?_
  have hdDen_len : dDen.length = 9 := by
    have h1 := hdDen.length_eq dummyEnv
    rw [length_addc, length_ofNat] at h1; omega
  have haDen_len : aDenSub.1.length = 9 := by
    have h1 := haDenSub.1.length_eq dummyEnv
    rw [length_subb, length_addc, length_ofNat, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP dDen (wireU isDbl) aDenSub.1
    (hdDen.mono (hS11.trans hS12)) haDenSub.1 (evalsU_wireU isDbl)
    (by rw [hdDen_len, haDen_len])) fun S13 denPre hS13 hdenPre => ?_
  have hdenPre_len : denPre.length = 9 := by
    have h1 := hdenPre.length_eq dummyEnv
    split_ifs at h1
    · rw [length_subb, length_addc, length_ofNat, length_ofNat] at h1; omega
    · rw [length_addc, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (padDigits (constDigits 1 8) 1) (wireU skipDiv) denPre
    (evalsBig_padDigits (evalsBig_constDigits 1 8) 1) hdenPre (evalsU_wireU skipDiv)
    (by simp [padDigits, constDigits, hdenPre_len])) fun S14 denForQ hS14 hdenForQ => ?_
  refine Computes.bind (computesPair_divmodP qDigits denForQ 16 9 512
    (evalsBig_constDigits q 8) hdenForQ) fun S15 denQR hS15 hdenQR => ?_
  have hdenModQ := evalsBig_take hdenQR.2 8
  have hnumModQ_len : (numQR.2.take 8).length = 8 := by
    have h1 := hnumModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len (hnumForQ.bounded dummyEnv) (by
      split_ifs
      · simp [padNat, length_subb, length_addc, length_ofNat]
      · exact List.length_take_le 16 _)
  have hdenModQ_len : (denQR.2.take 8).length = 8 := by
    have h1 := hdenModQ.length_eq dummyEnv
    rw [← h1]
    exact divmod_rem_take8_len_of_len (hdenForQ.bounded dummyEnv) (by
      split_ifs <;> simp [length_subb, length_addc, padNat, length_ofNat])
  have hS9_15 := hS10.trans (hS11.trans (hS12.trans (hS13.trans (hS14.trans hS15))))
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList (hnumModQ.mono hS9_15) hnumModQ_len)
    (evalsL8_ofList hdenModQ hdenModQ_len)) fun S16 lamL hS16 hlamL => ?_
  have hlamBig := evalsBig_toList hlamL fun env =>
    quotientLimbs_bounded_ofLen
      ((hnumModQ.mono hS9_15).bounded env)
      (hdenModQ.bounded env)
      (by rw [(hnumModQ.mono hS9_15).length_eq env]; exact hnumModQ_len)
      (by rw [hdenModQ.length_eq env]; exact hdenModQ_len)
  have hS10_16 := hS11.trans (hS12.trans (hS13.trans (hS14.trans (hS15.trans hS16))))
  have hS1_16 := hS19.trans (hS10.trans hS10_16)
  refine Computes.bind (computesBig_mulP _ _ hlamBig (hdDen.mono hS10_16)) fun S17 lamTwoV hS17 hlamTwoV => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlamBig.mono hS17) (hu2.mono (hS1_16.trans hS17)))
    fun S18 lamU2 hS18 hlamU2 => ?_
  have hlamTwoV16 := evalsBig_take (hlamTwoV.mono hS18) 16
  have hlamU2_16 := evalsBig_take hlamU2 16
  have hlamTwoV16_len : (lamTwoV.take 16).length = 16 := by
    have h1 := hlamTwoV16.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_addc, length_ofNat] at h1
    omega
  have hlamU2_16_len : (lamU2.take 16).length = 16 := by
    have h1 := hlamU2_16.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1
    omega
  refine Computes.bind (computesBig_selectP (lamTwoV.take 16) (wireU isDbl) (lamU2.take 16)
    hlamTwoV16 hlamU2_16 (evalsU_wireU isDbl) (by rw [hlamTwoV16_len, hlamU2_16_len]))
    fun S19 lhsDen1 hS19 hlhsDen1 => ?_
  have hlhsDen1_len : lhsDen1.length = 16 := by
    have h1 := hlhsDen1.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    split_ifs at h1
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_addc, length_ofNat] at h1; omega
  have hpadLam := evalsBig_padDigits (hlamBig.mono (hS17.trans (hS18.trans hS19))) 8
  have hpadLam_len : (padDigits lamL.toList 8).length = 16 := by
    have h1 := hpadLam.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, digitsOfLimbs, List.length_cons, List.length_nil] at h1
    omega
  refine Computes.bind (computesBig_selectP (padDigits lamL.toList 8) (wireU skipDiv) lhsDen1
    hpadLam hlhsDen1 (evalsU_wireU skipDiv) (by rw [hpadLam_len, hlhsDen1_len]))
    fun S20 lhsDenPos hS20 hlhsDenPos => ?_
  have hS1_20 := hS1_16.trans (hS17.trans (hS18.trans (hS19.trans hS20)))
  refine Computes.bind (computesBig_selectP (constDigits 0 8) (wireU isDbl) (wordDigits v1)
    (evalsBig_constDigits 0 8) (hv1.mono hS1_20) (evalsU_wireU isDbl)
    (by simp [constDigits, wordDigits, length_limbsDigits]))
    fun S21 lhsNumNeg hS21 hlhsNumNeg => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hlhsDenPos.mono hS21) hlhsNumNeg
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S22 lhs0 hS22 hlhs0 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlhs0 (evalsBig_constDigits dblBiasQ 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S23 lhs hS23 hlhs => ?_
  have hS16_23 := hS17.trans (hS18.trans (hS19.trans (hS20.trans (hS21.trans (hS22.trans hS23)))))
  have hS1_23 := hS1_16.trans hS16_23
  refine Computes.bind (computesBig_mulP _ _ (hlamBig.mono hS16_23) (hu1.mono hS1_23))
    fun S24 lamU1 hS24 hlamU1 => ?_
  have hlamU1_16 := evalsBig_take hlamU1 16
  have hlamU1_16_len : (lamU1.take 16).length = 16 := by
    have h1 := hlamU1_16.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (constDigits 0 16) (wireU isDbl) (lamU1.take 16)
    (evalsBig_constDigits 0 16) hlamU1_16 (evalsU_wireU isDbl)
    (by simp [constDigits, hlamU1_16_len])) fun S25 rhsDen1 hS25 hrhsDen1 => ?_
  have hrhsDen1_len : rhsDen1.length = 16 := by
    have h1 := hrhsDen1.length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    split_ifs at h1
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
    · rw [length_ofNat] at h1; omega
  refine Computes.bind (computesBig_selectP (constDigits 0 16) (wireU skipDiv) rhsDen1
    (evalsBig_constDigits 0 16) hrhsDen1 (evalsU_wireU skipDiv)
    (by simp [constDigits, hrhsDen1_len])) fun S26 rhsDenNeg hS26 hrhsDenNeg => ?_
  have hS5_26 := hS6.trans (hS7.trans (hS8.trans (hS9.trans (hS9_15.trans (hS16.trans
    (hS16_23.trans (hS24.trans (hS25.trans hS26))))))))
  have hS1_26 := hS1_23.trans (hS24.trans (hS25.trans hS26))
  have hpadV2 := evalsBig_padDigits (hv2.mono hS1_26) 8
  refine Computes.bind (computesBig_selectP (dNumFull.take 16) (wireU isDbl) (padDigits (wordDigits v2) 8)
    (hdNum16.mono hS5_26) hpadV2 (evalsU_wireU isDbl)
    (by simp [hdNum16_len, padDigits, wordDigits, length_limbsDigits]))
    fun S27 rhsNumPos hS27 hrhsNumPos => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hrhsDenNeg.mono hS27) hrhsNumPos
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos)) fun S28 rhs hS28 hrhs => ?_
  have hS23_28 := hS24.trans (hS25.trans (hS26.trans (hS27.trans hS28)))
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hlhs.mono hS23_28) hrhs
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S29 diffB hS29 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S30 qr hS30 hqr => ?_
  exact Computes.pure ((evalsV_pairBitsOut511
    (hlamBig.mono (hS16_23.trans (hS23_28.trans (hS29.trans hS30)))) hqr.1).congr fun env => by
    simp only [montAddLamValue, montAddLamRaw])

def montAddLamIR (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) : Witgen.WitgenIR K 511 :=
  sealIR (montAddLamProgram u1 v1 u2 v2 isDbl skipDiv)

theorem isIR_montAddLamIR (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire) :
    Challenge.WitgenIR.IsIR (montAddLamIR u1 v1 u2 v2 isDbl skipDiv) := isIR_sealIR _

theorem eval_montAddLamIR (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire)
    (env : ProverEnvironment K) :
    (montAddLamIR u1 v1 u2 v2 isDbl skipDiv).eval env =
      montAddLamValue u1 v1 u2 v2 isDbl skipDiv env := by
  rw [montAddLamIR, sealIR_eq]
  exact (computesV_montAddLamProgram u1 v1 u2 v2 isDbl skipDiv).toIR env

theorem eval_montAddLamIR_congr (u1 v1 u2 v2 : Word 254) (isDbl skipDiv : Wire)
    {env env' : ProverEnvironment K}
    (hu1 : ∀ i (hi : i < 254), u1[i].eval env.toEnvironment = u1[i].eval env'.toEnvironment)
    (hv1 : ∀ i (hi : i < 254), v1[i].eval env.toEnvironment = v1[i].eval env'.toEnvironment)
    (hu2 : ∀ i (hi : i < 254), u2[i].eval env.toEnvironment = u2[i].eval env'.toEnvironment)
    (hv2 : ∀ i (hi : i < 254), v2[i].eval env.toEnvironment = v2[i].eval env'.toEnvironment)
    (hd : isDbl.eval env.toEnvironment = isDbl.eval env'.toEnvironment)
    (hs : skipDiv.eval env.toEnvironment = skipDiv.eval env'.toEnvironment) :
    (montAddLamIR u1 v1 u2 v2 isDbl skipDiv).eval env =
      (montAddLamIR u1 v1 u2 v2 isDbl skipDiv).eval env' := by
  rw [eval_montAddLamIR, eval_montAddLamIR]
  simp only [montAddLamValue, wordVal_congr u1 hu1, wordVal_congr v1 hv1,
    wordVal_congr u2 hu2, wordVal_congr v2 hv2, hd, hs]

end Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
