import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
import Solution.BabyJubJubScalarMulFixedBaseGF2.MontIR
import Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve

/-!
# GF(2) Nondeterministic Witness Generators (`WitgenIR K 509`)

Provides four sealed `WitgenIR (F p2) 509` witness programs (each emitting a 254-bit result
and a 255-bit quotient `k`) using the already-proved `WitgenBigNat` and `MontIR` libraries:
- `divModQIR num den`: computes `(lam, k)` with `lam * den = k * q + num`, `lam < q`.
- `montX3IR lam x1 x2`: computes `(x3, k)` with `lam^2 + 4*q = k * q + x3 + x1 + x2 + A`, `x3 < q`.
- `montY3IR lam dx3 y1`: computes `(y3, k)` with `lam * dx3 + 2*q = k * q + y3 + y1`, `y3 < q`.
- `mulModQIR a b`: computes `(c, k)` with `a * b = k * q + c`, `c < q`.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.WitgenNat
open Solution.BabyJubJubScalarMulFixedBaseGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontFermat
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve

/-! ## 1. Opaque IR sealer and word ↔ big-nat bridge -/

@[irreducible]
def sealIR {n : ℕ} (prog : M K (VExpr K n)) : Witgen.WitgenIR K n :=
  prog.toIR

theorem sealIR_eq {n : ℕ} (prog : M K (VExpr K n)) : sealIR prog = prog.toIR := by
  unfold sealIR; rfl

theorem isIR_sealIR {n : ℕ} (prog : M K (VExpr K n)) :
    Challenge.WitgenIR.IsIR (sealIR prog) := by
  rw [sealIR_eq]
  exact isIR_ir _ _

/-- Constant Montgomery parameter `A = 168698` as `ℕ`. -/
def montANat : ℕ := 168698

theorem montANat_eq : (montANat : F q) = MontCurve.A_mont := by
  simp [montANat, MontCurve.A_mont]

theorem q_pos : 0 < q := by norm_num [Specs.BabyJubJub.q]
theorem q_lt_2_254 : q < 2 ^ 254 := by norm_num [Specs.BabyJubJub.q]
theorem base_pos : 0 < base := by simp [base, W]
theorem q_lt_base8 : q < base ^ 8 := by rw [base_pow]; decide
theorem four_q_lt_base8 : 4 * q < base ^ 8 := by rw [base_pow]; decide
theorem two_q_lt_base8 : 2 * q < base ^ 8 := by rw [base_pow]; decide
theorem montANat_lt_base8 : montANat < base ^ 8 := by rw [base_pow]; decide
theorem pow512_le_base16 : 2 ^ 512 ≤ base ^ 16 := by rw [base_pow]; simp [W]

private theorem pow508_lt_pow512 : 2 ^ 508 < 2 ^ 512 :=
  Nat.pow_lt_pow_right (by norm_num) (by norm_num)

private theorem pow508_add_pow256_lt_pow512 : 2 ^ 508 + 2 ^ 256 < 2 ^ 512 := by
  have h1 : 2 ^ 256 < 2 ^ 508 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h2 : 2 ^ 508 + 2 ^ 508 = 2 ^ 509 := by rw [pow_succ']; omega
  have h3 : 2 ^ 509 < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  exact lt_trans (Nat.add_lt_add_left h1 _) (h2.symm ▸ h3)

/-- Congruence of `wordVal` under pointwise agreement on wire evaluations. -/
theorem wordVal_congr {n : ℕ} (w : Word n) {env env' : Environment K}
    (h : ∀ i (hi : i < n), w[i].eval env = w[i].eval env') :
    wordVal env w = wordVal env' w := by
  induction n with
  | zero => rw [wordVal_zero_n, wordVal_zero_n]
  | succ m ih =>
    rw [wordVal_pop, wordVal_pop, h m (Nat.lt_succ_self m)]
    congr 1
    exact ih w.pop fun i hi => by
      simpa [Vector.getElem_pop] using h i (Nat.lt_succ_of_lt hi)

/-- `limbsVal 1 (limbVals w.toList env)` equals `wordVal env.toEnvironment w`. -/
theorem limbsVal_word (env : ProverEnvironment K) :
    ∀ {n : ℕ} (w : Word n),
      limbsVal 1 (limbVals w.toList env) = wordVal env.toEnvironment w
  | 0, w => by
    have hnil : w.toList = [] := by rw [← List.length_eq_zero_iff, Vector.length_toList]
    rw [hnil, wordVal_zero_n]; rfl
  | m + 1, w => by
    have hfold : limbsVal 1 (limbVals w.toList env) =
        (limbVals w.toList env).foldr (fun v acc => v + acc * 2) 0 := by
      simpa [pow_one] using limbsVal_eq_foldr 1 (limbVals w.toList env) (fun v hv => by
        simp only [limbVals, List.mem_map] at hv
        rcases hv with ⟨e, _, rfl⟩
        exact f2_val_lt _)
    rw [hfold]
    have hgen : ∀ (l : List Wire),
        (limbVals l env).foldr (fun v acc => v + acc * 2) 0 =
        ∑ i : Fin l.length, 2 ^ i.val * (l[i.val].eval env.toEnvironment).val := by
      intro l
      induction l with
      | nil => simp [limbVals]
      | cons x xs ih =>
        simp only [limbVals, List.map_cons, List.foldr_cons, List.length_cons,
          Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ',
          List.getElem_cons_zero, List.getElem_cons_succ]
        rw [show (List.map (fun e => (e.eval env.toEnvironment).val) xs) = limbVals xs env from rfl,
          ih, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl; intro i _; ring
    rw [hgen, wordVal_eq_sum,
      ← Fin.sum_univ_eq_sum_range (fun i => (w[i]?.getD 0 |> Expression.eval env.toEnvironment).val * 2 ^ i)]
    exact Fintype.sum_equiv (finCongr Vector.length_toList) _ _ fun i => by
      have hi : i.val < m + 1 := by simpa [Vector.length_toList] using i.isLt
      simp [Vector.getElem?_eq_getElem hi, Vector.getElem_toList, Nat.mul_comm]

/-- Read a `Word 254` into 8 32-bit limbs (zero steps). -/
def wordDigits (w : Word 254) : List (U64Expr K) :=
  limbsDigits 1 w.toList 8

theorem evalsBig_wordDigits {S : Array (Step K)} (w : Word 254) :
    EvalsBig S (wordDigits w) (fun env => ofNat (wordVal env.toEnvironment w) 8) :=
  (evalsBig_limbsDigits (by norm_num) w.toList 8).congr fun env => by
    rw [limbsVal_word]

/-- Emit a `(254, 255)`-bit pair `VExpr K 509` from two big-nat digit lists. -/
def pairBitsOut (a b : List (U64Expr K)) : VExpr K 509 :=
  .lit (Vector.ofFn fun j : Fin 509 =>
    if j.val < 254 then limbF a j.val 1 else limbF b (j.val - 254) 1)

/-- Expected 509-bit `Vector K 509` for a pair of natural numbers `(va, vb)`. -/
def pairBitsVec (va vb : ℕ) : Vector K 509 :=
  Vector.ofFn fun j : Fin 509 =>
    if j.val < 254 then ((va / 2 ^ j.val % 2 : ℕ) : K)
    else ((vb / 2 ^ (j.val - 254) % 2 : ℕ) : K)

theorem evalsV_pairBitsOut {S : Array (Step K)} {a b : List (U64Expr K)} {av bv}
    (ha : EvalsBig S a av) (hb : EvalsBig S b bv) :
    EvalsV S (pairBitsOut a b) (fun env => pairBitsVec (lval (av env)) (lval (bv env))) :=
  EvalsV.lit fun k hk => by
    simp only [pairBitsVec, Vector.getElem_ofFn]
    split_ifs with hlt
    · simpa [pow_one] using evalsF_limbF ha k 1
    · simpa [pow_one] using evalsF_limbF hb (k - 254) 1

/-- Emit a `(254, 254)`-bit pair `VExpr K 508` from two big-nat digit lists. -/
def pairBitsOut508 (a b : List (U64Expr K)) : VExpr K 508 :=
  .lit (Vector.ofFn fun j : Fin 508 =>
    if j.val < 254 then limbF a j.val 1 else limbF b (j.val - 254) 1)

/-- Expected 508-bit `Vector K 508` for a pair of natural numbers `(va, vb)`. -/
def pairBitsVec508 (va vb : ℕ) : Vector K 508 :=
  Vector.ofFn fun j : Fin 508 =>
    if j.val < 254 then ((va / 2 ^ j.val % 2 : ℕ) : K)
    else ((vb / 2 ^ (j.val - 254) % 2 : ℕ) : K)

theorem evalsV_pairBitsOut508 {S : Array (Step K)} {a b : List (U64Expr K)} {av bv}
    (ha : EvalsBig S a av) (hb : EvalsBig S b bv) :
    EvalsV S (pairBitsOut508 a b) (fun env => pairBitsVec508 (lval (av env)) (lval (bv env))) :=
  EvalsV.lit fun k hk => by
    simp only [pairBitsVec508, Vector.getElem_ofFn]
    split_ifs with hlt
    · simpa [pow_one] using evalsF_limbF ha k 1
    · simpa [pow_one] using evalsF_limbF hb (k - 254) 1

theorem wordVal_pairBits_fst508 (env : Environment K) {w : Word 508} {va vb : ℕ}
    (hva : va < 2 ^ 254)
    (hw : ∀ i (hi : i < 508), w[i].eval env = (pairBitsVec508 va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega)) = va := by
  rw [← Nat.mod_eq_of_lt hva, ← wordVal_constWord env 254 va]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw i (by omega), pairBitsVec508, hi, ↓reduceIte,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : va / 2 ^ i % 2 = 0 ∨ va / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

theorem wordVal_pairBits_snd508 (env : Environment K) {w : Word 508} {va vb : ℕ}
    (hvb : vb < 2 ^ 254)
    (hw : ∀ i (hi : i < 508), w[i].eval env = (pairBitsVec508 va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 254 => w[254 + i.val]'(by omega)) = vb := by
  rw [← Nat.mod_eq_of_lt hvb, ← wordVal_constWord env 254 vb]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw (254 + i) (by omega), pairBitsVec508,
    show ¬ (254 + i < 254) by omega, ↓reduceIte, show 254 + i - 254 = i by omega,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : vb / 2 ^ i % 2 = 0 ∨ vb / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

/-- Emit a `(254, 256)`-bit pair `VExpr K 510` from two big-nat digit lists. -/
def pairBitsOut510 (a b : List (U64Expr K)) : VExpr K 510 :=
  .lit (Vector.ofFn fun j : Fin 510 =>
    if j.val < 254 then limbF a j.val 1 else limbF b (j.val - 254) 1)

/-- Expected 510-bit `Vector K 510` for a pair of natural numbers `(va, vb)`. -/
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

theorem wordVal_pairBits_fst510 (env : Environment K) {w : Word 510} {va vb : ℕ}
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

theorem wordVal_pairBits_snd510 (env : Environment K) {w : Word 510} {va vb : ℕ}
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

/-- Reconstruct `wordVal` from `pairBitsVec` slices. -/
theorem wordVal_pairBits_fst (env : Environment K) {w : Word 509} {va vb : ℕ}
    (hva : va < 2 ^ 254)
    (hw : ∀ i (hi : i < 509), w[i].eval env = (pairBitsVec va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega)) = va := by
  rw [← Nat.mod_eq_of_lt hva, ← wordVal_constWord env 254 va]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw i (by omega), pairBitsVec, hi, ↓reduceIte,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : va / 2 ^ i % 2 = 0 ∨ va / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

theorem wordVal_pairBits_snd (env : Environment K) {w : Word 509} {va vb : ℕ}
    (hvb : vb < 2 ^ 255)
    (hw : ∀ i (hi : i < 509), w[i].eval env = (pairBitsVec va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 255 => w[254 + i.val]'(by omega)) = vb := by
  rw [← Nat.mod_eq_of_lt hvb, ← wordVal_constWord env 255 vb]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw (254 + i) (by omega), pairBitsVec,
    show ¬ (254 + i < 254) by omega, ↓reduceIte, show 254 + i - 254 = i by omega,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : vb / 2 ^ i % 2 = 0 ∨ vb / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

/-! ## Helper lemmas for `WitgenNat` arithmetic -/

private theorem ofNat_8_spec {v : ℕ} (hv : v < base ^ 8) :
    Bounded (ofNat v 8) ∧ (ofNat v 8).length = 8 ∧ lval (ofNat v 8) = v :=
  ⟨bounded_ofNat v 8, length_ofNat v 8, lval_ofNat_of_lt hv⟩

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

private theorem quotientLimbs_bounded_ofNat (a b : ℕ) :
    (quotientLimbs (limbsOfDigits (ofNat a 8)) (limbsOfDigits (ofNat b 8))).Bounded :=
  (quotientLimbs_spec _ _
    (limbsOfDigits_spec (bounded_ofNat a 8) (length_ofNat a 8)).1
    (limbsOfDigits_spec (bounded_ofNat b 8) (length_ofNat b 8)).1).1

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

/-- Constant `q` as 8 32-bit limbs (`U64Expr`). -/
def qDigits : List (U64Expr K) := constDigits q 8

/-! ## 2. `divModQIR`: `(lam, k)` with `lam * den = k * q + num` -/

def divModQProgram (num den : Word 254) : M K (VExpr K 509) := do
  let nD := wordDigits num
  let dD := wordDigits den
  let lamL ← quotientP (L8.ofList nD) (L8.ofList dD)
  let lamD := lamL.toList
  let prod ← mulP lamD dD
  let (kD, _) ← divmodP qDigits prod 16 9 512
  return pairBitsOut lamD kD

def divModQRaw (vnum vden : ℕ) : ℕ × ℕ :=
  let lamD := digitsOfLimbs (quotientLimbs (limbsOfDigits (ofNat vnum 8)) (limbsOfDigits (ofNat vden 8)))
  let prod := WitgenNat.mul lamD (ofNat vden 8)
  (lval lamD, lval (divmod (ofNat q 8) prod 16 9 512).1)

def divModQValue (num den : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  let p := divModQRaw (wordVal env.toEnvironment num) (wordVal env.toEnvironment den)
  pairBitsVec p.1 p.2

theorem divModQRaw_spec {vnum vden : ℕ} (hnum : vnum < q) (hden : vden < q) (hne : vden ≠ 0) :
    let (vlam, vk) := divModQRaw vnum vden
    vlam < q ∧ vk < 2 ^ 255 ∧ vlam * vden = vk * q + vnum := by
  dsimp only [divModQRaw]
  set nL := limbsOfDigits (ofNat vnum 8)
  set dL := limbsOfDigits (ofNat vden 8)
  set lamL := quotientLimbs nL dL
  set lamD := digitsOfLimbs lamL
  set prod := WitgenNat.mul lamD (ofNat vden 8)
  have hn8 := ofNat_8_spec (lt_trans hnum q_lt_base8)
  have hd8 := ofNat_8_spec (lt_trans hden q_lt_base8)
  have hq8 := ofNat_8_spec q_lt_base8
  have hnL := limbsOfDigits_spec hn8.1 hn8.2.1
  have hdL := limbsOfDigits_spec hd8.1 hd8.2.1
  have hqSpec := quotientLimbs_spec nL dL hnL.1 hdL.1
  have hlamB : Bounded lamD := bounded_digitsOfLimbs hqSpec.1
  have hlamVal : lval lamD = lamL.toNat := lval_digitsOfLimbs lamL
  have hlamEq : lamL.toNat = ((vnum : F q) * (vden : F q)⁻¹).val := by
    rw [hqSpec.2, hnL.2, hdL.2, hn8.2.2, hd8.2.2]
  have hlamLt : lamL.toNat < q := by
    rw [hlamEq]; exact ZMod.val_lt _
  have hdenF_ne : (vden : F q) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hden, ZMod.val_zero] at hval
    exact hne hval
  have hlamMod : (lamL.toNat * vden) % q = vnum := by
    have hcast : ((lamL.toNat * vden : ℕ) : F q) = (vnum : F q) := by
      push_cast
      rw [hlamEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdenF_ne, mul_one]
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hnum] at hval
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
      _ < 2 ^ 512 := pow508_lt_pow512
  have hdm := divmod_spec (ofNat q 8) prod 512 16 9 hq8.1 hprodB
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hprodLt pow512_le_base16
  have hquotVal : lval (divmod (ofNat q 8) prod 16 9 512).1 = lamL.toNat * vden / q := by
    rw [hdm.2.2.2.2.1, hprodVal, hq8.2.2]
  refine ⟨by rw [hlamVal]; exact hlamLt, ?_, ?_⟩
  · rw [hquotVal]
    have hltq : lamL.toNat * vden / q < q := by
      rw [Nat.div_lt_iff_lt_mul q_pos]
      exact Nat.mul_lt_mul'' hlamLt hden
    exact lt_trans hltq (lt_trans q_lt_2_254 (by norm_num))
  · rw [hlamVal, hquotVal]
    have hdiv := Nat.div_add_mod (lamL.toNat * vden) q
    rw [hlamMod] at hdiv
    linarith

theorem computesV_divModQProgram (num den : Word 254) :
    ComputesV #[] (divModQProgram num den) (divModQValue num den) := by
  unfold divModQProgram
  have hn := evalsBig_wordDigits (S := #[]) num
  have hd := evalsBig_wordDigits (S := #[]) den
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList hn (length_limbsDigits 1 num.toList 8))
    (evalsL8_ofList hd (length_limbsDigits 1 den.toList 8)))
    fun S1 lamL hS1 hlamL => ?_
  have hlamBig := evalsBig_toList hlamL (fun env => quotientLimbs_bounded_ofNat _ _)
  refine Computes.bind (computesBig_mulP _ _ hlamBig (hd.mono hS1))
    fun S2 prod hS2 hprod => ?_
  refine Computes.bind (computesPair_divmodP qDigits prod 16 9 512
    (evalsBig_constDigits q 8) hprod)
    fun S3 qr hS3 hqr => ?_
  exact Computes.pure ((evalsV_pairBitsOut (hlamBig.mono (hS2.trans hS3)) hqr.1).congr fun env => by
    simp only [divModQValue, divModQRaw])

def divModQIR (num den : Word 254) : Witgen.WitgenIR K 509 := sealIR (divModQProgram num den)
theorem isIR_divModQIR (num den : Word 254) : Challenge.WitgenIR.IsIR (divModQIR num den) := isIR_sealIR _

theorem eval_divModQIR (num den : Word 254) (env : ProverEnvironment K) :
    (divModQIR num den).eval env = divModQValue num den env := by
  rw [divModQIR, sealIR_eq]
  exact (computesV_divModQProgram num den).toIR env

theorem eval_divModQIR_congr (num den : Word 254) {env env' : ProverEnvironment K}
    (hn : ∀ i (hi : i < 254), num[i].eval env.toEnvironment = num[i].eval env'.toEnvironment)
    (hd : ∀ i (hi : i < 254), den[i].eval env.toEnvironment = den[i].eval env'.toEnvironment) :
    (divModQIR num den).eval env = (divModQIR num den).eval env' := by
  rw [eval_divModQIR, eval_divModQIR]
  simp only [divModQValue, wordVal_congr num hn, wordVal_congr den hd]

/-! ## 3. `montX3IR`: `(x3, k)` with `lam^2 + 4*q = k * q + x3 + x1 + x2 + A` -/

def montX3Program (lam x1 x2 : Word 254) : M K (VExpr K 509) := do
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x2D := wordDigits x2
  let lam2 ← mulP lamD lamD
  let lhs ← addP lam2 (constDigits (4 * q) 8) (uc 0)
  let s1 ← addP x1D x2D (uc 0)
  let s2 ← addP s1 (constDigits montANat 8) (uc 0)
  let diffB ← subP lhs s2 (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return pairBitsOut qr.2 qr.1

def montX3Raw (vlam vx1 vx2 : ℕ) : ℕ × ℕ :=
  let lamD := ofNat vlam 8
  let lam2 := WitgenNat.mul lamD lamD
  let lhs := addc lam2 (ofNat (4 * q) 8) 0
  let s1 := addc (ofNat vx1 8) (ofNat vx2 8) 0
  let s2 := addc s1 (ofNat montANat 8) 0
  let diff := subb lhs s2 0
  (lval (divmod (ofNat q 8) diff 16 9 512).2, lval (divmod (ofNat q 8) diff 16 9 512).1)

def montX3Value (lam x1 x2 : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  pairBitsVec
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (addc (ofNat (wordVal env.toEnvironment x1) 8) (ofNat (wordVal env.toEnvironment x2) 8) 0)
          (ofNat montANat 8) 0) 0) 16 9 512).2)
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (addc (ofNat (wordVal env.toEnvironment x1) 8) (ofNat (wordVal env.toEnvironment x2) 8) 0)
          (ofNat montANat 8) 0) 0) 16 9 512).1)

theorem montX3Raw_spec {vlam vx1 vx2 : ℕ} (hlam : vlam < q) (hx1 : vx1 < q) (hx2 : vx2 < q) :
    let (vx3, vk) := montX3Raw vlam vx1 vx2
    vx3 < q ∧ vk < 2 ^ 255 ∧ vlam * vlam + 4 * q = vk * q + vx3 + vx1 + vx2 + montANat := by
  dsimp only [montX3Raw]
  set lam2 := WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)
  set lhs := addc lam2 (ofNat (4 * q) 8) 0
  set s1 := addc (ofNat vx1 8) (ofNat vx2 8) 0
  set s2 := addc s1 (ofNat montANat 8) 0
  set diff := subb lhs s2 0
  have hlam8 := ofNat_8_spec (lt_trans hlam q_lt_base8)
  have hx18 := ofNat_8_spec (lt_trans hx1 q_lt_base8)
  have hx28 := ofNat_8_spec (lt_trans hx2 q_lt_base8)
  have h4q8 := ofNat_8_spec four_q_lt_base8
  have hA8 := ofNat_8_spec montANat_lt_base8
  have hq8 := ofNat_8_spec q_lt_base8
  have hlam2B : Bounded lam2 := bounded_mul _ _ hlam8.1 hlam8.1
  have hlam2Val : lval lam2 = vlam * vlam := by
    rw [lval_mul _ _, hlam8.2.2]
  have hlhsB : Bounded lhs := bounded_addc _ _ 0 hlam2B h4q8.1 base_pos
  have hlhsVal : lval lhs = vlam * vlam + 4 * q := by
    rw [lval_addc, hlam2Val, h4q8.2.2, add_zero]
  have hs1B : Bounded s1 := bounded_addc _ _ 0 hx18.1 hx28.1 base_pos
  have hs2B : Bounded s2 := bounded_addc _ _ 0 hs1B hA8.1 base_pos
  have hs2Val : lval s2 = vx1 + vx2 + montANat := by
    rw [lval_addc, lval_addc, hx18.2.2, hx28.2.2, hA8.2.2]; ring
  have hA_lt_q : montANat < q := by norm_num [montANat, Specs.BabyJubJub.q]
  have hge : lval s2 ≤ lval lhs := by rw [hs2Val, hlhsVal]; omega
  have hlen : s2.length ≤ lhs.length := by
    have hne : ofNat vlam 8 ≠ [] := by
      intro h; have := length_ofNat vlam 8; rw [h] at this; simp at this
    rw [length_addc, length_addc, length_addc, length_mul_eq _ _ hne,
        hx18.2.1, hx28.2.1, hA8.2.1, hlam8.2.1, h4q8.2.1]
    omega
  have hdiff := subb_exact hlhsB hs2B hge hlen
  rw [hlhsVal, hs2Val] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    have h1 : vlam < 2 ^ 254 := lt_trans hlam q_lt_2_254
    have h2 : 4 * q < 2 ^ 256 := by norm_num [Specs.BabyJubJub.q]
    have hsq : vlam * vlam < 2 ^ 508 := by
      calc vlam * vlam < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h1
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    exact lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_trans (Nat.add_lt_add hsq h2) pow508_add_pow256_lt_pow512)
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
  have hquotVal : lval (divmod (ofNat q 8) diff 16 9 512).1 =
      (vlam * vlam + 4 * q - (vx1 + vx2 + montANat)) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hremVal : lval (divmod (ofNat q 8) diff 16 9 512).2 =
      (vlam * vlam + 4 * q - (vx1 + vx2 + montANat)) % q := by
    rw [hdm.2.2.2.2.2, hdiff.2, hq8.2.2]
  refine ⟨by rw [hremVal]; exact Nat.mod_lt _ q_pos, ?_, ?_⟩
  · rw [hquotVal]
    have hdivLt : (vlam * vlam + 4 * q - (vx1 + vx2 + montANat)) / q < q + 4 := by
      rw [Nat.div_lt_iff_lt_mul q_pos]
      have : vlam * vlam < q * q := Nat.mul_lt_mul'' hlam hlam
      have : vlam * vlam + 4 * q < (q + 4) * q := by nlinarith
      exact lt_of_le_of_lt (Nat.sub_le _ _) this
    have : q + 4 < 2 ^ 255 := by norm_num [Specs.BabyJubJub.q]
    exact lt_trans hdivLt this
  · rw [hquotVal, hremVal]
    have hdiv := Nat.div_add_mod (vlam * vlam + 4 * q - (vx1 + vx2 + montANat)) q
    have hle : vx1 + vx2 + montANat ≤ vlam * vlam + 4 * q := by omega
    rw [Nat.mul_comm q _] at hdiv
    omega

theorem computesV_montX3Program (lam x1 x2 : Word 254) :
    ComputesV #[] (montX3Program lam x1 x2) (montX3Value lam x1 x2) := by
  unfold montX3Program
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hx2 := evalsBig_wordDigits (S := #[]) x2
  refine Computes.bind (computesBig_mulP _ _ hlam hlam)
    fun S1 lam2 hS1 hlam2 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlam2
    (evalsBig_constDigits (4 * q) 8) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0)
    (hx1.mono (hS1.trans hS2)) (hx2.mono (hS1.trans hS2))
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos))
    fun S3 s1 hS3 hs1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hs1
    (evalsBig_constDigits montANat 8) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos))
    fun S4 s2 hS4 hs2 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono (hS3.trans hS4)) hs2 (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1)
    fun S6 qr hS6 hqr => ?_
  exact Computes.pure (evalsV_pairBitsOut hqr.2 hqr.1)

def montX3IR (lam x1 x2 : Word 254) : Witgen.WitgenIR K 509 := sealIR (montX3Program lam x1 x2)
theorem isIR_montX3IR (lam x1 x2 : Word 254) : Challenge.WitgenIR.IsIR (montX3IR lam x1 x2) := isIR_sealIR _

theorem eval_montX3IR (lam x1 x2 : Word 254) (env : ProverEnvironment K) :
    (montX3IR lam x1 x2).eval env = montX3Value lam x1 x2 env := by
  rw [montX3IR, sealIR_eq]
  exact (computesV_montX3Program lam x1 x2).toIR env

theorem eval_montX3IR_congr (lam x1 x2 : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), x2[i].eval env.toEnvironment = x2[i].eval env'.toEnvironment) :
    (montX3IR lam x1 x2).eval env = (montX3IR lam x1 x2).eval env' := by
  rw [eval_montX3IR, eval_montX3IR]
  simp only [montX3Value, wordVal_congr lam h1, wordVal_congr x1 h2, wordVal_congr x2 h3]

/-- 508-bit variant of `montX3Program`: drops the redundant 255th quotient bit. -/
def montX3Program508 (lam x1 x2 : Word 254) : M K (VExpr K 508) := do
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x2D := wordDigits x2
  let lam2 ← mulP lamD lamD
  let lhs ← addP lam2 (constDigits (4 * q) 8) (uc 0)
  let s1 ← addP x1D x2D (uc 0)
  let s2 ← addP s1 (constDigits montANat 8) (uc 0)
  let diffB ← subP lhs s2 (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return pairBitsOut508 qr.2 qr.1

def montX3Value508 (lam x1 x2 : Word 254) (env : ProverEnvironment K) : Vector K 508 :=
  pairBitsVec508
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (addc (ofNat (wordVal env.toEnvironment x1) 8) (ofNat (wordVal env.toEnvironment x2) 8) 0)
          (ofNat montANat 8) 0) 0) 16 9 512).2)
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment lam) 8))
          (ofNat (4 * q) 8) 0)
        (addc (addc (ofNat (wordVal env.toEnvironment x1) 8) (ofNat (wordVal env.toEnvironment x2) 8) 0)
          (ofNat montANat 8) 0) 0) 16 9 512).1)

theorem montX3Raw_quotient_lt254 {vlam vx1 vx2 : ℕ}
    (hlam : vlam < q) (hx1 : vx1 < q) (hx2 : vx2 < q) :
    (montX3Raw vlam vx1 vx2).2 < 2 ^ 254 := by
  have hspec := montX3Raw_spec hlam hx1 hx2
  rcases hp : montX3Raw vlam vx1 vx2 with ⟨vx3, vk⟩
  rw [hp] at hspec
  dsimp only at hspec
  have hmul : vk * q < (q + 4) * q := by
    have hsq : vlam * vlam < q * q := Nat.mul_lt_mul'' hlam hlam
    have hle : vk * q ≤ vlam * vlam + 4 * q := by omega
    have hlt : vlam * vlam + 4 * q < (q + 4) * q := by nlinarith [hlam, q_pos]
    omega
  have hlt : vk < q + 4 := by
    have : vk * q < (q + 4) * q := hmul
    exact Nat.lt_of_mul_lt_mul_right this
  have hq4 : q + 4 < 2 ^ 254 := by norm_num [Specs.BabyJubJub.q]
  omega

theorem computesV_montX3Program508 (lam x1 x2 : Word 254) :
    ComputesV #[] (montX3Program508 lam x1 x2) (montX3Value508 lam x1 x2) := by
  unfold montX3Program508
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hx2 := evalsBig_wordDigits (S := #[]) x2
  refine Computes.bind (computesBig_mulP _ _ hlam hlam)
    fun S1 lam2 hS1 hlam2 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hlam2
    (evalsBig_constDigits (4 * q) 8) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0)
    (hx1.mono (hS1.trans hS2)) (hx2.mono (hS1.trans hS2))
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos))
    fun S3 s1 hS3 hs1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hs1
    (evalsBig_constDigits montANat 8) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos))
    fun S4 s2 hS4 hs2 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hlhs.mono (hS3.trans hS4)) hs2 (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1)
    fun S6 qr hS6 hqr => ?_
  exact Computes.pure (evalsV_pairBitsOut508 hqr.2 hqr.1)

def montX3IR508 (lam x1 x2 : Word 254) : Witgen.WitgenIR K 508 :=
  sealIR (montX3Program508 lam x1 x2)

theorem isIR_montX3IR508 (lam x1 x2 : Word 254) :
    Challenge.WitgenIR.IsIR (montX3IR508 lam x1 x2) := isIR_sealIR _

theorem eval_montX3IR508 (lam x1 x2 : Word 254) (env : ProverEnvironment K) :
    (montX3IR508 lam x1 x2).eval env = montX3Value508 lam x1 x2 env := by
  rw [montX3IR508, sealIR_eq]
  exact (computesV_montX3Program508 lam x1 x2).toIR env

theorem eval_montX3IR508_congr (lam x1 x2 : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), x2[i].eval env.toEnvironment = x2[i].eval env'.toEnvironment) :
    (montX3IR508 lam x1 x2).eval env = (montX3IR508 lam x1 x2).eval env' := by
  rw [eval_montX3IR508, eval_montX3IR508]
  simp only [montX3Value508, wordVal_congr lam h1, wordVal_congr x1 h2, wordVal_congr x2 h3]

/-! ## 4. `montY3IR`: `(y3, k)` with `lam * dx3 + 2*q = k * q + y3 + y1` -/

def montY3Program (lam dx3 y1 : Word 254) : M K (VExpr K 509) := do
  let lamD := wordDigits lam
  let dx3D := wordDigits dx3
  let y1D := wordDigits y1
  let prod ← mulP lamD dx3D
  let lhs ← addP prod (constDigits (2 * q) 8) (uc 0)
  let diffB ← subP lhs y1D (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  return pairBitsOut qr.2 qr.1

def montY3Raw (vlam vdx3 vy1 : ℕ) : ℕ × ℕ :=
  let prod := WitgenNat.mul (ofNat vlam 8) (ofNat vdx3 8)
  let lhs := addc prod (ofNat (2 * q) 8) 0
  let diff := subb lhs (ofNat vy1 8) 0
  (lval (divmod (ofNat q 8) diff 16 9 512).2, lval (divmod (ofNat q 8) diff 16 9 512).1)

def montY3Value (lam dx3 y1 : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  pairBitsVec
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment dx3) 8))
          (ofNat (2 * q) 8) 0)
        (ofNat (wordVal env.toEnvironment y1) 8) 0) 16 9 512).2)
    (lval (divmod (ofNat q 8)
      (subb (addc (WitgenNat.mul (ofNat (wordVal env.toEnvironment lam) 8) (ofNat (wordVal env.toEnvironment dx3) 8))
          (ofNat (2 * q) 8) 0)
        (ofNat (wordVal env.toEnvironment y1) 8) 0) 16 9 512).1)

theorem montY3Raw_spec {vlam vdx3 vy1 : ℕ} (hlam : vlam < q) (hdx3 : vdx3 < q) (hy1 : vy1 < q) :
    let (vy3, vk) := montY3Raw vlam vdx3 vy1
    vy3 < q ∧ vk < 2 ^ 255 ∧ vlam * vdx3 + 2 * q = vk * q + vy3 + vy1 := by
  dsimp only [montY3Raw]
  set prod := WitgenNat.mul (ofNat vlam 8) (ofNat vdx3 8)
  set lhs := addc prod (ofNat (2 * q) 8) 0
  set diff := subb lhs (ofNat vy1 8) 0
  have hlam8 := ofNat_8_spec (lt_trans hlam q_lt_base8)
  have hdx8 := ofNat_8_spec (lt_trans hdx3 q_lt_base8)
  have hy18 := ofNat_8_spec (lt_trans hy1 q_lt_base8)
  have h2q8 := ofNat_8_spec two_q_lt_base8
  have hq8 := ofNat_8_spec q_lt_base8
  have hprodB : Bounded prod := bounded_mul _ _ hlam8.1 hdx8.1
  have hprodVal : lval prod = vlam * vdx3 := by
    rw [lval_mul _ _, hlam8.2.2, hdx8.2.2]
  have hlhsB : Bounded lhs := bounded_addc _ _ 0 hprodB h2q8.1 base_pos
  have hlhsVal : lval lhs = vlam * vdx3 + 2 * q := by
    rw [lval_addc, hprodVal, h2q8.2.2, add_zero]
  have hge : lval (ofNat vy1 8) ≤ lval lhs := by rw [hy18.2.2, hlhsVal]; omega
  have hlen : (ofNat vy1 8).length ≤ lhs.length := by
    have hne : ofNat vlam 8 ≠ [] := by
      intro h; have := length_ofNat vlam 8; rw [h] at this; simp at this
    rw [length_addc, length_mul_eq _ _ hne, hy18.2.1, hlam8.2.1, hdx8.2.1, h2q8.2.1]
    omega
  have hdiff := subb_exact hlhsB hy18.1 hge hlen
  rw [hlhsVal, hy18.2.2] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    have h1 : vlam < 2 ^ 254 := lt_trans hlam q_lt_2_254
    have h2 : vdx3 < 2 ^ 254 := lt_trans hdx3 q_lt_2_254
    have h3 : 2 * q < 2 ^ 256 := by norm_num [Specs.BabyJubJub.q]
    have hmul : vlam * vdx3 < 2 ^ 508 := by
      calc vlam * vdx3 < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    exact lt_of_le_of_lt (Nat.sub_le _ _)
      (lt_trans (Nat.add_lt_add hmul h3) pow508_add_pow256_lt_pow512)
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
  have hquotVal : lval (divmod (ofNat q 8) diff 16 9 512).1 =
      (vlam * vdx3 + 2 * q - vy1) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hremVal : lval (divmod (ofNat q 8) diff 16 9 512).2 =
      (vlam * vdx3 + 2 * q - vy1) % q := by
    rw [hdm.2.2.2.2.2, hdiff.2, hq8.2.2]
  refine ⟨by rw [hremVal]; exact Nat.mod_lt _ q_pos, ?_, ?_⟩
  · rw [hquotVal]
    have hdivLt : (vlam * vdx3 + 2 * q - vy1) / q < q + 2 := by
      rw [Nat.div_lt_iff_lt_mul q_pos]
      have : vlam * vdx3 < q * q := Nat.mul_lt_mul'' hlam hdx3
      have : vlam * vdx3 + 2 * q < (q + 2) * q := by nlinarith
      exact lt_of_le_of_lt (Nat.sub_le _ _) this
    have : q + 2 < 2 ^ 255 := by norm_num [Specs.BabyJubJub.q]
    exact lt_trans hdivLt this
  · rw [hquotVal, hremVal]
    have hdiv := Nat.div_add_mod (vlam * vdx3 + 2 * q - vy1) q
    rw [Nat.mul_comm q _] at hdiv
    omega

theorem computesV_montY3Program (lam dx3 y1 : Word 254) :
    ComputesV #[] (montY3Program lam dx3 y1) (montY3Value lam dx3 y1) := by
  unfold montY3Program
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hdx3 := evalsBig_wordDigits (S := #[]) dx3
  have hy1 := evalsBig_wordDigits (S := #[]) y1
  refine Computes.bind (computesBig_mulP _ _ hlam hdx3)
    fun S1 prod hS1 hprod => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hprod
    (evalsBig_constDigits (2 * q) 8) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos))
    fun S2 lhs hS2 hlhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hlhs
    (hy1.mono (hS1.trans hS2)) (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S3 diffB hS3 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1)
    fun S4 qr hS4 hqr => ?_
  exact Computes.pure (evalsV_pairBitsOut hqr.2 hqr.1)

def montY3IR (lam dx3 y1 : Word 254) : Witgen.WitgenIR K 509 := sealIR (montY3Program lam dx3 y1)
theorem isIR_montY3IR (lam dx3 y1 : Word 254) : Challenge.WitgenIR.IsIR (montY3IR lam dx3 y1) := isIR_sealIR _

theorem eval_montY3IR (lam dx3 y1 : Word 254) (env : ProverEnvironment K) :
    (montY3IR lam dx3 y1).eval env = montY3Value lam dx3 y1 env := by
  rw [montY3IR, sealIR_eq]
  exact (computesV_montY3Program lam dx3 y1).toIR env

theorem eval_montY3IR_congr (lam dx3 y1 : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), dx3[i].eval env.toEnvironment = dx3[i].eval env'.toEnvironment)
    (h3 : ∀ i (hi : i < 254), y1[i].eval env.toEnvironment = y1[i].eval env'.toEnvironment) :
    (montY3IR lam dx3 y1).eval env = (montY3IR lam dx3 y1).eval env' := by
  rw [eval_montY3IR, eval_montY3IR]
  simp only [montY3Value, wordVal_congr lam h1, wordVal_congr dx3 h2, wordVal_congr y1 h3]

/-! ## 5. `mulModQIR`: `(c, k)` with `a * b = k * q + c` -/

def mulModQProgram (a b : Word 254) : M K (VExpr K 509) := do
  let aD := wordDigits a
  let bD := wordDigits b
  let prod ← mulP aD bD
  let qr ← divmodP qDigits prod 16 9 512
  return pairBitsOut qr.2 qr.1

def mulModQRaw (va vb : ℕ) : ℕ × ℕ :=
  let prod := WitgenNat.mul (ofNat va 8) (ofNat vb 8)
  (lval (divmod (ofNat q 8) prod 16 9 512).2, lval (divmod (ofNat q 8) prod 16 9 512).1)

def mulModQValue (a b : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  pairBitsVec
    (lval (divmod (ofNat q 8)
      (WitgenNat.mul (ofNat (wordVal env.toEnvironment a) 8) (ofNat (wordVal env.toEnvironment b) 8)) 16 9 512).2)
    (lval (divmod (ofNat q 8)
      (WitgenNat.mul (ofNat (wordVal env.toEnvironment a) 8) (ofNat (wordVal env.toEnvironment b) 8)) 16 9 512).1)

theorem mulModQRaw_spec {va vb : ℕ} (ha : va < q) (hb : vb < q) :
    let (vc, vk) := mulModQRaw va vb
    vc < q ∧ vk < 2 ^ 255 ∧ va * vb = vk * q + vc := by
  dsimp only [mulModQRaw]
  set prod := WitgenNat.mul (ofNat va 8) (ofNat vb 8)
  have ha8 := ofNat_8_spec (lt_trans ha q_lt_base8)
  have hb8 := ofNat_8_spec (lt_trans hb q_lt_base8)
  have hq8 := ofNat_8_spec q_lt_base8
  have hprodB : Bounded prod := bounded_mul _ _ ha8.1 hb8.1
  have hprodVal : lval prod = va * vb := by
    rw [lval_mul _ _, ha8.2.2, hb8.2.2]
  have hprodLt : lval prod < 2 ^ 512 := by
    rw [hprodVal]
    calc va * vb < 2 ^ 254 * 2 ^ 254 :=
          Nat.mul_lt_mul'' (lt_trans ha q_lt_2_254) (lt_trans hb q_lt_2_254)
      _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
      _ < 2 ^ 512 := pow508_lt_pow512
  have hdm := divmod_spec (ofNat q 8) prod 512 16 9 hq8.1 hprodB
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hprodLt pow512_le_base16
  have hquotVal : lval (divmod (ofNat q 8) prod 16 9 512).1 = va * vb / q := by
    rw [hdm.2.2.2.2.1, hprodVal, hq8.2.2]
  have hremVal : lval (divmod (ofNat q 8) prod 16 9 512).2 = va * vb % q := by
    rw [hdm.2.2.2.2.2, hprodVal, hq8.2.2]
  refine ⟨by rw [hremVal]; exact Nat.mod_lt _ q_pos, ?_, ?_⟩
  · rw [hquotVal]
    have hdivLt : va * vb / q < q := by
      rw [Nat.div_lt_iff_lt_mul q_pos]; exact Nat.mul_lt_mul'' ha hb
    exact lt_trans hdivLt (lt_trans q_lt_2_254 (by norm_num))
  · rw [hquotVal, hremVal]; have := Nat.div_add_mod (va * vb) q; linarith

theorem computesV_mulModQProgram (a b : Word 254) :
    ComputesV #[] (mulModQProgram a b) (mulModQValue a b) := by
  unfold mulModQProgram
  have ha := evalsBig_wordDigits (S := #[]) a
  have hb := evalsBig_wordDigits (S := #[]) b
  refine Computes.bind (computesBig_mulP _ _ ha hb)
    fun S1 prod hS1 hprod => ?_
  refine Computes.bind (computesPair_divmodP qDigits prod 16 9 512
    (evalsBig_constDigits q 8) hprod)
    fun S2 qr hS2 hqr => ?_
  exact Computes.pure (evalsV_pairBitsOut hqr.2 hqr.1)

def mulModQIR (a b : Word 254) : Witgen.WitgenIR K 509 := sealIR (mulModQProgram a b)
theorem isIR_mulModQIR (a b : Word 254) : Challenge.WitgenIR.IsIR (mulModQIR a b) := isIR_sealIR _

theorem eval_mulModQIR (a b : Word 254) (env : ProverEnvironment K) :
    (mulModQIR a b).eval env = mulModQValue a b env := by
  rw [mulModQIR, sealIR_eq]
  exact (computesV_mulModQProgram a b).toIR env

theorem eval_mulModQIR_congr (a b : Word 254) {env env' : ProverEnvironment K}
    (h1 : ∀ i (hi : i < 254), a[i].eval env.toEnvironment = a[i].eval env'.toEnvironment)
    (h2 : ∀ i (hi : i < 254), b[i].eval env.toEnvironment = b[i].eval env'.toEnvironment) :
    (mulModQIR a b).eval env = (mulModQIR a b).eval env' := by
  rw [eval_mulModQIR, eval_mulModQIR]
  simp only [mulModQValue, wordVal_congr a h1, wordVal_congr b h2]

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen
