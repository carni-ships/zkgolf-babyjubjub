import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen

/-!
# Deferred-Y RNS Witness Generators (`WitgenIR K 514`)

Provides two sealed `WitgenIR (F p2) 514` witness programs (each emitting a 254-bit value
and a 260-bit offset quotient) for deferred-`Y` Montgomery addition over the 27-modulus RNS:
- `divModQDeferredIR x1 y1 q1 x2 y2`: computes `(lam, k1Off)` where `lam = (y2 - y1) / (x2 - x1) mod q`
  and `lam * (x2 - x1) + (y1 + (q1 - qOff) * q) - y2 - q * k1Off + qOff * q = 0` in `ℤ`.
- `montY3DeferredIR lam x1 x3 y1 q1`: computes `(y3, qNext)` where `y3 < q` and
  `y3 + (qNext - qOff) * q = lam * (x1 - x3) - (y1 + (q1 - qOff) * q)` in `ℤ`.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns

set_option maxRecDepth 4096
set_option exponentiation.threshold 600

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen
open Solution.BabyJubJubScalarMulFixedBaseGF2.WitgenNat
open Solution.BabyJubJubScalarMulFixedBaseGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontFermat

/-! ## 1. Offsets, 260-bit word digits, and 514-bit output packing -/

def qOff : ℕ := 2 ^ 258
def baseOff : ℕ := 2 ^ 254

theorem qOff_lt_base9 : qOff < base ^ 9 := by
  rw [base_pow, qOff, W]; decide

theorem two_qOff_lt_base9 : 2 * qOff < base ^ 9 := by
  rw [base_pow, qOff, W]; decide

theorem pow259_lt_base9 : 2 ^ 259 < base ^ 9 := by rw [base_pow, W]; decide

theorem pow260_lt_base9 : 2 ^ 260 < base ^ 9 := by
  rw [base_pow, W]; exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem baseOff_lt_base9 : baseOff < base ^ 9 := by
  rw [base_pow, baseOff, W]; exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem baseOff_mul_q_lt_pow508 : baseOff * q < 2 ^ 508 := by
  rw [baseOff]
  calc 2 ^ 254 * q < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul_of_pos_left q_lt_2_254 (by positivity)
    _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm

theorem baseOff_mul_q_lt_base16 : baseOff * q < base ^ 16 := by
  rw [base_pow, W]
  exact lt_trans baseOff_mul_q_lt_pow508 (Nat.pow_lt_pow_right (by decide) (by decide))

theorem pow288_le_base9 : 2 ^ 288 ≤ base ^ 9 := by rw [base_pow]; simp [W]

private theorem two_mul_pow254_lt_pow288 : 2 * 2 ^ 254 < 2 ^ 288 := by
  calc 2 * 2 ^ 254 = 2 ^ 255 := by rw [← pow_succ']
    _ < 2 ^ 288 := Nat.pow_lt_pow_right (by decide) (by decide)

private theorem pow508_add_pow254_add_pow508_lt_pow512 : 2 ^ 508 + 2 ^ 254 + 2 ^ 508 < 2 ^ 512 := by
  have h1 : 2 ^ 254 < 2 ^ 508 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h3 : 2 ^ 508 * 4 = 2 ^ 510 := by
    calc 2 ^ 508 * 4 = 2 ^ 508 * 2 ^ 2 := by norm_num
      _ = 2 ^ (508 + 2) := (pow_add 2 508 2).symm
  have h4 : 2 ^ 510 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h2 : 2 ^ 508 + 2 ^ 254 + 2 ^ 508 < 2 ^ 508 * 4 := by
    have hp : 0 < 2 ^ 508 := Nat.two_pow_pos 508
    calc 2 ^ 508 + 2 ^ 254 + 2 ^ 508
        < 2 ^ 508 + 2 ^ 508 + 2 ^ 508 := Nat.add_lt_add_right (Nat.add_lt_add_left h1 _) _
      _ < 2 ^ 508 + 2 ^ 508 + 2 ^ 508 + 2 ^ 508 := Nat.lt_add_of_pos_right hp
      _ = 2 ^ 508 * 4 := by ring
  exact lt_trans h2 (h3.symm ▸ h4)

private theorem pow508_add_pow508_lt_pow512 : 2 ^ 508 + 2 ^ 508 < 2 ^ 512 := by
  have h1 : 2 ^ 508 + 2 ^ 508 = 2 ^ 509 := by rw [pow_succ']; omega
  exact h1 ▸ Nat.pow_lt_pow_right (by decide) (by decide)

private theorem mul_lt_pow508 {a b : ℕ} (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) : a * b < 2 ^ 508 := by
  calc a * b < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm

/-- Read a `Word 259` into 9 32-bit limbs (zero steps). -/
def wordDigits260 (w : Word 259) : List (U64Expr K) :=
  limbsDigits 1 w.toList 9

theorem evalsBig_wordDigits260 {S : Array (Step K)} (w : Word 259) :
    EvalsBig S (wordDigits260 w) (fun env => ofNat (wordVal env.toEnvironment w) 9) :=
  (evalsBig_limbsDigits (by norm_num) w.toList 9).congr fun env => by
    rw [limbsVal_word]

/-- Emit a `(254, 260)`-bit pair `VExpr K 514` from two big-nat digit lists. -/
def pairBits514Out (a b : List (U64Expr K)) : VExpr K 513 :=
  .lit (Vector.ofFn fun j : Fin 513 =>
    if j.val < 254 then limbF a j.val 1 else limbF b (j.val - 254) 1)

/-- Expected 514-bit `Vector K 513` for a pair of natural numbers `(va, vb)`. -/
def pairBits514Vec (va vb : ℕ) : Vector K 513 :=
  Vector.ofFn fun j : Fin 513 =>
    if j.val < 254 then ((va / 2 ^ j.val % 2 : ℕ) : K)
    else ((vb / 2 ^ (j.val - 254) % 2 : ℕ) : K)

theorem evalsV_pairBits514Out {S : Array (Step K)} {a b : List (U64Expr K)} {av bv}
    (ha : EvalsBig S a av) (hb : EvalsBig S b bv) :
    EvalsV S (pairBits514Out a b) (fun env => pairBits514Vec (lval (av env)) (lval (bv env))) :=
  EvalsV.lit fun k hk => by
    simp only [pairBits514Vec, Vector.getElem_ofFn]
    split_ifs with hlt
    · simpa [pow_one] using evalsF_limbF ha k 1
    · simpa [pow_one] using evalsF_limbF hb (k - 254) 1

theorem wordVal_pairBits514_fst (env : Environment K) {w : Word 513} {va vb : ℕ}
    (hva : va < 2 ^ 254)
    (hw : ∀ i (hi : i < 513), w[i].eval env = (pairBits514Vec va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega)) = va := by
  rw [← Nat.mod_eq_of_lt hva, ← wordVal_constWord env 254 va]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw i (by omega), pairBits514Vec, hi, ↓reduceIte,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : va / 2 ^ i % 2 = 0 ∨ va / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

theorem wordVal_pairBits514_snd (env : Environment K) {w : Word 513} {va vb : ℕ}
    (hvb : vb < 2 ^ 259)
    (hw : ∀ i (hi : i < 513), w[i].eval env = (pairBits514Vec va vb)[i]) :
    wordVal env (Vector.ofFn fun i : Fin 259 => w[254 + i.val]'(by omega)) = vb := by
  rw [← Nat.mod_eq_of_lt hvb, ← wordVal_constWord env 259 vb]
  apply wordVal_ext
  intro i hi
  simp only [Vector.getElem_ofFn, hw (254 + i) (by omega), pairBits514Vec,
    show ¬ (254 + i < 254) by omega, ↓reduceIte, show 254 + i - 254 = i by omega,
    constWord, constBit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : vb / 2 ^ i % 2 = 0 ∨ vb / 2 ^ i % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · simp [h0, Expression.eval]
  · simp [h1, Expression.eval]

/-! ## 2. Private `WitgenNat` arithmetic helpers -/

private theorem ofNat_spec {v k : ℕ} (hv : v < base ^ k) :
    Bounded (ofNat v k) ∧ (ofNat v k).length = k ∧ lval (ofNat v k) = v :=
  ⟨bounded_ofNat v k, length_ofNat v k, lval_ofNat_of_lt hv⟩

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

private theorem evalsBig_take {S : Array (Step K)} {ds : List (U64Expr K)} {dv}
    (h : EvalsBig S ds dv) (n : ℕ) :
    EvalsBig S (ds.take n) (fun env => (dv env).take n) := by
  refine ⟨fun env => by simp [h.1 env], fun env d hd => h.2.1 env d (List.mem_of_mem_take hd), ?_⟩
  intro k hk
  have hk_n : k < n := by have := List.length_take (l := ds) (i := n); omega
  have hk_ds : k < ds.length := by have := List.length_take (l := ds) (i := n); omega
  have he := h.2.2 k hk_ds
  rw [List.getElem_take]
  exact he.congr fun env => by
    have hlen : k < (dv env).length := by rw [h.1 env]; exact hk_ds
    have hlenT : k < ((dv env).take n).length := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem _ _ hlenT, List.getD_eq_getElem _ _ hlen, List.getElem_take]

private theorem lval_take_eq_of_lt : ∀ (k : ℕ) (ds : List ℕ),
    lval ds < base ^ k → lval (ds.take k) = lval ds
  | 0, [], _ => rfl
  | 0, d :: ds, h => by
    simp only [pow_zero, lval_cons] at h
    have hd0 : d = 0 := by omega
    have hds0 : lval ds = 0 := by
      have hb : 0 < base := GF2Witgen.base_pos
      nlinarith
    simp [lval_cons, hd0, hds0]
  | k + 1, [], _ => rfl
  | k + 1, d :: ds, h => by
    simp only [List.take_succ_cons, lval_cons]
    have hlt : lval ds < base ^ k := by
      simp only [lval_cons, pow_succ'] at h
      have hb : 0 < base := GF2Witgen.base_pos
      nlinarith
    rw [lval_take_eq_of_lt k ds hlt]

private theorem bounded_take {ds : List ℕ} (h : Bounded ds) (k : ℕ) : Bounded (ds.take k) :=
  fun d hd => h d (List.mem_of_mem_take hd)

private theorem divIter_bounded_len (n x : List ℕ) (bits : ℕ) (q0 r0 : List ℕ)
    (hn : Bounded n) (hq0 : Bounded q0) (hr0 : Bounded r0) :
    ∀ j, Bounded (divIter n x bits q0 r0 j).1 ∧ Bounded (divIter n x bits q0 r0 j).2 ∧
      (divIter n x bits q0 r0 j).1.length = q0.length ∧
      (divIter n x bits q0 r0 j).2.length = r0.length
  | 0 => ⟨hq0, hr0, rfl, rfl⟩
  | j + 1 => by
    obtain ⟨hbq, hbr, hlq, hlr⟩ := divIter_bounded_len n x bits q0 r0 hn hq0 hr0 j
    simp only [divIter]
    have hbit : WitgenNat.bitAt x (bits - 1 - j) < 2 := by
      unfold WitgenNat.bitAt; exact Nat.mod_lt _ (by decide)
    obtain ⟨hbq', hbr', hlq', hlr'⟩ := divStep_bounded hn hbq hbr hbit
    exact ⟨hbq', hbr', hlq'.trans hlq, hlr'.trans hlr⟩

private theorem divmod_bounded_len (n x : List ℕ) (qlen rlen bits : ℕ) (hn : Bounded n) :
    Bounded (divmod n x qlen rlen bits).1 ∧ Bounded (divmod n x qlen rlen bits).2 ∧
      (divmod n x qlen rlen bits).1.length = qlen ∧
      (divmod n x qlen rlen bits).2.length = rlen := by
  have hrep : ∀ k, Bounded (List.replicate k 0) := fun k d hd => by
    rw [List.mem_replicate] at hd; rw [hd.2]; exact GF2Witgen.base_pos
  have h := divIter_bounded_len n x bits (List.replicate qlen 0) (List.replicate rlen 0)
    hn (hrep qlen) (hrep rlen) bits
  simpa [divmod] using h

/-! ## 3. `subModQProg`: `(a + q - b) % q` as 8 limbs -/

def subModQProg (aD bD : List (U64Expr K)) : M K (List (U64Expr K)) := do
  let aq ← addP aD qDigits (uc 0)
  let diffB ← subP aq bD (uc 0)
  let qr ← divmodP qDigits diffB.1 9 9 288
  return qr.2.take 8

def subModQRaw (aD bD : List ℕ) : List ℕ :=
  let aq := addc aD (ofNat q 8) 0
  let diff := subb aq bD 0
  ((divmod (ofNat q 8) diff 9 9 288).2).take 8

theorem subModQRaw_bounded_len (aD bD : List ℕ) :
    Bounded (subModQRaw aD bD) ∧ (subModQRaw aD bD).length = 8 := by
  unfold subModQRaw
  dsimp only []
  have h := divmod_bounded_len (ofNat q 8) (subb (addc aD (ofNat q 8) 0) bD 0) 9 9 288 (bounded_ofNat q 8)
  exact ⟨bounded_take h.2.1 8, by rw [List.length_take, h.2.2.2]; norm_num⟩

private theorem subModQRaw_spec {va vb : ℕ} (ha : va < q) (hb : vb < q) :
    let r := subModQRaw (ofNat va 8) (ofNat vb 8)
    Bounded r ∧ r.length = 8 ∧ lval r = (va + q - vb) % q := by
  dsimp only [subModQRaw]
  have ha8 := ofNat_spec (lt_trans ha q_lt_base8)
  have hb8 := ofNat_spec (lt_trans hb q_lt_base8)
  have hq8 := ofNat_spec q_lt_base8
  have haqB : Bounded (addc (ofNat va 8) (ofNat q 8) 0) :=
    bounded_addc _ _ 0 ha8.1 hq8.1 GF2Witgen.base_pos
  have haqV : lval (addc (ofNat va 8) (ofNat q 8) 0) = va + q := by
    rw [lval_addc, ha8.2.2, hq8.2.2, add_zero]
  have hlen : (ofNat vb 8).length ≤ (addc (ofNat va 8) (ofNat q 8) 0).length := by
    rw [length_addc, ha8.2.1, hb8.2.1, hq8.2.1]; omega
  have hge : lval (ofNat vb 8) ≤ lval (addc (ofNat va 8) (ofNat q 8) 0) := by
    rw [hb8.2.2, haqV]; omega
  have hdiff := subb_exact haqB hb8.1 hge hlen
  rw [haqV, hb8.2.2] at hdiff
  have hlt : lval (subb (addc (ofNat va 8) (ofNat q 8) 0) (ofNat vb 8) 0) < 2 ^ 288 := by
    rw [hdiff.2]
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have h288 := two_mul_pow254_lt_pow288
    omega
  have hdm := divmod_spec (ofNat q 8) _ 288 9 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hlt pow288_le_base9
  have hrlt : lval (divmod (ofNat q 8) (subb (addc (ofNat va 8) (ofNat q 8) 0) (ofNat vb 8) 0) 9 9 288).2 < base ^ 8 := by
    rw [hdm.2.2.2.2.2, hq8.2.2]
    exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8
  refine ⟨bounded_take hdm.2.1 8, ?_, ?_⟩
  · rw [List.length_take, hdm.2.2.2.1]; norm_num
  · rw [lval_take_eq_of_lt 8 _ hrlt, hdm.2.2.2.2.2, hdiff.2, hq8.2.2]

theorem computesBig_subModQProg {S : Array (Step K)} {aD bD : List (U64Expr K)} {av bv}
    (ha : EvalsBig S aD av) (hb : EvalsBig S bD bv) :
    ComputesBig S (subModQProg aD bD) (fun env => subModQRaw (av env) (bv env)) := by
  unfold subModQProg
  refine Computes.bind (computesBig_addP aD qDigits (uc 0) ha
    (evalsBig_constDigits q 8) (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S1 aq hS1 haq => ?_
  refine Computes.bind (computesBigU_subP aq bD (uc 0) haq (hb.mono hS1)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S2 diffB hS2 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 9 9 288
    (evalsBig_constDigits q 8) hdiff.1) fun S3 qr hS3 hqr => ?_
  exact Computes.pure (evalsBig_take hqr.2 8)

/-! ## 4. `divModQDeferredIR`: `(lam, k1Off)` for deferred-`Y` slope -/

def divModQDeferredProgram (x1 y1 : Word 254) (q1 : Word 259) (x2 y2 : Word 254) :
    M K (VExpr K 513) := do
  let x1D := wordDigits x1
  let y1D := wordDigits y1
  let q1D := wordDigits260 q1
  let x2D := wordDigits x2
  let y2D := wordDigits y2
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
  let kOffB ← subP kSum (constDigits baseOff 9) (uc 0)
  return pairBits514Out lamD kOffB.1

def divModQDeferredRaw (vx1 vy1 vq1 vx2 vy2 : ℕ) : ℕ × ℕ :=
  let dxD := subModQRaw (ofNat vx2 8) (ofNat vx1 8)
  let dyD := subModQRaw (ofNat vy2 8) (ofNat vy1 8)
  let lamD := digitsOfLimbs (quotientLimbs (limbsOfDigits dyD) (limbsOfDigits dxD))
  let p2 := WitgenNat.mul lamD (ofNat vx2 8)
  let p1 := WitgenNat.mul lamD (ofNat vx1 8)
  let num := addc (addc p2 (ofNat vy1 8) 0) (ofNat (baseOff * q) 16) 0
  let den := addc p1 (ofNat vy2 8) 0
  let diff := subb num den 0
  let kBase := (divmod (ofNat q 8) diff 16 9 512).1
  let kOff := subb (addc kBase (ofNat vq1 9) 0) (ofNat baseOff 9) 0
  (lval lamD, lval kOff)

def divModQDeferredValue (x1 y1 : Word 254) (q1 : Word 259) (x2 y2 : Word 254)
    (env : ProverEnvironment K) : Vector K 513 :=
  let p := divModQDeferredRaw (wordVal env.toEnvironment x1) (wordVal env.toEnvironment y1)
    (wordVal env.toEnvironment q1) (wordVal env.toEnvironment x2) (wordVal env.toEnvironment y2)
  pairBits514Vec p.1 p.2

private theorem mul_add_lt_qq {a b c m : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    a * b + c < m * m := by
  have h1 : a * b ≤ (m - 1) * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (m - 1) * (m - 1) + m ≤ m * m := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.succ_mul, Nat.mul_succ]
  omega

theorem divModQDeferredRaw_spec {vx1 vy1 vq1 vx2 vy2 : ℕ}
    (hx1 : vx1 < q) (hy1 : vy1 < q) (hx2 : vx2 < q) (hy2 : vy2 < q)
    (hne : (vx1 : Fq) ≠ (vx2 : Fq))
    (hq1_lo : 2 * q ≤ vq1) (hq1_hi : vq1 + 2 * q < 2 ^ 259) :
    let (vlam, vk1Off) := divModQDeferredRaw vx1 vy1 vq1 vx2 vy2
    vlam < q ∧ vk1Off < 2 ^ 259 ∧
    (vlam : ℤ) * ((vx2 : ℤ) - (vx1 : ℤ)) +
      ((vy1 : ℤ) + ((vq1 : ℤ) - (qOff : ℤ)) * (q : ℤ)) - (vy2 : ℤ) -
      (q : ℤ) * (vk1Off : ℤ) + (qOff : ℤ) * (q : ℤ) = 0 := by
  dsimp only [divModQDeferredRaw]
  set dxD := subModQRaw (ofNat vx2 8) (ofNat vx1 8)
  set dyD := subModQRaw (ofNat vy2 8) (ofNat vy1 8)
  have hdx := subModQRaw_spec hx2 hx1
  have hdy := subModQRaw_spec hy2 hy1
  set dxL := limbsOfDigits dxD
  set dyL := limbsOfDigits dyD
  have hdxL := limbsOfDigits_spec hdx.1 hdx.2.1
  have hdyL := limbsOfDigits_spec hdy.1 hdy.2.1
  set lamL := quotientLimbs dyL dxL
  set lamD := digitsOfLimbs lamL
  have hqSpec := quotientLimbs_spec dyL dxL hdyL.1 hdxL.1
  have hlamB : Bounded lamD := bounded_digitsOfLimbs hqSpec.1
  have hlamVal : lval lamD = lamL.toNat := lval_digitsOfLimbs lamL
  have hdxFq : ((lval dxD : ℕ) : Fq) = (vx2 : Fq) - (vx1 : Fq) := by
    rw [hdx.2.2, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  have hdyFq : ((lval dyD : ℕ) : Fq) = (vy2 : Fq) - (vy1 : Fq) := by
    rw [hdy.2.2, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  have hdxNe : ((lval dxD : ℕ) : Fq) ≠ 0 := by
    rw [hdxFq]; exact sub_ne_zero.mpr hne.symm
  have hlamEq : lamL.toNat = (((lval dyD : ℕ) : Fq) * ((lval dxD : ℕ) : Fq)⁻¹).val := by
    rw [hqSpec.2, hdyL.2, hdxL.2]
  have hlamLt : lamL.toNat < q := by rw [hlamEq]; exact ZMod.val_lt _
  have hlamFq : (lamL.toNat : Fq) * ((vx2 : Fq) - (vx1 : Fq)) = (vy2 : Fq) - (vy1 : Fq) := by
    rw [← hdxFq, ← hdyFq, hlamEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdxNe, mul_one]
  have hx1_8 := ofNat_spec (k := 8) (lt_trans hx1 q_lt_base8)
  have hy1_8 := ofNat_spec (k := 8) (lt_trans hy1 q_lt_base8)
  have hx2_8 := ofNat_spec (k := 8) (lt_trans hx2 q_lt_base8)
  have hy2_8 := ofNat_spec (k := 8) (lt_trans hy2 q_lt_base8)
  have hq8 := ofNat_spec (k := 8) q_lt_base8
  have hq1_9 := ofNat_spec (k := 9) (lt_trans (by omega : vq1 < 2 ^ 259) pow259_lt_base9)
  have hbq16 := ofNat_spec (k := 16) baseOff_mul_q_lt_base16
  have hb9 := ofNat_spec (k := 9) baseOff_lt_base9
  set p2 := WitgenNat.mul lamD (ofNat vx2 8)
  set p1 := WitgenNat.mul lamD (ofNat vx1 8)
  set num1 := addc p2 (ofNat vy1 8) 0
  set num := addc num1 (ofNat (baseOff * q) 16) 0
  set den := addc p1 (ofNat vy2 8) 0
  set diff := subb num den 0
  have hp2B : Bounded p2 := bounded_mul _ _ hlamB hx2_8.1
  have hp2V : lval p2 = lamL.toNat * vx2 := by rw [lval_mul, hlamVal, hx2_8.2.2]
  have hp1B : Bounded p1 := bounded_mul _ _ hlamB hx1_8.1
  have hp1V : lval p1 = lamL.toNat * vx1 := by rw [lval_mul, hlamVal, hx1_8.2.2]
  have hnum1B : Bounded num1 := bounded_addc _ _ 0 hp2B hy1_8.1 GF2Witgen.base_pos
  have hnum1V : lval num1 = lamL.toNat * vx2 + vy1 := by rw [lval_addc, hp2V, hy1_8.2.2, add_zero]
  have hnumB : Bounded num := bounded_addc _ _ 0 hnum1B hbq16.1 GF2Witgen.base_pos
  have hnumV : lval num = lamL.toNat * vx2 + vy1 + baseOff * q := by
    rw [lval_addc, hnum1V, hbq16.2.2, add_zero]
  have hdenB : Bounded den := bounded_addc _ _ 0 hp1B hy2_8.1 GF2Witgen.base_pos
  have hdenV : lval den = lamL.toNat * vx1 + vy2 := by rw [lval_addc, hp1V, hy2_8.2.2, add_zero]
  have hq_lt_baseOff : q < baseOff := q_lt_2_254
  have hden_lt_qq : lamL.toNat * vx1 + vy2 < q * q := mul_add_lt_qq hlamLt hx1 hy2
  have hnum1_lt_qq : lamL.toNat * vx2 + vy1 < q * q := mul_add_lt_qq hlamLt hx2 hy1
  have hqq_le_bq : q * q ≤ baseOff * q := Nat.mul_le_mul_right q (Nat.le_of_lt hq_lt_baseOff)
  have hge_diff : lval den ≤ lval num := by rw [hdenV, hnumV]; omega
  have hlamNe : lamD ≠ [] := by simp [lamD, digitsOfLimbs]
  have hlen_diff : den.length ≤ num.length := by
    rw [length_addc, length_addc, length_addc, length_mul_eq _ _ hlamNe, length_mul_eq _ _ hlamNe,
        hx1_8.2.1, hx2_8.2.1, hy1_8.2.1, hy2_8.2.1, hbq16.2.1]; omega
  have hdiff := subb_exact hnumB hdenB hge_diff hlen_diff
  rw [hnumV, hdenV] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    have h1 : lamL.toNat * vx2 < 2 ^ 508 := mul_lt_pow508 (lt_trans hlamLt q_lt_2_254) (lt_trans hx2 q_lt_2_254)
    have h2 : baseOff * q < 2 ^ 508 := baseOff_mul_q_lt_pow508
    have h3 : vy1 < 2 ^ 254 := lt_trans hy1 q_lt_2_254
    have h4 := pow508_add_pow254_add_pow508_lt_pow512
    omega
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
  set kBase := (divmod (ofNat q 8) diff 16 9 512).1
  have hkBaseV : lval kBase = (lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2)) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hdiffMod0 : (lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2)) % q = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub (by omega)]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    linear_combination hlamFq
  have hkBaseMul : lval kBase * q = lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2) := by
    rw [hkBaseV]
    have := Nat.div_add_mod (lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2)) q
    rw [hdiffMod0, add_zero, mul_comm] at this
    exact this
  have hkBase_lo : baseOff - q ≤ lval kBase := by
    have hsub_mul : (baseOff - q) * q + q * q = baseOff * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hq_lt_baseOff)]
    have h1 : (baseOff - q) * q + (lamL.toNat * vx1 + vy2) ≤ lamL.toNat * vx2 + vy1 + baseOff * q := by
      refine le_trans (Nat.add_le_add_left (Nat.le_of_lt hden_lt_qq) _) ?_
      rw [hsub_mul]; exact Nat.le_add_left _ _
    have : (baseOff - q) * q ≤ lval kBase * q := by rw [hkBaseMul]; exact Nat.le_sub_of_add_le h1
    exact Nat.le_of_mul_le_mul_right this q_pos
  have hkBase_hi : lval kBase ≤ baseOff + q := by
    have hadd_mul : (baseOff + q) * q = baseOff * q + q * q := Nat.add_mul baseOff q q
    have h1 : lamL.toNat * vx2 + vy1 + baseOff * q ≤ baseOff * q + q * q := by
      rw [Nat.add_comm (baseOff * q)]; exact Nat.add_le_add_right (Nat.le_of_lt hnum1_lt_qq) _
    have : lval kBase * q ≤ (baseOff + q) * q := by
      rw [hkBaseMul, hadd_mul]; exact le_trans (Nat.sub_le _ _) h1
    exact Nat.le_of_mul_le_mul_right this q_pos
  set kSum := addc kBase (ofNat vq1 9) 0
  set kOff := subb kSum (ofNat baseOff 9) 0
  have hkSumB : Bounded kSum := bounded_addc _ _ 0 hdm.1 hq1_9.1 GF2Witgen.base_pos
  have hkSumV : lval kSum = lval kBase + vq1 := by rw [lval_addc, hq1_9.2.2, add_zero]
  have hkOff_ge : lval (ofNat baseOff 9) ≤ lval kSum := by
    rw [hb9.2.2, hkSumV]; omega
  have hkOff_len : (ofNat baseOff 9).length ≤ kSum.length := by
    rw [length_addc, hdm.2.2.1, hq1_9.2.1, hb9.2.1]; omega
  have hkOff := subb_exact hkSumB hb9.1 hkOff_ge hkOff_len
  rw [hkSumV, hb9.2.2] at hkOff
  refine ⟨by rw [hlamVal]; exact hlamLt, ?_, ?_⟩
  · rw [hkOff.2]; omega
  · rw [hlamVal, hkOff.2]
    have hmulZ : (lval kBase : ℤ) * (q : ℤ) =
        (lamL.toNat : ℤ) * (vx2 : ℤ) + (vy1 : ℤ) + (baseOff : ℤ) * (q : ℤ) -
        ((lamL.toNat : ℤ) * (vx1 : ℤ) + (vy2 : ℤ)) := by
      have hsub : lamL.toNat * vx1 + vy2 ≤ lamL.toNat * vx2 + vy1 + baseOff * q := by omega
      have h := congrArg (Nat.cast : ℕ → ℤ) hkBaseMul
      push_cast [Nat.cast_sub hsub] at h
      exact h
    have hsub2 : baseOff ≤ lval kBase + vq1 := by omega
    have hcast2 : ((lval kBase + vq1 - baseOff : ℕ) : ℤ) = (lval kBase : ℤ) + (vq1 : ℤ) - (baseOff : ℤ) := by
      rw [Nat.cast_sub hsub2]; push_cast; ring
    rw [hcast2]
    linear_combination -hmulZ

def dummyProverEnv : ProverEnvironment K := ⟨⟨fun _ => 0, fun _ _ => #[]⟩, default⟩

theorem computesV_divModQDeferredProgram (x1 y1 : Word 254) (q1 : Word 259) (x2 y2 : Word 254) :
    ComputesV #[] (divModQDeferredProgram x1 y1 q1 x2 y2) (divModQDeferredValue x1 y1 q1 x2 y2) := by
  unfold divModQDeferredProgram
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hy1 := evalsBig_wordDigits (S := #[]) y1
  have hq1 := evalsBig_wordDigits260 (S := #[]) q1
  have hx2 := evalsBig_wordDigits (S := #[]) x2
  have hy2 := evalsBig_wordDigits (S := #[]) y2
  refine Computes.bind (computesBig_subModQProg hx2 hx1) fun S1 dxD hS1 hdx => ?_
  refine Computes.bind (computesBig_subModQProg (hy2.mono hS1) (hy1.mono hS1)) fun S2 dyD hS2 hdy => ?_
  have hdxLen : dxD.length = 8 := by
    rw [← hdx.1 dummyProverEnv]; exact (subModQRaw_bounded_len _ _).2
  have hdyLen : dyD.length = 8 := by
    rw [← hdy.1 dummyProverEnv]; exact (subModQRaw_bounded_len _ _).2
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList hdy hdyLen) (evalsL8_ofList (hdx.mono hS2) hdxLen))
    fun S3 lamL hS3 hlamL => ?_
  have hlamB : ∀ env : ProverEnvironment K,
      (quotientLimbs (limbsOfDigits (subModQRaw (ofNat (wordVal env.toEnvironment y2) 8) (ofNat (wordVal env.toEnvironment y1) 8)))
        (limbsOfDigits (subModQRaw (ofNat (wordVal env.toEnvironment x2) 8) (ofNat (wordVal env.toEnvironment x1) 8)))).Bounded := by
    intro env
    have h1 := subModQRaw_bounded_len (ofNat (wordVal env.toEnvironment y2) 8) (ofNat (wordVal env.toEnvironment y1) 8)
    have h2 := subModQRaw_bounded_len (ofNat (wordVal env.toEnvironment x2) 8) (ofNat (wordVal env.toEnvironment x1) 8)
    exact (quotientLimbs_spec _ _ (limbsOfDigits_spec h1.1 h1.2).1 (limbsOfDigits_spec h2.1 h2.2).1).1
  have hlamBig := evalsBig_toList hlamL hlamB
  have h13 := (hS1.trans hS2).trans hS3
  refine Computes.bind (computesBig_mulP _ _ hlamBig (hx2.mono h13)) fun S4 p2 hS4 hp2 => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlamBig.mono hS4) (hx1.mono (h13.trans hS4))) fun S5 p1 hS5 hp1 => ?_
  have h15 := (h13.trans hS4).trans hS5
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp2.mono hS5) (hy1.mono h15)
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
  refine Computes.bind (computesBig_addP _ _ (uc 0) hqr.1 (hq1.mono h1_10)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S11 kSum hS11 hkSum => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hkSum (evalsBig_constDigits baseOff 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S12 kOffB hS12 hkOff => ?_
  have h3_12 := (((((((hS4.trans hS5).trans h57).trans hS8).trans hS9).trans hS10).trans hS11).trans hS12)
  exact Computes.pure ((evalsV_pairBits514Out (hlamBig.mono h3_12) hkOff.1).congr fun env => by
    simp only [divModQDeferredValue, divModQDeferredRaw])

def divModQDeferredIR (x1 y1 : Word 254) (q1 : Word 259) (x2 y2 : Word 254) :
    Witgen.WitgenIR K 513 := sealIR (divModQDeferredProgram x1 y1 q1 x2 y2)

theorem isIR_divModQDeferredIR (x1 y1 : Word 254) (q1 : Word 259) (x2 y2 : Word 254) :
    Challenge.WitgenIR.IsIR (divModQDeferredIR x1 y1 q1 x2 y2) := isIR_sealIR _

theorem eval_divModQDeferredIR (x1 y1 : Word 254) (q1 : Word 259) (x2 y2 : Word 254)
    (env : ProverEnvironment K) :
    (divModQDeferredIR x1 y1 q1 x2 y2).eval env = divModQDeferredValue x1 y1 q1 x2 y2 env := by
  rw [divModQDeferredIR, sealIR_eq]
  exact (computesV_divModQDeferredProgram x1 y1 q1 x2 y2).toIR env

theorem eval_divModQDeferredIR_congr (x1 y1 : Word 254) (q1 : Word 259) (x2 y2 : Word 254)
    {env env' : ProverEnvironment K}
    (hx1 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (hy1 : ∀ i (hi : i < 254), y1[i].eval env.toEnvironment = y1[i].eval env'.toEnvironment)
    (hq1 : ∀ i (hi : i < 259), q1[i].eval env.toEnvironment = q1[i].eval env'.toEnvironment)
    (hx2 : ∀ i (hi : i < 254), x2[i].eval env.toEnvironment = x2[i].eval env'.toEnvironment)
    (hy2 : ∀ i (hi : i < 254), y2[i].eval env.toEnvironment = y2[i].eval env'.toEnvironment) :
    (divModQDeferredIR x1 y1 q1 x2 y2).eval env =
    (divModQDeferredIR x1 y1 q1 x2 y2).eval env' := by
  rw [eval_divModQDeferredIR, eval_divModQDeferredIR]
  simp only [divModQDeferredValue, wordVal_congr x1 hx1, wordVal_congr y1 hy1,
    wordVal_congr q1 hq1, wordVal_congr x2 hx2, wordVal_congr y2 hy2]

def divModQDeferredSignedProgram (x1 y1 : Word 254) (q1 : Word 259) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) : M K (VExpr K 513) := do
  let x1D := wordDigits x1
  let y1D := wordDigits y1
  let q1D := wordDigits260 q1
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
  let kOffB ← subP kSum (constDigits baseOff 9) (uc 0)
  return pairBits514Out lamD kOffB.1

def divModQDeferredSignedValue (x1 y1 : Word 254) (q1 : Word 259) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) (env : ProverEnvironment K) : Vector K 513 :=
  let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
  let p := divModQDeferredRaw (wordVal env.toEnvironment x1) (wordVal env.toEnvironment y1)
    (wordVal env.toEnvironment q1) (wordVal env.toEnvironment x2) vy2
  pairBits514Vec p.1 p.2

theorem computesV_divModQDeferredSignedProgram (x1 y1 : Word 254) (q1 : Word 259) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) :
    ComputesV #[] (divModQDeferredSignedProgram x1 y1 q1 x2 sign v negV)
      (divModQDeferredSignedValue x1 y1 q1 x2 sign v negV) := by
  unfold divModQDeferredSignedProgram
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hy1 := evalsBig_wordDigits (S := #[]) y1
  have hq1 := evalsBig_wordDigits260 (S := #[]) q1
  have hx2 := evalsBig_wordDigits (S := #[]) x2
  have hv := evalsBig_wordDigits (S := #[]) v
  have hnegV := evalsBig_wordDigits (S := #[]) negV
  have hsign : EvalsU #[] (limbBitE 1 [sign] 0) (fun env => (sign.eval env.toEnvironment).val) := by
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
          (ofNat (wordVal env.toEnvironment y1) 8)))
        (limbsOfDigits (subModQRaw (ofNat (wordVal env.toEnvironment x2) 8) (ofNat (wordVal env.toEnvironment x1) 8)))).Bounded := by
    intro env
    have h1 : WitgenNat.Bounded (subModQRaw
          (if (sign.eval env.toEnvironment).val = 0 then ofNat (wordVal env.toEnvironment negV) 8
           else ofNat (wordVal env.toEnvironment v) 8)
          (ofNat (wordVal env.toEnvironment y1) 8)) ∧
        (subModQRaw
          (if (sign.eval env.toEnvironment).val = 0 then ofNat (wordVal env.toEnvironment negV) 8
           else ofNat (wordVal env.toEnvironment v) 8)
          (ofNat (wordVal env.toEnvironment y1) 8)).length = 8 := by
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
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hkSum (evalsBig_constDigits baseOff 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S12 kOffB hS12 hkOff => ?_
  have h3_12 := (((((((hS4.trans hS5).trans h57).trans hS8).trans hS9).trans hS10).trans hS11).trans hS12)
  exact Computes.pure ((evalsV_pairBits514Out (hlamBig.mono h3_12) hkOff.1).congr fun env => by
    simp only [divModQDeferredSignedValue, divModQDeferredRaw]
    split_ifs <;> rfl)

def divModQDeferredSignedIR (x1 y1 : Word 254) (q1 : Word 259) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) :
    Witgen.WitgenIR K 513 := sealIR (divModQDeferredSignedProgram x1 y1 q1 x2 sign v negV)

theorem isIR_divModQDeferredSignedIR (x1 y1 : Word 254) (q1 : Word 259) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) :
    Challenge.WitgenIR.IsIR (divModQDeferredSignedIR x1 y1 q1 x2 sign v negV) := isIR_sealIR _

theorem eval_divModQDeferredSignedIR (x1 y1 : Word 254) (q1 : Word 259) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254) (env : ProverEnvironment K) :
    (divModQDeferredSignedIR x1 y1 q1 x2 sign v negV).eval env =
      divModQDeferredSignedValue x1 y1 q1 x2 sign v negV env := by
  rw [divModQDeferredSignedIR, sealIR_eq]
  exact (computesV_divModQDeferredSignedProgram x1 y1 q1 x2 sign v negV).toIR env

theorem eval_divModQDeferredSignedIR_congr (x1 y1 : Word 254) (q1 : Word 259) (x2 : Word 254)
    (sign : Wire) (v negV : Word 254)
    {env env' : ProverEnvironment K}
    (hx1 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (hy1 : ∀ i (hi : i < 254), y1[i].eval env.toEnvironment = y1[i].eval env'.toEnvironment)
    (hq1 : ∀ i (hi : i < 259), q1[i].eval env.toEnvironment = q1[i].eval env'.toEnvironment)
    (hx2 : ∀ i (hi : i < 254), x2[i].eval env.toEnvironment = x2[i].eval env'.toEnvironment)
    (hs : sign.eval env.toEnvironment = sign.eval env'.toEnvironment)
    (hv : ∀ i (hi : i < 254), v[i].eval env.toEnvironment = v[i].eval env'.toEnvironment)
    (hnegV : ∀ i (hi : i < 254), negV[i].eval env.toEnvironment = negV[i].eval env'.toEnvironment) :
    (divModQDeferredSignedIR x1 y1 q1 x2 sign v negV).eval env =
    (divModQDeferredSignedIR x1 y1 q1 x2 sign v negV).eval env' := by
  rw [eval_divModQDeferredSignedIR, eval_divModQDeferredSignedIR]
  simp only [divModQDeferredSignedValue, wordVal_congr x1 hx1, wordVal_congr y1 hy1,
    wordVal_congr q1 hq1, wordVal_congr x2 hx2, hs, wordVal_congr v hv, wordVal_congr negV hnegV]

/-! ## 4b. `divModQDeferredSignedP30IR`: `(lam, kBase)` for the first step (`q1 = qOff`) -/

def divModQDeferredSignedP30Program (x1 y1 x2 : Word 254)
    (sign : Wire) (v negV : Word 254) : M K (VExpr K 509) := do
  let x1D := wordDigits x1
  let y1D := wordDigits y1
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
  return pairBitsOut lamD qr.1

def divModQDeferredSignedP30Raw (vx1 vy1 vx2 vy2 : ℕ) : ℕ × ℕ :=
  let dxD := subModQRaw (ofNat vx2 8) (ofNat vx1 8)
  let dyD := subModQRaw (ofNat vy2 8) (ofNat vy1 8)
  let lamD := digitsOfLimbs (quotientLimbs (limbsOfDigits dyD) (limbsOfDigits dxD))
  let p2 := WitgenNat.mul lamD (ofNat vx2 8)
  let p1 := WitgenNat.mul lamD (ofNat vx1 8)
  let num := addc (addc p2 (ofNat vy1 8) 0) (ofNat (baseOff * q) 16) 0
  let den := addc p1 (ofNat vy2 8) 0
  let diff := subb num den 0
  let qBase := (divmod (ofNat q 8) diff 16 9 512).1
  (lval lamD, lval qBase)

def divModQDeferredSignedP30Value (x1 y1 x2 : Word 254)
    (sign : Wire) (v negV : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment negV else wordVal env.toEnvironment v
  let p := divModQDeferredSignedP30Raw (wordVal env.toEnvironment x1) (wordVal env.toEnvironment y1)
    (wordVal env.toEnvironment x2) vy2
  pairBitsVec p.1 p.2

theorem divModQDeferredSignedP30Raw_spec {vx1 vy1 vx2 vy2 : ℕ}
    (hx1 : vx1 < q) (hy1 : vy1 < q) (hx2 : vx2 < q) (hy2 : vy2 < q)
    (hne : (vx1 : Fq) ≠ (vx2 : Fq)) :
    let (vlam, vkBase) := divModQDeferredSignedP30Raw vx1 vy1 vx2 vy2
    vlam < q ∧ vkBase < 2 ^ 255 ∧
    (vlam : ℤ) * ((vx2 : ℤ) - (vx1 : ℤ)) + (vy1 : ℤ) - (vy2 : ℤ) -
      (q : ℤ) * (vkBase : ℤ) + (baseOff : ℤ) * (q : ℤ) = 0 := by
  dsimp only [divModQDeferredSignedP30Raw]
  set dxD := subModQRaw (ofNat vx2 8) (ofNat vx1 8)
  set dyD := subModQRaw (ofNat vy2 8) (ofNat vy1 8)
  have hdx := subModQRaw_spec hx2 hx1
  have hdy := subModQRaw_spec hy2 hy1
  set dxL := limbsOfDigits dxD
  set dyL := limbsOfDigits dyD
  have hdxL := limbsOfDigits_spec hdx.1 hdx.2.1
  have hdyL := limbsOfDigits_spec hdy.1 hdy.2.1
  set lamL := quotientLimbs dyL dxL
  set lamD := digitsOfLimbs lamL
  have hqSpec := quotientLimbs_spec dyL dxL hdyL.1 hdxL.1
  have hlamB : Bounded lamD := bounded_digitsOfLimbs hqSpec.1
  have hlamVal : lval lamD = lamL.toNat := lval_digitsOfLimbs lamL
  have hdxFq : ((lval dxD : ℕ) : Fq) = (vx2 : Fq) - (vx1 : Fq) := by
    rw [hdx.2.2, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  have hdyFq : ((lval dyD : ℕ) : Fq) = (vy2 : Fq) - (vy1 : Fq) := by
    rw [hdy.2.2, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  have hdxNe : ((lval dxD : ℕ) : Fq) ≠ 0 := by
    rw [hdxFq]; exact sub_ne_zero.mpr hne.symm
  have hlamEq : lamL.toNat = (((lval dyD : ℕ) : Fq) * ((lval dxD : ℕ) : Fq)⁻¹).val := by
    rw [hqSpec.2, hdyL.2, hdxL.2]
  have hlamLt : lamL.toNat < q := by rw [hlamEq]; exact ZMod.val_lt _
  have hlamFq : (lamL.toNat : Fq) * ((vx2 : Fq) - (vx1 : Fq)) = (vy2 : Fq) - (vy1 : Fq) := by
    rw [← hdxFq, ← hdyFq, hlamEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdxNe, mul_one]
  have hx1_8 := ofNat_spec (k := 8) (lt_trans hx1 q_lt_base8)
  have hy1_8 := ofNat_spec (k := 8) (lt_trans hy1 q_lt_base8)
  have hx2_8 := ofNat_spec (k := 8) (lt_trans hx2 q_lt_base8)
  have hy2_8 := ofNat_spec (k := 8) (lt_trans hy2 q_lt_base8)
  have hq8 := ofNat_spec (k := 8) q_lt_base8
  have hbq16 := ofNat_spec (k := 16) baseOff_mul_q_lt_base16
  set p2 := WitgenNat.mul lamD (ofNat vx2 8)
  set p1 := WitgenNat.mul lamD (ofNat vx1 8)
  set num1 := addc p2 (ofNat vy1 8) 0
  set num := addc num1 (ofNat (baseOff * q) 16) 0
  set den := addc p1 (ofNat vy2 8) 0
  set diff := subb num den 0
  have hp2B : Bounded p2 := bounded_mul _ _ hlamB hx2_8.1
  have hp2V : lval p2 = lamL.toNat * vx2 := by rw [lval_mul, hlamVal, hx2_8.2.2]
  have hp1B : Bounded p1 := bounded_mul _ _ hlamB hx1_8.1
  have hp1V : lval p1 = lamL.toNat * vx1 := by rw [lval_mul, hlamVal, hx1_8.2.2]
  have hnum1B : Bounded num1 := bounded_addc _ _ 0 hp2B hy1_8.1 GF2Witgen.base_pos
  have hnum1V : lval num1 = lamL.toNat * vx2 + vy1 := by rw [lval_addc, hp2V, hy1_8.2.2, add_zero]
  have hnumB : Bounded num := bounded_addc _ _ 0 hnum1B hbq16.1 GF2Witgen.base_pos
  have hnumV : lval num = lamL.toNat * vx2 + vy1 + baseOff * q := by
    rw [lval_addc, hnum1V, hbq16.2.2, add_zero]
  have hdenB : Bounded den := bounded_addc _ _ 0 hp1B hy2_8.1 GF2Witgen.base_pos
  have hdenV : lval den = lamL.toNat * vx1 + vy2 := by rw [lval_addc, hp1V, hy2_8.2.2, add_zero]
  have hq_lt_baseOff : q < baseOff := q_lt_2_254
  have hden_lt_qq : lamL.toNat * vx1 + vy2 < q * q := mul_add_lt_qq hlamLt hx1 hy2
  have hnum1_lt_qq : lamL.toNat * vx2 + vy1 < q * q := mul_add_lt_qq hlamLt hx2 hy1
  have hqq_le_bq : q * q ≤ baseOff * q := Nat.mul_le_mul_right q (Nat.le_of_lt hq_lt_baseOff)
  have hge_diff : lval den ≤ lval num := by rw [hdenV, hnumV]; omega
  have hlamNe : lamD ≠ [] := by simp [lamD, digitsOfLimbs]
  have hlen_diff : den.length ≤ num.length := by
    rw [length_addc, length_addc, length_addc, length_mul_eq _ _ hlamNe, length_mul_eq _ _ hlamNe,
        hx1_8.2.1, hx2_8.2.1, hy1_8.2.1, hy2_8.2.1, hbq16.2.1]; omega
  have hdiff := subb_exact hnumB hdenB hge_diff hlen_diff
  rw [hnumV, hdenV] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    have h1 : lamL.toNat * vx2 < 2 ^ 508 := mul_lt_pow508 (lt_trans hlamLt q_lt_2_254) (lt_trans hx2 q_lt_2_254)
    have h2 : baseOff * q < 2 ^ 508 := baseOff_mul_q_lt_pow508
    have h3 : vy1 < 2 ^ 254 := lt_trans hy1 q_lt_2_254
    have h4 := pow508_add_pow254_add_pow508_lt_pow512
    omega
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
  set kBase := (divmod (ofNat q 8) diff 16 9 512).1
  have hkBaseV : lval kBase = (lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2)) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hdiffMod0 : (lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2)) % q = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub (by omega)]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    linear_combination hlamFq
  have hkBaseMul : lval kBase * q = lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2) := by
    rw [hkBaseV]
    have := Nat.div_add_mod (lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2)) q
    rw [hdiffMod0, add_zero, mul_comm] at this
    exact this
  have hkBase_lo : baseOff - q ≤ lval kBase := by
    have hsub_mul : (baseOff - q) * q + q * q = baseOff * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hq_lt_baseOff)]
    have h1 : (baseOff - q) * q + (lamL.toNat * vx1 + vy2) ≤ lamL.toNat * vx2 + vy1 + baseOff * q := by
      refine le_trans (Nat.add_le_add_left (Nat.le_of_lt hden_lt_qq) _) ?_
      rw [hsub_mul]; exact Nat.le_add_left _ _
    have : (baseOff - q) * q ≤ lval kBase * q := by rw [hkBaseMul]; exact Nat.le_sub_of_add_le h1
    exact Nat.le_of_mul_le_mul_right this q_pos
  have hkBase_hi : lval kBase ≤ baseOff + q := by
    have hadd_mul : (baseOff + q) * q = baseOff * q + q * q := Nat.add_mul baseOff q q
    have h1 : lamL.toNat * vx2 + vy1 + baseOff * q ≤ baseOff * q + q * q := by
      rw [Nat.add_comm (baseOff * q)]; exact Nat.add_le_add_right (Nat.le_of_lt hnum1_lt_qq) _
    have : lval kBase * q ≤ (baseOff + q) * q := by
      rw [hkBaseMul, hadd_mul]; exact le_trans (Nat.sub_le _ _) h1
    exact Nat.le_of_mul_le_mul_right this q_pos
  refine ⟨by rw [hlamVal]; exact hlamLt, ?_, ?_⟩
  · have hb : baseOff + q < 2 ^ 255 := by unfold baseOff q; decide
    exact lt_of_le_of_lt hkBase_hi hb
  · rw [hlamVal]
    have hmulZ : (lval kBase : ℤ) * (q : ℤ) =
        (lamL.toNat : ℤ) * (vx2 : ℤ) + (vy1 : ℤ) + (baseOff : ℤ) * (q : ℤ) -
        ((lamL.toNat : ℤ) * (vx1 : ℤ) + (vy2 : ℤ)) := by
      have hsub : lamL.toNat * vx1 + vy2 ≤ lamL.toNat * vx2 + vy1 + baseOff * q := by omega
      have h := congrArg (Nat.cast : ℕ → ℤ) hkBaseMul
      push_cast [Nat.cast_sub hsub] at h
      exact h
    linear_combination -hmulZ

def divModQDeferredCompRaw (vx1 vy1 vq1 vx2 vy2 : ℕ) : ℕ × ℕ :=
  let dxD := subModQRaw (ofNat vx2 8) (ofNat vx1 8)
  let dyD := subModQRaw (ofNat vy2 8) (ofNat vy1 8)
  let lamD := digitsOfLimbs (quotientLimbs (limbsOfDigits dyD) (limbsOfDigits dxD))
  let p2 := WitgenNat.mul lamD (ofNat vx2 8)
  let p1 := WitgenNat.mul lamD (ofNat vx1 8)
  let num := addc (addc p2 (ofNat vy1 8) 0) (ofNat (baseOff * q) 16) 0
  let den := addc p1 (ofNat vy2 8) 0
  let diff := subb num den 0
  let kBase := (divmod (ofNat q 8) diff 16 9 512).1
  let kSum := addc kBase (ofNat vq1 9) 0
  let kComp := subb kSum (ofNat (qOff - baseOff) 9) 0
  (lval lamD, lval kComp)

theorem divModQDeferredCompRaw_spec {vx1 vy1 vq1 vx2 vy2 : ℕ}
    (hx1 : vx1 < q) (hy1 : vy1 < q) (hx2 : vx2 < q) (hy2 : vy2 < q)
    (hne : (vx1 : Fq) ≠ (vx2 : Fq))
    (hq1_cut : |(vq1 : ℤ) - (qOff : ℤ)| ≤ (q : ℤ)) :
    let (vlam, vkComp) := divModQDeferredCompRaw vx1 vy1 vq1 vx2 vy2
    vlam < q ∧ vkComp < 2 ^ 256 ∧
    (vlam : ℤ) * ((vx2 : ℤ) - (vx1 : ℤ)) + (vy1 : ℤ) - (vy2 : ℤ) +
      (q : ℤ) * ((vq1 : ℤ) - (qOff : ℤ)) - (q : ℤ) * (vkComp : ℤ) +
      (2 ^ 255 : ℤ) * (q : ℤ) = 0 := by
  dsimp only [divModQDeferredCompRaw]
  set dxD := subModQRaw (ofNat vx2 8) (ofNat vx1 8)
  set dyD := subModQRaw (ofNat vy2 8) (ofNat vy1 8)
  have hdx := subModQRaw_spec hx2 hx1
  have hdy := subModQRaw_spec hy2 hy1
  set dxL := limbsOfDigits dxD
  set dyL := limbsOfDigits dyD
  have hdxL := limbsOfDigits_spec hdx.1 hdx.2.1
  have hdyL := limbsOfDigits_spec hdy.1 hdy.2.1
  set lamL := quotientLimbs dyL dxL
  set lamD := digitsOfLimbs lamL
  have hqSpec := quotientLimbs_spec dyL dxL hdyL.1 hdxL.1
  have hlamB : Bounded lamD := bounded_digitsOfLimbs hqSpec.1
  have hlamVal : lval lamD = lamL.toNat := lval_digitsOfLimbs lamL
  have hdxFq : ((lval dxD : ℕ) : Fq) = (vx2 : Fq) - (vx1 : Fq) := by
    rw [hdx.2.2, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  have hdyFq : ((lval dyD : ℕ) : Fq) = (vy2 : Fq) - (vy1 : Fq) := by
    rw [hdy.2.2, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  have hdxNe : ((lval dxD : ℕ) : Fq) ≠ 0 := by
    rw [hdxFq]; exact sub_ne_zero.mpr hne.symm
  have hlamEq : lamL.toNat = (((lval dyD : ℕ) : Fq) * ((lval dxD : ℕ) : Fq)⁻¹).val := by
    rw [hqSpec.2, hdyL.2, hdxL.2]
  have hlamLt : lamL.toNat < q := by rw [hlamEq]; exact ZMod.val_lt _
  have hlamFq : (lamL.toNat : Fq) * ((vx2 : Fq) - (vx1 : Fq)) = (vy2 : Fq) - (vy1 : Fq) := by
    rw [← hdxFq, ← hdyFq, hlamEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hdxNe, mul_one]
  have hx1_8 := ofNat_spec (k := 8) (lt_trans hx1 q_lt_base8)
  have hy1_8 := ofNat_spec (k := 8) (lt_trans hy1 q_lt_base8)
  have hx2_8 := ofNat_spec (k := 8) (lt_trans hx2 q_lt_base8)
  have hy2_8 := ofNat_spec (k := 8) (lt_trans hy2 q_lt_base8)
  have hq8 := ofNat_spec (k := 8) q_lt_base8
  have hbq16 := ofNat_spec (k := 16) baseOff_mul_q_lt_base16
  have hq1_bound : vq1 < base ^ 9 := by
    have hcut := abs_le.mp hq1_cut
    have hle : vq1 ≤ qOff + q := by
      have h' : (vq1 : ℤ) ≤ (qOff : ℤ) + (q : ℤ) := by linarith
      have hcast : ((qOff + q : ℕ) : ℤ) = (qOff : ℤ) + (q : ℤ) := by push_cast; rfl
      rw [← hcast] at h'; exact_mod_cast h'
    have hq_lt_qoff : q < qOff := by
      have hpow : (2 : ℕ) ^ 254 < 2 ^ 258 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      exact lt_trans q_lt_2_254 hpow
    have hsum : qOff + q < 2 * qOff := by
      simpa [two_mul] using Nat.add_lt_add_left hq_lt_qoff qOff
    exact lt_of_le_of_lt hle (lt_trans hsum two_qOff_lt_base9)
  have hq1_9 := ofNat_spec (k := 9) hq1_bound
  have hqsb := ofNat_spec (k := 9) (lt_of_le_of_lt (Nat.sub_le qOff baseOff) qOff_lt_base9)
  have hBq : baseOff ≤ qOff := by
    have hpow : (2 : ℕ) ^ 254 ≤ 2 ^ 258 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    exact hpow
  have hqB : q ≤ baseOff := le_of_lt q_lt_2_254
  have hsub_le : qOff - baseOff ≤ (baseOff - q) + (qOff - q) := by
    have key : ∀ (B Q q : ℕ), q ≤ B → B ≤ Q → Q - B ≤ (B - q) + (Q - q) := by
      intro B Q q h1 h2; omega
    exact key baseOff qOff q hqB hBq
  set p2 := WitgenNat.mul lamD (ofNat vx2 8)
  set p1 := WitgenNat.mul lamD (ofNat vx1 8)
  set num1 := addc p2 (ofNat vy1 8) 0
  set num := addc num1 (ofNat (baseOff * q) 16) 0
  set den := addc p1 (ofNat vy2 8) 0
  set diff := subb num den 0
  have hp2B : Bounded p2 := bounded_mul _ _ hlamB hx2_8.1
  have hp2V : lval p2 = lamL.toNat * vx2 := by rw [lval_mul, hlamVal, hx2_8.2.2]
  have hp1B : Bounded p1 := bounded_mul _ _ hlamB hx1_8.1
  have hp1V : lval p1 = lamL.toNat * vx1 := by rw [lval_mul, hlamVal, hx1_8.2.2]
  have hnum1B : Bounded num1 := bounded_addc _ _ 0 hp2B hy1_8.1 GF2Witgen.base_pos
  have hnum1V : lval num1 = lamL.toNat * vx2 + vy1 := by rw [lval_addc, hp2V, hy1_8.2.2, add_zero]
  have hnumB : Bounded num := bounded_addc _ _ 0 hnum1B hbq16.1 GF2Witgen.base_pos
  have hnumV : lval num = lamL.toNat * vx2 + vy1 + baseOff * q := by
    rw [lval_addc, hnum1V, hbq16.2.2, add_zero]
  have hdenB : Bounded den := bounded_addc _ _ 0 hp1B hy2_8.1 GF2Witgen.base_pos
  have hdenV : lval den = lamL.toNat * vx1 + vy2 := by rw [lval_addc, hp1V, hy2_8.2.2, add_zero]
  have hq_lt_baseOff : q < baseOff := q_lt_2_254
  have hden_lt_qq : lamL.toNat * vx1 + vy2 < q * q := mul_add_lt_qq hlamLt hx1 hy2
  have hnum1_lt_qq : lamL.toNat * vx2 + vy1 < q * q := mul_add_lt_qq hlamLt hx2 hy1
  have hqq_le_bq : q * q ≤ baseOff * q := Nat.mul_le_mul_right q (Nat.le_of_lt hq_lt_baseOff)
  have hge_diff : lval den ≤ lval num := by rw [hdenV, hnumV]; omega
  have hlamNe : lamD ≠ [] := by simp [lamD, digitsOfLimbs]
  have hlen_diff : den.length ≤ num.length := by
    rw [length_addc, length_addc, length_addc, length_mul_eq _ _ hlamNe, length_mul_eq _ _ hlamNe,
        hx1_8.2.1, hx2_8.2.1, hy1_8.2.1, hy2_8.2.1, hbq16.2.1]; omega
  have hdiff := subb_exact hnumB hdenB hge_diff hlen_diff
  rw [hnumV, hdenV] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    have h1 : lamL.toNat * vx2 < 2 ^ 508 := mul_lt_pow508 (lt_trans hlamLt q_lt_2_254) (lt_trans hx2 q_lt_2_254)
    have h2 : baseOff * q < 2 ^ 508 := baseOff_mul_q_lt_pow508
    have h3 : vy1 < 2 ^ 254 := lt_trans hy1 q_lt_2_254
    have h4 := pow508_add_pow254_add_pow508_lt_pow512
    omega
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
  set kBase := (divmod (ofNat q 8) diff 16 9 512).1
  have hkBaseV : lval kBase = (lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2)) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hdiffMod0 : (lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2)) % q = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub (by omega)]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    linear_combination hlamFq
  have hkBaseMul : lval kBase * q = lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2) := by
    rw [hkBaseV]
    have := Nat.div_add_mod (lamL.toNat * vx2 + vy1 + baseOff * q - (lamL.toNat * vx1 + vy2)) q
    rw [hdiffMod0, add_zero, mul_comm] at this
    exact this
  have hkBase_lo : baseOff - q ≤ lval kBase := by
    have hsub_mul : (baseOff - q) * q + q * q = baseOff * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hq_lt_baseOff)]
    have h1 : (baseOff - q) * q + (lamL.toNat * vx1 + vy2) ≤ lamL.toNat * vx2 + vy1 + baseOff * q := by
      refine le_trans (Nat.add_le_add_left (Nat.le_of_lt hden_lt_qq) _) ?_
      rw [hsub_mul]; exact Nat.le_add_left _ _
    have : (baseOff - q) * q ≤ lval kBase * q := by rw [hkBaseMul]; exact Nat.le_sub_of_add_le h1
    exact Nat.le_of_mul_le_mul_right this q_pos
  have hkBase_hi : lval kBase ≤ baseOff + q := by
    have hadd_mul : (baseOff + q) * q = baseOff * q + q * q := Nat.add_mul baseOff q q
    have h1 : lamL.toNat * vx2 + vy1 + baseOff * q ≤ baseOff * q + q * q := by
      rw [Nat.add_comm (baseOff * q)]; exact Nat.add_le_add_right (Nat.le_of_lt hnum1_lt_qq) _
    have : lval kBase * q ≤ (baseOff + q) * q := by
      rw [hkBaseMul, hadd_mul]; exact le_trans (Nat.sub_le _ _) h1
    exact Nat.le_of_mul_le_mul_right this q_pos
  set kSum := addc kBase (ofNat vq1 9) 0
  set kComp := subb kSum (ofNat (qOff - baseOff) 9) 0
  have hkSumB : Bounded kSum := bounded_addc _ _ 0 hdm.1 hq1_9.1 GF2Witgen.base_pos
  have hkSumV : lval kSum = lval kBase + vq1 := by rw [lval_addc, hq1_9.2.2, add_zero]
  have hq1_lo_nat : qOff - q ≤ vq1 := by
    have h := (abs_le.mp hq1_cut).1
    have h' : (qOff : ℤ) - (q : ℤ) ≤ (vq1 : ℤ) := by linarith
    have hb : (qOff : ℤ) - q ≥ 0 := by unfold qOff q; decide
    have : ((qOff - q : ℕ) : ℤ) = (qOff : ℤ) - (q : ℤ) := by
      rw [Nat.cast_sub (by decide : q ≤ qOff)]
    rw [← this] at h'
    exact_mod_cast h'
  have hkComp_ge : lval (ofNat (qOff - baseOff) 9) ≤ lval kSum := by
    rw [hqsb.2.2, hkSumV]
    exact le_trans hsub_le (Nat.add_le_add hkBase_lo hq1_lo_nat)
  have hkComp_len : (ofNat (qOff - baseOff) 9).length ≤ kSum.length := by
    rw [length_addc, hdm.2.2.1, hq1_9.2.1, hqsb.2.1]; omega
  have hkComp := subb_exact hkSumB hqsb.1 hkComp_ge hkComp_len
  rw [hkSumV, hqsb.2.2] at hkComp
  have hkComp_val : lval kComp = lval kBase + vq1 - (qOff - baseOff) := hkComp.2
  refine ⟨by rw [hlamVal]; exact hlamLt, ?_, ?_⟩
  · rw [hkComp_val]
    have hqcut_hi_nat : vq1 ≤ qOff + q := by
      have h := (abs_le.mp hq1_cut).2
      have h' : (vq1 : ℤ) ≤ (qOff : ℤ) + (q : ℤ) := by linarith
      have : ((qOff + q : ℕ) : ℤ) = (qOff : ℤ) + (q : ℤ) := by push_cast; rfl
      rw [← this] at h'; exact_mod_cast h'
    have key : ∀ (B Q q kb v : ℕ), q ≤ B → B ≤ Q → kb ≤ B + q → v ≤ Q + q →
        kb + v - (Q - B) ≤ 2 * B + 2 * q := by
      intro B Q q kb v h1 h2 h3 h4; omega
    have hbound := key baseOff qOff q (lval kBase) vq1 hqB hBq hkBase_hi hqcut_hi_nat
    have h4B : 4 * baseOff = 2 ^ 256 := by
      change 4 * 2 ^ 254 = 2 ^ 256
      rw [show (256 : ℕ) = 2 + 254 by norm_num, pow_add]
      norm_num
    have hlt : 2 * baseOff + 2 * q < 2 ^ 256 := by
      rw [← h4B]
      calc 2 * baseOff + 2 * q < 2 * baseOff + 2 * baseOff := by
            exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left q_lt_2_254 (by norm_num)) _
        _ = 4 * baseOff := by ring
    exact lt_of_le_of_lt hbound hlt
  · rw [hlamVal, hkComp_val]
    have hmulZ : (lval kBase : ℤ) * (q : ℤ) =
        (lamL.toNat : ℤ) * (vx2 : ℤ) + (vy1 : ℤ) + (baseOff : ℤ) * (q : ℤ) -
        ((lamL.toNat : ℤ) * (vx1 : ℤ) + (vy2 : ℤ)) := by
      have hsub : lamL.toNat * vx1 + vy2 ≤ lamL.toNat * vx2 + vy1 + baseOff * q := by omega
      have h := congrArg (Nat.cast : ℕ → ℤ) hkBaseMul
      push_cast [Nat.cast_sub hsub] at h
      exact h
    have hsub2 : qOff - baseOff ≤ lval kBase + vq1 := by
      exact le_trans hsub_le (Nat.add_le_add hkBase_lo hq1_lo_nat)
    have hcast2 : ((lval kBase + vq1 - (qOff - baseOff) : ℕ) : ℤ) =
        (lval kBase : ℤ) + (vq1 : ℤ) - ((qOff : ℤ) - (baseOff : ℤ)) := by
      rw [Nat.cast_sub hsub2]
      have hsubq : ((qOff - baseOff : ℕ) : ℤ) = (qOff : ℤ) - (baseOff : ℤ) :=
        Nat.cast_sub hBq
      rw [hsubq, Nat.cast_add]
    rw [hcast2]
    have h2 : (2 ^ 255 : ℤ) = 2 * (baseOff : ℤ) := by unfold baseOff; norm_num
    rw [h2]
    linear_combination -hmulZ

theorem computesV_divModQDeferredSignedP30Program (x1 y1 x2 : Word 254)
    (sign : Wire) (v negV : Word 254) :
    ComputesV #[] (divModQDeferredSignedP30Program x1 y1 x2 sign v negV)
      (divModQDeferredSignedP30Value x1 y1 x2 sign v negV) := by
  unfold divModQDeferredSignedP30Program
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hy1 := evalsBig_wordDigits (S := #[]) y1
  have hx2 := evalsBig_wordDigits (S := #[]) x2
  have hv := evalsBig_wordDigits (S := #[]) v
  have hnegV := evalsBig_wordDigits (S := #[]) negV
  have hsign : EvalsU #[] (limbBitE 1 [sign] 0) (fun env => (sign.eval env.toEnvironment).val) := by
    refine (evalsU_limbBitE 1 [sign] 0).congr fun env => ?_
    simp [limbBitN, limbVals, Nat.mod_eq_of_lt (f2_val_lt _)]
  refine Computes.bind (computesBig_selectP (wordDigits v) (limbBitE 1 [sign] 0) (wordDigits negV)
    hv hnegV hsign (by simp [wordDigits])) fun S0 y2D hS0 hy2 => ?_
  have hx1' := hx1.mono hS0
  have hy1' := hy1.mono hS0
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
          (ofNat (wordVal env.toEnvironment y1) 8)))
        (limbsOfDigits (subModQRaw (ofNat (wordVal env.toEnvironment x2) 8) (ofNat (wordVal env.toEnvironment x1) 8)))).Bounded := by
    intro env
    have h1 : WitgenNat.Bounded (subModQRaw
          (if (sign.eval env.toEnvironment).val = 0 then ofNat (wordVal env.toEnvironment negV) 8
           else ofNat (wordVal env.toEnvironment v) 8)
          (ofNat (wordVal env.toEnvironment y1) 8)) ∧
        (subModQRaw
          (if (sign.eval env.toEnvironment).val = 0 then ofNat (wordVal env.toEnvironment negV) 8
           else ofNat (wordVal env.toEnvironment v) 8)
          (ofNat (wordVal env.toEnvironment y1) 8)).length = 8 := by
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
  have h3_10 := (((((hS4.trans hS5).trans h57).trans hS8).trans hS9).trans hS10)
  exact Computes.pure ((evalsV_pairBitsOut (hlamBig.mono h3_10) hqr.1).congr fun env => by
    simp only [divModQDeferredSignedP30Value, divModQDeferredSignedP30Raw]
    split_ifs <;> rfl)

def divModQDeferredSignedP30IR (x1 y1 x2 : Word 254)
    (sign : Wire) (v negV : Word 254) : Witgen.WitgenIR K 509 :=
  sealIR (divModQDeferredSignedP30Program x1 y1 x2 sign v negV)

theorem isIR_divModQDeferredSignedP30IR (x1 y1 x2 : Word 254)
    (sign : Wire) (v negV : Word 254) :
    Challenge.WitgenIR.IsIR (divModQDeferredSignedP30IR x1 y1 x2 sign v negV) := isIR_sealIR _

theorem eval_divModQDeferredSignedP30IR (x1 y1 x2 : Word 254)
    (sign : Wire) (v negV : Word 254) (env : ProverEnvironment K) :
    (divModQDeferredSignedP30IR x1 y1 x2 sign v negV).eval env =
      divModQDeferredSignedP30Value x1 y1 x2 sign v negV env := by
  rw [divModQDeferredSignedP30IR, sealIR_eq]
  exact (computesV_divModQDeferredSignedP30Program x1 y1 x2 sign v negV).toIR env

theorem eval_divModQDeferredSignedP30IR_congr (x1 y1 x2 : Word 254)
    (sign : Wire) (v negV : Word 254)
    {env env' : ProverEnvironment K}
    (hx1 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (hy1 : ∀ i (hi : i < 254), y1[i].eval env.toEnvironment = y1[i].eval env'.toEnvironment)
    (hx2 : ∀ i (hi : i < 254), x2[i].eval env.toEnvironment = x2[i].eval env'.toEnvironment)
    (hs : sign.eval env.toEnvironment = sign.eval env'.toEnvironment)
    (hv : ∀ i (hi : i < 254), v[i].eval env.toEnvironment = v[i].eval env'.toEnvironment)
    (hnegV : ∀ i (hi : i < 254), negV[i].eval env.toEnvironment = negV[i].eval env'.toEnvironment) :
    (divModQDeferredSignedP30IR x1 y1 x2 sign v negV).eval env =
    (divModQDeferredSignedP30IR x1 y1 x2 sign v negV).eval env' := by
  rw [eval_divModQDeferredSignedP30IR, eval_divModQDeferredSignedP30IR]
  simp only [divModQDeferredSignedP30Value, wordVal_congr x1 hx1, wordVal_congr y1 hy1,
    wordVal_congr x2 hx2, hs, wordVal_congr v hv, wordVal_congr negV hnegV]

/-! ## 5. `montY3DeferredIR`: `(y3, qNext)` for deferred-`Y` update -/

def montY3DeferredProgram (lam x1 x3 y1 : Word 254) (q1 : Word 259) :
    M K (VExpr K 513) := do
  let lamD := wordDigits lam
  let x1D := wordDigits x1
  let x3D := wordDigits x3
  let y1D := wordDigits y1
  let q1D := wordDigits260 q1
  let p1 ← mulP lamD x1D
  let p3 ← mulP lamD x3D
  let num ← addP p1 (constDigits (baseOff * q) 16) (uc 0)
  let den ← addP p3 y1D (uc 0)
  let diffB ← subP num den (uc 0)
  let qr ← divmodP qDigits diffB.1 16 9 512
  let lhsQ ← addP (constDigits (2 * qOff) 9) qr.1 (uc 0)
  let rhsQ ← addP (constDigits baseOff 9) q1D (uc 0)
  let qNextB ← subP lhsQ rhsQ (uc 0)
  return pairBits514Out qr.2 qNextB.1

def montY3DeferredRaw (vlam vx1 vx3 vy1 vq1 : ℕ) : ℕ × ℕ :=
  let p1 := WitgenNat.mul (ofNat vlam 8) (ofNat vx1 8)
  let p3 := WitgenNat.mul (ofNat vlam 8) (ofNat vx3 8)
  let num := addc p1 (ofNat (baseOff * q) 16) 0
  let den := addc p3 (ofNat vy1 8) 0
  let diff := subb num den 0
  let qr := divmod (ofNat q 8) diff 16 9 512
  let lhsQ := addc (ofNat (2 * qOff) 9) qr.1 0
  let rhsQ := addc (ofNat baseOff 9) (ofNat vq1 9) 0
  let qNext := subb lhsQ rhsQ 0
  (lval qr.2, lval qNext)

def montY3DeferredValue (lam x1 x3 y1 : Word 254) (q1 : Word 259)
    (env : ProverEnvironment K) : Vector K 513 :=
  let p := montY3DeferredRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1)
    (wordVal env.toEnvironment x3) (wordVal env.toEnvironment y1) (wordVal env.toEnvironment q1)
  pairBits514Vec p.1 p.2

theorem montY3DeferredRaw_spec {vlam vx1 vx3 vy1 vq1 : ℕ}
    (hlam : vlam < q) (hx1 : vx1 < q) (hx3 : vx3 < q) (hy1 : vy1 < q)
    (hq1_lo : 2 * q ≤ vq1) (hq1_hi : vq1 + 2 * q < 2 ^ 259) :
    let (vy3, vqNext) := montY3DeferredRaw vlam vx1 vx3 vy1 vq1
    vy3 < q ∧ vqNext < 2 ^ 259 ∧
    (vy3 : ℤ) + ((vqNext : ℤ) - (qOff : ℤ)) * (q : ℤ) =
      (vlam : ℤ) * ((vx1 : ℤ) - (vx3 : ℤ)) -
        ((vy1 : ℤ) + ((vq1 : ℤ) - (qOff : ℤ)) * (q : ℤ)) ∧
    |((vqNext : ℤ) - (qOff : ℤ))| ≤ |((vq1 : ℤ) - (qOff : ℤ))| + (q : ℤ) := by
  dsimp only [montY3DeferredRaw]
  have hlam8 := ofNat_spec (k := 8) (lt_trans hlam q_lt_base8)
  have hx1_8 := ofNat_spec (k := 8) (lt_trans hx1 q_lt_base8)
  have hx3_8 := ofNat_spec (k := 8) (lt_trans hx3 q_lt_base8)
  have hy1_8 := ofNat_spec (k := 8) (lt_trans hy1 q_lt_base8)
  have hq8 := ofNat_spec (k := 8) q_lt_base8
  have hq1_9 := ofNat_spec (k := 9) (lt_trans (by omega : vq1 < 2 ^ 259) pow259_lt_base9)
  have hbq16 := ofNat_spec (k := 16) baseOff_mul_q_lt_base16
  have hb9 := ofNat_spec (k := 9) baseOff_lt_base9
  have h2qOff9 := ofNat_spec (k := 9) two_qOff_lt_base9
  set p1 := WitgenNat.mul (ofNat vlam 8) (ofNat vx1 8)
  set p3 := WitgenNat.mul (ofNat vlam 8) (ofNat vx3 8)
  set num := addc p1 (ofNat (baseOff * q) 16) 0
  set den := addc p3 (ofNat vy1 8) 0
  set diff := subb num den 0
  have hp1B : Bounded p1 := bounded_mul _ _ hlam8.1 hx1_8.1
  have hp1V : lval p1 = vlam * vx1 := by rw [lval_mul, hlam8.2.2, hx1_8.2.2]
  have hp3B : Bounded p3 := bounded_mul _ _ hlam8.1 hx3_8.1
  have hp3V : lval p3 = vlam * vx3 := by rw [lval_mul, hlam8.2.2, hx3_8.2.2]
  have hnumB : Bounded num := bounded_addc _ _ 0 hp1B hbq16.1 GF2Witgen.base_pos
  have hnumV : lval num = vlam * vx1 + baseOff * q := by rw [lval_addc, hp1V, hbq16.2.2, add_zero]
  have hdenB : Bounded den := bounded_addc _ _ 0 hp3B hy1_8.1 GF2Witgen.base_pos
  have hdenV : lval den = vlam * vx3 + vy1 := by rw [lval_addc, hp3V, hy1_8.2.2, add_zero]
  have hq_lt_baseOff : q < baseOff := q_lt_2_254
  have hden_lt_qq : vlam * vx3 + vy1 < q * q := mul_add_lt_qq hlam hx3 hy1
  have hp1_lt_qq : vlam * vx1 < q * q := Nat.mul_lt_mul'' hlam hx1
  have hqq_le_bq : q * q ≤ baseOff * q := Nat.mul_le_mul_right q (Nat.le_of_lt hq_lt_baseOff)
  have hge_diff : lval den ≤ lval num := by rw [hdenV, hnumV]; omega
  have hlamNe : ofNat vlam 8 ≠ [] := by
    intro h; have := length_ofNat vlam 8; rw [h] at this; simp at this
  have hlen_diff : den.length ≤ num.length := by
    rw [length_addc, length_addc, length_mul_eq _ _ hlamNe, length_mul_eq _ _ hlamNe,
        hlam8.2.1, hx1_8.2.1, hx3_8.2.1, hy1_8.2.1, hbq16.2.1]; omega
  have hdiff := subb_exact hnumB hdenB hge_diff hlen_diff
  rw [hnumV, hdenV] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    have h1 : vlam * vx1 < 2 ^ 508 := mul_lt_pow508 (lt_trans hlam q_lt_2_254) (lt_trans hx1 q_lt_2_254)
    have h2 : baseOff * q < 2 ^ 508 := baseOff_mul_q_lt_pow508
    have h3 := pow508_add_pow508_lt_pow512
    omega
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
  set qr := divmod (ofNat q 8) diff 16 9 512
  have hq3V : lval qr.1 = (vlam * vx1 + baseOff * q - (vlam * vx3 + vy1)) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hy3V : lval qr.2 = (vlam * vx1 + baseOff * q - (vlam * vx3 + vy1)) % q := by
    rw [hdm.2.2.2.2.2, hdiff.2, hq8.2.2]
  have hy3Lt : lval qr.2 < q := by rw [hy3V]; exact Nat.mod_lt _ q_pos
  have hdivEq : lval qr.1 * q + lval qr.2 = vlam * vx1 + baseOff * q - (vlam * vx3 + vy1) := by
    rw [hq3V, hy3V, mul_comm]; exact Nat.div_add_mod _ q
  have hq3_lo : baseOff - q ≤ lval qr.1 := by
    have hsub_mul : (baseOff - q) * q + q * q = baseOff * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hq_lt_baseOff)]
    have h1 : (baseOff - q) * q + (vlam * vx3 + vy1) ≤ vlam * vx1 + baseOff * q := by
      refine le_trans (Nat.add_le_add_left (Nat.le_of_lt hden_lt_qq) _) ?_
      rw [hsub_mul]; exact Nat.le_add_left _ _
    have h2 : (baseOff - q) * q ≤ lval qr.1 * q + lval qr.2 := by
      rw [hdivEq]; exact Nat.le_sub_of_add_le h1
    have h3 : (baseOff - q) * q < (lval qr.1 + 1) * q := by
      rw [Nat.add_mul, one_mul]; exact lt_of_le_of_lt h2 (Nat.add_lt_add_left hy3Lt _)
    have h4 : baseOff - q < lval qr.1 + 1 := Nat.lt_of_mul_lt_mul_right h3
    exact Nat.le_of_lt_succ h4
  have hq3_hi : lval qr.1 ≤ baseOff + q := by
    have hadd_mul : (baseOff + q) * q = baseOff * q + q * q := Nat.add_mul baseOff q q
    have h1 : vlam * vx1 + baseOff * q ≤ baseOff * q + q * q := by
      rw [Nat.add_comm (baseOff * q)]; exact Nat.add_le_add_right (Nat.le_of_lt hp1_lt_qq) _
    have h2 : lval qr.1 * q ≤ (baseOff + q) * q := by
      rw [hadd_mul]
      refine le_trans (Nat.le_add_right _ (lval qr.2)) ?_
      rw [hdivEq]; exact le_trans (Nat.sub_le _ _) h1
    exact Nat.le_of_mul_le_mul_right h2 q_pos
  set lhsQ := addc (ofNat (2 * qOff) 9) qr.1 0
  set rhsQ := addc (ofNat baseOff 9) (ofNat vq1 9) 0
  set qNext := subb lhsQ rhsQ 0
  have hlhsB : Bounded lhsQ := bounded_addc _ _ 0 h2qOff9.1 hdm.1 GF2Witgen.base_pos
  have hlhsV : lval lhsQ = 2 * qOff + lval qr.1 := by rw [lval_addc, h2qOff9.2.2, add_zero]
  have hrhsB : Bounded rhsQ := bounded_addc _ _ 0 hb9.1 hq1_9.1 GF2Witgen.base_pos
  have hrhsV : lval rhsQ = baseOff + vq1 := by rw [lval_addc, hb9.2.2, hq1_9.2.2, add_zero]
  have h2qOff_eq : 2 * qOff = 2 ^ 259 := by rw [qOff, ← pow_succ']
  have hqNext_ge : lval rhsQ ≤ lval lhsQ := by rw [hrhsV, hlhsV]; omega
  have hqNext_len : rhsQ.length ≤ lhsQ.length := by
    rw [length_addc, length_addc, h2qOff9.2.1, hdm.2.2.1, hb9.2.1, hq1_9.2.1]; omega
  have hqNext := subb_exact hlhsB hrhsB hqNext_ge hqNext_len
  rw [hlhsV, hrhsV] at hqNext
  have hqNext_lt : lval qNext < 2 ^ 259 := by rw [hqNext.2]; omega
  have hdivZ : (lval qr.1 : ℤ) * (q : ℤ) + (lval qr.2 : ℤ) =
      (vlam : ℤ) * (vx1 : ℤ) + (baseOff : ℤ) * (q : ℤ) - ((vlam : ℤ) * (vx3 : ℤ) + (vy1 : ℤ)) := by
    have hsub : vlam * vx3 + vy1 ≤ vlam * vx1 + baseOff * q := by omega
    have h := congrArg (Nat.cast : ℕ → ℤ) hdivEq
    push_cast [Nat.cast_sub hsub] at h
    exact h
  have hqNextZ : (lval qNext : ℤ) = 2 * (qOff : ℤ) + (lval qr.1 : ℤ) - ((baseOff : ℤ) + (vq1 : ℤ)) := by
    rw [hqNext.2, Nat.cast_sub (by omega)]
    push_cast; ring
  have hmain : (lval qr.2 : ℤ) + ((lval qNext : ℤ) - (qOff : ℤ)) * (q : ℤ) =
      (vlam : ℤ) * ((vx1 : ℤ) - (vx3 : ℤ)) - ((vy1 : ℤ) + ((vq1 : ℤ) - (qOff : ℤ)) * (q : ℤ)) := by
    rw [hqNextZ]; linear_combination hdivZ
  have hqNext_diff : (lval qNext : ℤ) - (qOff : ℤ) =
      -((vq1 : ℤ) - (qOff : ℤ)) + ((lval qr.1 : ℤ) - (baseOff : ℤ)) := by
    rw [hqNextZ]; ring
  have habs_q3 : |(lval qr.1 : ℤ) - (baseOff : ℤ)| ≤ (q : ℤ) := by
    rw [abs_le]; constructor <;> omega
  refine ⟨hy3Lt, hqNext_lt, hmain, ?_⟩
  rw [hqNext_diff]
  calc |-((vq1 : ℤ) - (qOff : ℤ)) + ((lval qr.1 : ℤ) - (baseOff : ℤ))|
      ≤ |-((vq1 : ℤ) - (qOff : ℤ))| + |(lval qr.1 : ℤ) - (baseOff : ℤ)| := abs_add_le _ _
    _ = |(vq1 : ℤ) - (qOff : ℤ)| + |(lval qr.1 : ℤ) - (baseOff : ℤ)| := by rw [abs_neg]
    _ ≤ |(vq1 : ℤ) - (qOff : ℤ)| + (q : ℤ) := by linarith

def montY3TableSignedRaw (vlam vx2 vx3 vy2 : ℕ) : ℕ × ℕ :=
  let p2 := WitgenNat.mul (ofNat vlam 8) (ofNat vx2 8)
  let p3 := WitgenNat.mul (ofNat vlam 8) (ofNat vx3 8)
  let num := addc p2 (ofNat (baseOff * q) 16) 0
  let den := addc p3 (ofNat vy2 8) 0
  let diff := subb num den 0
  let qr := divmod (ofNat q 8) diff 16 9 512
  (lval qr.2, lval qr.1)

theorem montY3TableSignedRaw_spec {vlam vx2 vx3 vy2 : ℕ}
    (hlam : vlam < q) (hx2 : vx2 < q) (hx3 : vx3 < q) (hy2 : vy2 < q) :
    let (vy3, vq3) := montY3TableSignedRaw vlam vx2 vx3 vy2
    vy3 < q ∧ vq3 < 2 ^ 255 ∧
    (vy3 : ℤ) + ((vq3 : ℤ) - (baseOff : ℤ)) * (q : ℤ) =
      (vlam : ℤ) * ((vx2 : ℤ) - (vx3 : ℤ)) - (vy2 : ℤ) := by
  dsimp only [montY3TableSignedRaw]
  have hlam8 := ofNat_spec (k := 8) (lt_trans hlam q_lt_base8)
  have hx2_8 := ofNat_spec (k := 8) (lt_trans hx2 q_lt_base8)
  have hx3_8 := ofNat_spec (k := 8) (lt_trans hx3 q_lt_base8)
  have hy2_8 := ofNat_spec (k := 8) (lt_trans hy2 q_lt_base8)
  have hq8 := ofNat_spec (k := 8) q_lt_base8
  have hbq16 := ofNat_spec (k := 16) baseOff_mul_q_lt_base16
  set p2 := WitgenNat.mul (ofNat vlam 8) (ofNat vx2 8)
  set p3 := WitgenNat.mul (ofNat vlam 8) (ofNat vx3 8)
  set num := addc p2 (ofNat (baseOff * q) 16) 0
  set den := addc p3 (ofNat vy2 8) 0
  set diff := subb num den 0
  have hp2B : Bounded p2 := bounded_mul _ _ hlam8.1 hx2_8.1
  have hp2V : lval p2 = vlam * vx2 := by rw [lval_mul, hlam8.2.2, hx2_8.2.2]
  have hp3B : Bounded p3 := bounded_mul _ _ hlam8.1 hx3_8.1
  have hp3V : lval p3 = vlam * vx3 := by rw [lval_mul, hlam8.2.2, hx3_8.2.2]
  have hnumB : Bounded num := bounded_addc _ _ 0 hp2B hbq16.1 GF2Witgen.base_pos
  have hnumV : lval num = vlam * vx2 + baseOff * q := by rw [lval_addc, hp2V, hbq16.2.2, add_zero]
  have hdenB : Bounded den := bounded_addc _ _ 0 hp3B hy2_8.1 GF2Witgen.base_pos
  have hdenV : lval den = vlam * vx3 + vy2 := by rw [lval_addc, hp3V, hy2_8.2.2, add_zero]
  have hq_lt_baseOff : q < baseOff := q_lt_2_254
  have hden_lt_qq : vlam * vx3 + vy2 < q * q := mul_add_lt_qq hlam hx3 hy2
  have hp2_lt_qq : vlam * vx2 < q * q := Nat.mul_lt_mul'' hlam hx2
  have hqq_le_bq : q * q ≤ baseOff * q := Nat.mul_le_mul_right q (Nat.le_of_lt hq_lt_baseOff)
  have hge_diff : lval den ≤ lval num := by rw [hdenV, hnumV]; omega
  have hlamNe : ofNat vlam 8 ≠ [] := by
    intro h; have := length_ofNat vlam 8; rw [h] at this; simp at this
  have hlen_diff : den.length ≤ num.length := by
    rw [length_addc, length_addc, length_mul_eq _ _ hlamNe, length_mul_eq _ _ hlamNe,
        hlam8.2.1, hx2_8.2.1, hx3_8.2.1, hy2_8.2.1, hbq16.2.1]; omega
  have hdiff := subb_exact hnumB hdenB hge_diff hlen_diff
  rw [hnumV, hdenV] at hdiff
  have hdiffLt : lval diff < 2 ^ 512 := by
    rw [hdiff.2]
    have h1 : vlam * vx2 < 2 ^ 508 := mul_lt_pow508 (lt_trans hlam q_lt_2_254) (lt_trans hx2 q_lt_2_254)
    have h2 : baseOff * q < 2 ^ 508 := baseOff_mul_q_lt_pow508
    have h3 := pow508_add_pow508_lt_pow512
    omega
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
  set qr := divmod (ofNat q 8) diff 16 9 512
  have hq3V : lval qr.1 = (vlam * vx2 + baseOff * q - (vlam * vx3 + vy2)) / q := by
    rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hy3V : lval qr.2 = (vlam * vx2 + baseOff * q - (vlam * vx3 + vy2)) % q := by
    rw [hdm.2.2.2.2.2, hdiff.2, hq8.2.2]
  have hy3Lt : lval qr.2 < q := by rw [hy3V]; exact Nat.mod_lt _ q_pos
  have hdivEq : lval qr.1 * q + lval qr.2 = vlam * vx2 + baseOff * q - (vlam * vx3 + vy2) := by
    rw [hq3V, hy3V, mul_comm]; exact Nat.div_add_mod _ q
  have hq3_lo : baseOff - q ≤ lval qr.1 := by
    have hsub_mul : (baseOff - q) * q + q * q = baseOff * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hq_lt_baseOff)]
    have h1 : (baseOff - q) * q + (vlam * vx3 + vy2) ≤ vlam * vx2 + baseOff * q := by
      refine le_trans (Nat.add_le_add_left (Nat.le_of_lt hden_lt_qq) _) ?_
      rw [hsub_mul]; exact Nat.le_add_left _ _
    have h2 : (baseOff - q) * q ≤ lval qr.1 * q + lval qr.2 := by
      rw [hdivEq]; exact Nat.le_sub_of_add_le h1
    have h3 : (baseOff - q) * q < (lval qr.1 + 1) * q := by
      rw [Nat.add_mul, one_mul]; exact lt_of_le_of_lt h2 (Nat.add_lt_add_left hy3Lt _)
    have h4 : baseOff - q < lval qr.1 + 1 := Nat.lt_of_mul_lt_mul_right h3
    exact Nat.le_of_lt_succ h4
  have hq3_hi : lval qr.1 ≤ baseOff + q := by
    have hadd_mul : (baseOff + q) * q = baseOff * q + q * q := Nat.add_mul baseOff q q
    have h1 : vlam * vx2 + baseOff * q ≤ baseOff * q + q * q := by
      rw [Nat.add_comm (baseOff * q)]; exact Nat.add_le_add_right (Nat.le_of_lt hp2_lt_qq) _
    have h2 : lval qr.1 * q ≤ (baseOff + q) * q := by
      rw [hadd_mul]
      refine le_trans (Nat.le_add_right _ (lval qr.2)) ?_
      rw [hdivEq]; exact le_trans (Nat.sub_le _ _) h1
    exact Nat.le_of_mul_le_mul_right h2 q_pos
  refine ⟨hy3Lt, ?_, ?_⟩
  · have hb : baseOff + q < 2 ^ 255 := by unfold baseOff q; decide
    exact lt_of_le_of_lt hq3_hi hb
  · have hdivZ : (lval qr.1 : ℤ) * (q : ℤ) + (lval qr.2 : ℤ) =
        (vlam : ℤ) * (vx2 : ℤ) + (baseOff : ℤ) * (q : ℤ) - ((vlam : ℤ) * (vx3 : ℤ) + (vy2 : ℤ)) := by
      have hsub : vlam * vx3 + vy2 ≤ vlam * vx2 + baseOff * q := by omega
      have h := congrArg (Nat.cast : ℕ → ℤ) hdivEq
      push_cast [Nat.cast_sub hsub] at h
      exact h
    linear_combination hdivZ


theorem computesV_montY3DeferredProgram (lam x1 x3 y1 : Word 254) (q1 : Word 259) :
    ComputesV #[] (montY3DeferredProgram lam x1 x3 y1 q1) (montY3DeferredValue lam x1 x3 y1 q1) := by
  unfold montY3DeferredProgram
  have hlam := evalsBig_wordDigits (S := #[]) lam
  have hx1 := evalsBig_wordDigits (S := #[]) x1
  have hx3 := evalsBig_wordDigits (S := #[]) x3
  have hy1 := evalsBig_wordDigits (S := #[]) y1
  have hq1 := evalsBig_wordDigits260 (S := #[]) q1
  refine Computes.bind (computesBig_mulP _ _ hlam hx1) fun S1 p1 hS1 hp1 => ?_
  refine Computes.bind (computesBig_mulP _ _ (hlam.mono hS1) (hx3.mono hS1)) fun S2 p3 hS2 hp3 => ?_
  have h12 := hS1.trans hS2
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp1.mono hS2) (evalsBig_constDigits (baseOff * q) 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S3 num hS3 hnum => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp3.mono hS3) (hy1.mono (h12.trans hS3))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S4 den hS4 hden => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hnum.mono hS4) hden
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 diffB hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  have h16 := (((h12.trans hS3).trans hS4).trans hS5).trans hS6
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_constDigits (2 * qOff) 9) hqr.1
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S7 lhsQ hS7 hlhsQ => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_constDigits baseOff 9) (hq1.mono (h16.trans hS7))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S8 rhsQ hS8 hrhsQ => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hlhsQ.mono hS8) hrhsQ
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S9 qNextB hS9 hqNext => ?_
  exact Computes.pure ((evalsV_pairBits514Out (hqr.2.mono ((hS7.trans hS8).trans hS9)) hqNext.1).congr fun env => by
    simp only [montY3DeferredValue, montY3DeferredRaw])

def montY3DeferredIR (lam x1 x3 y1 : Word 254) (q1 : Word 259) :
    Witgen.WitgenIR K 513 := sealIR (montY3DeferredProgram lam x1 x3 y1 q1)

theorem isIR_montY3DeferredIR (lam x1 x3 y1 : Word 254) (q1 : Word 259) :
    Challenge.WitgenIR.IsIR (montY3DeferredIR lam x1 x3 y1 q1) := isIR_sealIR _

theorem eval_montY3DeferredIR (lam x1 x3 y1 : Word 254) (q1 : Word 259)
    (env : ProverEnvironment K) :
    (montY3DeferredIR lam x1 x3 y1 q1).eval env = montY3DeferredValue lam x1 x3 y1 q1 env := by
  rw [montY3DeferredIR, sealIR_eq]
  exact (computesV_montY3DeferredProgram lam x1 x3 y1 q1).toIR env

theorem eval_montY3DeferredIR_congr (lam x1 x3 y1 : Word 254) (q1 : Word 259)
    {env env' : ProverEnvironment K}
    (hlam : ∀ i (hi : i < 254), lam[i].eval env.toEnvironment = lam[i].eval env'.toEnvironment)
    (hx1 : ∀ i (hi : i < 254), x1[i].eval env.toEnvironment = x1[i].eval env'.toEnvironment)
    (hx3 : ∀ i (hi : i < 254), x3[i].eval env.toEnvironment = x3[i].eval env'.toEnvironment)
    (hy1 : ∀ i (hi : i < 254), y1[i].eval env.toEnvironment = y1[i].eval env'.toEnvironment)
    (hq1 : ∀ i (hi : i < 259), q1[i].eval env.toEnvironment = q1[i].eval env'.toEnvironment) :
    (montY3DeferredIR lam x1 x3 y1 q1).eval env =
    (montY3DeferredIR lam x1 x3 y1 q1).eval env' := by
  rw [eval_montY3DeferredIR, eval_montY3DeferredIR]
  simp only [montY3DeferredValue, wordVal_congr lam hlam, wordVal_congr x1 hx1,
    wordVal_congr x3 hx3, wordVal_congr y1 hy1, wordVal_congr q1 hq1]


/-! ## 6. Fused `edXIR` & `edYIR` (`WitgenIR K 509`) for Montgomery → Edwards -/

section FusedMontToEd

open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve

def edNegX4Nat : ℕ := q - x4Nat
theorem edNegX4Nat_lt_q : edNegX4Nat < q := by norm_num [edNegX4Nat, x4Nat, Specs.BabyJubJub.q]
theorem q_sub_edNegX4Nat_lt_q : q - edNegX4Nat < q := Nat.sub_lt q_pos (by norm_num [edNegX4Nat, x4Nat, Specs.BabyJubJub.q])
theorem edV4Nat_lt_q : v4Nat < q := by norm_num [v4Nat, Specs.BabyJubJub.q]
theorem q_sub_edV4Nat_lt_q : q - v4Nat < q := Nat.sub_lt q_pos (by norm_num [v4Nat, Specs.BabyJubJub.q])

private theorem pow508_add_pow254_lt_pow512 : 2 ^ 508 + 2 ^ 254 < 2 ^ 512 := by
  have h1 : 2 ^ 254 < 2 ^ 508 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h2 : 2 ^ 508 + 2 ^ 508 = 2 ^ 509 := by rw [pow_succ']; omega
  have h3 : 2 ^ 509 < 2 ^ 512 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  exact lt_trans (Nat.add_lt_add_left h1 _) (h2.symm ▸ h3)

private theorem two_mul_pow508_lt_pow512 : 2 * 2 ^ 508 < 2 ^ 512 := by
  have h2 : 2 * 2 ^ 508 = 2 ^ 509 := by rw [mul_comm, ← pow_succ]
  rw [h2]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

private theorem ofNat_spec_w {v : ℕ} (hv : v < base ^ 8) :
    Bounded (ofNat v 8) ∧ (ofNat v 8).length = 8 ∧ lval (ofNat v 8) = v :=
  ⟨bounded_ofNat v 8, length_ofNat v 8, lval_ofNat_of_lt hv⟩

def edXProgram (u : Word 254) : M K (VExpr K 509) := do
  let uD := wordDigits u
  let uP1D ← subModQProg uD (constDigits (q - 1) 8)
  let prod1 ← mulP (constDigits edNegX4Nat 8) uD
  let sum1 ← addP prod1 (constDigits (q - edNegX4Nat) 8) (uc 0)
  let qr1 ← divmodP qDigits sum1 16 9 512
  let numXD := qr1.2.take 8
  let xOutL ← quotientP (L8.ofList numXD) (L8.ofList uP1D)
  let xOutD := xOutL.toList
  let p1 ← mulP xOutD uP1D
  let c1u ← mulP (constDigits (q - edNegX4Nat) 8) uD
  let p2 ← addP p1 c1u (uc 0)
  let p3 ← addP p2 (constDigits edNegX4Nat 8) (uc 0)
  let qr2 ← divmodP qDigits p3 16 9 512
  let kSum ← addP qr2.1 (constDigits q 9) (uc 0)
  let kOutB ← subP kSum (resizeDigits uD 9) (uc 0)
  return pairBitsOut xOutD kOutB.1

def edXRaw (vu : ℕ) : ℕ × ℕ :=
  let uD := ofNat vu 8
  let uP1D := subModQRaw uD (ofNat (q - 1) 8)
  let sum1 := addc (WitgenNat.mul (ofNat edNegX4Nat 8) uD) (ofNat (q - edNegX4Nat) 8) 0
  let numXD := ((divmod (ofNat q 8) sum1 16 9 512).2).take 8
  let xOutD := digitsOfLimbs (quotientLimbs (limbsOfDigits numXD) (limbsOfDigits uP1D))
  let p2 := addc (WitgenNat.mul xOutD uP1D) (WitgenNat.mul (ofNat (q - edNegX4Nat) 8) uD) 0
  let p3 := addc p2 (ofNat edNegX4Nat 8) 0
  let kXList := (divmod (ofNat q 8) p3 16 9 512).1
  let kX := lval kXList
  let kOut := lval (subb (addc kXList (ofNat q 9) 0) (ofNat vu 9) 0)
  (lval xOutD, kOut)

def edXValue (u : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  let p := edXRaw (wordVal env.toEnvironment u)
  pairBitsVec p.1 p.2

theorem edXRaw_spec {vu : ℕ} (hu : vu < q) (hu1_ne : (vu : Fq) + 1 ≠ 0) :
    let (vx, vk) := edXRaw vu
    vx < q ∧ vk < 2 ^ 255 ∧
      (vx : ℤ) * (vu : ℤ) - (edNegX4Nat : ℤ) * (vu : ℤ) + (vx : ℤ) + (edNegX4Nat : ℤ) +
        (q : ℤ) * (q : ℤ) = (vk : ℤ) * (q : ℤ) := by
  dsimp only [edXRaw]
  set uD := ofNat vu 8
  set uP1D := subModQRaw uD (ofNat (q - 1) 8)
  set sum1 := addc (WitgenNat.mul (ofNat edNegX4Nat 8) uD) (ofNat (q - edNegX4Nat) 8) 0
  set numXD := ((divmod (ofNat q 8) sum1 16 9 512).2).take 8
  set xOutL := quotientLimbs (limbsOfDigits numXD) (limbsOfDigits uP1D)
  set xOutD := digitsOfLimbs xOutL
  set p2 := addc (WitgenNat.mul xOutD uP1D) (WitgenNat.mul (ofNat (q - edNegX4Nat) 8) uD) 0
  set p3 := addc p2 (ofNat edNegX4Nat 8) 0
  set kXList := (divmod (ofNat q 8) p3 16 9 512).1
  set kX := lval kXList
  set kOut := lval (subb (addc kXList (ofNat q 9) 0) (ofNat vu 9) 0)
  have hu8 := ofNat_spec_w (lt_trans hu q_lt_base8)
  have hnx8 := ofNat_spec_w (lt_trans edNegX4Nat_lt_q q_lt_base8)
  have hqnx8 := ofNat_spec_w (lt_trans q_sub_edNegX4Nat_lt_q q_lt_base8)
  have hq8 := ofNat_spec_w q_lt_base8
  have huP1 := subModQRaw_spec hu (Nat.sub_lt q_pos (by norm_num : 0 < 1))
  have hne : vu ≠ q - 1 := by
    intro heq; apply hu1_ne; rw [heq]
    have h1 : (q - 1) + 1 = q := Nat.sub_add_cancel (Nat.le_of_lt (by norm_num [Specs.BabyJubJub.q]))
    have hc := congrArg (Nat.cast : ℕ → Fq) h1
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hc
    exact hc
  have hlt : vu + 1 < q := by omega
  have huP1Val : lval uP1D = vu + 1 := by
    rw [huP1.2.2, show vu + q - (q - 1) = vu + 1 by omega, Nat.mod_eq_of_lt hlt]
  have huP1Lt : lval uP1D < q := by rw [huP1Val]; exact hlt
  have huP1Ne : lval uP1D ≠ 0 := by rw [huP1Val]; omega
  have hprod1B : Bounded (WitgenNat.mul (ofNat edNegX4Nat 8) uD) := bounded_mul _ _ hnx8.1 hu8.1
  have hprod1V : lval (WitgenNat.mul (ofNat edNegX4Nat 8) uD) = edNegX4Nat * vu := by
    rw [lval_mul, hnx8.2.2, hu8.2.2]
  have hsum1B : Bounded sum1 := bounded_addc _ _ 0 hprod1B hqnx8.1 GF2Witgen.base_pos
  have hsum1V : lval sum1 = edNegX4Nat * vu + (q - edNegX4Nat) := by
    rw [lval_addc, hprod1V, hqnx8.2.2, add_zero]
  have hsum1Lt : lval sum1 < 2 ^ 512 := by
    rw [hsum1V]
    have h1 : edNegX4Nat < 2 ^ 254 := lt_trans edNegX4Nat_lt_q q_lt_2_254
    have h2 : vu < 2 ^ 254 := lt_trans hu q_lt_2_254
    have h3 : q - edNegX4Nat < 2 ^ 254 := lt_trans q_sub_edNegX4Nat_lt_q q_lt_2_254
    have hmul : edNegX4Nat * vu < 2 ^ 508 := by
      calc edNegX4Nat * vu < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    exact lt_trans (Nat.add_lt_add hmul h3) pow508_add_pow254_lt_pow512
  have hdm1 := divmod_spec (ofNat q 8) sum1 512 16 9 hq8.1 hsum1B
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hsum1Lt pow512_le_base16
  have hnumXLt : lval (divmod (ofNat q 8) sum1 16 9 512).2 < base ^ 8 := by
    rw [hdm1.2.2.2.2.2, hq8.2.2]; exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8
  have hnumXB : Bounded numXD := bounded_take hdm1.2.1 8
  have hnumXLen : numXD.length = 8 := by rw [List.length_take, hdm1.2.2.2.1]; norm_num
  have hnumXV : lval numXD = (edNegX4Nat * vu + (q - edNegX4Nat)) % q := by
    rw [lval_take_eq_of_lt 8 _ hnumXLt, hdm1.2.2.2.2.2, hsum1V, hq8.2.2]
  have hnL := limbsOfDigits_spec hnumXB hnumXLen
  have hdL := limbsOfDigits_spec huP1.1 huP1.2.1
  have hqSpec := quotientLimbs_spec _ _ hnL.1 hdL.1
  have hxOutB : Bounded xOutD := bounded_digitsOfLimbs hqSpec.1
  have hxOutVal : lval xOutD = xOutL.toNat := lval_digitsOfLimbs xOutL
  have hxOutEq : xOutL.toNat = ((lval numXD : Fq) * (lval uP1D : Fq)⁻¹).val := by
    rw [hqSpec.2, hnL.2, hdL.2]
  have hxOutLt : xOutL.toNat < q := by rw [hxOutEq]; exact ZMod.val_lt _
  have hp1B : Bounded (WitgenNat.mul xOutD uP1D) := bounded_mul _ _ hxOutB huP1.1
  have hp1V : lval (WitgenNat.mul xOutD uP1D) = xOutL.toNat * (vu + 1) := by
    rw [lval_mul, hxOutVal, huP1Val]
  have hc1uB : Bounded (WitgenNat.mul (ofNat (q - edNegX4Nat) 8) uD) := bounded_mul _ _ hqnx8.1 hu8.1
  have hc1uV : lval (WitgenNat.mul (ofNat (q - edNegX4Nat) 8) uD) = (q - edNegX4Nat) * vu := by
    rw [lval_mul, hqnx8.2.2, hu8.2.2]
  have hp2B : Bounded p2 := bounded_addc _ _ 0 hp1B hc1uB GF2Witgen.base_pos
  have hp2V : lval p2 = xOutL.toNat * (vu + 1) + (q - edNegX4Nat) * vu := by
    rw [lval_addc, hp1V, hc1uV, add_zero]
  have hp3B : Bounded p3 := bounded_addc _ _ 0 hp2B hnx8.1 GF2Witgen.base_pos
  have hp3V : lval p3 = xOutL.toNat * (vu + 1) + (q - edNegX4Nat) * vu + edNegX4Nat := by
    rw [lval_addc, hp2V, hnx8.2.2, add_zero]
  have hp3Lt2q2 : lval p3 < 2 * q * q := by
    have h1 : xOutL.toNat * (vu + 1) < q * q :=
      Nat.mul_lt_mul_of_lt_of_le' hxOutLt (by omega) (Nat.succ_pos vu)
    have h2 : (q - edNegX4Nat) * vu + edNegX4Nat < q * q := by
      have ha : (q - edNegX4Nat) * vu ≤ (q - 1) * (q - 1) :=
        Nat.mul_le_mul (Nat.le_pred_of_lt q_sub_edNegX4Nat_lt_q) (Nat.le_pred_of_lt hu)
      have hb : (q - 1) * (q - 1) ≤ (q - 1) * q := Nat.mul_le_mul_left (q - 1) (Nat.pred_le q)
      have hnxlt : edNegX4Nat < q := edNegX4Nat_lt_q
      have hc : (q - 1) * q + q = q * q := by
        have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel q_pos
        calc (q - 1) * q + q = (q - 1) * q + 1 * q := by rw [one_mul]
          _ = (q - 1 + 1) * q := (Nat.add_mul _ _ _).symm
          _ = q * q := by rw [hq1]
      omega
    calc lval p3 = xOutL.toNat * (vu + 1) + ((q - edNegX4Nat) * vu + edNegX4Nat) := by rw [hp3V]; ring
      _ < q * q + q * q := Nat.add_lt_add h1 h2
      _ = 2 * q * q := by ring
  have hp3Lt : lval p3 < 2 ^ 512 := by
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have hqq : q * q < 2 ^ 508 := by
      calc q * q < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' hq254 hq254
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    have h2 : 2 * q * q < 2 * 2 ^ 508 := by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hqq (by norm_num)
    exact lt_trans hp3Lt2q2 (lt_trans h2 two_mul_pow508_lt_pow512)
  have hdm2 := divmod_spec (ofNat q 8) p3 512 16 9 hq8.1 hp3B
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hp3Lt pow512_le_base16
  have hkVal : lval (divmod (ofNat q 8) p3 16 9 512).1 = lval p3 / q := by
    rw [hdm2.2.2.2.2.1, hq8.2.2]
  have hp3Mod : lval p3 % q = 0 := by
    rw [← ZMod.val_natCast (n := q) (lval p3), ZMod.val_eq_zero, hp3V]
    have huP1F_ne : (lval uP1D : Fq) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt huP1Lt, ZMod.val_zero] at hv
      exact huP1Ne hv
    have hxMul : ((xOutL.toNat : Fq) * (lval uP1D : Fq)) = (lval numXD : Fq) := by
      rw [hxOutEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ huP1F_ne, mul_one]
    have hnumXF : (lval numXD : Fq) = (edNegX4Nat : Fq) * (vu : Fq) + ((q - edNegX4Nat : ℕ) : Fq) := by
      rw [hnumXV]; push_cast [ZMod.natCast_mod]; rfl
    have hqsub : ((q - edNegX4Nat : ℕ) : Fq) = -(edNegX4Nat : Fq) := by
      have h : (q - edNegX4Nat) + edNegX4Nat = q := Nat.sub_add_cancel (le_of_lt edNegX4Nat_lt_q)
      have hc := congrArg (Nat.cast : ℕ → Fq) h
      rw [Nat.cast_add, ZMod.natCast_self] at hc
      linear_combination hc
    push_cast
    rw [show ((vu : Fq) + 1) = (lval uP1D : Fq) by rw [huP1Val]; push_cast; ring]
    rw [hxMul, hnumXF, hqsub]
    ring
  have hkVal' : kX = lval p3 / q := hkVal
  have hkq : (kX : ℤ) * (q : ℤ) = (lval p3 : ℤ) := by
    rw [hkVal']
    have hdiv := Nat.div_add_mod (lval p3) q
    rw [hp3Mod, add_zero] at hdiv
    have hcast : (q : ℤ) * ((lval p3 / q : ℕ) : ℤ) = (lval p3 : ℤ) := by
      exact_mod_cast hdiv
    linarith
  have hp3Z : (lval p3 : ℤ) = (xOutL.toNat : ℤ) * ((vu : ℤ) + 1) +
      ((q : ℤ) - (edNegX4Nat : ℤ)) * (vu : ℤ) + (edNegX4Nat : ℤ) := by
    rw [hp3V]
    push_cast [Nat.cast_sub (le_of_lt edNegX4Nat_lt_q)]
    ring
  have hold : (xOutL.toNat : ℤ) * ((vu : ℤ) + 1) +
      ((q : ℤ) - (edNegX4Nat : ℤ)) * (vu : ℤ) + (edNegX4Nat : ℤ) = (kX : ℤ) * (q : ℤ) :=
    hp3Z.symm.trans hkq.symm
  have hxOutZ : (xOutL.toNat : ℤ) < (q : ℤ) := by exact_mod_cast hxOutLt
  have hNZ : (edNegX4Nat : ℤ) < (q : ℤ) := by exact_mod_cast edNegX4Nat_lt_q
  have hqposZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast q_pos
  have hvuZ : (vu : ℤ) < (q : ℤ) := by exact_mod_cast hu
  have hWlt : (xOutL.toNat : ℤ) - (edNegX4Nat : ℤ) < (q : ℤ) := by linarith
  have hWvu_le : ((xOutL.toNat : ℤ) - (edNegX4Nat : ℤ)) * (vu : ℤ) ≤ (q : ℤ) * (vu : ℤ) :=
    mul_le_mul_of_nonneg_right hWlt.le (by exact_mod_cast Nat.zero_le vu)
  have hqv : (q : ℤ) * (vu : ℤ) < (q : ℤ) * (q : ℤ) :=
    mul_lt_mul_of_pos_left hvuZ hqposZ
  have hR : ((kX : ℤ) - (vu : ℤ)) * (q : ℤ) =
      ((xOutL.toNat : ℤ) - (edNegX4Nat : ℤ)) * (vu : ℤ) + (xOutL.toNat : ℤ) + (edNegX4Nat : ℤ) := by
    rw [sub_mul, hkq, hp3Z]; ring
  have hRlt : ((xOutL.toNat : ℤ) - (edNegX4Nat : ℤ)) * (vu : ℤ) + (xOutL.toNat : ℤ) + (edNegX4Nat : ℤ) <
      (q : ℤ) * (q : ℤ) + 2 * (q : ℤ) := by
    linarith only [hWvu_le, hqv, hxOutZ, hNZ]
  have hklt : (kX : ℤ) - (vu : ℤ) < (q : ℤ) + 2 := by
    by_contra hnot
    have hge : (q : ℤ) + 2 ≤ (kX : ℤ) - (vu : ℤ) := by omega
    have hm := mul_le_mul_of_nonneg_right hge (le_of_lt hqposZ)
    have hexp : ((q : ℤ) + 2) * (q : ℤ) = (q : ℤ) * (q : ℤ) + 2 * (q : ℤ) := by ring
    linarith only [hR, hRlt, hm, hexp]
  have hsub_le : vu ≤ kX + q := le_trans (Nat.le_of_lt hu) (Nat.le_add_left q kX)
  have hkX_lt_base9 : kX < base ^ 9 := by
    have hdivLt : lval p3 / q < 2 * q := by
      rw [Nat.div_lt_iff_lt_mul q_pos]; simpa [Nat.mul_assoc] using hp3Lt2q2
    have hkXeq : kX = lval p3 / q := hkVal
    have h2q_lt : 2 * q < 2 ^ 255 := by have : q < 2 ^ 254 := q_lt_2_254; omega
    have h255 : 2 ^ 255 < base ^ 9 := by rw [base_pow, W]; decide
    exact lt_trans (by rw [hkXeq]; exact hdivLt) (lt_trans h2q_lt h255)
  have hq_lt_base9 : q < base ^ 9 := by
    have h255 : 2 ^ 255 < base ^ 9 := by rw [base_pow, W]; decide
    exact lt_trans (by have : q < 2 ^ 254 := q_lt_2_254; omega) (lt_trans (by decide : 2 ^ 254 < 2 ^ 255) h255)
  have hqr2B := divmod_bounded_len (ofNat q 8) p3 16 9 512 hq8.1
  have hxBound : Bounded (addc kXList (ofNat q 9) 0) :=
    bounded_addc _ _ 0 hqr2B.1 (bounded_ofNat q 9) GF2Witgen.base_pos
  have hxVal : lval (addc kXList (ofNat q 9) 0) = kX + q := by
    rw [lval_addc, show lval kXList = kX from rfl, lval_ofNat_of_lt hq_lt_base9, add_zero]
  have hvu_base9 : vu < base ^ 9 := lt_trans hu hq_lt_base9
  have hyVal : lval (ofNat vu 9) = vu := lval_ofNat_of_lt hvu_base9
  have hlen : (ofNat vu 9).length ≤ (addc kXList (ofNat q 9) 0).length := by
    rw [length_ofNat, length_addc, hqr2B.2.2.1, length_ofNat]; omega
  have hkOut_eq : kOut = kX + q - vu := by
    rw [show kOut = lval (subb (addc kXList (ofNat q 9) 0) (ofNat vu 9) 0) from rfl]
    rw [lval_subb_of_le hxBound (bounded_ofNat vu 9) hlen (by rw [hxVal, hyVal]; exact hsub_le), hxVal, hyVal]
  have hvk_int : ((kX + q - vu : ℕ) : ℤ) = (kX : ℤ) - (vu : ℤ) + (q : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.sub_add_cancel hsub_le)
    have hc : ((kX + q - vu : ℕ) : ℤ) + (vu : ℤ) = (kX : ℤ) + (q : ℤ) := by
      simpa only [Nat.cast_add] using h
    linarith
  have h2q : (2 : ℤ) * (q : ℤ) + 2 < (2 ^ 255 : ℤ) := by unfold q; norm_num
  have hvk_lt : kX + q - vu < 2 ^ 255 := by
    have hzi : ((kX + q - vu : ℕ) : ℤ) < (2 ^ 255 : ℤ) := by
      rw [hvk_int]; linarith
    exact_mod_cast hzi
  have hnew : (xOutL.toNat : ℤ) * (vu : ℤ) - (edNegX4Nat : ℤ) * (vu : ℤ) +
      (xOutL.toNat : ℤ) + (edNegX4Nat : ℤ) + (q : ℤ) * (q : ℤ) =
      ((kX + q - vu : ℕ) : ℤ) * (q : ℤ) := by
    rw [hvk_int]
    linear_combination hold
  refine ⟨by rw [hxOutVal]; exact hxOutLt, ?_, ?_⟩
  · rw [hkOut_eq]; exact hvk_lt
  · rw [hkOut_eq, hxOutVal]; exact hnew

private theorem edX_quotient_bounded (u : Word 254) (env : ProverEnvironment K) :
    (quotientLimbs (limbsOfDigits (((divmod (ofNat q 8)
      (addc (WitgenNat.mul (ofNat edNegX4Nat 8) (ofNat (wordVal env.toEnvironment u) 8))
        (ofNat (q - edNegX4Nat) 8) 0) 16 9 512).2).take 8))
      (limbsOfDigits (subModQRaw (ofNat (wordVal env.toEnvironment u) 8) (ofNat (q - 1) 8)))).Bounded := by
  have hdm := divmod_bounded_len (ofNat q 8)
    (addc (WitgenNat.mul (ofNat edNegX4Nat 8) (ofNat (wordVal env.toEnvironment u) 8))
      (ofNat (q - edNegX4Nat) 8) 0) 16 9 512 (bounded_ofNat q 8)
  have h1 := bounded_take hdm.2.1 8
  have h2 : (((divmod (ofNat q 8)
    (addc (WitgenNat.mul (ofNat edNegX4Nat 8) (ofNat (wordVal env.toEnvironment u) 8))
      (ofNat (q - edNegX4Nat) 8) 0) 16 9 512).2).take 8).length = 8 := by
    rw [List.length_take, hdm.2.2.2]; norm_num
  have h3 := subModQRaw_bounded_len (ofNat (wordVal env.toEnvironment u) 8) (ofNat (q - 1) 8)
  exact (quotientLimbs_spec _ _ (limbsOfDigits_spec h1 h2).1 (limbsOfDigits_spec h3.1 h3.2).1).1

private theorem edX_numX_len (u : Word 254) :
    (((divmod (ofNat q 8)
      (addc (WitgenNat.mul (ofNat edNegX4Nat 8) (ofNat (wordVal dummyProverEnv.toEnvironment u) 8))
        (ofNat (q - edNegX4Nat) 8) 0) 16 9 512).2).take 8).length = 8 := by
  have h := divmod_bounded_len (ofNat q 8)
    (addc (WitgenNat.mul (ofNat edNegX4Nat 8) (ofNat (wordVal dummyProverEnv.toEnvironment u) 8))
      (ofNat (q - edNegX4Nat) 8) 0) 16 9 512 (bounded_ofNat q 8)
  rw [List.length_take, h.2.2.2]; norm_num

theorem computesV_edXProgram (u : Word 254) :
    ComputesV #[] (edXProgram u) (edXValue u) := by
  unfold edXProgram
  have hu := evalsBig_wordDigits (S := #[]) u
  refine Computes.bind (computesBig_subModQProg hu (evalsBig_constDigits (q - 1) 8))
    fun S1 uP1D hS1 huP1 => ?_
  have huP1Len : uP1D.length = 8 := by
    rw [← huP1.1 dummyProverEnv]; exact (subModQRaw_bounded_len _ _).2
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits edNegX4Nat 8) (hu.mono hS1))
    fun S2 prod1 hS2 hprod1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hprod1 (evalsBig_constDigits (q - edNegX4Nat) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos))
    fun S3 sum1 hS3 hsum1 => ?_
  refine Computes.bind (computesPair_divmodP qDigits sum1 16 9 512 (evalsBig_constDigits q 8) hsum1)
    fun S4 qr1 hS4 hqr1 => ?_
  have hnumX := evalsBig_take hqr1.2 8
  have hnumXLen : (qr1.2.take 8).length = 8 := by
    rw [← hnumX.1 dummyProverEnv]; exact edX_numX_len u
  have h14 := ((hS1.trans hS2).trans hS3).trans hS4
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList hnumX hnumXLen)
    (evalsL8_ofList (huP1.mono ((hS2.trans hS3).trans hS4)) huP1Len))
    fun S5 xOutL hS5 hxOutL => ?_
  have hxOutBig := evalsBig_toList hxOutL (edX_quotient_bounded u)
  have h15 := h14.trans hS5
  refine Computes.bind (computesBig_mulP _ _ hxOutBig (huP1.mono (((hS2.trans hS3).trans hS4).trans hS5)))
    fun S6 p1 hS6 hp1 => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits (q - edNegX4Nat) 8) (hu.mono (h15.trans hS6)))
    fun S7 c1u hS7 hc1u => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp1.mono hS7) hc1u
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos))
    fun S8 p2 hS8 hp2 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hp2 (evalsBig_constDigits edNegX4Nat 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos))
    fun S9 p3 hS9 hp3 => ?_
  refine Computes.bind (computesPair_divmodP qDigits p3 16 9 512 (evalsBig_constDigits q 8) hp3)
    fun S10 qr2 hS10 hqr2 => ?_
  have h1_10 := ((((hS6.trans hS7).trans hS8).trans hS9).trans hS10)
  refine Computes.bind (computesBig_addP _ _ (uc 0) hqr2.1
    (evalsBig_constDigits q 9) (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos))
    fun S11 kSum hS11 hkSum => ?_
  have h0_5 := hS1.trans (hS2.trans (hS3.trans (hS4.trans hS5)))
  have h0_11 := h0_5.trans (h1_10.trans hS11)
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hkSum
    (evalsBig_resizeDigits (hu.mono h0_11) 9) (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S12 kOutB hS12 hkOut => ?_
  have h1_12 := h1_10.trans (hS11.trans hS12)
  exact Computes.pure ((evalsV_pairBitsOut (hxOutBig.mono h1_12) hkOut.1).congr fun env => by
    have hw8 : lval (ofNat (wordVal env.toEnvironment u) 8) = wordVal env.toEnvironment u :=
      lval_ofNat_of_lt (lt_trans (wordVal_lt env.toEnvironment u) (by decide : 2 ^ 254 < base ^ 8))
    simp only [edXValue, edXRaw, hw8])

def edXIR (u : Word 254) : Witgen.WitgenIR K 509 := sealIR (edXProgram u)
theorem isIR_edXIR (u : Word 254) : Challenge.WitgenIR.IsIR (edXIR u) := isIR_sealIR _

theorem eval_edXIR (u : Word 254) (env : ProverEnvironment K) :
    (edXIR u).eval env = edXValue u env := by
  rw [edXIR, sealIR_eq]
  exact (computesV_edXProgram u).toIR env

theorem eval_edXIR_congr (u : Word 254) {env env' : ProverEnvironment K}
    (hu : ∀ i (hi : i < 254), u[i].eval env.toEnvironment = u[i].eval env'.toEnvironment) :
    (edXIR u).eval env = (edXIR u).eval env' := by
  rw [eval_edXIR, eval_edXIR]
  simp only [edXValue, wordVal_congr u hu]

def edYProgram (u v : Word 254) : M K (VExpr K 509) := do
  let uD := wordDigits u
  let vD := wordDigits v
  let prod1 ← mulP (constDigits v4Nat 8) uD
  let qr1 ← divmodP qDigits prod1 16 9 512
  let numYD := qr1.2.take 8
  let yOutL ← quotientP (L8.ofList numYD) (L8.ofList vD)
  let yOutD := yOutL.toList
  let p1 ← mulP yOutD vD
  let c2u ← mulP (constDigits (q - v4Nat) 8) uD
  let p2 ← addP p1 c2u (uc 0)
  let qr2 ← divmodP qDigits p2 16 9 512
  return pairBitsOut yOutD qr2.1

def edYRaw (vu vv : ℕ) : ℕ × ℕ :=
  let uD := ofNat vu 8
  let vD := ofNat vv 8
  let prod1 := WitgenNat.mul (ofNat v4Nat 8) uD
  let numYD := ((divmod (ofNat q 8) prod1 16 9 512).2).take 8
  let yOutD := digitsOfLimbs (quotientLimbs (limbsOfDigits numYD) (limbsOfDigits vD))
  let p2 := addc (WitgenNat.mul yOutD vD) (WitgenNat.mul (ofNat (q - v4Nat) 8) uD) 0
  (lval yOutD, lval (divmod (ofNat q 8) p2 16 9 512).1)

def edYValue (u v : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  let p := edYRaw (wordVal env.toEnvironment u) (wordVal env.toEnvironment v)
  pairBitsVec p.1 p.2

theorem edYRaw_spec {vu vv : ℕ} (hu : vu < q) (hv : vv < q) (hv_ne : vv ≠ 0) :
    let (vy, vk) := edYRaw vu vv
    vy < q ∧ vk < 2 ^ 255 ∧ vy * vv + (q - v4Nat) * vu = vk * q := by
  dsimp only [edYRaw]
  set uD := ofNat vu 8
  set vD := ofNat vv 8
  set prod1 := WitgenNat.mul (ofNat v4Nat 8) uD
  set numYD := ((divmod (ofNat q 8) prod1 16 9 512).2).take 8
  set yOutL := quotientLimbs (limbsOfDigits numYD) (limbsOfDigits vD)
  set yOutD := digitsOfLimbs yOutL
  set p2 := addc (WitgenNat.mul yOutD vD) (WitgenNat.mul (ofNat (q - v4Nat) 8) uD) 0
  have hu8 := ofNat_spec_w (lt_trans hu q_lt_base8)
  have hv8 := ofNat_spec_w (lt_trans hv q_lt_base8)
  have hv4_8 := ofNat_spec_w (lt_trans edV4Nat_lt_q q_lt_base8)
  have hqv4_8 := ofNat_spec_w (lt_trans q_sub_edV4Nat_lt_q q_lt_base8)
  have hq8 := ofNat_spec_w q_lt_base8
  have hprod1B : Bounded prod1 := bounded_mul _ _ hv4_8.1 hu8.1
  have hprod1V : lval prod1 = v4Nat * vu := by rw [lval_mul, hv4_8.2.2, hu8.2.2]
  have hprod1Lt : lval prod1 < 2 ^ 512 := by
    rw [hprod1V]
    have hmul : v4Nat * vu < 2 ^ 508 := by
      calc v4Nat * vu < 2 ^ 254 * 2 ^ 254 :=
            Nat.mul_lt_mul'' (lt_trans edV4Nat_lt_q q_lt_2_254) (lt_trans hu q_lt_2_254)
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    exact lt_trans hmul (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
  have hdm1 := divmod_spec (ofNat q 8) prod1 512 16 9 hq8.1 hprod1B
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hprod1Lt pow512_le_base16
  have hnumYLt : lval (divmod (ofNat q 8) prod1 16 9 512).2 < base ^ 8 := by
    rw [hdm1.2.2.2.2.2, hq8.2.2]; exact lt_trans (Nat.mod_lt _ q_pos) q_lt_base8
  have hnumYB : Bounded numYD := bounded_take hdm1.2.1 8
  have hnumYLen : numYD.length = 8 := by rw [List.length_take, hdm1.2.2.2.1]; norm_num
  have hnumYV : lval numYD = (v4Nat * vu) % q := by
    rw [lval_take_eq_of_lt 8 _ hnumYLt, hdm1.2.2.2.2.2, hprod1V, hq8.2.2]
  have hnL := limbsOfDigits_spec hnumYB hnumYLen
  have hdL := limbsOfDigits_spec hv8.1 hv8.2.1
  have hqSpec := quotientLimbs_spec _ _ hnL.1 hdL.1
  have hyOutB : Bounded yOutD := bounded_digitsOfLimbs hqSpec.1
  have hyOutVal : lval yOutD = yOutL.toNat := lval_digitsOfLimbs yOutL
  have hyOutEq : yOutL.toNat = ((lval numYD : Fq) * (vv : Fq)⁻¹).val := by
    rw [hqSpec.2, hnL.2, hdL.2, hv8.2.2]
  have hyOutLt : yOutL.toNat < q := by rw [hyOutEq]; exact ZMod.val_lt _
  have hp1B : Bounded (WitgenNat.mul yOutD vD) := bounded_mul _ _ hyOutB hv8.1
  have hp1V : lval (WitgenNat.mul yOutD vD) = yOutL.toNat * vv := by
    rw [lval_mul, hyOutVal, hv8.2.2]
  have hc2uB : Bounded (WitgenNat.mul (ofNat (q - v4Nat) 8) uD) := bounded_mul _ _ hqv4_8.1 hu8.1
  have hc2uV : lval (WitgenNat.mul (ofNat (q - v4Nat) 8) uD) = (q - v4Nat) * vu := by
    rw [lval_mul, hqv4_8.2.2, hu8.2.2]
  have hp2B : Bounded p2 := bounded_addc _ _ 0 hp1B hc2uB GF2Witgen.base_pos
  have hp2V : lval p2 = yOutL.toNat * vv + (q - v4Nat) * vu := by
    rw [lval_addc, hp1V, hc2uV, add_zero]
  have hp2Lt2q2 : lval p2 < 2 * q * q := by
    have h1 : yOutL.toNat * vv < q * q := Nat.mul_lt_mul'' hyOutLt hv
    have h2 : (q - v4Nat) * vu < q * q := Nat.mul_lt_mul'' q_sub_edV4Nat_lt_q hu
    calc lval p2 = yOutL.toNat * vv + (q - v4Nat) * vu := hp2V
      _ < q * q + q * q := Nat.add_lt_add h1 h2
      _ = 2 * q * q := by ring
  have hp2Lt : lval p2 < 2 ^ 512 := by
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have hqq : q * q < 2 ^ 508 := by
      calc q * q < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' hq254 hq254
        _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm
    have h2 : 2 * q * q < 2 * 2 ^ 508 := by rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hqq (by norm_num)
    exact lt_trans hp2Lt2q2 (lt_trans h2 two_mul_pow508_lt_pow512)
  have hdm2 := divmod_spec (ofNat q 8) p2 512 16 9 hq8.1 hp2B
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hp2Lt pow512_le_base16
  have hkVal : lval (divmod (ofNat q 8) p2 16 9 512).1 = lval p2 / q := by
    rw [hdm2.2.2.2.2.1, hq8.2.2]
  have hp2Mod : lval p2 % q = 0 := by
    rw [← ZMod.val_natCast (n := q) (lval p2), ZMod.val_eq_zero, hp2V]
    have hvF_ne : (vv : Fq) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv, ZMod.val_zero] at hval
      exact hv_ne hval
    have hyMul : ((yOutL.toNat : Fq) * (vv : Fq)) = (lval numYD : Fq) := by
      rw [hyOutEq, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hvF_ne, mul_one]
    have hnumYF : (lval numYD : Fq) = (v4Nat : Fq) * (vu : Fq) := by
      rw [hnumYV]; push_cast [ZMod.natCast_mod]; rfl
    have hqsub : ((q - v4Nat : ℕ) : Fq) = -(v4Nat : Fq) := by
      have h : (q - v4Nat) + v4Nat = q := Nat.sub_add_cancel (le_of_lt edV4Nat_lt_q)
      have hc := congrArg (Nat.cast : ℕ → Fq) h
      rw [Nat.cast_add, ZMod.natCast_self] at hc
      linear_combination hc
    push_cast
    rw [hyMul, hnumYF, hqsub]
    ring
  refine ⟨by rw [hyOutVal]; exact hyOutLt, ?_, ?_⟩
  · rw [hkVal]
    have hdivLt : lval p2 / q < 2 * q := by
      rw [Nat.div_lt_iff_lt_mul q_pos]; simpa [Nat.mul_assoc] using hp2Lt2q2
    exact lt_trans hdivLt (by have : q < 2 ^ 254 := q_lt_2_254; omega)
  · rw [hyOutVal, hkVal, ← hp2V]
    have hdiv := Nat.div_add_mod (lval p2) q
    rw [hp2Mod, add_zero, Nat.mul_comm] at hdiv
    exact hdiv.symm

private theorem edY_quotient_bounded (u v : Word 254) (env : ProverEnvironment K) :
    (quotientLimbs (limbsOfDigits (((divmod (ofNat q 8)
      (WitgenNat.mul (ofNat v4Nat 8) (ofNat (wordVal env.toEnvironment u) 8)) 16 9 512).2).take 8))
      (limbsOfDigits (ofNat (wordVal env.toEnvironment v) 8))).Bounded := by
  have hdm := divmod_bounded_len (ofNat q 8)
    (WitgenNat.mul (ofNat v4Nat 8) (ofNat (wordVal env.toEnvironment u) 8))
    16 9 512 (bounded_ofNat q 8)
  have h1 := bounded_take hdm.2.1 8
  have h2 : (((divmod (ofNat q 8)
    (WitgenNat.mul (ofNat v4Nat 8) (ofNat (wordVal env.toEnvironment u) 8)) 16 9 512).2).take 8).length = 8 := by
    rw [List.length_take, hdm.2.2.2]; norm_num
  have h3 := ofNat_spec_w (lt_trans (wordVal_lt env.toEnvironment v)
    (by rw [base_pow, W]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  exact (quotientLimbs_spec _ _ (limbsOfDigits_spec h1 h2).1 (limbsOfDigits_spec h3.1 h3.2.1).1).1

private theorem edY_numY_len (u : Word 254) :
    (((divmod (ofNat q 8)
      (WitgenNat.mul (ofNat v4Nat 8) (ofNat (wordVal dummyProverEnv.toEnvironment u) 8)) 16 9 512).2).take 8).length = 8 := by
  have h := divmod_bounded_len (ofNat q 8)
    (WitgenNat.mul (ofNat v4Nat 8) (ofNat (wordVal dummyProverEnv.toEnvironment u) 8))
    16 9 512 (bounded_ofNat q 8)
  rw [List.length_take, h.2.2.2]; norm_num

theorem computesV_edYProgram (u v : Word 254) :
    ComputesV #[] (edYProgram u v) (edYValue u v) := by
  unfold edYProgram
  have hu := evalsBig_wordDigits (S := #[]) u
  have hv := evalsBig_wordDigits (S := #[]) v
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits v4Nat 8) hu)
    fun S1 prod1 hS1 hprod1 => ?_
  refine Computes.bind (computesPair_divmodP qDigits prod1 16 9 512 (evalsBig_constDigits q 8) hprod1)
    fun S2 qr1 hS2 hqr1 => ?_
  have hnumY := evalsBig_take hqr1.2 8
  have hnumYLen : (qr1.2.take 8).length = 8 := by
    rw [← hnumY.1 dummyProverEnv]; exact edY_numY_len u
  have h12 := hS1.trans hS2
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList hnumY hnumYLen)
    (evalsL8_ofList (hv.mono h12) (length_limbsDigits 1 v.toList 8)))
    fun S3 yOutL hS3 hyOutL => ?_
  have hyOutBig := evalsBig_toList hyOutL (edY_quotient_bounded u v)
  have h13 := h12.trans hS3
  refine Computes.bind (computesBig_mulP _ _ hyOutBig (hv.mono h13))
    fun S4 p1 hS4 hp1 => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits (q - v4Nat) 8) (hu.mono (h13.trans hS4)))
    fun S5 c2u hS5 hc2u => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hp1.mono hS5) hc2u
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos))
    fun S6 p2 hS6 hp2 => ?_
  refine Computes.bind (computesPair_divmodP qDigits p2 16 9 512 (evalsBig_constDigits q 8) hp2)
    fun S7 qr2 hS7 hqr2 => ?_
  exact Computes.pure ((evalsV_pairBitsOut (hyOutBig.mono (((hS4.trans hS5).trans hS6).trans hS7)) hqr2.1).congr fun env => by
    simp only [edYValue, edYRaw])

def edYIR (u v : Word 254) : Witgen.WitgenIR K 509 := sealIR (edYProgram u v)
theorem isIR_edYIR (u v : Word 254) : Challenge.WitgenIR.IsIR (edYIR u v) := isIR_sealIR _

theorem eval_edYIR (u v : Word 254) (env : ProverEnvironment K) :
    (edYIR u v).eval env = edYValue u v env := by
  rw [edYIR, sealIR_eq]
  exact (computesV_edYProgram u v).toIR env

theorem eval_edYIR_congr (u v : Word 254) {env env' : ProverEnvironment K}
    (hu : ∀ i (hi : i < 254), u[i].eval env.toEnvironment = u[i].eval env'.toEnvironment)
    (hv : ∀ i (hi : i < 254), v[i].eval env.toEnvironment = v[i].eval env'.toEnvironment) :
    (edYIR u v).eval env = (edYIR u v).eval env' := by
  rw [eval_edYIR, eval_edYIR]
  simp only [edYValue, wordVal_congr u hu, wordVal_congr v hv]

end FusedMontToEd

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns
