import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Solution.BabyJubJubScalarMulGF2.FusedPrefix
import Solution.BabyJubJubScalarMulGF2.FusedWholeCircuit
import Solution.BabyJubJubScalarMulGF2.FusedBindClosed
import Solution.BabyJubJubScalarMulGF2.FusedSuffix
import Solution.BabyJubJubScalarMulGF2.WeierCurve
import Solution.BabyJubJubScalarMulGF2.WeierWitgen
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeAssert
import Solution.BabyJubJubScalarMulGF2.DeferredGuard

section

namespace Solution.BabyJubJubScalarMulGF2.DoubleYHint
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Arith GF2Witgen GF2WitgenRns WitgenNat WitgenBigNat
set_option maxRecDepth 4096

structure Hint where
  lam : Word 254
  x   : Word 254
  x2  : Word 254
  y   : Word 254

def Hint.Affine (h : Hint) : Prop :=
  GF2Core.AffineW h.lam ∧ GF2Core.AffineW h.x ∧ GF2Core.AffineW h.x2 ∧ GF2Core.AffineW h.y

def Hint.LtQ (env : Environment K) (h : Hint) : Prop :=
  wordVal env h.lam < q ∧ wordVal env h.x < q ∧ wordVal env h.x2 < q ∧ wordVal env h.y < q

def Hint.Reads (k : ℕ) (h : Hint) : Prop :=
  ReadsW k h.lam ∧ ReadsW k h.x ∧ ReadsW k h.x2 ∧ ReadsW k h.y

theorem Hint.Reads.mono {k k' : ℕ} {h : Hint} (hr : h.Reads k) (hk : k ≤ k') : h.Reads k' :=
  ⟨fun i hi => (hr.1 i hi).mono hk,
   fun i hi => (hr.2.1 i hi).mono hk,
   fun i hi => (hr.2.2.1 i hi).mono hk,
   fun i hi => (hr.2.2.2 i hi).mono hk⟩

def digitsProgram (h : Hint) : M K (List (U64Expr K) × List (U64Expr K)) := do
  let lamD := wordDigits h.lam
  let x1D := wordDigits h.x
  let x3D := wordDigits h.x2
  let y1D := wordDigits h.y
  let lx1 ← mulP lamD x1D
  let lhs ← addP lx1 (constDigits y3Bias 16) (uc 0)
  let lx3 ← mulP lamD x3D
  let rhs ← addP lx3 y1D (uc 0)
  let diffB ← subP lhs rhs (uc 0)
  divmodP (constDigits q 8) diffB.1 16 9 512

def rawPair (h : Hint) (env : ProverEnvironment K) : ℕ × ℕ :=
  montY3SubRaw (wordVal env.toEnvironment h.lam) (wordVal env.toEnvironment h.x)
    (wordVal env.toEnvironment h.x2) (wordVal env.toEnvironment h.y)

def rawDigits (h : Hint) (env : ProverEnvironment K) : List ℕ × List ℕ :=
  let lx1 := WitgenNat.mul (ofNat (wordVal env.toEnvironment h.lam) 8) (ofNat (wordVal env.toEnvironment h.x) 8)
  let lhs := addc lx1 (ofNat y3Bias 16) 0
  let lx3 := WitgenNat.mul (ofNat (wordVal env.toEnvironment h.lam) 8) (ofNat (wordVal env.toEnvironment h.x2) 8)
  let rhs := addc lx3 (ofNat (wordVal env.toEnvironment h.y) 8) 0
  let diff := subb lhs rhs 0
  divmod (ofNat q 8) diff 16 9 512

theorem rawDigits_lval (h : Hint) (env : ProverEnvironment K) :
    (lval (rawDigits h env).2, lval (rawDigits h env).1) = rawPair h env := rfl

private theorem bpos_local : 0 < base := WitgenNat.base_pos

theorem computes_digitsProgram (S : Array (Step K)) (h : Hint) :
    ComputesPair S (digitsProgram h) (rawDigits h) := by
  unfold digitsProgram rawDigits
  have hlam := evalsBig_wordDigits (S := S) h.lam
  have hx1 := evalsBig_wordDigits (S := S) h.x
  have hx3 := evalsBig_wordDigits (S := S) h.x2
  have hy1 := evalsBig_wordDigits (S := S) h.y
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
  exact computesPair_divmodP (constDigits q 8) diffB.1 16 9 512
    (evalsBig_constDigits q 8) hdiff.1

theorem ofNat_spec {v n : ℕ} (hv : v < base ^ n) :
    Bounded (ofNat v n) ∧ (ofNat v n).length = n ∧ lval (ofNat v n) = v :=
  ⟨bounded_ofNat v n, length_ofNat v n, lval_ofNat_of_lt hv⟩

theorem lval_lt_pow_base : ∀ {xs : List ℕ}, Bounded xs → lval xs < base ^ xs.length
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

theorem length_addc : ∀ (a b : List ℕ) (c : ℕ),
    (addc a b c).length = max a.length b.length + 1
  | [], [], _ => by simp [addc]
  | [], _ :: bs, c => by simp [addc, length_addc [] bs _]
  | _ :: as, [], c => by simp [addc, length_addc as [] _]
  | _ :: as, _ :: bs, c => by simp only [addc, List.length_cons, length_addc as bs _]; omega

theorem subb_exact {xs ys : List ℕ} (hx : Bounded xs) (hy : Bounded ys)
    (hge : lval ys ≤ lval xs) (hlen : ys.length ≤ xs.length) :
    Bounded (subb xs ys 0) ∧ lval (subb xs ys 0) = lval xs - lval ys :=
  ⟨bounded_subb xs ys 0 hx hy (by norm_num), lval_subb_of_le hx hy hlen hge⟩


theorem length_mulAdd : ∀ (b : List ℕ) (x c : ℕ), (mulAdd b x c).length = b.length + 1
  | [], _, _ => by simp [mulAdd]
  | _ :: bs, x, c => by simp only [mulAdd, List.length_cons, length_mulAdd bs _ _]

theorem length_mul_eq : ∀ (a b : List ℕ), a ≠ [] →
    (WitgenNat.mul a b).length = 2 * a.length + b.length
  | [], _, h => absurd rfl h
  | [a], b, _ => by simp only [WitgenNat.mul, length_addc, length_mulAdd, List.length_cons, List.length_nil]; omega
  | a :: a' :: as, b, _ => by
    have ih := length_mul_eq (a' :: as) b (List.cons_ne_nil _ _)
    simp only [WitgenNat.mul, length_addc, length_mulAdd, List.length_cons] at ih ⊢; omega

theorem evalsU_wireU {S : Array (Step K)} (w : Wire) :
    EvalsU S (wireU w) (fun env => (w.eval env.toEnvironment).val) :=
  (EvalsU.bit w 0).congr fun env => by
    rcases f2_cases (w.eval env.toEnvironment) with h | h <;> rw [h] <;> decide

/-! ## 1. 511-bit Pair Output (`Word 254 × Word 257`) -/

theorem rawDigits_bounded_and_lengths (h : Hint) (env : ProverEnvironment K)
    (hl : wordVal env.toEnvironment h.lam < q)
    (hx : wordVal env.toEnvironment h.x < q)
    (hx2 : wordVal env.toEnvironment h.x2 < q)
    (hy : wordVal env.toEnvironment h.y < q) :
    Bounded (rawDigits h env).1 ∧ Bounded (rawDigits h env).2 ∧
    (rawDigits h env).1.length = 16 ∧ (rawDigits h env).2.length = 9 := by
  unfold rawDigits
  set E := env.toEnvironment
  have hlam8 := ofNat_spec (lt_trans hl q_lt_base8)
  have hx18 := ofNat_spec (lt_trans hx q_lt_base8)
  have hx38 := ofNat_spec (lt_trans hx2 q_lt_base8)
  have hy18 := ofNat_spec (lt_trans hy q_lt_base8)
  have hbias16 := ofNat_spec y3Bias_lt_base16
  have hq8 := ofNat_spec q_lt_base8
  have hlhsB : Bounded (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x) 8)) (ofNat y3Bias 16) 0) :=
    bounded_addc _ _ 0 (bounded_mul _ _ hlam8.1 hx18.1) hbias16.1 bpos_local
  have hrhsB : Bounded (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x2) 8)) (ofNat (wordVal E h.y) 8) 0) :=
    bounded_addc _ _ 0 (bounded_mul _ _ hlam8.1 hx38.1) hy18.1 bpos_local
  have hlhsVal : lval (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x) 8)) (ofNat y3Bias 16) 0) =
      wordVal E h.lam * wordVal E h.x + y3Bias := by
    rw [lval_addc, lval_mul, hlam8.2.2, hx18.2.2, hbias16.2.2, Nat.add_zero]
  have hrhsVal : lval (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x2) 8)) (ofNat (wordVal E h.y) 8) 0) =
      wordVal E h.lam * wordVal E h.x2 + wordVal E h.y := by
    rw [lval_addc, lval_mul, hlam8.2.2, hx38.2.2, hy18.2.2, Nat.add_zero]
  have hge : lval (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x2) 8)) (ofNat (wordVal E h.y) 8) 0) ≤
      lval (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x) 8)) (ofNat y3Bias 16) 0) := by
    rw [hrhsVal, hlhsVal]
    have hq254 : q < 2 ^ 254 := q_lt_2_254
    have h1 : wordVal E h.lam * wordVal E h.x2 + wordVal E h.y < q * q := by
      have hm : wordVal E h.lam * wordVal E h.x2 ≤ (q - 1) * (q - 1) :=
        Nat.mul_le_mul (Nat.le_sub_one_of_lt hl) (Nat.le_sub_one_of_lt hx2)
      have hq1 : (q - 1) * (q - 1) + (q - 1) < q * q := by
        have hqge : 1 ≤ q := q_pos
        have : (q - 1) * (q - 1) + (q - 1) = (q - 1) * q := by
          calc (q - 1) * (q - 1) + (q - 1)
              = (q - 1) * ((q - 1) + 1) := (Nat.mul_add_one (q - 1) (q - 1)).symm
            _ = (q - 1) * q := by rw [Nat.sub_add_cancel hqge]
        rw [this]; exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt q_pos Nat.one_pos) q_pos
      omega
    have h2 : q * q < y3Bias := by
      unfold y3Bias; exact Nat.mul_lt_mul_of_pos_left q_lt_2_254 q_pos
    omega
  have hlen : (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x2) 8)) (ofNat (wordVal E h.y) 8) 0).length ≤
      (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x) 8)) (ofNat y3Bias 16) 0).length := by
    have hne : ofNat (wordVal E h.lam) 8 ≠ [] := by
      intro hc; have := length_ofNat (wordVal E h.lam) 8; rw [hc] at this; simp at this
    rw [length_addc, length_addc, length_mul_eq _ _ hne, length_mul_eq _ _ hne,
      hlam8.2.1, hx18.2.1, hx38.2.1, hy18.2.1, hbias16.2.1]
    omega
  have hdiff := subb_exact hlhsB hrhsB hge hlen
  have hdiffLt : lval (subb (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x) 8)) (ofNat y3Bias 16) 0)
      (addc (WitgenNat.mul (ofNat (wordVal E h.lam) 8) (ofNat (wordVal E h.x2) 8)) (ofNat (wordVal E h.y) 8) 0) 0) < 2 ^ 512 := by
    rw [hdiff.2, hlhsVal, hrhsVal]
    have h1 : wordVal E h.lam * wordVal E h.x < 2 ^ 508 := by
      calc wordVal E h.lam * wordVal E h.x < 2 ^ 254 * 2 ^ 254 :=
            Nat.mul_lt_mul'' (lt_trans hl q_lt_2_254) (lt_trans hx q_lt_2_254)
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
  have hdm := divmod_spec (ofNat q 8) _ 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt hbase16
  exact ⟨hdm.1, hdm.2.1, hdm.2.2.1, hdm.2.2.2.1⟩


private theorem take8_of_bound {xs : List ℕ} {v : ℕ}
    (hb : Bounded xs) (hlen : 8 ≤ xs.length) (heq : lval xs = v) (hlt : v < 2 ^ 256) :
    lval (xs.take 8) = v := by
  have htake : ofNat (lval xs) 8 = xs.take 8 := FusedDigits.ofNat_lval_take xs hb 8 hlen
  rw [← htake, lval_ofNat, heq]
  exact Nat.mod_eq_of_lt hlt

private theorem pair_bounds_of_let {p : ℕ × ℕ} {P : Prop}
    (h : let (vy3, vk) := p; vy3 < q ∧ vk < 2 ^ 255 ∧ P) :
    p.1 < q ∧ p.2 < 2 ^ 255 := by
  rcases p with ⟨a, b⟩
  exact ⟨h.1, h.2.1⟩

private theorem take8_yp_of_pair (d : List ℕ × List ℕ) (p : ℕ × ℕ)
    (hpair : (lval d.2, lval d.1) = p)
    (hb : Bounded d.2) (hlen : 8 ≤ d.2.length) (h1 : p.1 < q) :
    lval (d.2.take 8) = p.1 :=
  take8_of_bound hb hlen (congrArg Prod.fst hpair) (lt_trans h1 (by unfold q; decide))

private theorem take8_helper_of_pair (d : List ℕ × List ℕ) (p : ℕ × ℕ)
    (hpair : (lval d.2, lval d.1) = p)
    (hb : Bounded d.1) (hlen : 8 ≤ d.1.length) (h2 : p.2 < 2 ^ 255) :
    lval (d.1.take 8) = p.2 :=
  take8_of_bound hb hlen (congrArg Prod.snd hpair) (lt_trans h2 (by decide))

attribute [local irreducible] rawDigits rawPair

theorem rawDigits_take8_yp (h : Hint) (env : ProverEnvironment K)
    (hl : wordVal env.toEnvironment h.lam < q)
    (hx : wordVal env.toEnvironment h.x < q)
    (hx2 : wordVal env.toEnvironment h.x2 < q)
    (hy : wordVal env.toEnvironment h.y < q) :
    lval ((rawDigits h env).2.take 8) = (rawPair h env).1 := by
  have hb := rawDigits_bounded_and_lengths h env hl hx hx2 hy
  have hpb : (rawPair h env).1 < q ∧ (rawPair h env).2 < 2 ^ 255 := by
    unfold rawPair
    exact pair_bounds_of_let (montY3SubRaw_spec hl hx hx2 hy)
  have hlen : 8 ≤ (rawDigits h env).2.length := by rw [hb.2.2.2]; decide
  exact take8_yp_of_pair (rawDigits h env) (rawPair h env) (rawDigits_lval h env) hb.2.1 hlen hpb.1

theorem rawDigits_take8_helper (h : Hint) (env : ProverEnvironment K)
    (hl : wordVal env.toEnvironment h.lam < q)
    (hx : wordVal env.toEnvironment h.x < q)
    (hx2 : wordVal env.toEnvironment h.x2 < q)
    (hy : wordVal env.toEnvironment h.y < q) :
    lval ((rawDigits h env).1.take 8) = (rawPair h env).2 := by
  have hb := rawDigits_bounded_and_lengths h env hl hx hx2 hy
  have hpb : (rawPair h env).1 < q ∧ (rawPair h env).2 < 2 ^ 255 := by
    unfold rawPair
    exact pair_bounds_of_let (montY3SubRaw_spec hl hx hx2 hy)
  have hlen : 8 ≤ (rawDigits h env).1.length := by rw [hb.2.2.1]; decide
  exact take8_helper_of_pair (rawDigits h env) (rawPair h env) (rawDigits_lval h env) hb.1 hlen hpb.2

theorem rawPair_congr (h : Hint) {env env' : ProverEnvironment K}
    (hl : ∀ i (hi : i < 254), h.lam[i].eval env.toEnvironment = h.lam[i].eval env'.toEnvironment)
    (hx : ∀ i (hi : i < 254), h.x[i].eval env.toEnvironment = h.x[i].eval env'.toEnvironment)
    (hx2 : ∀ i (hi : i < 254), h.x2[i].eval env.toEnvironment = h.x2[i].eval env'.toEnvironment)
    (hy : ∀ i (hi : i < 254), h.y[i].eval env.toEnvironment = h.y[i].eval env'.toEnvironment) :
    rawPair h env = rawPair h env' := by
  simp only [rawPair, wordVal_congr h.lam hl, wordVal_congr h.x hx,
    wordVal_congr h.x2 hx2, wordVal_congr h.y hy]

end Solution.BabyJubJubScalarMulGF2.DoubleYHint

end


section

namespace Solution.BabyJubJubScalarMulGF2.FusedWholeHint
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Witgen GF2WitgenRns WeierWitgen WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
open DoubleYHint FusedSlopePrefix
theorem quotientLimbs_bounded_ofLen {a b : List ℕ}
    (ha : Bounded a) (hb : Bounded b) (hla : a.length = 8) (hlb : b.length = 8) :
    (quotientLimbs (limbsOfDigits a) (limbsOfDigits b)).Bounded :=
  (quotientLimbs_spec _ _
    (limbsOfDigits_spec ha hla).1 (limbsOfDigits_spec hb hlb).1).1
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private theorem bpos_local : 0 < base := WitgenNat.base_pos

private def dummyEnv : ProverEnvironment K :=
  ProverEnvironment.mk ⟨fun _ => 0, fun _ _ => #[]⟩ (ProverHint.empty K)

def y3Digits (m xp xd : Word 254) (ypD : List (U64Expr K)) :
    M K (List (U64Expr K) × List (U64Expr K)) := do
  let mxP ← mulP (wordDigits m) (wordDigits xp)
  let left ← addP mxP (constDigits y3Bias 16) (uc 0)
  let mxD ← mulP (wordDigits m) (wordDigits xd)
  let right ← addP mxD ypD (uc 0)
  let diff ← subP left right (uc 0)
  divmodP qDigits diff.1 16 9 512

def y3DigitsValue (m xp xd : Word 254) (YP : ProverEnvironment K → List ℕ)
    (env : ProverEnvironment K) : List ℕ × List ℕ :=
  let mD := ofNat (wordVal env.toEnvironment m) 8
  let xpD := ofNat (wordVal env.toEnvironment xp) 8
  let xdD := ofNat (wordVal env.toEnvironment xd) 8
  let left := addc (WitgenNat.mul mD xpD) (ofNat y3Bias 16) 0
  let right := addc (WitgenNat.mul mD xdD) (YP env) 0
  divmod (ofNat q 8) (subb left right 0) 16 9 512

theorem computes_y3Digits (S : Array (Step K)) (m xp xd : Word 254)
    (ypD : List (U64Expr K)) (YP : ProverEnvironment K → List ℕ)
    (hyp : EvalsBig S ypD YP) :
    ComputesPair S (y3Digits m xp xd ypD) (y3DigitsValue m xp xd YP) := by
  unfold y3Digits y3DigitsValue
  have hm := evalsBig_wordDigits (S := S) m
  have hxp := evalsBig_wordDigits (S := S) xp
  have hxd := evalsBig_wordDigits (S := S) xd
  refine Computes.bind (computesBig_mulP _ _ hm hxp) fun S1 mxp hS1 hmxp => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hmxp
    (evalsBig_constDigits y3Bias 16) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S2 left hS2 hleft => ?_
  refine Computes.bind (computesBig_mulP _ _ (hm.mono (hS1.trans hS2)) (hxd.mono (hS1.trans hS2)))
    fun S3 mxd hS3 hmxd => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hmxd
    (hyp.mono (hS1.trans (hS2.trans hS3))) (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local))
    fun S4 right hS4 hright => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0)
    (hleft.mono (hS3.trans hS4)) hright (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num))
    fun S5 diff hS5 hdiff => ?_
  exact computesPair_divmodP qDigits diff.1 16 9 512 (evalsBig_constDigits q 8) hdiff.1

def slopeDigits (xp xd : Word 254) (ypD yd : List (U64Expr K)) : M K (L8 K) := do
  let num0 ← addP ypD qDigits (uc 0)
  let num1 ← subP num0 yd (uc 0)
  let numqr ← divmodP qDigits (padDigits num1.1 7) 16 9 512
  let den0 ← addP (wordDigits xp) qDigits (uc 0)
  let den1 ← subP den0 (wordDigits xd) (uc 0)
  let denqr ← divmodP qDigits den1.1 16 9 512
  quotientP (L8.ofList (numqr.2.take 8)) (L8.ofList (denqr.2.take 8))

def slopeDigitsValue (xp xd : Word 254) (YP Y : ProverEnvironment K → List ℕ)
    (env : ProverEnvironment K) : Limbs8 :=
  let xP := ofNat (wordVal env.toEnvironment xp) 8
  let xD := ofNat (wordVal env.toEnvironment xd) 8
  let num := padNat (subb (addc (YP env) (ofNat q 8) 0) (Y env) 0) 7
  let den := subb (addc xP (ofNat q 8) 0) xD 0
  quotientLimbs (limbsOfDigits ((divmod (ofNat q 8) num 16 9 512).2.take 8))
    (limbsOfDigits ((divmod (ofNat q 8) den 16 9 512).2.take 8))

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

private theorem rem_len_local {xs : List ℕ} (hB : Bounded xs) (hL : xs.length ≤ 16) :
    ((divmod (ofNat q 8) xs 16 9 512).2.take 8).length = 8 := by
  have hb := ofNat_spec q_lt_base8
  have h16 : lval xs < 2 ^ 512 := by
    have hlt := lval_lt_pow_base hB
    have hpow : base ^ xs.length ≤ base ^ 16 := Nat.pow_le_pow_right bpos_local hL
    have heq : base ^ 16 = 2 ^ 512 := by rw [show base = 2 ^ 32 by simp [base, W], ← pow_mul]
    omega
  have hbase16 : 2 ^ 512 ≤ base ^ 16 := by
    rw [show base = 2 ^ 32 by simp [base, W], ← pow_mul]
  have hdm := divmod_spec (ofNat q 8) xs 512 16 9 hb.1 hB
    (by rw [hb.2.2]; exact q_pos) (by rw [hb.2.1]; norm_num) h16 hbase16
  simp [List.length_take, hdm.2.2.2.1]

theorem computes_slopeDigits (S : Array (Step K)) (xp xd : Word 254)
    (ypD yd : List (U64Expr K)) (YP Y : ProverEnvironment K → List ℕ)
    (hyp : EvalsBig S ypD YP) (hy : EvalsBig S yd Y)
    (hyplen : ypD.length = 8) (hlen : yd.length = 8) :
    Computes (fun S n V => EvalsL8 S n V ∧ ∀ env, (V env).Bounded)
      S (slopeDigits xp xd ypD yd) (slopeDigitsValue xp xd YP Y) := by
  unfold slopeDigits slopeDigitsValue
  have hxp := evalsBig_wordDigits (S := S) xp
  have hxd := evalsBig_wordDigits (S := S) xd
  refine Computes.bind (computesBig_addP _ _ (uc 0) hyp (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local)) fun S1 num0 hS1 hnum0 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hnum0 (hy.mono hS1)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S2 num1 hS2 hnum1 => ?_
  have hnum := evalsBig_padDigits hnum1.1 7
  refine Computes.bind (computesPair_divmodP qDigits (padDigits num1.1 7) 16 9 512
    (evalsBig_constDigits q 8) hnum) fun S3 numqr hS3 hnumqr => ?_
  have hnum8 := evalsBig_take hnumqr.2 8
  have hS13 := hS1.trans (hS2.trans hS3)
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hxp.mono hS13) (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local)) fun S4 den0 hS4 hden0 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hden0 (hxd.mono (hS13.trans hS4))
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 den1 hS5 hden1 => ?_
  refine Computes.bind (computesPair_divmodP qDigits den1.1 16 9 512
    (evalsBig_constDigits q 8) hden1.1) fun S6 denqr hS6 hdenqr => ?_
  have hden8 := evalsBig_take hdenqr.2 8
  have hnum_len : (numqr.2.take 8).length = 8 := by
    rw [← hnum8.length_eq dummyEnv]
    have hyl := hy.length_eq dummyEnv
    have hypl := hyp.length_eq dummyEnv
    exact rem_len_local (hnum.bounded dummyEnv) (by
      simp only [padNat, List.length_append, List.length_replicate, length_subb, length_addc,
        length_ofNat, ← hyl, ← hypl, hlen, hyplen]
      omega)
  have hden_len : (denqr.2.take 8).length = 8 := by
    rw [← hden8.length_eq dummyEnv]
    exact rem_len_local (hden1.1.bounded dummyEnv) (by simp [length_subb, length_addc, length_ofNat])
  have hres := computesL8_quotientP (evalsL8_ofList (hnum8.mono (hS4.trans (hS5.trans hS6))) hnum_len)
    (evalsL8_ofList hden8 hden_len)
  refine ⟨hres.1, hres.2, ?_⟩
  intro env
  exact (quotientLimbs_spec _ _
    (limbsOfDigits_spec (hnum8.bounded env) (by rw [hnum8.length_eq env]; exact hnum_len)).1
    (limbsOfDigits_spec (hden8.bounded env) (by rw [hden8.length_eq env]; exact hden_len)).1).1

def kqrDigits (xp xd : Word 254) (ypD yd : List (U64Expr K)) (n : L8 K) :
    M K (List (U64Expr K) × List (U64Expr K)) := do
  let nxP ← mulP n.toList (wordDigits xp)
  let kl0 ← addP (nxP.take 16) yd (uc 0)
  let kl ← addP kl0 (constDigits dblBiasQ 16) (uc 0)
  let nxD ← mulP n.toList (wordDigits xd)
  let kr ← addP (nxD.take 16) (padDigits ypD 8) (uc 0)
  let diff ← subP kl kr (uc 0)
  divmodP qDigits diff.1 16 9 512

def kqrDigitsValue (xp xd : Word 254) (YP Y : ProverEnvironment K → List ℕ)
    (N : ProverEnvironment K → Limbs8) (env : ProverEnvironment K) : List ℕ × List ℕ :=
  let xP := ofNat (wordVal env.toEnvironment xp) 8
  let xD := ofNat (wordVal env.toEnvironment xd) 8
  let nd := digitsOfLimbs (N env)
  let kl := addc (addc ((WitgenNat.mul nd xP).take 16) (Y env) 0) (ofNat dblBiasQ 16) 0
  let kr := addc ((WitgenNat.mul nd xD).take 16) (padNat (YP env) 8) 0
  divmod (ofNat q 8) (subb kl kr 0) 16 9 512

theorem computes_kqrDigits (S : Array (Step K)) (xp xd : Word 254)
    (ypD yd : List (U64Expr K)) (YP Y : ProverEnvironment K → List ℕ)
    (n : L8 K) (N : ProverEnvironment K → Limbs8)
    (hyp : EvalsBig S ypD YP) (hy : EvalsBig S yd Y)
    (hn : EvalsL8 S n N) (hb : ∀ env, (N env).Bounded) :
    ComputesPair S (kqrDigits xp xd ypD yd n) (kqrDigitsValue xp xd YP Y N) := by
  unfold kqrDigits kqrDigitsValue
  have hxp := evalsBig_wordDigits (S := S) xp
  have hxd := evalsBig_wordDigits (S := S) xd
  have hnD := evalsBig_toList hn hb
  refine Computes.bind (computesBig_mulP _ _ hnD hxp) fun S1 nxp hS1 hnxp => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_take hnxp 16) (hy.mono hS1)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local)) fun S2 kl0 hS2 hkl0 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hkl0 (evalsBig_constDigits dblBiasQ 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local)) fun S3 kl hS3 hkl => ?_
  have hS13 := hS1.trans (hS2.trans hS3)
  refine Computes.bind (computesBig_mulP _ _ (hnD.mono hS13) (hxd.mono hS13)) fun S4 nxd hS4 hnxd => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_take hnxd 16)
    (evalsBig_padDigits (hyp.mono (hS13.trans hS4)) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local)) fun S5 kr hS5 hkr => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hkl.mono (hS4.trans hS5)) hkr
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S6 diff hS6 hdiff => ?_
  exact computesPair_divmodP qDigits diff.1 16 9 512 (evalsBig_constDigits q 8) hdiff.1

def suffixSlopeDigits (y k : List (U64Expr K) × List (U64Expr K)) (n : L8 K)
    (helpD : List (U64Expr K)) : M K (VExpr K 511) := do
  let sum ← addP (y.1.take 8) (k.1.take 8) (uc 0)
  let biased ← addP sum (constDigits (5 * 2^254 - dblBiasK) 8) (uc 0)
  let oldD := biased.take 8
  let s ← addP oldD (constDigits (12 * 2^254) 9) (uc 0)
  let h2D ← addP helpD helpD (uc 0)
  let h2 ← subP s h2D (uc 0)
  return pairBitsOut511 n.toList h2.1

def suffixSlopeDigitsValue (Y Q : ProverEnvironment K → List ℕ × List ℕ)
    (N : ProverEnvironment K → Limbs8) (H : ProverEnvironment K → List ℕ)
    (env : ProverEnvironment K) : Vector K 511 :=
  let s := addc ((Y env).1.take 8) ((Q env).1.take 8) 0
  let b := addc s (ofNat (5 * 2^254 - dblBiasK) 8) 0
  let old := b.take 8
  let s2 := addc old (ofNat (12 * 2^254) 9) 0
  let h2 := addc (H env) (H env) 0
  pairBitsVec511 (lval (digitsOfLimbs (N env))) (lval (subb s2 h2 0))

theorem computes_suffixSlopeDigits (S : Array (Step K))
    (y k : List (U64Expr K) × List (U64Expr K)) (n : L8 K) (helpD : List (U64Expr K))
    (Y Q : ProverEnvironment K → List ℕ × List ℕ) (N : ProverEnvironment K → Limbs8)
    (H : ProverEnvironment K → List ℕ)
    (hy : EvalsPair S y Y) (hk : EvalsPair S k Q)
    (hn : EvalsL8 S n N) (hb : ∀ e, (N e).Bounded) (hh : EvalsBig S helpD H) :
    ComputesV S (suffixSlopeDigits y k n helpD) (suffixSlopeDigitsValue Y Q N H) := by
  unfold suffixSlopeDigits suffixSlopeDigitsValue
  have hy8 := evalsBig_take hy.1 8
  have hk8 := evalsBig_take hk.1 8
  refine Computes.bind (computesBig_addP _ _ (uc 0) hy8 hk8
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local)) fun S1 sum hS1 hsum => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hsum
    (evalsBig_constDigits (5 * 2^254 - dblBiasK) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local)) fun S2 biased hS2 hbiased => ?_
  have hold := evalsBig_take hbiased 8
  refine Computes.bind (computesBig_addP _ _ (uc 0) hold
    (evalsBig_constDigits (12 * 2^254) 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local)) fun S3 s hS3 hs => ?_
  have hh3 := hh.mono (hS1.trans (hS2.trans hS3))
  refine Computes.bind (computesBig_addP _ _ (uc 0) hh3 hh3
    (EvalsU.uc 0 (by norm_num)) (fun _ => bpos_local)) fun S4 h2D hS4 hh2 => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hs.mono hS4) hh2
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 d hS5 hd => ?_
  exact Computes.pure (evalsV_pairBitsOut511
    (evalsBig_toList (hn.mono (hS1.trans (hS2.trans (hS3.trans (hS4.trans hS5))))) hb) hd.1)

/-- Fused zero-duplicate Witgen program for `DeferredSlopeCore.circuit`:
    calls `DoubleYHint.digitsProgram h` **once** and computes `[n, k]` (511 bits)
    without allocating `yp` or `helper` wires. -/
def programSlopeHint (m xp xd : Word 254) (h : Hint) : M K (VExpr K 511) := do
  let hqr ← digitsProgram h
  let ypD := hqr.2.take 8
  let helpD := hqr.1.take 8
  let y ← y3Digits m xp xd ypD
  let n ← slopeDigits xp xd ypD (y.2.take 8)
  let k ← kqrDigits xp xd ypD (y.2.take 8) n
  suffixSlopeDigits y k n helpD

def slopeHintRawValue (m xp xd : Word 254) (h : Hint) (env : ProverEnvironment K) : Vector K 511 :=
  let YP := fun e => (rawDigits h e).2.take 8
  let H := fun e => (rawDigits h e).1.take 8
  let Y := y3DigitsValue m xp xd YP
  let Y8 := fun e => (Y e).2.take 8
  let N := slopeDigitsValue xp xd YP Y8
  let Q := kqrDigitsValue xp xd YP Y8 N
  suffixSlopeDigitsValue Y Q N H env

theorem computesV_programSlopeHint (m xp xd : Word 254) (h : Hint)
    (hyplen : ∀ e, ((rawDigits h e).2.take 8).length = 8)
    (hylen : ∀ e, ((y3DigitsValue m xp xd (fun e => (rawDigits h e).2.take 8) e).2.take 8).length = 8) :
    ComputesV #[] (programSlopeHint m xp xd h) (slopeHintRawValue m xp xd h) := by
  unfold programSlopeHint slopeHintRawValue
  refine Computes.bind (computes_digitsProgram #[] h) fun S0 hqr hS0 hhqr => ?_
  have hyp8 := evalsBig_take hhqr.2 8
  have hhelp8 := evalsBig_take hhqr.1 8
  refine Computes.bind (computes_y3Digits S0 m xp xd (hqr.2.take 8) _ hyp8) fun S1 y hS1 hy => ?_
  have hy8 := evalsBig_take hy.2 8
  have hylen_expr : (y.2.take 8).length = 8 := by
    rw [← hy8.length_eq dummyEnv]; exact hylen dummyEnv
  have hyplen_expr : (hqr.2.take 8).length = 8 := by
    rw [← hyp8.length_eq dummyEnv]; exact hyplen dummyEnv
  refine Computes.bind (computes_slopeDigits S1 xp xd (hqr.2.take 8) (y.2.take 8) _ _
    (hyp8.mono hS1) hy8 hyplen_expr hylen_expr) fun S2 n hS2 hn => ?_
  refine Computes.bind (computes_kqrDigits S2 xp xd (hqr.2.take 8) (y.2.take 8) _ _ n _
    (hyp8.mono (hS1.trans hS2)) (hy8.mono hS2) hn.1 hn.2) fun S3 k hS3 hk => ?_
  exact computes_suffixSlopeDigits S3 y k n (hqr.1.take 8) _ _ _ _
    ⟨hy.1.mono (hS2.trans hS3), hy.2.mono (hS2.trans hS3)⟩ hk
    (hn.1.mono hS3) hn.2 (hhelp8.mono (hS1.trans (hS2.trans hS3)))


private theorem divmod_rem_bounded_len (n x : List ℕ) (qlen rlen bits : ℕ) (hn : Bounded n) :
    Bounded (divmod n x qlen rlen bits).2 ∧ (divmod n x qlen rlen bits).2.length = rlen := by
  suffices ∀ j, Bounded (divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j).1 ∧
      Bounded (divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j).2 ∧
      (divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j).1.length = qlen ∧
      (divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j).2.length = rlen by
    exact ⟨(this bits).2.1, (this bits).2.2.2⟩
  intro j
  induction j with
  | zero =>
    exact ⟨bounded_replicate_zero _, bounded_replicate_zero _, by simp [divIter], by simp [divIter]⟩
  | succ j ih =>
    obtain ⟨hbq, hbr, hlq, hlr⟩ := ih
    set st := divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j with hst
    have hbit := bitAt_lt_two x (bits - 1 - j)
    obtain ⟨hbq', hbr', hlq', hlr'⟩ :=
      divStep_bounded (n := n) (bit := bitAt x (bits - 1 - j)) (q := st.1) (r := st.2)
        hn hbq hbr hbit
    have hdi : divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) (j + 1)
        = divStep n (bitAt x (bits - 1 - j)) (st.1, st.2) := by
      rw [divIter, ← hst]
    rw [hdi]
    exact ⟨hbq', hbr', hlq'.trans hlq, hlr'.trans hlr⟩

theorem y3_rem_len (m xp xd : Word 254) (h : Hint) (e : ProverEnvironment K) :
    ((y3DigitsValue m xp xd (fun e => (rawDigits h e).2.take 8) e).2.take 8).length = 8 := by
  have hq8 := ofNat_spec q_lt_base8
  simp only [y3DigitsValue, List.length_take, (divmod_rem_bounded_len (ofNat q 8) _ 16 9 512 hq8.1).2]
  norm_num

def slopeHintIR (m xp xd : Word 254) (h : Hint) : Witgen.WitgenIR K 511 :=
  sealIR (programSlopeHint m xp xd h)

theorem isIR_slopeHintIR (m xp xd : Word 254) (h : Hint) :
    Challenge.WitgenIR.IsIR (slopeHintIR m xp xd h) :=
  isIR_sealIR _

theorem eval_slopeHintIR (m xp xd : Word 254) (h : Hint) (env : ProverEnvironment K)
    (hyplen : ∀ e, ((rawDigits h e).2.take 8).length = 8)
    (hylen : ∀ e, ((y3DigitsValue m xp xd (fun e => (rawDigits h e).2.take 8) e).2.take 8).length = 8) :
    (slopeHintIR m xp xd h).eval env = slopeHintRawValue m xp xd h env := by
  rw [slopeHintIR, sealIR_eq]
  exact (computesV_programSlopeHint m xp xd h hyplen hylen).toIR env

theorem eval_slopeHintIR_congr (m xp xd : Word 254) (h : Hint)
    (hyplen : ∀ e, ((rawDigits h e).2.take 8).length = 8)
    (hylen : ∀ e, ((y3DigitsValue m xp xd (fun e => (rawDigits h e).2.take 8) e).2.take 8).length = 8)
    {env env' : ProverEnvironment K}
    (hm : ∀ i (hi : i < 254), m[i].eval env.toEnvironment = m[i].eval env'.toEnvironment)
    (hxp : ∀ i (hi : i < 254), xp[i].eval env.toEnvironment = xp[i].eval env'.toEnvironment)
    (hxd : ∀ i (hi : i < 254), xd[i].eval env.toEnvironment = xd[i].eval env'.toEnvironment)
    (hhl : ∀ i (hi : i < 254), h.lam[i].eval env.toEnvironment = h.lam[i].eval env'.toEnvironment)
    (hhx : ∀ i (hi : i < 254), h.x[i].eval env.toEnvironment = h.x[i].eval env'.toEnvironment)
    (hhx2 : ∀ i (hi : i < 254), h.x2[i].eval env.toEnvironment = h.x2[i].eval env'.toEnvironment)
    (hhy : ∀ i (hi : i < 254), h.y[i].eval env.toEnvironment = h.y[i].eval env'.toEnvironment) :
    (slopeHintIR m xp xd h).eval env = (slopeHintIR m xp xd h).eval env' := by
  rw [eval_slopeHintIR m xp xd h env hyplen hylen, eval_slopeHintIR m xp xd h env' hyplen hylen]
  simp only [slopeHintRawValue, y3DigitsValue, slopeDigitsValue, kqrDigitsValue,
    suffixSlopeDigitsValue, rawDigits,
    wordVal_congr m hm, wordVal_congr xp hxp, wordVal_congr xd hxd,
    wordVal_congr h.lam hhl, wordVal_congr h.x hhx,
    wordVal_congr h.x2 hhx2, wordVal_congr h.y hhy]

end Solution.BabyJubJubScalarMulGF2.FusedWholeHint

end


section

namespace Solution.BabyJubJubScalarMulGF2.WeierWitgenHint
open WeierCurve WeierWitgen
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2MontHelpers WitgenNat WitgenBigNat MontIR MontFermat
open DoubleYHint FusedSlopePrefix
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private theorem base_pos' : 0 < base := WitgenNat.base_pos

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

private theorem rem_len_local {xs : List ℕ} (hB : Bounded xs) (hL : xs.length ≤ 16) :
    ((divmod (ofNat q 8) xs 16 9 512).2.take 8).length = 8 := by
  have hb := ofNat_spec q_lt_base8
  have h16 : lval xs < 2 ^ 512 := by
    have hlt := lval_lt_pow_base hB
    have hpow : base ^ xs.length ≤ base ^ 16 := Nat.pow_le_pow_right base_pos' hL
    have heq : base ^ 16 = 2 ^ 512 := by rw [show base = 2 ^ 32 by simp [base, W], ← pow_mul]
    omega
  have hbase16 : 2 ^ 512 ≤ base ^ 16 := by
    rw [show base = 2 ^ 32 by simp [base, W], ← pow_mul]
  have hdm := divmod_spec (ofNat q 8) xs 512 16 9 hb.1 hB
    (by rw [hb.2.2]; exact q_pos) (by rw [hb.2.1]; norm_num) h16 hbase16
  simp [List.length_take, hdm.2.2.2.1]

/-- Fused zero-duplicate Witgen program for `NineFirstCore.circuit`:
    calls `DoubleYHint.digitsProgram h` **once** and computes `[m, k]` (510 bits)
    without allocating `yp` or `helper` wires. -/

private theorem divmod_rem_bounded_len (n x : List ℕ) (qlen rlen bits : ℕ) (hn : Bounded n) :
    Bounded (divmod n x qlen rlen bits).2 ∧ (divmod n x qlen rlen bits).2.length = rlen := by
  suffices ∀ j, Bounded (divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j).1 ∧
      Bounded (divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j).2 ∧
      (divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j).1.length = qlen ∧
      (divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j).2.length = rlen by
    exact ⟨(this bits).2.1, (this bits).2.2.2⟩
  intro j
  induction j with
  | zero =>
    exact ⟨bounded_replicate_zero _, bounded_replicate_zero _, by simp [divIter], by simp [divIter]⟩
  | succ j ih =>
    obtain ⟨hbq, hbr, hlq, hlr⟩ := ih
    set st := divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) j with hst
    have hbit := bitAt_lt_two x (bits - 1 - j)
    obtain ⟨hbq', hbr', hlq', hlr'⟩ :=
      divStep_bounded (n := n) (bit := bitAt x (bits - 1 - j)) (q := st.1) (r := st.2)
        hn hbq hbr hbit
    have hdi : divIter n x bits (List.replicate qlen 0) (List.replicate rlen 0) (j + 1)
        = divStep n (bitAt x (bits - 1 - j)) (st.1, st.2) := by
      rw [divIter, ← hst]
    rw [hdi]
    exact ⟨hbq', hbr', hlq'.trans hlq, hlr'.trans hlr⟩

theorem rawDigits_rem_len (h : Hint) (e : ProverEnvironment K) :
    ((rawDigits h e).2.take 8).length = 8 := by
  have hq8 := ofNat_spec q_lt_base8
  simp only [rawDigits, List.length_take, (divmod_rem_bounded_len (ofNat q 8) _ 16 9 512 hq8.1).2]
  norm_num

def weierAddLamFirstHintProgram (u1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (h : Hint) :
    M K (VExpr K 510) := do
  let hqr ← digitsProgram h
  let v1D := hqr.2.take 8
  let helpD := hqr.1.take 8
  let u1D := wordDigits u1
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
  let s1 ← addP qr.1 helpD (uc 0)
  let s2 ← addP s1 (constDigits (3 * 2^254) 8) (uc 0)
  return pairBitsOut510 lamD s2

def weierAddLamFirstHintValue (u1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (h : Hint)
    (env : ProverEnvironment K) : Vector K 510 :=
  let (hD, yD) := rawDigits h env
  let v1D := yD.take 8
  let helpD := hD.take 8
  let p := weierAddLamRaw
    (wordVal env.toEnvironment u1) (lval v1D)
    (wordVal env.toEnvironment u2) (wordVal env.toEnvironment v2)
    (isDbl.eval env.toEnvironment).val (skipDiv.eval env.toEnvironment).val
  pairBitsVec510 p.1 ((p.2 + lval helpD + 3 * 2^254) % 2^256)

private theorem ofNat_lval_take8' {xs : List ℕ} (hb : Bounded (xs.take 8))
    (hlen : (xs.take 8).length = 8) :
    ofNat (lval (xs.take 8)) 8 = xs.take 8 := by
  have ht := FusedDigits.ofNat_lval_take (xs.take 8) hb 8 (Nat.le_of_eq hlen.symm)
  rwa [List.take_take, Nat.min_self] at ht

private theorem pairBitsVec510_mod' (a b : ℕ) :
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

private theorem pairBitsVec510_addc_lval' (L : ℕ) (X H : List ℕ) (C : ℕ)
    (hC : C < 2^256) :
    pairBitsVec510 L (lval (addc (addc X H 0) (ofNat C 8) 0)) =
      pairBitsVec510 L ((lval X + lval H + C) % 2^256) := by
  rw [pairBitsVec510_mod']
  congr 1
  rw [lval_addc, lval_addc, lval_ofNat, Nat.add_zero]
  have hbase8 : base ^ 8 = 2^256 := by norm_num [base, W]
  rw [hbase8, Nat.mod_eq_of_lt hC]
  omega

set_option maxHeartbeats 10000000 in
theorem computesV_weierAddLamFirstHintProgram (u1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (h : Hint)
    (hv1len : ∀ e, ((rawDigits h e).2.take 8).length = 8) :
    ComputesV #[] (weierAddLamFirstHintProgram u1 u2 v2 isDbl skipDiv h)
      (weierAddLamFirstHintValue u1 u2 v2 isDbl skipDiv h) := by
  unfold weierAddLamFirstHintProgram
  refine Computes.bind (computes_digitsProgram #[] h) fun S0 hqr hS0 hhqr => ?_
  have hv1 := evalsBig_take hhqr.2 8
  have hhelper0 := evalsBig_take hhqr.1 8
  have hv1_len : (hqr.2.take 8).length = 8 := by
    rw [← hv1.length_eq dummyEnv]; exact hv1len dummyEnv
  have hu1 := (evalsBig_wordDigits (S := #[]) u1).mono hS0
  have hu2 := (evalsBig_wordDigits (S := #[]) u2).mono hS0
  have hv2 := (evalsBig_wordDigits (S := #[]) v2).mono hS0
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
    have hne3 : ofNat 3 8 ≠ [] := by intro hc; have := length_ofNat 3 8; rw [hc] at this; simp at this
    have hneu : ofNat (wordVal dummyEnv.toEnvironment u1) 8 ≠ [] := by
      intro hc; have := length_ofNat (wordVal dummyEnv.toEnvironment u1) 8; rw [hc] at this; simp at this
    rw [List.length_take, length_addc, length_mul_eq _ _ hne3, length_mul_eq _ _ hneu,
      length_ofNat, length_ofNat, length_ofNat] at h1
    omega
  have haNum16_len : (padDigits aNumSub.1 7).length = 16 := by
    have h1 := haNum16.length_eq dummyEnv
    have hv1l := hv1.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, length_subb, length_addc, length_ofNat,
      hv1len dummyEnv] at h1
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
    rw [length_addc, hv1len dummyEnv] at h1; omega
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
    · rw [length_addc, hv1len dummyEnv] at h1; omega
  refine Computes.bind (computesBig_selectP (padDigits (constDigits 1 8) 1) (wireU skipDiv) denPre
    (evalsBig_padDigits (evalsBig_constDigits 1 8) 1) hdenPre (evalsU_wireU skipDiv)
    (by simp [padDigits, constDigits, hdenPre_len])) fun S12 denForQ hS12 hdenForQ => ?_
  refine Computes.bind (computesPair_divmodP qDigits denForQ 16 9 512
    (evalsBig_constDigits q 8) hdenForQ) fun S13 denQR hS13 hdenQR => ?_
  have hdenModQ := evalsBig_take hdenQR.2 8
  have hnumModQ_len : (numQR.2.take 8).length = 8 := by
    rw [← hnumModQ.length_eq dummyEnv]
    simp only [List.length_take, (divmod_rem_bounded_len (ofNat q 8) _ 16 9 512 (ofNat_spec q_lt_base8).1).2]
    norm_num
  have hdenModQ_len : (denQR.2.take 8).length = 8 := by
    rw [← hdenModQ.length_eq dummyEnv]
    simp only [List.length_take, (divmod_rem_bounded_len (ofNat q 8) _ 16 9 512 (ofNat_spec q_lt_base8).1).2]
    norm_num
  have hS8_13 := hS8.trans (hS9.trans (hS10.trans (hS11.trans (hS12.trans hS13))))
  refine Computes.bind (computesL8_quotientP
    (evalsL8_ofList (hnumModQ.mono hS8_13) hnumModQ_len)
    (evalsL8_ofList hdenModQ hdenModQ_len)) fun S14 lamL hS14 hlamL => ?_
  have hlamBig := evalsBig_toList hlamL fun env =>
    FusedWholeHint.quotientLimbs_bounded_ofLen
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
  have hlamTwoV16Len : (lamTwoV.take 16).length = 16 := by
    have h1 := (hlamTwoV16.mono hS16).length_eq dummyEnv
    have hnelam : ∀ x, digitsOfLimbs x ≠ [] := fun _ => by simp [digitsOfLimbs]
    have hlamLen : ∀ x, (digitsOfLimbs x).length = 8 := fun _ => by simp [digitsOfLimbs]
    have hv1l := hv1.length_eq dummyEnv
    rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_addc, hv1len dummyEnv] at h1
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
    have hv1l := hv1.length_eq dummyEnv
    split_ifs at h1
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_ofNat] at h1; omega
    · rw [List.length_take, length_mul_eq _ _ (hnelam _), hlamLen _, length_addc, hv1len dummyEnv] at h1; omega
  have hpadLam := evalsBig_padDigits (hlamBig.mono (hS15.trans (hS16.trans hS17))) 8
  have hpadLam_len : (padDigits lamL.toList 8).length = 16 := by
    have h1 := hpadLam.length_eq dummyEnv
    simp only [padNat, List.length_append, List.length_replicate, digitsOfLimbs, List.length_cons, List.length_nil] at h1
    omega
  refine Computes.bind (computesBig_selectP (padDigits lamL.toList 8) (wireU skipDiv) lhsDen1
    hpadLam hlhsDen1 (evalsU_wireU skipDiv)
    (by rw [hpadLam_len, hlhsDen1_len])) fun S18 lhsDenPos hS18 hlhsDenPos => ?_
  have hS1_18 := hS1_14.trans (hS15.trans (hS16.trans (hS17.trans hS18)))
  refine Computes.bind (computesBig_selectP (constDigits 0 8) (wireU isDbl) (hqr.2.take 8)
    (evalsBig_constDigits 0 8) (hv1.mono hS1_18) (evalsU_wireU isDbl)
    (by simp [constDigits, hv1_len])) fun S19 lhsNumNeg hS19 hlhsNumNeg => ?_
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
  have hhelper := hhelper0.mono (hS1_24.trans (hS25.trans (hS26.trans (hS27.trans hS28))))
  refine Computes.bind (computesBig_addP _ _ (uc 0) hqr.1 hhelper
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S29 s1 hS29 hs1 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hs1 (evalsBig_constDigits (3 * 2^254) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos')) fun S30 s2 hS30 hs2 => ?_
  refine Computes.pure ((evalsV_pairBitsOut510
    (hlamBig.mono (hS15_21.trans (hS22.trans (hS23.trans (hS24.trans (hS25.trans (hS26.trans (hS27.trans (hS28.trans (hS29.trans hS30)))))))))) hs2).congr fun env => ?_)
  simp only [weierAddLamFirstHintValue, weierAddLamRaw]
  have hv1_ofNat := ofNat_lval_take8' (hv1.bounded env) (hv1len env)
  rw [hv1_ofNat]
  exact pairBitsVec510_addc_lval' _ _ _ _ (by norm_num)

def weierAddLamFirstHintIR (u1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (h : Hint) :
    Witgen.WitgenIR K 510 :=
  sealIR (weierAddLamFirstHintProgram u1 u2 v2 isDbl skipDiv h)

theorem isIR_weierAddLamFirstHintIR (u1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (h : Hint) :
    Challenge.WitgenIR.IsIR (weierAddLamFirstHintIR u1 u2 v2 isDbl skipDiv h) :=
  isIR_sealIR _

theorem eval_weierAddLamFirstHintIR (u1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (h : Hint)
    (hv1len : ∀ e, ((rawDigits h e).2.take 8).length = 8)
    (env : ProverEnvironment K) :
    (weierAddLamFirstHintIR u1 u2 v2 isDbl skipDiv h).eval env =
      weierAddLamFirstHintValue u1 u2 v2 isDbl skipDiv h env := by
  rw [weierAddLamFirstHintIR, sealIR_eq]
  exact (computesV_weierAddLamFirstHintProgram u1 u2 v2 isDbl skipDiv h hv1len).toIR env

theorem eval_weierAddLamFirstHintIR_congr (u1 u2 v2 : Word 254) (isDbl skipDiv : Wire) (h : Hint)
    (hv1len : ∀ e, ((rawDigits h e).2.take 8).length = 8)
    {env env' : ProverEnvironment K}
    (hu1 : ∀ i (hi : i < 254), u1[i].eval env.toEnvironment = u1[i].eval env'.toEnvironment)
    (hu2 : ∀ i (hi : i < 254), u2[i].eval env.toEnvironment = u2[i].eval env'.toEnvironment)
    (hv2 : ∀ i (hi : i < 254), v2[i].eval env.toEnvironment = v2[i].eval env'.toEnvironment)
    (hdbl : isDbl.eval env.toEnvironment = isDbl.eval env'.toEnvironment)
    (hskip : skipDiv.eval env.toEnvironment = skipDiv.eval env'.toEnvironment)
    (hhl : ∀ i (hi : i < 254), h.lam[i].eval env.toEnvironment = h.lam[i].eval env'.toEnvironment)
    (hhx : ∀ i (hi : i < 254), h.x[i].eval env.toEnvironment = h.x[i].eval env'.toEnvironment)
    (hhx2 : ∀ i (hi : i < 254), h.x2[i].eval env.toEnvironment = h.x2[i].eval env'.toEnvironment)
    (hhy : ∀ i (hi : i < 254), h.y[i].eval env.toEnvironment = h.y[i].eval env'.toEnvironment) :
    (weierAddLamFirstHintIR u1 u2 v2 isDbl skipDiv h).eval env =
      (weierAddLamFirstHintIR u1 u2 v2 isDbl skipDiv h).eval env' := by
  rw [eval_weierAddLamFirstHintIR u1 u2 v2 isDbl skipDiv h hv1len env,
      eval_weierAddLamFirstHintIR u1 u2 v2 isDbl skipDiv h hv1len env']
  simp only [weierAddLamFirstHintValue, rawDigits,
    wordVal_congr u1 hu1, wordVal_congr u2 hu2, wordVal_congr v2 hv2, hdbl, hskip,
    wordVal_congr h.lam hhl, wordVal_congr h.x hhx,
    wordVal_congr h.x2 hhx2, wordVal_congr h.y hhy]

end Solution.BabyJubJubScalarMulGF2.WeierWitgenHint

end
