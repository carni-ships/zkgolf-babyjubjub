import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ShortCurve
import Solution.BabyJubJubScalarMulGF2.WitgenNat

namespace Solution.BabyJubJubScalarMulGF2.Short.Direct
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.MontIR
open Solution.BabyJubJubScalarMulGF2.MontFermat
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat

/-- Witness computes quotient and remainder of the biased curve numerator. -/
def quotientProgram (xx yy xy : Word 254) : M K (VExpr K 509) := do
  let dx ← mulP (constDigits 168696 8) (wordDigits xy)
  let ax ← mulP (constDigits 168700 8) (wordDigits xx)
  let lhs ← addP dx (constDigits (168701 * q + 1) 16) (uc 0)
  let rhs ← addP ax (wordDigits yy) (uc 0)
  let diff ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diff.1 16 9 512
  return pairBitsOut qr.2 qr.1

def quotientRaw (X Y Z : ℕ) : ℕ × ℕ :=
  let dx := WitgenNat.mul (ofNat 168696 8) (ofNat Z 8)
  let ax := WitgenNat.mul (ofNat 168700 8) (ofNat X 8)
  let lhs := addc dx (ofNat (168701 * q + 1) 16) 0
  let rhs := addc ax (ofNat Y 8) 0
  let diff := subb lhs rhs 0
  (lval (divmod (ofNat q 8) diff 16 9 512).2,
   lval (divmod (ofNat q 8) diff 16 9 512).1)

def quotientValue (xx yy xy : Word 254) (env : ProverEnvironment K) : Vector K 509 :=
  let dx := WitgenNat.mul (ofNat 168696 8) (ofNat (wordVal env.toEnvironment xy) 8)
  let ax := WitgenNat.mul (ofNat 168700 8) (ofNat (wordVal env.toEnvironment xx) 8)
  let lhs := addc dx (ofNat (168701 * q + 1) 16) 0
  let rhs := addc ax (ofNat (wordVal env.toEnvironment yy) 8) 0
  let diff := subb lhs rhs 0
  pairBitsVec (lval (divmod (ofNat q 8) diff 16 9 512).2)
    (lval (divmod (ofNat q 8) diff 16 9 512).1)

theorem computesV_quotientProgram (xx yy xy : Word 254) :
    ComputesV #[] (quotientProgram xx yy xy) (quotientValue xx yy xy) := by
  unfold quotientProgram quotientValue
  have hx := evalsBig_wordDigits (S := #[]) xx
  have hy := evalsBig_wordDigits (S := #[]) yy
  have hz := evalsBig_wordDigits (S := #[]) xy
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 168696 8) hz) fun S1 dx hS1 hdx => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 168700 8) (hx.mono hS1)) fun S2 ax hS2 hax => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hdx.mono hS2)
    (evalsBig_constDigits (168701 * q + 1) 16) (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S3 lhs hS3 hlhs => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hax.mono hS3) (hy.mono (hS1.trans (hS2.trans hS3)))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S4 rhs hS4 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hlhs.mono hS4) hrhs
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 diff hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diff.1 16 9 512 (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  exact Computes.pure (evalsV_pairBitsOut hqr.2 hqr.1)

def quotientIR (xx yy xy : Word 254) : Witgen.WitgenIR K 509 := sealIR (quotientProgram xx yy xy)
theorem isIR_quotientIR (xx yy xy : Word 254) : IsIR (quotientIR xx yy xy) := isIR_sealIR _
theorem eval_quotientIR (xx yy xy : Word 254) (env : ProverEnvironment K) :
    (quotientIR xx yy xy).eval env = quotientValue xx yy xy env := by
  rw [quotientIR, sealIR_eq]
  exact (computesV_quotientProgram xx yy xy).toIR env

theorem eval_quotientIR_congr (xx yy xy : Word 254) {env env' : ProverEnvironment K}
    (hx : ∀ i (hi : i < 254), xx[i].eval env.toEnvironment = xx[i].eval env'.toEnvironment)
    (hy : ∀ i (hi : i < 254), yy[i].eval env.toEnvironment = yy[i].eval env'.toEnvironment)
    (hz : ∀ i (hi : i < 254), xy[i].eval env.toEnvironment = xy[i].eval env'.toEnvironment) :
    (quotientIR xx yy xy).eval env = (quotientIR xx yy xy).eval env' := by
  rw [eval_quotientIR, eval_quotientIR]
  simp only [quotientValue, wordVal_congr xx hx, wordVal_congr yy hy, wordVal_congr xy hz]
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



private theorem ofNatSpec {v n : ℕ} (hv : v < base ^ n) :
    Bounded (ofNat v n) ∧ (ofNat v n).length = n ∧ lval (ofNat v n) = v :=
  ⟨bounded_ofNat v n, length_ofNat v n, lval_ofNat_of_lt hv⟩

theorem quotientRaw_spec {X Y Z : ℕ} (hx : X < q) (hy : Y < q) (hz : Z < q) :
    (quotientRaw X Y Z).1 < q ∧ (quotientRaw X Y Z).2 < 2^255 ∧
    168696*Z + (168701*q+1) = (quotientRaw X Y Z).2*q + (quotientRaw X Y Z).1 + (168700*X+Y) := by
  dsimp only [quotientRaw]
  set dx := WitgenNat.mul (ofNat 168696 8) (ofNat Z 8)
  set ax := WitgenNat.mul (ofNat 168700 8) (ofNat X 8)
  set lhs := addc dx (ofNat (168701*q+1) 16) 0
  set rhs := addc ax (ofNat Y 8) 0
  set diff := subb lhs rhs 0
  have hx8 := ofNatSpec (n := 8) (lt_trans hx q_lt_base8)
  have hy8 := ofNatSpec (n := 8) (lt_trans hy q_lt_base8)
  have hz8 := ofNatSpec (n := 8) (lt_trans hz q_lt_base8)
  have hq8 := ofNatSpec (n := 8) q_lt_base8
  have hc1 := ofNatSpec (n := 8) (v := 168696) (by rw [base_pow] <;> decide)
  have hc2 := ofNatSpec (n := 8) (v := 168700) (by rw [base_pow] <;> decide)
  have hb := ofNatSpec (n := 16) (v := 168701*q+1) (by rw [base_pow]; norm_num [Specs.BabyJubJub.q, W] <;> decide)
  have hdxB : Bounded dx := bounded_mul _ _ hc1.1 hz8.1
  have haxB : Bounded ax := bounded_mul _ _ hc2.1 hx8.1
  have hdx : lval dx = 168696*Z := by rw [lval_mul, hc1.2.2, hz8.2.2]
  have hax : lval ax = 168700*X := by rw [lval_mul, hc2.2.2, hx8.2.2]
  have hlhsB : Bounded lhs := bounded_addc _ _ 0 hdxB hb.1 GF2Witgen.base_pos
  have hrhsB : Bounded rhs := bounded_addc _ _ 0 haxB hy8.1 GF2Witgen.base_pos
  have hlhs : lval lhs = 168696*Z+(168701*q+1) := by rw [lval_addc, hdx, hb.2.2, add_zero]
  have hrhs : lval rhs = 168700*X+Y := by rw [lval_addc, hax, hy8.2.2, add_zero]
  have hge : lval rhs ≤ lval lhs := by rw [hlhs, hrhs]; omega
  have hlen : rhs.length ≤ lhs.length := by
    have hc1ne : ofNat 168696 8 ≠ [] := by intro h; have := length_ofNat 168696 8; rw [h] at this; simp at this
    have hc2ne : ofNat 168700 8 ≠ [] := by intro h; have := length_ofNat 168700 8; rw [h] at this; simp at this
    rw [length_addc, length_addc, length_mul_eq _ _ hc1ne, length_mul_eq _ _ hc2ne,
      hc1.2.1, hc2.2.1, hx8.2.1, hy8.2.1, hz8.2.1, hb.2.1]
    omega
  have hdiff := subb_exact hlhsB hrhsB hge hlen
  rw [hlhs, hrhs] at hdiff
  have hdiffLt : lval diff < 2^512 := by
    rw [hdiff.2]
    have hbound : 168696*q + (168701*q+1) < 2^512 := by norm_num [Specs.BabyJubJub.q] <;> decide
    omega
  have hdm := divmod_spec (ofNat q 8) diff 512 16 9 hq8.1 hdiff.1
    (by rw [hq8.2.2]; exact q_pos) (by rw [hq8.2.1]; norm_num) hdiffLt pow512_le_base16
  have hquot : lval (divmod (ofNat q 8) diff 16 9 512).1 =
      (168696*Z+(168701*q+1)-(168700*X+Y))/q := by rw [hdm.2.2.2.2.1, hdiff.2, hq8.2.2]
  have hrem : lval (divmod (ofNat q 8) diff 16 9 512).2 =
      (168696*Z+(168701*q+1)-(168700*X+Y))%q := by rw [hdm.2.2.2.2.2, hdiff.2, hq8.2.2]
  refine ⟨by rw [hrem]; exact Nat.mod_lt _ q_pos, ?_, ?_⟩
  · rw [hquot, Nat.div_lt_iff_lt_mul q_pos]
    have : 168696*q+(168701*q+1) < (2^255)*q := by norm_num [Specs.BabyJubJub.q] <;> decide
    omega
  · rw [hquot, hrem]
    have hd := Nat.div_add_mod (168696*Z+(168701*q+1)-(168700*X+Y)) q
    have hle : 168700*X+Y ≤ 168696*Z+(168701*q+1) := by omega
    rw [Nat.mul_comm q _] at hd
    omega

def quotientProgram508 (xx yy xy : Word 254) : M K (VExpr K 508) := do
  let dx ← mulP (constDigits 168696 8) (wordDigits xy)
  let ax ← mulP (constDigits 168700 8) (wordDigits xx)
  let lhs ← addP dx (constDigits (168701 * q + 1) 16) (uc 0)
  let rhs ← addP ax (wordDigits yy) (uc 0)
  let diff ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diff.1 16 9 512
  return pairBitsOut508 qr.2 qr.1

theorem quotientRaw_quotient_lt254 {X Y Z : ℕ} (hx : X < q) (hy : Y < q) (hz : Z < q) :
    (quotientRaw X Y Z).2 < 2 ^ 254 := by
  have hspec := quotientRaw_spec hx hy hz
  rcases hp : quotientRaw X Y Z with ⟨r, k⟩
  rw [hp] at hspec
  dsimp only at hspec
  have hqpos : 0 < q := GF2Witgen.q_pos
  have hnum : k * q ≤ 168696 * Z + (168701 * q + 1) := by omega
  have hupper : 168696 * Z + (168701 * q + 1) < 337398 * q := by nlinarith
  have hk : k < 337398 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hnum hupper)
  have h337 : (337398 : ℕ) < 2 ^ 254 := by norm_num
  omega

def quotientValue508 (xx yy xy : Word 254) (env : ProverEnvironment K) : Vector K 508 :=
  let dx := WitgenNat.mul (ofNat 168696 8) (ofNat (wordVal env.toEnvironment xy) 8)
  let ax := WitgenNat.mul (ofNat 168700 8) (ofNat (wordVal env.toEnvironment xx) 8)
  let lhs := addc dx (ofNat (168701 * q + 1) 16) 0
  let rhs := addc ax (ofNat (wordVal env.toEnvironment yy) 8) 0
  let diff := subb lhs rhs 0
  pairBitsVec508 (lval (divmod (ofNat q 8) diff 16 9 512).2)
    (lval (divmod (ofNat q 8) diff 16 9 512).1)

theorem computesV_quotientProgram508 (xx yy xy : Word 254) :
    ComputesV #[] (quotientProgram508 xx yy xy) (quotientValue508 xx yy xy) := by
  unfold quotientProgram508 quotientValue508
  have hx := evalsBig_wordDigits (S := #[]) xx
  have hy := evalsBig_wordDigits (S := #[]) yy
  have hz := evalsBig_wordDigits (S := #[]) xy
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 168696 8) hz) fun S1 dx hS1 hdx => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 168700 8) (hx.mono hS1)) fun S2 ax hS2 hax => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hdx.mono hS2)
    (evalsBig_constDigits (168701 * q + 1) 16) (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S3 lhs hS3 hlhs => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hax.mono hS3) (hy.mono (hS1.trans (hS2.trans hS3)))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S4 rhs hS4 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hlhs.mono hS4) hrhs
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 diff hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diff.1 16 9 512 (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  exact Computes.pure (evalsV_pairBitsOut508 hqr.2 hqr.1)

def quotientIR508 (xx yy xy : Word 254) : Witgen.WitgenIR K 508 := sealIR (quotientProgram508 xx yy xy)
theorem isIR_quotientIR508 (xx yy xy : Word 254) : IsIR (quotientIR508 xx yy xy) := isIR_sealIR _
theorem eval_quotientIR508 (xx yy xy : Word 254) (env : ProverEnvironment K) :
    (quotientIR508 xx yy xy).eval env = quotientValue508 xx yy xy env := by
  rw [quotientIR508, sealIR_eq]
  exact (computesV_quotientProgram508 xx yy xy).toIR env

theorem eval_quotientIR508_congr (xx yy xy : Word 254) {env env' : ProverEnvironment K}
    (hx : ∀ i (hi : i < 254), xx[i].eval env.toEnvironment = xx[i].eval env'.toEnvironment)
    (hy : ∀ i (hi : i < 254), yy[i].eval env.toEnvironment = yy[i].eval env'.toEnvironment)
    (hz : ∀ i (hi : i < 254), xy[i].eval env.toEnvironment = xy[i].eval env'.toEnvironment) :
    (quotientIR508 xx yy xy).eval env = (quotientIR508 xx yy xy).eval env' := by
  rw [eval_quotientIR508, eval_quotientIR508]
  simp only [quotientValue508, wordVal_congr xx hx, wordVal_congr yy hy, wordVal_congr xy hz]

/-! ## 19-bit quotient-only witness for the curve relation -/

def bits19 (a : List (U64Expr K)) : VExpr K 19 :=
  .lit (Vector.ofFn fun j : Fin 19 => limbF a j.val 1)

def bits19Value (a : ℕ) : Vector K 19 :=
  Vector.ofFn fun j : Fin 19 => ((a / 2 ^ j.val % 2 : ℕ) : K)

theorem evalsV_bits19 {S : Array (Step K)} {a : List (U64Expr K)} {av}
    (ha : EvalsBig S a av) :
    EvalsV S (bits19 a) (fun env => bits19Value (lval (av env))) :=
  EvalsV.lit fun k hk => by
    simpa [bits19Value, pow_one] using evalsF_limbF ha k 1

theorem bits19Value_nat (env : Environment K) (v : ℕ) :
    toNat (bits19Value v) = v % 2 ^ 19 := by
  have heq : bits19Value v = (constWord 19 v).map (Expression.eval env) := by
    apply Vector.ext
    intro i hi
    simp only [bits19Value, constWord, Vector.getElem_ofFn, Vector.getElem_map]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm : v / 2 ^ i % 2 = 0 ∨ v / 2 ^ i % 2 = 1 := by omega
    rcases hm with h | h <;> simp [h, constBit, Expression.eval]
  rw [heq]
  exact wordVal_constWord env 19 v

theorem quotientRaw_quotient_lt19 {X Y Z : ℕ} (hx : X < q) (hy : Y < q) (hz : Z < q) :
    (quotientRaw X Y Z).2 < 2 ^ 19 := by
  have hspec := quotientRaw_spec hx hy hz
  rcases hp : quotientRaw X Y Z with ⟨r, k⟩
  rw [hp] at hspec
  dsimp only at hspec
  have hqpos : 0 < q := GF2Witgen.q_pos
  have hnum : k * q ≤ 168696 * Z + (168701 * q + 1) := by omega
  have hupper : 168696 * Z + (168701 * q + 1) < 337398 * q := by nlinarith
  have hk : k < 337398 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hnum hupper)
  have h337 : (337398 : ℕ) < 2 ^ 19 := by norm_num
  omega

def quotientOutProgram (xx yy xy : Word 254) : M K (VExpr K 19) := do
  let dx ← mulP (constDigits 168696 8) (wordDigits xy)
  let ax ← mulP (constDigits 168700 8) (wordDigits xx)
  let lhs ← addP dx (constDigits (168701 * q + 1) 16) (uc 0)
  let rhs ← addP ax (wordDigits yy) (uc 0)
  let diff ← subP lhs rhs (uc 0)
  let qr ← divmodP qDigits diff.1 16 9 512
  return bits19 qr.1

def quotientOutValue (xx yy xy : Word 254) (env : ProverEnvironment K) : Vector K 19 :=
  bits19Value (quotientRaw (wordVal env.toEnvironment xx) (wordVal env.toEnvironment yy)
    (wordVal env.toEnvironment xy)).2

theorem computesV_quotientOutProgram (xx yy xy : Word 254) :
    ComputesV #[] (quotientOutProgram xx yy xy) (quotientOutValue xx yy xy) := by
  unfold quotientOutProgram quotientOutValue
  have hx := evalsBig_wordDigits (S := #[]) xx
  have hy := evalsBig_wordDigits (S := #[]) yy
  have hz := evalsBig_wordDigits (S := #[]) xy
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 168696 8) hz) fun S1 dx hS1 hdx => ?_
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits 168700 8) (hx.mono hS1)) fun S2 ax hS2 hax => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hdx.mono hS2)
    (evalsBig_constDigits (168701 * q + 1) 16) (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S3 lhs hS3 hlhs => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (hax.mono hS3) (hy.mono (hS1.trans (hS2.trans hS3)))
    (EvalsU.uc 0 (by norm_num)) (fun _ => GF2Witgen.base_pos)) fun S4 rhs hS4 hrhs => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hlhs.mono hS4) hrhs
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S5 diff hS5 hdiff => ?_
  refine Computes.bind (computesPair_divmodP qDigits diff.1 16 9 512 (evalsBig_constDigits q 8) hdiff.1) fun S6 qr hS6 hqr => ?_
  exact Computes.pure ((evalsV_bits19 hqr.1).congr fun env => by
    simp only [quotientOutValue, quotientRaw])

def quotientOutIR (xx yy xy : Word 254) : Witgen.WitgenIR K 19 := sealIR (quotientOutProgram xx yy xy)
theorem isIR_quotientOutIR (xx yy xy : Word 254) : IsIR (quotientOutIR xx yy xy) := isIR_sealIR _
theorem eval_quotientOutIR (xx yy xy : Word 254) (env : ProverEnvironment K) :
    (quotientOutIR xx yy xy).eval env = quotientOutValue xx yy xy env := by
  rw [quotientOutIR, sealIR_eq]
  exact (computesV_quotientOutProgram xx yy xy).toIR env

theorem eval_quotientOutIR_congr (xx yy xy : Word 254) {env env' : ProverEnvironment K}
    (hx : ∀ i (hi : i < 254), xx[i].eval env.toEnvironment = xx[i].eval env'.toEnvironment)
    (hy : ∀ i (hi : i < 254), yy[i].eval env.toEnvironment = yy[i].eval env'.toEnvironment)
    (hz : ∀ i (hi : i < 254), xy[i].eval env.toEnvironment = xy[i].eval env'.toEnvironment) :
    (quotientOutIR xx yy xy).eval env = (quotientOutIR xx yy xy).eval env' := by
  rw [eval_quotientOutIR, eval_quotientOutIR]
  simp only [quotientOutValue, wordVal_congr xx hx, wordVal_congr yy hy, wordVal_congr xy hz]
end Solution.BabyJubJubScalarMulGF2.Short.Direct
