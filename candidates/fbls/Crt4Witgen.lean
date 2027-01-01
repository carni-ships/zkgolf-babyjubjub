import Solution.BabyJubJubScalarMulFixedBaseBLS12381.DivWitness
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core

/-! Sealed `WitgenIR` programs for 4-limb `4x66` Deferred-y Montgomery CRT circuits:
1. `carryShiftIR cBits w`: `[ ((w.eval env).val / 2^132) % 2^cBits ]`
2. `crt4X3IR lam xPrev xQ`: `[ x3, k2_shifted ]` where `x3 = (lam^2 - A - xPrev - xQ) % q`
3. `crt4DivConstIR c_num numW denW`: `[ res, k_lo, k_hi ]` for final `x_final` and `y_final`
4. `crt4FinalVIR y0P S0 S1 SP`: `[ v, kv_lo, kv_hi ]` recovering `v = (y0 + S) % q`
5. `crt4SlopeIR sign xPrev xQ y0P yQP S0 S1 SP`: `[ lam, k1_lo, k1_hi ]`
-/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Witgen

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Witgen Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenNat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenBigNat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.IRLimbs

def invB4Nat : ℕ := 39375926212033056759404787206673864797361362485344374507792082943500835780033
def corrB4Nat : ℕ := 29642661766540800211837078831184056863652103115434584354487821723228878460157952
def shiftS516ModQ : ℕ := 15118986898387335146426628068315928775852269627671086793884685745170014460528

theorem invB4_spec : ((2 ^ 264 : ℕ) * invB4Nat) % scalarPrime = 1 := by
  have h : ((2 ^ 264 : ℕ) % scalarPrime * invB4Nat) % scalarPrime = 1 := by
    have h264 : (2 ^ 264 : ℕ) % scalarPrime = (2 ^ 132 % scalarPrime * (2 ^ 132 % scalarPrime)) % scalarPrime := by
      have : 2 ^ 264 = 2 ^ 132 * 2 ^ 132 := by rw [← pow_add]
      rw [this, Nat.mul_mod]
    rw [h264]; decide
  rwa [Nat.mod_mul_mod] at h

theorem corrB4_spec : (corrB4Nat + 2 ^ 246 * (1 + 2 ^ 127)) % 2 ^ 264 = 0 := by
  have h1 : corrB4Nat + 2 ^ 246 * (1 + 2 ^ 127) = 2 ^ 264 * (1 + 2 ^ 109) := by
    unfold corrB4Nat
    have h264 : (2 ^ 264 : ℕ) = 2 ^ 132 * 2 ^ 132 := by rw [← pow_add]
    have h230 : (2 ^ 246 : ℕ) = 2 ^ 123 * 2 ^ 123 := by rw [← pow_add]
    rw [h264, h230]; decide
  rw [h1, Nat.mul_mod_right]

theorem shiftS516ModQ_spec : (2 ^ 516) % q = shiftS516ModQ := by
  have h1 : (2 ^ 258 : ℕ) % q = 3515256640640002027109419384348854553564286253825534940168048113560540151787 := by
    have : 2 ^ 258 = (2 ^ 129) * (2 ^ 129) := by rw [← pow_add]
    rw [this]; decide
  have h2 : 2 ^ 516 = 2 ^ 258 * 2 ^ 258 := by rw [← pow_add]
  rw [h2, Nat.mul_mod, h1]
  decide

private theorem length_addc : ∀ (a b : List ℕ) (c : ℕ),
    (addc a b c).length = max a.length b.length + 1
  | [], [], _ => by simp [addc]
  | [], _ :: bs, c => by
    simp only [addc, List.length_cons, List.length_nil, length_addc [] bs _, Nat.zero_max]
  | _ :: as, [], c => by
    simp only [addc, List.length_cons, List.length_nil, length_addc as [] _, Nat.max_zero]
  | _ :: as, _ :: bs, c => by
    simp only [addc, List.length_cons, length_addc as bs _]
    omega

private theorem length_mulAdd : ∀ (b : List ℕ) (x c : ℕ),
    (mulAdd b x c).length = b.length + 1
  | [], _, _ => by simp [mulAdd]
  | _ :: bs, x, c => by simp only [mulAdd, List.length_cons, length_mulAdd bs _ _]

private theorem length_mul_eq : ∀ (a b : List ℕ), a ≠ [] →
    (WitgenNat.mul a b).length = 2 * a.length + b.length
  | [], _, h => absurd rfl h
  | [a], b, _ => by
    simp only [WitgenNat.mul, length_addc, length_mulAdd, List.length_cons, List.length_nil]
    omega
  | a :: a' :: as, b, _ => by
    have ih := length_mul_eq (a' :: as) b (List.cons_ne_nil _ _)
    simp only [WitgenNat.mul, length_addc, length_mulAdd, List.length_cons] at ih ⊢
    omega

private theorem ofNat_ne_nil {v n : ℕ} (hn : 0 < n) : ofNat v n ≠ [] := by
  intro h; have := length_ofNat v n; rw [h] at this; simp at this; omega

private theorem lval_subb_of_le {xs ys : List ℕ} (hxs : Bounded xs) (hys : Bounded ys)
    (hlen : ys.length ≤ xs.length) (hle : lval ys ≤ lval xs) :
    Bounded (subb xs ys 0) ∧ lval (subb xs ys 0) = lval xs - lval ys := by
  have hb := bounded_subb xs ys 0 hxs hys (by norm_num)
  have heq := lval_subb xs ys 0 hxs hys (by norm_num) hlen
  have hlt : lval (subb xs ys 0) < base ^ xs.length := by
    rw [← length_subb xs ys 0]; exact lval_lt hb
  have hbo : subbOut xs ys 0 = 0 := by
    by_contra hne
    have hge1 : subbOut xs ys 0 ≥ 1 := by omega
    have hmul : base ^ xs.length * subbOut xs ys 0 ≥ base ^ xs.length :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hbo, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at heq
  exact ⟨hb, by omega⟩

private theorem read_spec (e : Wire) (env : ProverEnvironment Host) :
    (ofNat ((e.eval env.toEnvironment).val % 2 ^ 256 * 2 ^ 0) (numChunks (0 + 256))).length = 8 ∧
    Bounded (ofNat ((e.eval env.toEnvironment).val % 2 ^ 256 * 2 ^ 0) (numChunks (0 + 256))) ∧
    lval (ofNat ((e.eval env.toEnvironment).val % 2 ^ 256 * 2 ^ 0) (numChunks (0 + 256))) =
      (e.eval env.toEnvironment).val % 2 ^ 256 := by
  have hlen : (ofNat ((e.eval env.toEnvironment).val % 2 ^ 256 * 2 ^ 0) (numChunks (0 + 256))).length = 8 :=
    length_ofNat _ _
  have hb : Bounded (ofNat ((e.eval env.toEnvironment).val % 2 ^ 256 * 2 ^ 0) (numChunks (0 + 256))) :=
    bounded_ofNat _ _
  have hlt : (e.eval env.toEnvironment).val % 2 ^ 256 * 2 ^ 0 < base ^ numChunks (0 + 256) := by
    rw [pow_zero, Nat.mul_one, base_pow]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by decide)
  exact ⟨hlen, hb, (lval_ofNat_of_lt hlt).trans (by simp)⟩

private theorem ofNat_8_spec {v : ℕ} (hv : v < base ^ 8) :
    Bounded (ofNat v 8) ∧ (ofNat v 8).length = 8 ∧ lval (ofNat v 8) = v :=
  ⟨bounded_ofNat v 8, length_ofNat v 8, lval_ofNat_of_lt hv⟩

private theorem bounded_digitsOfLimbs {x : Montgomery.Native64x8.Limbs8} (hx : x.Bounded) :
    Bounded (MontIR.digitsOfLimbs x) := by
  intro d hd
  simp only [MontIR.digitsOfLimbs, List.mem_cons, List.mem_nil_iff, or_false] at hd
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
    (MontFermat.quotientLimbs (MontIR.limbsOfDigits (ofNat a 8)) (MontIR.limbsOfDigits (ofNat b 8))).Bounded :=
  (MontFermat.quotientLimbs_spec _ _
    (MontIR.limbsOfDigits_spec (bounded_ofNat a 8) (length_ofNat a 8)).1
    (MontIR.limbsOfDigits_spec (bounded_ofNat b 8) (length_ofNat b 8)).1).1

private theorem q_lt_base8 : q < base ^ 8 := by rw [base_pow]; decide
private theorem p_lt_base8 : scalarPrime < base ^ 8 := by rw [base_pow]; decide

private theorem pow2_le_base_pow (k m : ℕ) (h : k ≤ 32 * m) : 2 ^ k ≤ base ^ m := by
  rw [base_pow, W]
  exact Nat.pow_le_pow_right (by norm_num) h

private theorem pow2_lt_base_pow (k m : ℕ) (h : k < 32 * m) : 2 ^ k < base ^ m := by
  rw [base_pow, W]
  exact Nat.pow_lt_pow_right (by norm_num) h

private theorem lval_lt_of_lt_pow2 {xs : List ℕ} {k : ℕ} (h : lval xs < 2 ^ k) {m : ℕ} (hm : k ≤ 32 * m) :
    lval xs < 2 ^ (32 * m) := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hm)

/-! ### 1. `carryShiftIR`: extract `((w.eval env).val / 2^132) % 2^cBits` -/

def carryShiftProgram (cBits : ℕ) (w : Wire) : M Host (VExpr Host 1) :=
  Pure.pure (.lit #v[limbF (readBitsAt w 0 256) 132 cBits])

def carryShiftValue (cBits : ℕ) (w : Wire) (env : ProverEnvironment Host) : Vector Host 1 :=
  #v[((((w.eval env.toEnvironment).val / 2 ^ 132) % 2 ^ cBits : ℕ) : Host)]

theorem computesV_carryShiftProgram (cBits : ℕ) (w : Wire) :
    ComputesV #[] (carryShiftProgram cBits w) (carryShiftValue cBits w) := by
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hi0 : i = 0 := by omega
  subst hi0
  refine (evalsF_limbF (evalsBig_readBitsAt_F w 0 256) 132 cBits).congr fun env => ?_
  have hr := (read_spec w env).2.2
  have hlt : (w.eval env.toEnvironment).val < 2 ^ 256 := lt_trans (ZMod.val_lt _) (by decide)
  simp only [carryShiftValue, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero]
  rw [hr, Nat.mod_eq_of_lt hlt]

def carryShiftIR (cBits : ℕ) (w : Wire) : Witgen.WitgenIR Host 1 := sealIR (carryShiftProgram cBits w)
theorem carryShiftIR_eq (cBits : ℕ) (w : Wire) : carryShiftIR cBits w = (carryShiftProgram cBits w).toIR := sealIR_eq _
theorem isIR_carryShiftIR (cBits : ℕ) (w : Wire) : Challenge.WitgenIR.IsIR (carryShiftIR cBits w) := isIR_sealIR _

theorem eval_carryShiftIR (cBits : ℕ) (w : Wire) (env : ProverEnvironment Host) :
    (carryShiftIR cBits w).eval env = carryShiftValue cBits w env :=
  eval_ir_of_eq_toIR (carryShiftIR_eq cBits w) (computesV_carryShiftProgram cBits w) env

theorem eval_carryShiftIR_congr (cBits : ℕ) (w : Wire) {env env' : ProverEnvironment Host}
    (hw : w.eval env.toEnvironment = w.eval env'.toEnvironment) :
    (carryShiftIR cBits w).eval env = (carryShiftIR cBits w).eval env' := by
  rw [eval_carryShiftIR, eval_carryShiftIR]
  unfold carryShiftValue; rw [hw]

attribute [irreducible] carryShiftProgram carryShiftIR

/-! ### 2. `crt4X3IR`: `[x3, k2_shifted]` for `lam^2 + 4*q - 168698 - xPrev - xQ` -/

def crt4X3Program (lam xPrev xQ : Wire) : M Host (VExpr Host 1) := do
  let lamD := readBitsAt lam 0 256
  let sq ← mulP lamD lamD
  let num ← addP sq (constDigits (4 * q - 168698) 9) (uc 0)
  let sumX ← addP (readBitsAt xPrev 0 256) (readBitsAt xQ 0 256) (uc 0)
  let diff ← subP num sumX (uc 0)
  let qr ← divmodP (constDigits q 8) diff.1 17 9 544
  Pure.pure (.lit #v[limbF qr.2 0 254])

def crt4X3Raw (vlam vxP vxQ : ℕ) : ℕ × ℕ :=
  let num_l := addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q - 168698) 9) 0
  let sumX_l := addc (ofNat vxP 8) (ofNat vxQ 8) 0
  let diff_l := subb num_l sumX_l 0
  let qr := divmod (ofNat q 8) diff_l 17 9 544
  (lval qr.2, lval qr.1)

def crt4X3Value (lam xPrev xQ : Wire) (env : ProverEnvironment Host) : Vector Host 2 :=
  let r := crt4X3Raw ((lam.eval env.toEnvironment).val % 2 ^ 256)
    ((xPrev.eval env.toEnvironment).val % 2 ^ 256)
    ((xQ.eval env.toEnvironment).val % 2 ^ 256)
  #v[((r.1 % 2 ^ 254 : ℕ) : Host), ((r.2 % 2 ^ 254 : ℕ) : Host)]

theorem crt4X3Raw_spec {vlam vxP vxQ : ℕ}
    (hlam : vlam < q) (hxP : vxP < 2 ^ 254) (hxQ : vxQ < 2 ^ 254) :
    let num := vlam * vlam + (4 * q - 168698) - (vxP + vxQ)
    crt4X3Raw vlam vxP vxQ = (num % q, num / q) := by
  dsimp only [crt4X3Raw]
  have hlam254 : vlam < 2 ^ 254 := lt_trans hlam (by decide)
  have hl8 : vlam < base ^ 8 := lt_trans hlam254 (pow2_lt_base_pow 254 8 (by norm_num))
  have hp8 : vxP < base ^ 8 := lt_trans hxP (pow2_lt_base_pow 254 8 (by norm_num))
  have hq8 : vxQ < base ^ 8 := lt_trans hxQ (pow2_lt_base_pow 254 8 (by norm_num))
  have hc9 : 4 * q - 168698 < base ^ 9 := lt_trans (by decide : 4 * q - 168698 < 2 ^ 256) (pow2_lt_base_pow 256 9 (by norm_num))
  have hsq_b := bounded_mul _ _ (bounded_ofNat vlam 8) (bounded_ofNat vlam 8)
  have hnum_b := bounded_addc _ _ 0 hsq_b (bounded_ofNat (4 * q - 168698) 9) base_pos
  have hnum_v : lval (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q - 168698) 9) 0) =
      vlam * vlam + (4 * q - 168698) := by
    rw [lval_addc, lval_mul, lval_ofNat_of_lt hl8, lval_ofNat_of_lt hc9, Nat.add_zero]
  have hsum_b := bounded_addc _ _ 0 (bounded_ofNat vxP 8) (bounded_ofNat vxQ 8) base_pos
  have hsum_v : lval (addc (ofNat vxP 8) (ofNat vxQ 8) 0) = vxP + vxQ := by
    rw [lval_addc, lval_ofNat_of_lt hp8, lval_ofNat_of_lt hq8, Nat.add_zero]
  have hlen_le : (addc (ofNat vxP 8) (ofNat vxQ 8) 0).length ≤
      (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q - 168698) 9) 0).length := by
    rw [length_addc, length_addc, length_mul_eq _ _ (ofNat_ne_nil (by norm_num)),
      length_ofNat, length_ofNat, length_ofNat, length_ofNat]
    omega
  have hle : vxP + vxQ ≤ vlam * vlam + (4 * q - 168698) := by
    have : 2 ^ 254 + 2 ^ 254 ≤ 4 * q - 168698 := by decide
    omega
  have hsub := lval_subb_of_le hnum_b hsum_b hlen_le (by rw [hnum_v, hsum_v]; exact hle)
  have hq_val : lval (ofNat q 8) = q := lval_ofNat_of_lt q_lt_base8
  have hdiff_lt : lval (subb (addc (WitgenNat.mul (ofNat vlam 8) (ofNat vlam 8)) (ofNat (4 * q - 168698) 9) 0) (addc (ofNat vxP 8) (ofNat vxQ 8) 0) 0) < 2 ^ 544 := by
    rw [hsub.2, hnum_v, hsum_v]
    have hsq_lt : vlam * vlam < 2 ^ 508 := by
      have := Nat.mul_lt_mul_of_lt_of_lt hlam254 hlam254
      rwa [← pow_add] at this
    have hc_lt : 4 * q - 168698 < 2 ^ 256 := by decide
    have h508 : 2 ^ 508 + 2 ^ 256 < 2 ^ 544 := by
      have h1 : 2 ^ 256 < 2 ^ 508 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have h2 : 2 ^ 509 < 2 ^ 544 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have h3 : 2 ^ 508 + 2 ^ 508 = 2 ^ 509 := by rw [show (509 : ℕ) = 508 + 1 from rfl, pow_succ]; omega
      exact lt_trans (Nat.add_lt_add_left h1 _) (by rw [h3]; exact h2)
    omega
  have hdm := divmod_spec (ofNat q 8) _ 544 17 9 (bounded_ofNat _ _) hsub.1
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega) hdiff_lt
    (pow2_le_base_pow 544 17 (by norm_num))
  rw [hdm.2.2.2.2.1, hdm.2.2.2.2.2, hsub.2, hnum_v, hsum_v, hq_val]

theorem crt4X3Value_spec {lam xPrev xQ : Wire} {env : ProverEnvironment Host}
    (hlam : (lam.eval env.toEnvironment).val < q)
    (hxP : (xPrev.eval env.toEnvironment).val < 2 ^ 254)
    (hxQ : (xQ.eval env.toEnvironment).val < 2 ^ 254) :
    let vlam := (lam.eval env.toEnvironment).val
    let vxP := (xPrev.eval env.toEnvironment).val
    let vxQ := (xQ.eval env.toEnvironment).val
    let num := vlam * vlam + (4 * q - 168698) - (vxP + vxQ)
    crt4X3Value lam xPrev xQ env = #v[((num % q : ℕ) : Host), ((num / q : ℕ) : Host)] := by
  have hlam254 : (lam.eval env.toEnvironment).val < 2 ^ 254 := lt_trans hlam (by decide)
  have hml : (lam.eval env.toEnvironment).val % 2 ^ 256 = (lam.eval env.toEnvironment).val :=
    Nat.mod_eq_of_lt (lt_trans hlam254 (by norm_num))
  have hmp : (xPrev.eval env.toEnvironment).val % 2 ^ 256 = (xPrev.eval env.toEnvironment).val :=
    Nat.mod_eq_of_lt (lt_trans hxP (by norm_num))
  have hmq : (xQ.eval env.toEnvironment).val % 2 ^ 256 = (xQ.eval env.toEnvironment).val :=
    Nat.mod_eq_of_lt (lt_trans hxQ (by norm_num))
  have hraw := crt4X3Raw_spec hlam hxP hxQ
  change #v[(( (crt4X3Raw ((lam.eval env.toEnvironment).val % 2 ^ 256)
      ((xPrev.eval env.toEnvironment).val % 2 ^ 256)
      ((xQ.eval env.toEnvironment).val % 2 ^ 256)).1 % 2 ^ 254 : ℕ) : Host),
    (( (crt4X3Raw ((lam.eval env.toEnvironment).val % 2 ^ 256)
      ((xPrev.eval env.toEnvironment).val % 2 ^ 256)
      ((xQ.eval env.toEnvironment).val % 2 ^ 256)).2 % 2 ^ 254 : ℕ) : Host)] = _
  rw [hml, hmp, hmq, hraw]
  set vlam := (lam.eval env.toEnvironment).val
  set vxP := (xPrev.eval env.toEnvironment).val
  set vxQ := (xQ.eval env.toEnvironment).val
  have hrem_lt : (vlam * vlam + (4 * q - 168698) - (vxP + vxQ)) % q < 2 ^ 254 :=
    lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  have hquo_lt : (vlam * vlam + (4 * q - 168698) - (vxP + vxQ)) / q < 2 ^ 254 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    have hsq_lt : vlam * vlam < q * q := Nat.mul_lt_mul_of_lt_of_lt hlam hlam
    have hq4 : q + 4 < 2 ^ 254 := by decide
    have hmul : (q + 4) * q < 2 ^ 254 * q := Nat.mul_lt_mul_of_pos_right hq4 (by decide)
    have hqq : q * q + (4 * q - 168698) ≤ (q + 4) * q := by
      have : (q + 4) * q = q * q + 4 * q := by ring
      omega
    omega
  dsimp only
  rw [Nat.mod_eq_of_lt hrem_lt, Nat.mod_eq_of_lt hquo_lt]

theorem computesV_crt4X3Program (lam xPrev xQ : Wire) :
    ComputesV #[] (crt4X3Program lam xPrev xQ) (fun env => #v[(crt4X3Value lam xPrev xQ env)[0]]) := by
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_readBitsAt_F lam 0 256) (evalsBig_readBitsAt_F lam 0 256)) ?_
  intro S1 sq _ hsq
  refine Computes.bind (computesBig_addP _ _ _ hsq (evalsBig_constDigits _ 9) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S2 num _ hnum
  refine Computes.bind (computesBig_addP _ _ _ (evalsBig_readBitsAt_F xPrev 0 256) (evalsBig_readBitsAt_F xQ 0 256)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S3 sumX h3_pre hsumX
  refine Computes.bind (computesBigU_subP _ _ _ (hnum.mono h3_pre) hsumX (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S4 diff _ hdiff
  refine Computes.bind (computesPair_divmodP (constDigits q 8) diff.1 17 9 544 (evalsBig_constDigits q 8) hdiff.1) ?_
  intro S5 qr _ hqr
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hnc : numChunks (0 + 256) = 8 := rfl
  have hz : i = 0 := by omega
  subst i
  · refine (evalsF_limbF hqr.2 0 254).congr fun env => ?_
    dsimp only [crt4X3Value, crt4X3Raw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero]
    simp only [pow_zero, Nat.div_one, Nat.mul_one, Nat.zero_add, hnc]

def crt4X3IR (lam xPrev xQ : Wire) : Witgen.WitgenIR Host 1 := sealIR (crt4X3Program lam xPrev xQ)
theorem crt4X3IR_eq (lam xPrev xQ : Wire) : crt4X3IR lam xPrev xQ = (crt4X3Program lam xPrev xQ).toIR := sealIR_eq _
theorem isIR_crt4X3IR (lam xPrev xQ : Wire) : Challenge.WitgenIR.IsIR (crt4X3IR lam xPrev xQ) := isIR_sealIR _

theorem eval_crt4X3IR (lam xPrev xQ : Wire) (env : ProverEnvironment Host) :
    (crt4X3IR lam xPrev xQ).eval env = #v[(crt4X3Value lam xPrev xQ env)[0]] :=
  eval_ir_of_eq_toIR (crt4X3IR_eq lam xPrev xQ) (computesV_crt4X3Program lam xPrev xQ) env

attribute [irreducible] crt4X3Raw

theorem eval_crt4X3IR_congr (lam xPrev xQ : Wire) {env env' : ProverEnvironment Host}
    (h1 : lam.eval env.toEnvironment = lam.eval env'.toEnvironment)
    (h2 : xPrev.eval env.toEnvironment = xPrev.eval env'.toEnvironment)
    (h3 : xQ.eval env.toEnvironment = xQ.eval env'.toEnvironment) :
    (crt4X3IR lam xPrev xQ).eval env = (crt4X3IR lam xPrev xQ).eval env' := by
  rw [eval_crt4X3IR, eval_crt4X3IR]
  unfold crt4X3Value
  have hr : crt4X3Raw ((lam.eval env.toEnvironment).val % 2 ^ 256) ((xPrev.eval env.toEnvironment).val % 2 ^ 256) ((xQ.eval env.toEnvironment).val % 2 ^ 256) =
      crt4X3Raw ((lam.eval env'.toEnvironment).val % 2 ^ 256) ((xPrev.eval env'.toEnvironment).val % 2 ^ 256) ((xQ.eval env'.toEnvironment).val % 2 ^ 256) := by
    rw [h1, h2, h3]
  exact congrArg (fun (p : ℕ × ℕ) => #v[((p.1 % 2 ^ 254 : ℕ) : Host)]) hr

attribute [irreducible] crt4X3Program crt4X3IR

/-! ### 3. `crt4DivConstIR`: `[res, k_lo, k_hi]` for `res * den ≡ c_num * num (mod q)` -/

def crt4DivConstProgram (c_num : ℕ) (numW denW : Wire) : M Host (VExpr Host 3) := do
  let numD := readBitsAt numW 0 256
  let denD := readBitsAt denW 0 256
  let prod ← mulP (constDigits c_num 8) numD
  let numMod ← divmodP (constDigits q 8) prod 17 9 544
  let denMod ← divmodP (constDigits q 8) denD 9 9 288
  let numL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits numMod.2 8))
  let denL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits denMod.2 8))
  let reso ← MontIR.quotientP numL8 denL8
  let resD := reso.toList
  let lhs ← mulP resD denD
  let lhsPlus ← addP lhs (constDigits (2 ^ 255 * q) 17) (uc 0)
  let diff ← subP lhsPlus prod (uc 0)
  let kqr ← divmodP (constDigits q 8) diff.1 17 9 544
  Pure.pure (.lit #v[limbF resD 0 254, limbF kqr.1 0 132, limbF kqr.1 132 128])

def crt4DivConstRaw (c_num vnum vden : ℕ) : ℕ × ℕ :=
  let prod_l := WitgenNat.mul (ofNat c_num 8) (ofNat vnum 8)
  let numMod_l := (divmod (ofNat q 8) prod_l 17 9 544).2
  let denMod_l := (divmod (ofNat q 8) (ofNat vden 8) 9 9 288).2
  let reso := MontFermat.quotientLimbs
    (MontIR.limbsOfDigits (ofNat (lval numMod_l) 8))
    (MontIR.limbsOfDigits (ofNat (lval denMod_l) 8))
  let res_l := MontIR.digitsOfLimbs reso
  let lhsPlus_l := addc (WitgenNat.mul res_l (ofNat vden 8)) (ofNat (2 ^ 255 * q) 17) 0
  let k := lval (divmod (ofNat q 8) (subb lhsPlus_l prod_l 0) 17 9 544).1
  (lval res_l, k)

def crt4DivConstValue (c_num : ℕ) (numW denW : Wire) (env : ProverEnvironment Host) : Vector Host 3 :=
  let r := crt4DivConstRaw c_num ((numW.eval env.toEnvironment).val % 2 ^ 256)
    ((denW.eval env.toEnvironment).val % 2 ^ 256)
  #v[((r.1 % 2 ^ 254 : ℕ) : Host), ((r.2 % 2 ^ 132 : ℕ) : Host), (((r.2 / 2 ^ 132) % 2 ^ 128 : ℕ) : Host)]

theorem crt4DivConstRaw_spec {c_num vnum vden : ℕ}
    (hc : c_num < q) (hnum : vnum < 2 ^ 254) (hden : vden < 2 ^ 254) :
    let res := (((c_num * vnum : ℕ) : Fq) * ((vden : Fq)⁻¹)).val
    crt4DivConstRaw c_num vnum vden = (res, (res * vden + 2 ^ 255 * q - c_num * vnum) / q) := by
  dsimp only [crt4DivConstRaw]
  have hc8 : c_num < base ^ 8 := lt_trans hc q_lt_base8
  have hn8 : vnum < base ^ 8 := lt_trans hnum (pow2_lt_base_pow 254 8 (by norm_num))
  have hd8 : vden < base ^ 8 := lt_trans hden (pow2_lt_base_pow 254 8 (by norm_num))
  have hq_val : lval (ofNat q 8) = q := lval_ofNat_of_lt q_lt_base8
  have hprod_b := bounded_mul _ _ (bounded_ofNat c_num 8) (bounded_ofNat vnum 8)
  have hprod_v : lval (WitgenNat.mul (ofNat c_num 8) (ofNat vnum 8)) = c_num * vnum := by
    rw [lval_mul, lval_ofNat_of_lt hc8, lval_ofNat_of_lt hn8]
  have hprod_lt508 : c_num * vnum < 2 ^ 508 := by
    have hc254 : c_num < 2 ^ 254 := lt_trans hc (by decide)
    have := Nat.mul_lt_mul_of_lt_of_lt hc254 hnum
    rwa [← pow_add] at this
  have hdm_num := divmod_spec (ofNat q 8) _ 544 17 9 (bounded_ofNat _ _) hprod_b
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega)
    (by rw [hprod_v]; exact lt_trans hprod_lt508 (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    (pow2_le_base_pow 544 17 (by norm_num))
  have hdm_den := divmod_spec (ofNat q 8) (ofNat vden 8) 288 9 9 (bounded_ofNat _ _) (bounded_ofNat _ _)
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega)
    (by rw [lval_ofNat_of_lt hd8]; exact lt_trans hden (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    (pow2_le_base_pow 288 9 (by norm_num))
  have hnm_lt : lval (divmod (ofNat q 8) (WitgenNat.mul (ofNat c_num 8) (ofNat vnum 8)) 17 9 544).2 < base ^ 8 := by
    rw [hdm_num.2.2.2.2.2, hq_val]; exact lt_trans (Nat.mod_lt _ (by decide)) q_lt_base8
  have hdn_lt : lval (divmod (ofNat q 8) (ofNat vden 8) 9 9 288).2 < base ^ 8 := by
    rw [hdm_den.2.2.2.2.2, hq_val]; exact lt_trans (Nat.mod_lt _ (by decide)) q_lt_base8
  have hnm_rs := ofNat_8_spec hnm_lt
  have hdn_rs := ofNat_8_spec hdn_lt
  have hnm_read := MontIR.limbsOfDigits_spec hnm_rs.1 hnm_rs.2.1
  have hdn_read := MontIR.limbsOfDigits_spec hdn_rs.1 hdn_rs.2.1
  have hqspec := MontFermat.quotientLimbs_spec
    (MontIR.limbsOfDigits (ofNat (lval (divmod (ofNat q 8) (WitgenNat.mul (ofNat c_num 8) (ofNat vnum 8)) 17 9 544).2) 8))
    (MontIR.limbsOfDigits (ofNat (lval (divmod (ofNat q 8) (ofNat vden 8) 9 9 288).2) 8))
    hnm_read.1 hdn_read.1
  set res_l := MontIR.digitsOfLimbs (MontFermat.quotientLimbs _ _)
  have hres_b : Bounded res_l := bounded_digitsOfLimbs hqspec.1
  have hres_v : lval res_l = (((c_num * vnum : ℕ) : Fq) * ((vden : Fq)⁻¹)).val := by
    rw [MontIR.lval_digitsOfLimbs, hqspec.2, hnm_read.2, hnm_rs.2.2, hdn_read.2, hdn_rs.2.2,
      hdm_num.2.2.2.2.2, hdm_den.2.2.2.2.2, hprod_v, lval_ofNat_of_lt hd8, hq_val,
      ZMod.natCast_mod, ZMod.natCast_mod]
  have hres_lt : lval res_l < q := by rw [hres_v]; exact ZMod.val_lt _
  have hsh_lt : 2 ^ 255 * q < base ^ 17 := by
    have h1 : 2 ^ 255 * q < 2 ^ 255 * 2 ^ 254 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    rw [← pow_add] at h1
    exact lt_trans h1 (pow2_lt_base_pow 509 17 (by norm_num))
  have hlhs_b := bounded_addc _ _ 0 (bounded_mul _ _ hres_b (bounded_ofNat vden 8)) (bounded_ofNat (2 ^ 255 * q) 17) base_pos
  have hlhs_v : lval (addc (WitgenNat.mul res_l (ofNat vden 8)) (ofNat (2 ^ 255 * q) 17) 0) =
      lval res_l * vden + 2 ^ 255 * q := by
    rw [lval_addc, lval_mul, lval_ofNat_of_lt hd8, lval_ofNat_of_lt hsh_lt, Nat.add_zero]
  have hres_len : res_l.length = 8 := rfl
  have hres_ne : res_l ≠ [] := by intro h; rw [h] at hres_len; simp at hres_len
  have hlen_le : (WitgenNat.mul (ofNat c_num 8) (ofNat vnum 8)).length ≤
      (addc (WitgenNat.mul res_l (ofNat vden 8)) (ofNat (2 ^ 255 * q) 17) 0).length := by
    rw [length_addc, length_mul_eq _ _ hres_ne, length_mul_eq _ _ (ofNat_ne_nil (by norm_num)),
      hres_len, length_ofNat, length_ofNat, length_ofNat, length_ofNat]
    omega
  have hle : c_num * vnum ≤ lval res_l * vden + 2 ^ 255 * q := by
    have hq253 : 2 ^ 253 < q := by decide
    have h255q : 2 ^ 508 < 2 ^ 255 * q := by
      have : 2 ^ 508 = 2 ^ 255 * 2 ^ 253 := by rw [← pow_add]
      rw [this]; exact Nat.mul_lt_mul_of_pos_left hq253 (by positivity)
    omega
  have hsub := lval_subb_of_le hlhs_b hprod_b hlen_le (by rw [hlhs_v, hprod_v]; exact hle)
  have hdiff_lt : lval (subb (addc (WitgenNat.mul res_l (ofNat vden 8)) (ofNat (2 ^ 255 * q) 17) 0) (WitgenNat.mul (ofNat c_num 8) (ofNat vnum 8)) 0) < 2 ^ 544 := by
    rw [hsub.2, hlhs_v, hprod_v]
    have hrv : lval res_l * vden < 2 ^ 508 := by
      have hr254 : lval res_l < 2 ^ 254 := lt_trans hres_lt (by decide)
      have := Nat.mul_lt_mul_of_lt_of_lt hr254 hden
      rwa [← pow_add] at this
    have h255q : 2 ^ 255 * q < 2 ^ 509 := by
      have : 2 ^ 255 * q < 2 ^ 255 * 2 ^ 254 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
      rwa [← pow_add] at this
    have h510 : 2 ^ 508 + 2 ^ 509 < 2 ^ 544 := by
      have h1 : 2 ^ 508 < 2 ^ 509 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have h2 : 2 ^ 510 < 2 ^ 544 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have h3 : 2 ^ 509 + 2 ^ 509 = 2 ^ 510 := by rw [pow_succ]; omega
      omega
    omega
  have hdm_k := divmod_spec (ofNat q 8) _ 544 17 9 (bounded_ofNat _ _) hsub.1
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega) hdiff_lt
    (pow2_le_base_pow 544 17 (by norm_num))
  rw [hdm_k.2.2.2.2.1, hsub.2, hlhs_v, hprod_v, hq_val, hres_v]

theorem computesV_crt4DivConstProgram (c_num : ℕ) (numW denW : Wire) :
    ComputesV #[] (crt4DivConstProgram c_num numW denW) (crt4DivConstValue c_num numW denW) := by
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_constDigits c_num 8) (evalsBig_readBitsAt_F numW 0 256)) ?_
  intro S1 prod _ hprod
  refine Computes.bind (computesPair_divmodP (constDigits q 8) prod 17 9 544 (evalsBig_constDigits q 8) hprod) ?_
  intro S2 numMod h2_pre hnumMod
  refine Computes.bind (computesPair_divmodP (constDigits q 8) (readBitsAt denW 0 256) 9 9 288
    (evalsBig_constDigits q 8) (evalsBig_readBitsAt_F denW 0 256)) ?_
  intro S3 denMod h3_pre hdenMod
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hnumMod.2.mono h3_pre) 8) (length_resizeDigits _ 8))) ?_
  intro S4 numL8 h4_pre hnumL8
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hdenMod.2.mono h4_pre) 8) (length_resizeDigits _ 8))) ?_
  intro S5 denL8 h5_pre hdenL8
  refine Computes.bind (MontIR.computesL8_quotientP (hnumL8.mono h5_pre) hdenL8) ?_
  intro S6 reso h6_pre hreso
  have hresD := MontIR.evalsBig_toList hreso (fun _ => quotientLimbs_bounded_ofNat _ _)
  refine Computes.bind (computesBig_mulP _ _ hresD (evalsBig_readBitsAt_F denW 0 256)) ?_
  intro S7 lhs h7_pre hlhs
  refine Computes.bind (computesBig_addP _ _ _ hlhs (evalsBig_constDigits (2 ^ 255 * q) 17)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S8 lhsPlus h8_pre hlhsPlus
  have hprod8 := hprod.mono (h2_pre.trans (h3_pre.trans (h4_pre.trans (h5_pre.trans (h6_pre.trans (h7_pre.trans h8_pre))))))
  refine Computes.bind (computesBigU_subP _ _ _ hlhsPlus hprod8 (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S9 diff h9_pre hdiff
  refine Computes.bind (computesPair_divmodP (constDigits q 8) diff.1 17 9 544 (evalsBig_constDigits q 8) hdiff.1) ?_
  intro S10 kqr h10_pre hkqr
  have hresD10 := hresD.mono (h7_pre.trans (h8_pre.trans (h9_pre.trans h10_pre)))
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hnc : numChunks (0 + 256) = 8 := rfl
  rcases hi3 with rfl | rfl | rfl
  · refine (evalsF_limbF hresD10 0 254).congr fun env => ?_
    dsimp only [crt4DivConstValue, crt4DivConstRaw, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero]
    simp only [pow_zero, Nat.div_one, Nat.mul_one, Nat.zero_add, hnc]
  · refine (evalsF_limbF hkqr.1 0 132).congr fun env => ?_
    dsimp only [crt4DivConstValue, crt4DivConstRaw, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_succ, List.getElem_cons_zero]
    simp only [pow_zero, Nat.div_one, Nat.mul_one, Nat.zero_add, hnc]
  · refine (evalsF_limbF hkqr.1 132 128).congr fun env => ?_
    dsimp only [crt4DivConstValue, crt4DivConstRaw, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_succ, List.getElem_cons_zero]
    simp only [pow_zero, Nat.mul_one, Nat.zero_add, hnc]

def crt4DivConstIR (c_num : ℕ) (numW denW : Wire) : Witgen.WitgenIR Host 3 :=
  sealIR (crt4DivConstProgram c_num numW denW)
theorem crt4DivConstIR_eq (c_num : ℕ) (numW denW : Wire) :
    crt4DivConstIR c_num numW denW = (crt4DivConstProgram c_num numW denW).toIR := sealIR_eq _
theorem isIR_crt4DivConstIR (c_num : ℕ) (numW denW : Wire) :
    Challenge.WitgenIR.IsIR (crt4DivConstIR c_num numW denW) := isIR_sealIR _

theorem eval_crt4DivConstIR (c_num : ℕ) (numW denW : Wire) (env : ProverEnvironment Host) :
    (crt4DivConstIR c_num numW denW).eval env = crt4DivConstValue c_num numW denW env :=
  eval_ir_of_eq_toIR (crt4DivConstIR_eq c_num numW denW) (computesV_crt4DivConstProgram c_num numW denW) env

attribute [irreducible] crt4DivConstRaw

theorem eval_crt4DivConstIR_congr (c_num : ℕ) (numW denW : Wire) {env env' : ProverEnvironment Host}
    (h1 : numW.eval env.toEnvironment = numW.eval env'.toEnvironment)
    (h2 : denW.eval env.toEnvironment = denW.eval env'.toEnvironment) :
    (crt4DivConstIR c_num numW denW).eval env = (crt4DivConstIR c_num numW denW).eval env' := by
  rw [eval_crt4DivConstIR, eval_crt4DivConstIR]
  unfold crt4DivConstValue
  have hr : crt4DivConstRaw c_num ((numW.eval env.toEnvironment).val % 2 ^ 256) ((denW.eval env.toEnvironment).val % 2 ^ 256) =
      crt4DivConstRaw c_num ((numW.eval env'.toEnvironment).val % 2 ^ 256) ((denW.eval env'.toEnvironment).val % 2 ^ 256) := by
    rw [h1, h2]
  exact congrArg (fun p => #v[((p.1 % 2 ^ 254 : ℕ) : Host), ((p.2 % 2 ^ 132 : ℕ) : Host), ((p.2 / 2 ^ 132 % 2 ^ 128 : ℕ) : Host)]) hr

attribute [irreducible] crt4DivConstProgram crt4DivConstIR

/-! ### Shared unsigned CRT recovery of `S_u = S + 2^516` from `(S0, S1, SP)` -/

def recoverSUProgram (S0 S1 SP : Wire) : M Host (List (U64Expr Host)) := do
  let s0D := readBitsAt (S0 + constWire (2 ^ 246)) 0 256
  let s1D := readBitsAt (S1 + constWire (2 ^ 246)) 0 256
  let s1Sh ← mulP s1D (constDigits (2 ^ 127) 5)
  let rSum1 ← addP s0D s1Sh (uc 0)
  let rSum ← addP rSum1 (constDigits corrB4Nat 9) (uc 0)
  let rB4 ← divmodP (constDigits (2 ^ 264) 9) rSum 12 10 384
  let rB4ModP ← divmodP (constDigits scalarPrime 8) rB4.2 9 9 288
  let spPlus ← addP (readBitsAt SP 0 256) (constDigits scalarPrime 8) (uc 0)
  let diffP ← subP spPlus rB4ModP.2 (uc 0)
  let tProd ← mulP diffP.1 (constDigits invB4Nat 8)
  let tRaw ← addP tProd (constDigits (2 ^ 252) 8) (uc 0)
  let tU ← divmodP (constDigits scalarPrime 8) tRaw 17 9 544
  let tSh ← mulP tU.2 (constDigits (2 ^ 264) 9)
  addP rB4.2 tSh (uc 0)

def recoverSURawList (vs0u vs1u vsp : ℕ) : List ℕ :=
  let rSum := addc (addc (ofNat vs0u 8) (WitgenNat.mul (ofNat vs1u 8) (ofNat (2 ^ 127) 5)) 0)
    (ofNat corrB4Nat 9) 0
  let rB4 := (divmod (ofNat (2 ^ 264) 9) rSum 12 10 384).2
  let rB4ModP := (divmod (ofNat scalarPrime 8) rB4 9 9 288).2
  let diffP := subb (addc (ofNat vsp 8) (ofNat scalarPrime 8) 0) rB4ModP 0
  let tRaw := addc (WitgenNat.mul diffP (ofNat invB4Nat 8)) (ofNat (2 ^ 252) 8) 0
  let tU := (divmod (ofNat scalarPrime 8) tRaw 17 9 544).2
  addc rB4 (WitgenNat.mul tU (ofNat (2 ^ 264) 9)) 0

theorem computesBig_recoverSUProgram {S : _} (S0 S1 SP : Wire) :
    ComputesBig S (recoverSUProgram S0 S1 SP) (fun env =>
      recoverSURawList (((S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
        (((S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
        ((SP.eval env.toEnvironment).val % 2 ^ 256)) := by
  unfold recoverSUProgram
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_readBitsAt_F (S1 + constWire (2 ^ 246)) 0 256)
    (evalsBig_constDigits (2 ^ 127) 5)) ?_
  intro S1' s1Sh _ hs1Sh
  refine Computes.bind (computesBig_addP _ _ _ (evalsBig_readBitsAt_F (S0 + constWire (2 ^ 246)) 0 256)
    hs1Sh (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S2 rSum1 _ hrSum1
  refine Computes.bind (computesBig_addP _ _ _ hrSum1 (evalsBig_constDigits corrB4Nat 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S3 rSum _ hrSum
  refine Computes.bind (computesPair_divmodP (constDigits (2 ^ 264) 9) rSum 12 10 384
    (evalsBig_constDigits (2 ^ 264) 9) hrSum) ?_
  intro S4 rB4 _ hrB4
  refine Computes.bind (computesPair_divmodP (constDigits scalarPrime 8) rB4.2 9 9 288
    (evalsBig_constDigits scalarPrime 8) hrB4.2) ?_
  intro S5 rB4ModP h5_pre hrB4ModP
  refine Computes.bind (computesBig_addP _ _ _ (evalsBig_readBitsAt_F SP 0 256)
    (evalsBig_constDigits scalarPrime 8) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S6 spPlus h6_pre hspPlus
  refine Computes.bind (computesBigU_subP _ _ _ hspPlus (hrB4ModP.2.mono h6_pre)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S7 diffP h7_pre hdiffP
  refine Computes.bind (computesBig_mulP _ _ hdiffP.1 (evalsBig_constDigits invB4Nat 8)) ?_
  intro S8 tProd h8_pre htProd
  refine Computes.bind (computesBig_addP _ _ _ htProd (evalsBig_constDigits (2 ^ 252) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S9 tRaw h9_pre htRaw
  refine Computes.bind (computesPair_divmodP (constDigits scalarPrime 8) tRaw 17 9 544
    (evalsBig_constDigits scalarPrime 8) htRaw) ?_
  intro S10 tU h10_pre htU
  refine Computes.bind (computesBig_mulP _ _ htU.2 (evalsBig_constDigits (2 ^ 264) 9)) ?_
  intro S11 tSh h11_pre htSh
  have hrB4_11 := hrB4.2.mono (h5_pre.trans (h6_pre.trans (h7_pre.trans (h8_pre.trans (h9_pre.trans (h10_pre.trans h11_pre))))))
  refine (computesBig_addP _ _ _ hrB4_11 htSh (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)).congr fun env => ?_
  simp only [recoverSURawList, pow_zero, Nat.mul_one, Nat.zero_add]
  rfl

theorem recoverSURawList_spec {S_int S0_int S1_int : ℤ} {vs0u vs1u vsp : ℕ}
    (hSabs : |S_int| < 2 ^ 513)
    (hS0abs : |S0_int| < 2 ^ 246) (hS1abs : |S1_int| < 2 ^ 246)
    (hSmodB4 : (2 ^ 264 : ℤ) ∣ (S_int - (S0_int + 2 ^ 127 * S1_int)))
    (hvs0 : (vs0u : ℤ) = S0_int + 2 ^ 246)
    (hvs1 : (vs1u : ℤ) = S1_int + 2 ^ 246)
    (hvsp_lt : vsp < scalarPrime)
    (hvsp : (vsp : Host) = (S_int : Host)) :
    Bounded (recoverSURawList vs0u vs1u vsp) ∧
    (recoverSURawList vs0u vs1u vsp).length = 28 ∧
    (lval (recoverSURawList vs0u vs1u vsp) : ℤ) = S_int + 2 ^ 516 := by
  dsimp only [recoverSURawList]
  rw [abs_lt] at hS0abs hS1abs
  have hvs0_lt : vs0u < 2 ^ 247 := by omega
  have hvs1_lt : vs1u < 2 ^ 247 := by omega
  have hs0_8 : vs0u < base ^ 8 := lt_trans hvs0_lt (pow2_lt_base_pow 247 8 (by norm_num))
  have hs1_8 : vs1u < base ^ 8 := lt_trans hvs1_lt (pow2_lt_base_pow 247 8 (by norm_num))
  have h132_5 : 2 ^ 127 < base ^ 5 := pow2_lt_base_pow 127 5 (by norm_num)
  have hcorr_9 : corrB4Nat < base ^ 9 := by
    have : corrB4Nat < 2 ^ 264 := by unfold corrB4Nat; omega
    exact lt_trans this (pow2_lt_base_pow 264 9 (by norm_num))
  have h264_9 : 2 ^ 264 < base ^ 9 := pow2_lt_base_pow 264 9 (by norm_num)
  have hinv_8 : invB4Nat < base ^ 8 := lt_trans (by unfold invB4Nat; decide : invB4Nat < 2 ^ 255) (pow2_lt_base_pow 255 8 (by norm_num))
  have h252_8 : 2 ^ 252 < base ^ 8 := pow2_lt_base_pow 252 8 (by norm_num)
  have hrSum_b := bounded_addc _ _ 0
    (bounded_addc _ _ 0 (bounded_ofNat vs0u 8) (bounded_mul _ _ (bounded_ofNat vs1u 8) (bounded_ofNat (2 ^ 127) 5)) base_pos)
    (bounded_ofNat corrB4Nat 9) base_pos
  have hrSum_v : lval (addc (addc (ofNat vs0u 8) (WitgenNat.mul (ofNat vs1u 8) (ofNat (2 ^ 127) 5)) 0)
      (ofNat corrB4Nat 9) 0) = vs0u + vs1u * 2 ^ 127 + corrB4Nat := by
    rw [lval_addc, lval_addc, lval_mul, lval_ofNat_of_lt hs0_8, lval_ofNat_of_lt hs1_8,
      lval_ofNat_of_lt h132_5, lval_ofNat_of_lt hcorr_9, Nat.add_zero, Nat.add_zero]
  have hrSum_lt : vs0u + vs1u * 2 ^ 127 + corrB4Nat < 2 ^ 384 := by
    have h1 : vs1u * 2 ^ 127 < 2 ^ 247 * 2 ^ 127 := Nat.mul_lt_mul_of_pos_right hvs1_lt (by positivity)
    rw [← pow_add] at h1
    have h2 : corrB4Nat < 2 ^ 264 := by unfold corrB4Nat; omega
    have h3 : 2 ^ 247 + 2 ^ 374 + 2 ^ 264 < 2 ^ 384 := by
      have a1 : 2 ^ 247 < 2 ^ 374 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have a2 : 2 ^ 264 < 2 ^ 374 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have a3 : 2 ^ 376 < 2 ^ 384 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have a4 : 4 * 2 ^ 374 = 2 ^ 376 := by
        have : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [this, ← pow_add]
      omega
    omega
  have h264_val : lval (ofNat (2 ^ 264) 9) = 2 ^ 264 := lval_ofNat_of_lt h264_9
  have hdm_rB4 := divmod_spec (ofNat (2 ^ 264) 9) _ 384 12 10 (bounded_ofNat _ _) hrSum_b
    (by rw [h264_val]; positivity) (by rw [length_ofNat]; omega)
    (by rw [hrSum_v]; exact hrSum_lt) (pow2_le_base_pow 384 12 (by norm_num))
  set rB4_l := (divmod (ofNat (2 ^ 264) 9) _ 12 10 384).2
  have hrB4_v : lval rB4_l = (vs0u + vs1u * 2 ^ 127 + corrB4Nat) % 2 ^ 264 := by
    rw [hdm_rB4.2.2.2.2.2, hrSum_v, h264_val]
  have hrB4_lt : lval rB4_l < 2 ^ 264 := by rw [hrB4_v]; exact Nat.mod_lt _ (by positivity)
  have hp_val : lval (ofNat scalarPrime 8) = scalarPrime := lval_ofNat_of_lt p_lt_base8
  have hdm_rP := divmod_spec (ofNat scalarPrime 8) rB4_l 288 9 9 (bounded_ofNat _ _) hdm_rB4.2.1
    (by rw [hp_val]; decide) (by rw [length_ofNat]; omega)
    (lt_trans hrB4_lt (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
    (pow2_le_base_pow 288 9 (by norm_num))
  set rB4P_l := (divmod (ofNat scalarPrime 8) rB4_l 9 9 288).2
  have hrB4P_v : lval rB4P_l = lval rB4_l % scalarPrime := by rw [hdm_rP.2.2.2.2.2, hp_val]
  have hsp_b := bounded_addc _ _ 0 (bounded_ofNat vsp 8) (bounded_ofNat scalarPrime 8) base_pos
  have hsp_v : lval (addc (ofNat vsp 8) (ofNat scalarPrime 8) 0) = vsp + scalarPrime := by
    rw [lval_addc, lval_ofNat_of_lt (lt_trans hvsp_lt p_lt_base8), hp_val, Nat.add_zero]
  have hlen_rP : rB4P_l.length ≤ (addc (ofNat vsp 8) (ofNat scalarPrime 8) 0).length := by
    rw [hdm_rP.2.2.2.1, length_addc, length_ofNat, length_ofNat]; omega
  have hle_rP : lval rB4P_l ≤ lval (addc (ofNat vsp 8) (ofNat scalarPrime 8) 0) := by
    rw [hrB4P_v, hsp_v]
    have : lval rB4_l % scalarPrime < scalarPrime := Nat.mod_lt _ (by decide)
    omega
  have hdiffP := lval_subb_of_le hsp_b hdm_rP.2.1 hlen_rP hle_rP
  have htRaw_b := bounded_addc _ _ 0 (bounded_mul _ _ hdiffP.1 (bounded_ofNat invB4Nat 8)) (bounded_ofNat (2 ^ 252) 8) base_pos
  have htRaw_v : lval (addc (WitgenNat.mul (subb (addc (ofNat vsp 8) (ofNat scalarPrime 8) 0) rB4P_l 0) (ofNat invB4Nat 8)) (ofNat (2 ^ 252) 8) 0) =
      (vsp + scalarPrime - lval rB4_l % scalarPrime) * invB4Nat + 2 ^ 252 := by
    rw [lval_addc, lval_mul, hdiffP.2, hsp_v, hrB4P_v, lval_ofNat_of_lt hinv_8, lval_ofNat_of_lt h252_8, Nat.add_zero]
  have htRaw_lt : (vsp + scalarPrime - lval rB4_l % scalarPrime) * invB4Nat + 2 ^ 252 < 2 ^ 544 := by
    have h1 : vsp + scalarPrime - lval rB4_l % scalarPrime < 2 ^ 256 := by
      have hp255 : scalarPrime < 2 ^ 255 := by decide
      omega
    have h2 : invB4Nat < 2 ^ 255 := by unfold invB4Nat; decide
    have h3 : (vsp + scalarPrime - lval rB4_l % scalarPrime) * invB4Nat < 2 ^ 511 := by
      have := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      rwa [← pow_add] at this
    have h4 : 2 ^ 511 + 2 ^ 252 < 2 ^ 544 := by
      have a1 : 2 ^ 252 < 2 ^ 511 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have a2 : 2 ^ 512 < 2 ^ 544 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      have a3 : 2 ^ 511 + 2 ^ 511 = 2 ^ 512 := by rw [show (512 : ℕ) = 511 + 1 from rfl, pow_succ]; omega
      exact lt_trans (Nat.add_lt_add_left a1 _) (by rw [a3]; exact a2)
    omega
  have hdm_tU := divmod_spec (ofNat scalarPrime 8) _ 544 17 9 (bounded_ofNat _ _) htRaw_b
    (by rw [hp_val]; decide) (by rw [length_ofNat]; omega)
    (by rw [htRaw_v]; exact htRaw_lt) (pow2_le_base_pow 544 17 (by norm_num))
  set tU_l := (divmod (ofNat scalarPrime 8) _ 17 9 544).2
  have htU_v : lval tU_l = ((vsp + scalarPrime - lval rB4_l % scalarPrime) * invB4Nat + 2 ^ 252) % scalarPrime := by
    rw [hdm_tU.2.2.2.2.2, htRaw_v, hp_val]
  have hfinal_b := bounded_addc _ _ 0 hdm_rB4.2.1 (bounded_mul _ _ hdm_tU.2.1 (bounded_ofNat (2 ^ 264) 9)) base_pos
  have hfinal_len : (addc rB4_l (WitgenNat.mul tU_l (ofNat (2 ^ 264) 9)) 0).length = 28 := by
    have htU_ne : tU_l ≠ [] := by intro h; have := hdm_tU.2.2.2.1; rw [h] at this; simp at this
    rw [length_addc, length_mul_eq _ _ htU_ne, hdm_rB4.2.2.2.1, hdm_tU.2.2.2.1, length_ofNat]; norm_num
  have hfinal_v : lval (addc rB4_l (WitgenNat.mul tU_l (ofNat (2 ^ 264) 9)) 0) =
      lval rB4_l + lval tU_l * 2 ^ 264 := by
    rw [lval_addc, lval_mul, h264_val, Nat.add_zero]
  refine ⟨hfinal_b, hfinal_len, ?_⟩
  rw [hfinal_v]
  have hmodB4 : (2 ^ 264 : ℤ) ∣ (S_int - (lval rB4_l : ℤ)) := by
    have h1 : (2 ^ 264 : ℤ) ∣ ((vs0u + vs1u * 2 ^ 127 + corrB4Nat : ℕ) - (lval rB4_l : ℤ)) := by
      rw [hrB4_v]
      refine ⟨((vs0u + vs1u * 2 ^ 127 + corrB4Nat) / 2 ^ 264 : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod (vs0u + vs1u * 2 ^ 127 + corrB4Nat) (2 ^ 264)
      omega
    have h2 : (2 ^ 264 : ℤ) ∣ ((vs0u + vs1u * 2 ^ 127 + corrB4Nat : ℕ) - (S0_int + 2 ^ 127 * S1_int)) := by
      have hcorr : (2 ^ 264 : ℤ) ∣ ((corrB4Nat + 2 ^ 246 * (1 + 2 ^ 127) : ℕ) : ℤ) := by
        exact_mod_cast Nat.dvd_of_mod_eq_zero corrB4_spec
      have heq : ((vs0u + vs1u * 2 ^ 127 + corrB4Nat : ℕ) : ℤ) - (S0_int + 2 ^ 127 * S1_int) =
          ((corrB4Nat + 2 ^ 246 * (1 + 2 ^ 127) : ℕ) : ℤ) := by
        push_cast; linarith
      rw [heq]; exact hcorr
    have hcomb := dvd_add hSmodB4 (dvd_sub h1 h2)
    have : S_int - (S0_int + 2 ^ 127 * S1_int) +
        (((vs0u + vs1u * 2 ^ 127 + corrB4Nat : ℕ) - (lval rB4_l : ℤ)) -
         ((vs0u + vs1u * 2 ^ 127 + corrB4Nat : ℕ) - (S0_int + 2 ^ 127 * S1_int))) =
        S_int - (lval rB4_l : ℤ) := by ring
    rwa [this] at hcomb
  obtain ⟨t_int, ht_eq⟩ := hmodB4
  have ht_abs : |t_int| < 2 ^ 250 := by
    have h1 : |S_int - (lval rB4_l : ℤ)| < 2 ^ 514 := by
      have hr : (lval rB4_l : ℤ) < 2 ^ 264 := by exact_mod_cast hrB4_lt
      have hr0 : (0 : ℤ) ≤ lval rB4_l := Int.natCast_nonneg _
      have h264_lt : (2 ^ 264 : ℤ) < 2 ^ 513 := by
        exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 264 < 513)
      have h513 : (2 ^ 513 : ℤ) + 2 ^ 513 = 2 ^ 514 := by rw [← two_mul, ← pow_succ']
      rw [abs_lt] at hSabs ⊢
      rw [← h513]
      have haux : ∀ (a b P Q : ℤ), -P < a → a < P → 0 ≤ b → b < Q → Q < P → -(P + P) < a - b ∧ a - b < P + P := by
        intros; constructor <;> linarith
      exact haux S_int (lval rB4_l) (2 ^ 513) (2 ^ 264) hSabs.1 hSabs.2 hr0 hr h264_lt
    rw [ht_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 264)] at h1
    have h514 : (2 ^ 514 : ℤ) = 2 ^ 264 * 2 ^ 250 := by rw [← pow_add]
    rw [h514] at h1
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  have htU_eq : (lval tU_l : ℤ) = t_int + 2 ^ 252 := by
    have htU_lt : lval tU_l < scalarPrime := by rw [htU_v]; exact Nat.mod_lt _ (by decide)
    have hdiff_abs : |(lval tU_l : ℤ) - (t_int + 2 ^ 252)| < (scalarPrime : ℤ) := by
      have h250 : (2 ^ 250 : ℤ) < 2 ^ 252 := by
        exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 250 < 252)
      have h253 : (2 ^ 253 : ℤ) < scalarPrime := by decide
      have h252_2 : (2 ^ 252 : ℤ) + 2 ^ 252 = 2 ^ 253 := by rw [pow_succ]; ring
      rw [abs_lt] at ht_abs ⊢
      omega
    have hzero : (((lval tU_l : ℤ) - (t_int + 2 ^ 252) : ℤ) : Host) = 0 := by
      have h1 : (lval tU_l : Host) = (((vsp : Host) - (lval rB4_l : Host)) * (invB4Nat : Host) + (2 ^ 252 : Host)) := by
        rw [htU_v, ZMod.natCast_mod]
        have hsub_cast : ((vsp + scalarPrime - lval rB4_l % scalarPrime : ℕ) : Host) =
            (vsp : Host) - (lval rB4_l : Host) := by
          have hrp : lval rB4_l % scalarPrime < scalarPrime := Nat.mod_lt _ (by decide)
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsub_cast]
      have hS_host : (S_int : Host) - (lval rB4_l : Host) = (2 ^ 264 : Host) * (t_int : Host) := by
        have := congrArg (fun z : ℤ => (z : Host)) ht_eq
        push_cast at this; exact this
      have hinv_host : (2 ^ 264 : Host) * (invB4Nat : Host) = 1 := by
        have := congrArg (fun n : ℕ => (n : Host)) invB4_spec
        rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
        exact this
      push_cast
      rw [h1, hvsp, hS_host]
      linear_combination (t_int : Host) * hinv_host
    generalize lval tU_l = tU_v at hzero hdiff_abs ⊢
    have hdvd : (scalarPrime : ℤ) ∣ ((tU_v : ℤ) - (t_int + 2 ^ 252)) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((tU_v : ℤ) - (t_int + 2 ^ 252)) scalarPrime).mp hzero
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      have hp : (0 : ℤ) < scalarPrime := by decide
      have hmul : (scalarPrime : ℤ) * 1 ≤ (scalarPrime : ℤ) * |k| :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
      rw [mul_one, ← abs_of_pos hp, ← abs_mul, ← hk] at hmul
      rw [abs_of_pos hp] at hmul; linarith
    rw [hk0, mul_zero] at hk
    exact sub_eq_zero.mp hk
  have h516 : (2 ^ 516 : ℤ) = 2 ^ 252 * 2 ^ 264 := by rw [← pow_add]
  push_cast
  rw [htU_eq, h516]
  linarith

/-! ### 4. `crt4FinalVIR`: `[v, kv_lo, kv_hi]` recovering `v = (y0 + S) % q` -/

def crt4FinalVProgram (y0P S0 S1 SP : Wire) : M Host (VExpr Host 3) := do
  let sU ← recoverSUProgram S0 S1 SP
  let tot ← addP (readBitsAt y0P 0 256) sU (uc 0)
  let totMod ← divmodP (constDigits q 8) tot 17 9 544
  let totPlus ← addP totMod.2 (constDigits q 8) (uc 0)
  let vRaw ← subP totPlus (constDigits shiftS516ModQ 8) (uc 0)
  let vMod ← divmodP (constDigits q 8) vRaw.1 9 9 288
  let numPos ← addP tot (constDigits (2 ^ 259 * q) 17) (uc 0)
  let numNeg ← addP (constDigits (2 ^ 516) 17) vMod.2 (uc 0)
  let diff ← subP numPos numNeg (uc 0)
  let kqr ← divmodP (constDigits q 8) diff.1 17 9 544
  Pure.pure (.lit #v[limbF vMod.2 0 254, limbF kqr.1 0 132, limbF kqr.1 132 128])

def crt4FinalVRaw (vy0 vs0u vs1u vsp : ℕ) : ℕ × ℕ :=
  let sU_l := recoverSURawList vs0u vs1u vsp
  let tot_l := addc (ofNat vy0 8) sU_l 0
  let totMod_l := (divmod (ofNat q 8) tot_l 17 9 544).2
  let vRaw_l := subb (addc totMod_l (ofNat q 8) 0) (ofNat shiftS516ModQ 8) 0
  let vMod_l := (divmod (ofNat q 8) vRaw_l 9 9 288).2
  let numPos_l := addc tot_l (ofNat (2 ^ 259 * q) 17) 0
  let numNeg_l := addc (ofNat (2 ^ 516) 17) vMod_l 0
  let diff_l := subb numPos_l numNeg_l 0
  let kqr_l := (divmod (ofNat q 8) diff_l 17 9 544).1
  (lval vMod_l, lval kqr_l)

def crt4FinalVValue (y0P S0 S1 SP : Wire) (env : ProverEnvironment Host) : Vector Host 3 :=
  let r := crt4FinalVRaw
    ((y0P.eval env.toEnvironment).val % 2 ^ 256)
    (((S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
    (((S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
    ((SP.eval env.toEnvironment).val % 2 ^ 256)
  #v[((r.1 % 2 ^ 254 : ℕ) : Host), ((r.2 % 2 ^ 132 : ℕ) : Host), (((r.2 / 2 ^ 132) % 2 ^ 128 : ℕ) : Host)]

theorem crt4FinalVRaw_spec {S_int S0_int S1_int : ℤ} {vy0 vs0u vs1u vsp : ℕ}
    (hy0 : vy0 < q)
    (hSabs : |S_int| < 2 ^ 513)
    (hSbound : |S_int| ≤ 22 * (q : ℤ) * 2 ^ 254)
    (hS0abs : |S0_int| < 2 ^ 246) (hS1abs : |S1_int| < 2 ^ 246)
    (hSmodB4 : (2 ^ 264 : ℤ) ∣ (S_int - (S0_int + 2 ^ 127 * S1_int)))
    (hvs0 : (vs0u : ℤ) = S0_int + 2 ^ 246)
    (hvs1 : (vs1u : ℤ) = S1_int + 2 ^ 246)
    (hvsp_lt : vsp < scalarPrime)
    (hvsp : (vsp : Host) = (S_int : Host)) :
    let v := (((vy0 : ℤ) + S_int : ℤ) : Fq).val
    let r := crt4FinalVRaw vy0 vs0u vs1u vsp
    r.1 = v ∧
    ((r.2 : ℤ) - 2 ^ 259) * (q : ℤ) = (vy0 : ℤ) + S_int - (v : ℤ) ∧
    r.2 < 2 ^ 260 := by
  dsimp only [crt4FinalVRaw]
  have hsU := recoverSURawList_spec hSabs hS0abs hS1abs hSmodB4 hvs0 hvs1 hvsp_lt hvsp
  set sU_l := recoverSURawList vs0u vs1u vsp
  have hsU_b := hsU.1
  have hsU_len := hsU.2.1
  have hsU_v := hsU.2.2
  have hq_val : lval (ofNat q 8) = q := lval_ofNat_of_lt q_lt_base8
  have hy0_8 : vy0 < base ^ 8 := lt_trans hy0 q_lt_base8
  have htot_b := bounded_addc _ _ 0 (bounded_ofNat vy0 8) hsU_b base_pos
  have htot_v : (lval (addc (ofNat vy0 8) sU_l 0) : ℤ) = (vy0 : ℤ) + S_int + 2 ^ 516 := by
    rw [lval_addc, lval_ofNat_of_lt hy0_8, Nat.add_zero]
    push_cast; linarith
  have htot_lt544 : lval (addc (ofNat vy0 8) sU_l 0) < 2 ^ 544 := by
    have hq254 : (q : ℤ) < 2 ^ 254 := by decide
    have h1 : (2 ^ 254 : ℤ) + 2 ^ 513 + 2 ^ 516 < 2 ^ 544 := by
      have a1 : (2 ^ 254 : ℤ) < 2 ^ 516 := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 254 < 516)
      have a2 : (2 ^ 513 : ℤ) < 2 ^ 516 := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 513 < 516)
      have a3 : (2 ^ 518 : ℤ) < 2 ^ 544 := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 518 < 544)
      have a4 : (4 : ℤ) * 2 ^ 516 = 2 ^ 518 := by
        have : (4 : ℤ) = 2 ^ 2 := by norm_num
        rw [this, ← pow_add]
      omega
    rw [abs_lt] at hSabs
    have : (lval (addc (ofNat vy0 8) sU_l 0) : ℤ) < 2 ^ 544 := by omega
    exact_mod_cast this
  have hdm_tot := divmod_spec (ofNat q 8) _ 544 17 9 (bounded_ofNat _ _) htot_b
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega) htot_lt544
    (pow2_le_base_pow 544 17 (by norm_num))
  set totMod_l := (divmod (ofNat q 8) (addc (ofNat vy0 8) sU_l 0) 17 9 544).2
  have htotMod_v : lval totMod_l = lval (addc (ofNat vy0 8) sU_l 0) % q := by rw [hdm_tot.2.2.2.2.2, hq_val]
  have htotPlus_b := bounded_addc _ _ 0 hdm_tot.2.1 (bounded_ofNat q 8) base_pos
  have htotPlus_v : lval (addc totMod_l (ofNat q 8) 0) = lval totMod_l + q := by
    rw [lval_addc, hq_val, Nat.add_zero]
  have hsh_lt : shiftS516ModQ < q := by unfold shiftS516ModQ; decide
  have hsh_8 : shiftS516ModQ < base ^ 8 := lt_trans hsh_lt q_lt_base8
  have hlen_sh : (ofNat shiftS516ModQ 8).length ≤ (addc totMod_l (ofNat q 8) 0).length := by
    rw [length_addc, hdm_tot.2.2.2.1, length_ofNat, length_ofNat]; omega
  have hvRaw := lval_subb_of_le htotPlus_b (bounded_ofNat shiftS516ModQ 8) hlen_sh
    (by rw [htotPlus_v, lval_ofNat_of_lt hsh_8]; omega)
  have hvRaw_v : lval (subb (addc totMod_l (ofNat q 8) 0) (ofNat shiftS516ModQ 8) 0) =
      lval totMod_l + q - shiftS516ModQ := by rw [hvRaw.2, htotPlus_v, lval_ofNat_of_lt hsh_8]
  have hvRaw_lt : lval (subb (addc totMod_l (ofNat q 8) 0) (ofNat shiftS516ModQ 8) 0) < 2 ^ 288 := by
    rw [hvRaw_v, htotMod_v]
    have : lval (addc (ofNat vy0 8) sU_l 0) % q < q := Nat.mod_lt _ (by decide)
    have h2q : 2 * q < 2 ^ 288 := by
      have hq254 : q < 2 ^ 254 := by decide
      have : 2 * 2 ^ 254 < 2 ^ 288 := by
        rw [← pow_succ']
        exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      omega
    omega
  have hdm_v := divmod_spec (ofNat q 8) _ 288 9 9 (bounded_ofNat _ _) hvRaw.1
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega) hvRaw_lt
    (pow2_le_base_pow 288 9 (by norm_num))
  set vMod_l := (divmod (ofNat q 8) _ 9 9 288).2
  have hvMod_v : lval vMod_l = (lval totMod_l + q - shiftS516ModQ) % q := by
    rw [hdm_v.2.2.2.2.2, hvRaw_v, hq_val]
  have hvMod_lt : lval vMod_l < q := by rw [hvMod_v]; exact Nat.mod_lt _ (by decide)
  have hvMod_eq : lval vMod_l = (((vy0 : ℤ) + S_int : ℤ) : Fq).val := by
    have hfq : (lval vMod_l : Fq) = ((vy0 : ℤ) + S_int : ℤ) := by
      rw [hvMod_v, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
        htotMod_v, ZMod.natCast_mod]
      have h1 : (lval (addc (ofNat vy0 8) sU_l 0) : Fq) = ((vy0 : ℤ) + S_int + 2 ^ 516 : ℤ) := by
        have := congrArg (fun z : ℤ => (z : Fq)) htot_v
        simpa using this
      have h2 : (shiftS516ModQ : Fq) = (2 ^ 516 : Fq) := by
        rw [← shiftS516ModQ_spec, ZMod.natCast_mod]; push_cast; rfl
      rw [h1, h2]; push_cast; ring
    have := congrArg ZMod.val hfq
    rwa [ZMod.val_natCast_of_lt hvMod_lt] at this
  -- Now prove kqr
  have h259q_lt : 2 ^ 259 * q < base ^ 17 := by
    have h1 : 2 ^ 259 * q < 2 ^ 259 * 2 ^ 254 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
    rw [← pow_add] at h1
    exact lt_trans h1 (pow2_lt_base_pow 513 17 (by norm_num))
  have h516_lt : 2 ^ 516 < base ^ 17 := pow2_lt_base_pow 516 17 (by norm_num)
  have hpos_b := bounded_addc _ _ 0 htot_b (bounded_ofNat (2 ^ 259 * q) 17) base_pos
  have hpos_v : (lval (addc (addc (ofNat vy0 8) sU_l 0) (ofNat (2 ^ 259 * q) 17) 0) : ℤ) =
      (vy0 : ℤ) + S_int + 2 ^ 516 + 2 ^ 259 * (q : ℤ) := by
    rw [lval_addc, lval_ofNat_of_lt h259q_lt, Nat.add_zero]
    push_cast; linarith
  have hneg_b := bounded_addc _ _ 0 (bounded_ofNat (2 ^ 516) 17) hdm_v.2.1 base_pos
  have hneg_v : (lval (addc (ofNat (2 ^ 516) 17) vMod_l 0) : ℤ) = 2 ^ 516 + (lval vMod_l : ℤ) := by
    rw [lval_addc, lval_ofNat_of_lt h516_lt, Nat.add_zero]
    push_cast; ring
  have hlen_pn : (addc (ofNat (2 ^ 516) 17) vMod_l 0).length ≤
      (addc (addc (ofNat vy0 8) sU_l 0) (ofNat (2 ^ 259 * q) 17) 0).length := by
    rw [length_addc, length_addc, length_addc, hsU_len, hdm_v.2.2.2.1, length_ofNat, length_ofNat, length_ofNat]
    omega
  have h259_bound : |((vy0 : ℤ) + S_int - (lval vMod_l : ℤ))| < 2 ^ 259 * (q : ℤ) := by
    have hq_pos : (0 : ℤ) < q := by decide
    have h32 : (32 : ℤ) * (2 ^ 254 : ℤ) = (2 ^ 259 : ℤ) := by
      have : (32 : ℤ) = 2 ^ 5 := by norm_num
      rw [this, ← pow_add]
    have hpos : (1 : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast Nat.one_lt_pow (by norm_num) (by norm_num : 1 < 2)
    have h22 : 22 * (2 ^ 254 : ℤ) + 1 < 2 ^ 259 := by rw [← h32]; linarith
    have hmul : (22 * (2 ^ 254 : ℤ) + 1) * (q : ℤ) < 2 ^ 259 * (q : ℤ) :=
      mul_lt_mul_of_pos_right h22 hq_pos
    have hmul' : 22 * (q : ℤ) * 2 ^ 254 + (q : ℤ) < 2 ^ 259 * (q : ℤ) := by
      have : (22 * (2 ^ 254 : ℤ) + 1) * (q : ℤ) = 22 * (q : ℤ) * 2 ^ 254 + (q : ℤ) := by ring
      rwa [this] at hmul
    rw [abs_le] at hSbound
    rw [abs_lt]
    have hy0_z : (vy0 : ℤ) < q := by exact_mod_cast hy0
    have hv_z : (lval vMod_l : ℤ) < q := by exact_mod_cast hvMod_lt
    have hv_nn : (0 : ℤ) ≤ lval vMod_l := Int.natCast_nonneg _
    have hy0_nn : (0 : ℤ) ≤ vy0 := Int.natCast_nonneg _
    have haux : ∀ (y s v Q M B : ℤ), -M ≤ s → s ≤ M → M + Q < B → 0 ≤ y → y < Q → 0 ≤ v → v < Q →
        -B < y + s - v ∧ y + s - v < B := by intros; constructor <;> linarith
    exact haux vy0 S_int (lval vMod_l) q (22 * (q : ℤ) * 2 ^ 254) (2 ^ 259 * (q : ℤ))
      hSbound.1 hSbound.2 hmul' hy0_nn hy0_z hv_nn hv_z
  have hle_pn : lval (addc (ofNat (2 ^ 516) 17) vMod_l 0) ≤
      lval (addc (addc (ofNat vy0 8) sU_l 0) (ofNat (2 ^ 259 * q) 17) 0) := by
    rw [abs_lt] at h259_bound
    have : (lval (addc (ofNat (2 ^ 516) 17) vMod_l 0) : ℤ) ≤
        (lval (addc (addc (ofNat vy0 8) sU_l 0) (ofNat (2 ^ 259 * q) 17) 0) : ℤ) := by linarith
    exact_mod_cast this
  set diff_l := subb (addc (addc (ofNat vy0 8) sU_l 0) (ofNat (2 ^ 259 * q) 17) 0) (addc (ofNat (2 ^ 516) 17) vMod_l 0) 0
  have hdiff := lval_subb_of_le hpos_b hneg_b hlen_pn hle_pn
  have hdiff_v : (lval diff_l : ℤ) = (vy0 : ℤ) + S_int - (lval vMod_l : ℤ) + 2 ^ 259 * (q : ℤ) := by
    rw [hdiff.2]
    have := Nat.cast_sub (R := ℤ) hle_pn
    linarith
  have hdiff_lt544 : lval diff_l < 2 ^ 544 := by
    rw [abs_lt] at h259_bound
    have h1 : 2 * (2 ^ 259 * (q : ℤ)) < 2 ^ 544 := by
      have hq254 : (q : ℤ) < 2 ^ 254 := by decide
      have hpow : 2 * (2 ^ 259 * (2 ^ 254 : ℤ)) = 2 ^ 514 := by rw [← pow_add, ← pow_succ']
      have h514 : (2 ^ 514 : ℤ) < 2 ^ 544 := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 514 < 544)
      have hmul : 2 * (2 ^ 259 * (q : ℤ)) < 2 * (2 ^ 259 * (2 ^ 254 : ℤ)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hq254 (by positivity)) (by norm_num)
      exact lt_trans hmul (by rw [hpow]; exact h514)
    have : (lval diff_l : ℤ) < 2 ^ 544 := by
      have haux : ∀ (d e B C : ℤ), d = e + B → e < B → 2 * B < C → d < C := by intros; linarith
      exact haux _ _ _ _ hdiff_v h259_bound.2 h1
    exact_mod_cast this
  have hdm_k := divmod_spec (ofNat q 8) diff_l 544 17 9 (bounded_ofNat _ _) hdiff.1
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; norm_num) hdiff_lt544
    (pow2_le_base_pow 544 17 (by norm_num))
  have hk_v : lval (divmod (ofNat q 8) diff_l 17 9 544).1 = lval diff_l / q := by
    rw [hdm_k.2.2.2.2.1, hq_val]
  have hdvd : (q : ℤ) ∣ (lval diff_l : ℤ) := by
    rw [hdiff_v]
    have h0 : (((vy0 : ℤ) + S_int - (lval vMod_l : ℤ) + 2 ^ 259 * (q : ℤ) : ℤ) : Fq) = 0 := by
      rw [hvMod_eq]
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self]
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hdvd_nat : q ∣ lval diff_l := Int.ofNat_dvd.mp hdvd
  refine ⟨hvMod_eq, ?_, ?_⟩
  · rw [hk_v, ← hvMod_eq]
    have hmul : (lval diff_l / q) * q = lval diff_l := Nat.div_mul_cancel hdvd_nat
    have hmul_z : ((lval diff_l / q : ℕ) : ℤ) * (q : ℤ) = (lval diff_l : ℤ) := by
      exact_mod_cast hmul
    have haux : ∀ (a b c d : ℤ), a * b = c → c = d + 2 ^ 259 * b → (a - 2 ^ 259) * b = d := by
      intros; linarith
    exact haux _ _ _ _ hmul_z hdiff_v
  · rw [hk_v, Nat.div_lt_iff_lt_mul (by decide)]
    rw [abs_lt] at h259_bound
    have h260 : (2 ^ 260 : ℤ) * (q : ℤ) = 2 * (2 ^ 259 * (q : ℤ)) := by
      rw [show (260 : ℕ) = 259 + 1 from rfl, pow_succ']; ring
    have : (lval diff_l : ℤ) < (2 ^ 260 : ℤ) * (q : ℤ) := by
      have haux : ∀ (d e B C : ℤ), d = e + B → C = 2 * B → e < B → d < C := by intros; linarith
      exact haux _ _ _ _ hdiff_v h260 h259_bound.2
    exact_mod_cast this

theorem computesV_crt4FinalVProgram (y0P S0 S1 SP : Wire) :
    ComputesV #[] (crt4FinalVProgram y0P S0 S1 SP) (crt4FinalVValue y0P S0 S1 SP) := by
  refine Computes.bind (computesBig_recoverSUProgram S0 S1 SP) ?_
  intro S1' sU _ hsU
  refine Computes.bind (computesBig_addP _ _ _ (evalsBig_readBitsAt_F y0P 0 256) hsU
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S2 tot _ htot
  refine Computes.bind (computesPair_divmodP (constDigits q 8) tot 17 9 544 (evalsBig_constDigits q 8) htot) ?_
  intro S3 totMod h3_pre htotMod
  refine Computes.bind (computesBig_addP _ _ _ htotMod.2 (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S4 totPlus h4_pre htotPlus
  refine Computes.bind (computesBigU_subP _ _ _ htotPlus (evalsBig_constDigits shiftS516ModQ 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S5 vRaw h5_pre hvRaw
  refine Computes.bind (computesPair_divmodP (constDigits q 8) vRaw.1 9 9 288
    (evalsBig_constDigits q 8) hvRaw.1) ?_
  intro S6 vMod h6_pre hvMod
  have htot6 := htot.mono (h3_pre.trans (h4_pre.trans (h5_pre.trans h6_pre)))
  refine Computes.bind (computesBig_addP _ _ _ htot6 (evalsBig_constDigits (2 ^ 259 * q) 17)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S7 numPos h7_pre hnumPos
  refine Computes.bind (computesBig_addP _ _ _ (evalsBig_constDigits (2 ^ 516) 17) (hvMod.2.mono h7_pre)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S8 numNeg h8_pre hnumNeg
  refine Computes.bind (computesBigU_subP _ _ _ (hnumPos.mono h8_pre) hnumNeg
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S9 diff h9_pre hdiff
  refine Computes.bind (computesPair_divmodP (constDigits q 8) diff.1 17 9 544
    (evalsBig_constDigits q 8) hdiff.1) ?_
  intro S10 kqr h10_pre hkqr
  have hvMod10 := hvMod.2.mono (h7_pre.trans (h8_pre.trans (h9_pre.trans h10_pre)))
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hnc : numChunks (0 + 256) = 8 := rfl
  rcases hi3 with rfl | rfl | rfl
  · refine (evalsF_limbF hvMod10 0 254).congr fun env => ?_
    dsimp only [crt4FinalVValue, crt4FinalVRaw, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero]
    simp only [pow_zero, Nat.div_one, Nat.mul_one, Nat.zero_add, hnc]
  · refine (evalsF_limbF hkqr.1 0 132).congr fun env => ?_
    dsimp only [crt4FinalVValue, crt4FinalVRaw, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_succ, List.getElem_cons_zero]
    simp only [pow_zero, Nat.div_one, Nat.mul_one, Nat.zero_add, hnc]
  · refine (evalsF_limbF hkqr.1 132 128).congr fun env => ?_
    dsimp only [crt4FinalVValue, crt4FinalVRaw, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_succ, List.getElem_cons_zero]
    simp only [pow_zero, Nat.mul_one, Nat.zero_add, hnc]

def crt4FinalVIR (y0P S0 S1 SP : Wire) : Witgen.WitgenIR Host 3 :=
  sealIR (crt4FinalVProgram y0P S0 S1 SP)
theorem crt4FinalVIR_eq (y0P S0 S1 SP : Wire) :
    crt4FinalVIR y0P S0 S1 SP = (crt4FinalVProgram y0P S0 S1 SP).toIR := sealIR_eq _
theorem isIR_crt4FinalVIR (y0P S0 S1 SP : Wire) :
    Challenge.WitgenIR.IsIR (crt4FinalVIR y0P S0 S1 SP) := isIR_sealIR _

theorem eval_crt4FinalVIR (y0P S0 S1 SP : Wire) (env : ProverEnvironment Host) :
    (crt4FinalVIR y0P S0 S1 SP).eval env = crt4FinalVValue y0P S0 S1 SP env :=
  eval_ir_of_eq_toIR (crt4FinalVIR_eq y0P S0 S1 SP) (computesV_crt4FinalVProgram y0P S0 S1 SP) env

attribute [irreducible] crt4FinalVRaw

theorem eval_crt4FinalVIR_congr (y0P S0 S1 SP : Wire) {env env' : ProverEnvironment Host}
    (h1 : y0P.eval env.toEnvironment = y0P.eval env'.toEnvironment)
    (h2 : S0.eval env.toEnvironment = S0.eval env'.toEnvironment)
    (h3 : S1.eval env.toEnvironment = S1.eval env'.toEnvironment)
    (h4 : SP.eval env.toEnvironment = SP.eval env'.toEnvironment) :
    (crt4FinalVIR y0P S0 S1 SP).eval env = (crt4FinalVIR y0P S0 S1 SP).eval env' := by
  rw [eval_crt4FinalVIR, eval_crt4FinalVIR]
  unfold crt4FinalVValue
  have hr : crt4FinalVRaw ((y0P.eval env.toEnvironment).val % 2 ^ 256)
      (((S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
      (((S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
      ((SP.eval env.toEnvironment).val % 2 ^ 256) =
      crt4FinalVRaw ((y0P.eval env'.toEnvironment).val % 2 ^ 256)
      (((S0 + constWire (2 ^ 246)).eval env'.toEnvironment).val % 2 ^ 256)
      (((S1 + constWire (2 ^ 246)).eval env'.toEnvironment).val % 2 ^ 256)
      ((SP.eval env'.toEnvironment).val % 2 ^ 256) := by
    simp only [Expression.eval, constWire]; rw [h1, h2, h3, h4]
  exact congrArg (fun p => #v[((p.1 % 2 ^ 254 : ℕ) : Host), ((p.2 % 2 ^ 132 : ℕ) : Host), ((p.2 / 2 ^ 132 % 2 ^ 128 : ℕ) : Host)]) hr

attribute [irreducible] crt4FinalVProgram crt4FinalVIR


/-! ### Unsigned CRT recovery of `x` (`< q`) from 8 signed `WideX` limbs (`|v i| < 2^72`) -/

def corrWideXNat : ℕ :=
  788365271771299940965117443092600586269156837984923252051434483330674091106

theorem corrWideX_lt_q : corrWideXNat < q := by norm_num [corrWideXNat, q]

theorem corrWideX_spec :
    (corrWideXNat + (∑ i : Fin 8, 2 ^ 72 * 2 ^ (33 * i.val))) % q = 0 := by
  rw [Fin.sum_univ_eight]
  norm_num [corrWideXNat, q]

def recoverWideXProgram (x : Fin 8 → Wire) : M Host (List (U64Expr Host)) := do
  let d0 := readBitsAt (x 0 + constWire (2 ^ 72)) 0 96
  let d1 := readBitsAt (x 1 + constWire (2 ^ 72)) 0 96
  let d2 := readBitsAt (x 2 + constWire (2 ^ 72)) 0 96
  let d3 := readBitsAt (x 3 + constWire (2 ^ 72)) 0 96
  let d4 := readBitsAt (x 4 + constWire (2 ^ 72)) 0 96
  let d5 := readBitsAt (x 5 + constWire (2 ^ 72)) 0 96
  let d6 := readBitsAt (x 6 + constWire (2 ^ 72)) 0 96
  let d7 := readBitsAt (x 7 + constWire (2 ^ 72)) 0 96
  let s1 ← mulP d1 (constDigits (2 ^ 33) 2)
  let s2 ← mulP d2 (constDigits (2 ^ 66) 3)
  let s3 ← mulP d3 (constDigits (2 ^ 99) 4)
  let s4 ← mulP d4 (constDigits (2 ^ 132) 5)
  let s5 ← mulP d5 (constDigits (2 ^ 165) 6)
  let s6 ← mulP d6 (constDigits (2 ^ 198) 7)
  let s7 ← mulP d7 (constDigits (2 ^ 231) 8)
  let a1 ← addP d0 s1 (uc 0)
  let a2 ← addP a1 s2 (uc 0)
  let a3 ← addP a2 s3 (uc 0)
  let a4 ← addP a3 s4 (uc 0)
  let a5 ← addP a4 s5 (uc 0)
  let a6 ← addP a5 s6 (uc 0)
  let a7 ← addP a6 s7 (uc 0)
  let tot ← addP a7 (constDigits corrWideXNat 8) (uc 0)
  let dm ← divmodP (constDigits q 8) tot 11 9 352
  Pure.pure dm.2

def recoverWideXRawList (vs : Fin 8 → ℕ) : List ℕ :=
  let d0 := ofNat (vs 0) 3
  let s1 := WitgenNat.mul (ofNat (vs 1) 3) (ofNat (2 ^ 33) 2)
  let s2 := WitgenNat.mul (ofNat (vs 2) 3) (ofNat (2 ^ 66) 3)
  let s3 := WitgenNat.mul (ofNat (vs 3) 3) (ofNat (2 ^ 99) 4)
  let s4 := WitgenNat.mul (ofNat (vs 4) 3) (ofNat (2 ^ 132) 5)
  let s5 := WitgenNat.mul (ofNat (vs 5) 3) (ofNat (2 ^ 165) 6)
  let s6 := WitgenNat.mul (ofNat (vs 6) 3) (ofNat (2 ^ 198) 7)
  let s7 := WitgenNat.mul (ofNat (vs 7) 3) (ofNat (2 ^ 231) 8)
  let a1 := addc d0 s1 0
  let a2 := addc a1 s2 0
  let a3 := addc a2 s3 0
  let a4 := addc a3 s4 0
  let a5 := addc a4 s5 0
  let a6 := addc a5 s6 0
  let a7 := addc a6 s7 0
  let tot := addc a7 (ofNat corrWideXNat 8) 0
  (divmod (ofNat q 8) tot 11 9 352).2

theorem computesBig_recoverWideXProgram {S : _} (x : Fin 8 → Wire) :
    ComputesBig S (recoverWideXProgram x) (fun env =>
      recoverWideXRawList (fun i => ((x i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96)) := by
  unfold recoverWideXProgram
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_readBitsAt_F (x 1 + constWire (2 ^ 72)) 0 96)
    (evalsBig_constDigits (2 ^ 33) 2)) ?_; intro S1 s1 h1 hs1
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_readBitsAt_F (x 2 + constWire (2 ^ 72)) 0 96)
    (evalsBig_constDigits (2 ^ 66) 3)) ?_; intro S2 s2 h2 hs2
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_readBitsAt_F (x 3 + constWire (2 ^ 72)) 0 96)
    (evalsBig_constDigits (2 ^ 99) 4)) ?_; intro S3 s3 h3 hs3
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_readBitsAt_F (x 4 + constWire (2 ^ 72)) 0 96)
    (evalsBig_constDigits (2 ^ 132) 5)) ?_; intro S4 s4 h4 hs4
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_readBitsAt_F (x 5 + constWire (2 ^ 72)) 0 96)
    (evalsBig_constDigits (2 ^ 165) 6)) ?_; intro S5 s5 h5 hs5
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_readBitsAt_F (x 6 + constWire (2 ^ 72)) 0 96)
    (evalsBig_constDigits (2 ^ 198) 7)) ?_; intro S6 s6 h6 hs6
  refine Computes.bind (computesBig_mulP _ _ (evalsBig_readBitsAt_F (x 7 + constWire (2 ^ 72)) 0 96)
    (evalsBig_constDigits (2 ^ 231) 8)) ?_; intro S7 s7 h7 hs7
  refine Computes.bind (computesBig_addP _ _ _ (evalsBig_readBitsAt_F (x 0 + constWire (2 ^ 72)) 0 96)
    (hs1.mono (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S8 a1 h8 ha1
  refine Computes.bind (computesBig_addP _ _ _ ha1
    (hs2.mono (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S9 a2 h9 ha2
  refine Computes.bind (computesBig_addP _ _ _ ha2
    (hs3.mono (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9)))))) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S10 a3 h10 ha3
  refine Computes.bind (computesBig_addP _ _ _ ha3
    (hs4.mono (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans h10)))))) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S11 a4 h11 ha4
  refine Computes.bind (computesBig_addP _ _ _ ha4
    (hs5.mono (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans h11)))))) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S12 a5 h12 ha5
  refine Computes.bind (computesBig_addP _ _ _ ha5
    (hs6.mono (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans h12)))))) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S13 a6 h13 ha6
  refine Computes.bind (computesBig_addP _ _ _ ha6
    (hs7.mono (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans h13)))))) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S14 a7 h14 ha7
  refine Computes.bind (computesBig_addP _ _ _ ha7 (evalsBig_constDigits corrWideXNat 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S15 tot h15 htot
  refine Computes.bind (computesPair_divmodP (constDigits q 8) tot 11 9 352 (evalsBig_constDigits q 8) htot) ?_
  intro S16 dm h16 hdm
  refine Computes.pure (hdm.2.congr fun env => ?_)
  dsimp only [recoverWideXRawList]
  have hnc : numChunks (0 + 96) = 3 := rfl
  simp only [pow_zero, Nat.div_one, Nat.mul_one, Nat.zero_add, hnc]

set_option maxRecDepth 4096 in
theorem recoverWideXRawList_spec {v : Fin 8 → ℤ} {vs : Fin 8 → ℕ} {X : Fq}
    (hv_b : ∀ i, |v i| < 2 ^ 72)
    (hvs : ∀ i, (vs i : ℤ) = v i + 2 ^ 72)
    (hX : ((∑ i : Fin 8, (2 ^ (33 * i.val) : ℤ) * v i : ℤ) : Fq) = X) :
    Bounded (recoverWideXRawList vs) ∧
    (recoverWideXRawList vs).length = 9 ∧
    lval (recoverWideXRawList vs) < q ∧
    ((lval (recoverWideXRawList vs) : ℕ) : Fq) = X := by
  dsimp only [recoverWideXRawList]
  have hvs_lt : ∀ i, vs i < 2 ^ 73 := fun i => by
    have hb := abs_lt.mp (hv_b i); have hs := hvs i; omega
  have hvs_b3 : ∀ i, vs i < base ^ 3 := fun i =>
    lt_trans (hvs_lt i) (pow2_lt_base_pow 73 3 (by norm_num))
  have hc_lt : corrWideXNat < base ^ 8 :=
    lt_trans corrWideX_lt_q (lt_trans (by norm_num [q]) (pow2_lt_base_pow 254 8 (by norm_num)))
  have hpow_b : ∀ (k m : ℕ), k < 32 * m → 2 ^ k < base ^ m := fun k m h => pow2_lt_base_pow k m h
  have h1_b := bounded_mul _ _ (bounded_ofNat (vs 1) 3) (bounded_ofNat (2 ^ 33) 2)
  have h2_b := bounded_mul _ _ (bounded_ofNat (vs 2) 3) (bounded_ofNat (2 ^ 66) 3)
  have h3_b := bounded_mul _ _ (bounded_ofNat (vs 3) 3) (bounded_ofNat (2 ^ 99) 4)
  have h4_b := bounded_mul _ _ (bounded_ofNat (vs 4) 3) (bounded_ofNat (2 ^ 132) 5)
  have h5_b := bounded_mul _ _ (bounded_ofNat (vs 5) 3) (bounded_ofNat (2 ^ 165) 6)
  have h6_b := bounded_mul _ _ (bounded_ofNat (vs 6) 3) (bounded_ofNat (2 ^ 198) 7)
  have h7_b := bounded_mul _ _ (bounded_ofNat (vs 7) 3) (bounded_ofNat (2 ^ 231) 8)
  have ha1_b := bounded_addc _ _ 0 (bounded_ofNat (vs 0) 3) h1_b base_pos
  have ha2_b := bounded_addc _ _ 0 ha1_b h2_b base_pos
  have ha3_b := bounded_addc _ _ 0 ha2_b h3_b base_pos
  have ha4_b := bounded_addc _ _ 0 ha3_b h4_b base_pos
  have ha5_b := bounded_addc _ _ 0 ha4_b h5_b base_pos
  have ha6_b := bounded_addc _ _ 0 ha5_b h6_b base_pos
  have ha7_b := bounded_addc _ _ 0 ha6_b h7_b base_pos
  have htot_b := bounded_addc _ _ 0 ha7_b (bounded_ofNat corrWideXNat 8) base_pos
  have h0_v : lval (ofNat (vs 0) 3) = vs 0 := lval_ofNat_of_lt (hvs_b3 0)
  have h1_v : lval (WitgenNat.mul (ofNat (vs 1) 3) (ofNat (2 ^ 33) 2)) = vs 1 * 2 ^ 33 := by
    rw [lval_mul, lval_ofNat_of_lt (hvs_b3 1), lval_ofNat_of_lt (hpow_b 33 2 (by norm_num))]
  have h2_v : lval (WitgenNat.mul (ofNat (vs 2) 3) (ofNat (2 ^ 66) 3)) = vs 2 * 2 ^ 66 := by
    rw [lval_mul, lval_ofNat_of_lt (hvs_b3 2), lval_ofNat_of_lt (hpow_b 66 3 (by norm_num))]
  have h3_v : lval (WitgenNat.mul (ofNat (vs 3) 3) (ofNat (2 ^ 99) 4)) = vs 3 * 2 ^ 99 := by
    rw [lval_mul, lval_ofNat_of_lt (hvs_b3 3), lval_ofNat_of_lt (hpow_b 99 4 (by norm_num))]
  have h4_v : lval (WitgenNat.mul (ofNat (vs 4) 3) (ofNat (2 ^ 132) 5)) = vs 4 * 2 ^ 132 := by
    rw [lval_mul, lval_ofNat_of_lt (hvs_b3 4), lval_ofNat_of_lt (hpow_b 132 5 (by norm_num))]
  have h5_v : lval (WitgenNat.mul (ofNat (vs 5) 3) (ofNat (2 ^ 165) 6)) = vs 5 * 2 ^ 165 := by
    rw [lval_mul, lval_ofNat_of_lt (hvs_b3 5), lval_ofNat_of_lt (hpow_b 165 6 (by norm_num))]
  have h6_v : lval (WitgenNat.mul (ofNat (vs 6) 3) (ofNat (2 ^ 198) 7)) = vs 6 * 2 ^ 198 := by
    rw [lval_mul, lval_ofNat_of_lt (hvs_b3 6), lval_ofNat_of_lt (hpow_b 198 7 (by norm_num))]
  have h7_v : lval (WitgenNat.mul (ofNat (vs 7) 3) (ofNat (2 ^ 231) 8)) = vs 7 * 2 ^ 231 := by
    rw [lval_mul, lval_ofNat_of_lt (hvs_b3 7), lval_ofNat_of_lt (hpow_b 231 8 (by norm_num))]
  have htot_val : lval (addc (addc (addc (addc (addc (addc (addc (addc (ofNat (vs 0) 3)
      (WitgenNat.mul (ofNat (vs 1) 3) (ofNat (2 ^ 33) 2)) 0)
      (WitgenNat.mul (ofNat (vs 2) 3) (ofNat (2 ^ 66) 3)) 0)
      (WitgenNat.mul (ofNat (vs 3) 3) (ofNat (2 ^ 99) 4)) 0)
      (WitgenNat.mul (ofNat (vs 4) 3) (ofNat (2 ^ 132) 5)) 0)
      (WitgenNat.mul (ofNat (vs 5) 3) (ofNat (2 ^ 165) 6)) 0)
      (WitgenNat.mul (ofNat (vs 6) 3) (ofNat (2 ^ 198) 7)) 0)
      (WitgenNat.mul (ofNat (vs 7) 3) (ofNat (2 ^ 231) 8)) 0)
      (ofNat corrWideXNat 8) 0) =
      (∑ i : Fin 8, vs i * 2 ^ (33 * i.val)) + corrWideXNat := by
    rw [lval_addc, lval_addc, lval_addc, lval_addc, lval_addc, lval_addc, lval_addc, lval_addc,
        h0_v, h1_v, h2_v, h3_v, h4_v, h5_v, h6_v, h7_v, lval_ofNat_of_lt hc_lt,
        Fin.sum_univ_eight]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
  have htot_lt : (∑ i : Fin 8, vs i * 2 ^ (33 * i.val)) + corrWideXNat < 2 ^ 352 := by
    have h0 := hvs_lt 0; have h1 := hvs_lt 1; have h2 := hvs_lt 2; have h3 := hvs_lt 3
    have h4 := hvs_lt 4; have h5 := hvs_lt 5; have h6 := hvs_lt 6; have h7 := hvs_lt 7
    have hc : corrWideXNat < 2 ^ 254 := lt_trans corrWideX_lt_q (by norm_num [q])
    rw [Fin.sum_univ_eight]; norm_num; omega
  have hq_val : lval (ofNat q 8) = q := lval_ofNat_of_lt q_lt_base8
  have hdm := divmod_spec (ofNat q 8) _ 352 11 9 (bounded_ofNat _ _) htot_b
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; norm_num)
    (by rw [htot_val]; exact htot_lt)
    (pow2_le_base_pow 352 11 (by norm_num))
  refine ⟨hdm.2.1, hdm.2.2.2.1, ?_, ?_⟩
  · rw [hdm.2.2.2.2.2, hq_val]; exact Nat.mod_lt _ (by norm_num [q])
  · rw [hdm.2.2.2.2.2, hq_val, htot_val]
    have hmod : ((((∑ i : Fin 8, vs i * 2 ^ (33 * i.val)) + corrWideXNat) % q : ℕ) : Fq) =
        (((∑ i : Fin 8, vs i * 2 ^ (33 * i.val)) + corrWideXNat : ℕ) : Fq) := ZMod.natCast_mod _ _
    rw [hmod]
    have hz : (((∑ i : Fin 8, vs i * 2 ^ (33 * i.val)) + corrWideXNat : ℕ) : ℤ) =
        (∑ i : Fin 8, (2 ^ (33 * i.val) : ℤ) * v i) +
        ((corrWideXNat + ∑ i : Fin 8, 2 ^ 72 * 2 ^ (33 * i.val) : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hterm : ∀ i : Fin 8, (vs i : ℤ) * 2 ^ (33 * i.val) =
          (2 ^ (33 * i.val) : ℤ) * v i + 2 ^ 72 * 2 ^ (33 * i.val) := by
        intro i; rw [hvs i]; ring
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]; ring
    have hq0 : (((corrWideXNat + ∑ i : Fin 8, 2 ^ 72 * 2 ^ (33 * i.val) : ℕ) : ℤ) : Fq) = 0 := by
      rw [Int.cast_natCast, ← ZMod.natCast_mod, corrWideX_spec, Nat.cast_zero]
    have hcast := congrArg (fun z : ℤ => (z : Fq)) hz
    rw [Int.cast_natCast, Int.cast_add, hX, hq0, add_zero] at hcast
    exact hcast

/-! ### 5. `crt4SlopeIR`: `[lam, k1_lo, k1_hi]` for `lam*(xQ - xPrev) + s*(S + y0) - yQ = k1*q` -/

def slopeNumRawP (sign : Bool) (y0D yQUD sModD : List (U64Expr Host)) : M Host (List (U64Expr Host)) :=
  if sign then do
    let a1 ← addP yQUD (constDigits (2 * q) 9) (uc 0)
    let a2 ← addP y0D sModD (uc 0)
    let d1 ← subP a1 a2 (uc 0)
    Pure.pure d1.1
  else do
    let a1 ← addP yQUD y0D (uc 0)
    addP a1 sModD (uc 0)

def slopeDiffP (sign : Bool) (lamXQ lamXP sU y0D yQUD : List (U64Expr Host)) :
    M Host (List (U64Expr Host) × U64Expr Host) :=
  if sign then do
    let p1 ← addP lamXQ sU (uc 0)
    let p2 ← addP p1 y0D (uc 0)
    let pos ← addP p2 (constDigits (2 ^ 259 * q + q) 17) (uc 0)
    let n1 ← addP lamXP yQUD (uc 0)
    let neg ← addP n1 (constDigits (2 ^ 516) 17) (uc 0)
    subP pos neg (uc 0)
  else do
    let pos ← addP lamXQ (constDigits (2 ^ 516 + 2 ^ 259 * q + q) 32) (uc 0)
    let n1 ← addP lamXP sU (uc 0)
    let n2 ← addP n1 y0D (uc 0)
    let neg ← addP n2 yQUD (uc 0)
    subP pos neg (uc 0)

def crt4SlopeProgram (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire) : M Host (VExpr Host 1) := do
  let xPrevD ← recoverWideXProgram xPrev
  let sU ← recoverSUProgram S0 S1 SP
  let xQD := readBitsAt xQ 0 256
  let y0D := readBitsAt y0P 0 256
  let yQUD := readBitsAt (yQP + constWire q) 0 256
  let sMod1 ← divmodP (constDigits q 8) sU 17 9 544
  let sModPlus ← addP sMod1.2 (constDigits q 8) (uc 0)
  let sModSub ← subP sModPlus (constDigits shiftS516ModQ 8) (uc 0)
  let sMod ← divmodP (constDigits q 8) sModSub.1 9 9 288
  let numRaw ← slopeNumRawP sign y0D yQUD sMod.2
  let numMod ← divmodP (constDigits q 8) numRaw 10 9 320
  let denPlus ← addP xQD (constDigits (2 * q) 9) (uc 0)
  let denSub ← subP denPlus (resizeDigits xPrevD 8) (uc 0)
  let denMod ← divmodP (constDigits q 8) denSub.1 10 9 320
  let numL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits numMod.2 8))
  let denL8 ← MontIR.bindL8 (MontIR.L8.ofList (resizeDigits denMod.2 8))
  let lamo ← MontIR.quotientP numL8 denL8
  let lamD := lamo.toList
  Pure.pure (.lit #v[limbF lamD 0 254])

def crt4SlopeRaw (sign : Bool) (vxP vxQ vy0 vyQU vs0u vs1u vsp : ℕ) : ℕ × ℕ :=
  let sU_l := recoverSURawList vs0u vs1u vsp
  let sMod1_l := (divmod (ofNat q 8) sU_l 17 9 544).2
  let sMod_l := (divmod (ofNat q 8) (subb (addc sMod1_l (ofNat q 8) 0) (ofNat shiftS516ModQ 8) 0) 9 9 288).2
  let numRaw_l := if sign then
    subb (addc (ofNat vyQU 8) (ofNat (2 * q) 9) 0) (addc (ofNat vy0 8) sMod_l 0) 0
  else
    addc (addc (ofNat vyQU 8) (ofNat vy0 8) 0) sMod_l 0
  let numMod_l := (divmod (ofNat q 8) numRaw_l 10 9 320).2
  let denMod_l := (divmod (ofNat q 8) (subb (addc (ofNat vxQ 8) (ofNat (2 * q) 9) 0) (ofNat vxP 8) 0) 10 9 320).2
  let lamo := MontFermat.quotientLimbs
    (MontIR.limbsOfDigits (ofNat (lval numMod_l) 8))
    (MontIR.limbsOfDigits (ofNat (lval denMod_l) 8))
  let lam_l := MontIR.digitsOfLimbs lamo
  let lamXQ_l := WitgenNat.mul lam_l (ofNat vxQ 8)
  let lamXP_l := WitgenNat.mul lam_l (ofNat vxP 8)
  let diff_l := if sign then
    subb (addc (addc (addc lamXQ_l sU_l 0) (ofNat vy0 8) 0) (ofNat (2 ^ 259 * q + q) 17) 0)
      (addc (addc lamXP_l (ofNat vyQU 8) 0) (ofNat (2 ^ 516) 17) 0) 0
  else
    subb (addc lamXQ_l (ofNat (2 ^ 516 + 2 ^ 259 * q + q) 32) 0)
      (addc (addc (addc lamXP_l sU_l 0) (ofNat vy0 8) 0) (ofNat vyQU 8) 0) 0
  let kqr_l := (divmod (ofNat q 8) diff_l 17 9 544).1
  (lval lam_l, lval kqr_l)

def crt4SlopeValue (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire) (env : ProverEnvironment Host) : Vector Host 3 :=
  let r := crt4SlopeRaw sign
    (WitgenNat.lval (recoverWideXRawList (fun i => ((xPrev i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96)))
    ((xQ.eval env.toEnvironment).val % 2 ^ 256)
    ((y0P.eval env.toEnvironment).val % 2 ^ 256)
    (((yQP + constWire q).eval env.toEnvironment).val % 2 ^ 256)
    (((S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
    (((S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
    ((SP.eval env.toEnvironment).val % 2 ^ 256)
  #v[((r.1 % 2 ^ 254 : ℕ) : Host), ((r.2 % 2 ^ 132 : ℕ) : Host), (((r.2 / 2 ^ 132) % 2 ^ 128 : ℕ) : Host)]

set_option maxHeartbeats 400000 in
theorem crt4SlopeRaw_spec {sign : Bool} {S_int S0_int S1_int yQ_int : ℤ} {vxP vxQ vy0 vyQU vs0u vs1u vsp : ℕ}
    (hxP : vxP < 2 ^ 254) (hxQ : vxQ < 2 ^ 254) (hy0 : vy0 < q)
    (hyQ_abs : |yQ_int| < q) (hvyQU : (vyQU : ℤ) = yQ_int + q)
    (hSabs : |S_int| < 2 ^ 513)
    (hSbound : |S_int| ≤ 21 * (q : ℤ) * 2 ^ 254)
    (hS0abs : |S0_int| < 2 ^ 246) (hS1abs : |S1_int| < 2 ^ 246)
    (hSmodB4 : (2 ^ 264 : ℤ) ∣ (S_int - (S0_int + 2 ^ 127 * S1_int)))
    (hvs0 : (vs0u : ℤ) = S0_int + 2 ^ 246)
    (hvs1 : (vs1u : ℤ) = S1_int + 2 ^ 246)
    (hvsp_lt : vsp < scalarPrime)
    (hvsp : (vsp : Host) = (S_int : Host))
    (hden_ne : ((vxQ : Fq) - (vxP : Fq)) ≠ 0) :
    let s : ℤ := if sign then 1 else -1
    let lam := (((yQ_int - s * ((vy0 : ℤ) + S_int) : ℤ) : Fq) * ((vxQ : Fq) - (vxP : Fq))⁻¹).val
    let r := crt4SlopeRaw sign vxP vxQ vy0 vyQU vs0u vs1u vsp
    r.1 = lam ∧
    ((r.2 : ℤ) - 2 ^ 259) * (q : ℤ) = (lam : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + s * ((vy0 : ℤ) + S_int) - yQ_int ∧
    r.2 < 2 ^ 260 := by
  dsimp only [crt4SlopeRaw]
  have hsU := recoverSURawList_spec hSabs hS0abs hS1abs hSmodB4 hvs0 hvs1 hvsp_lt hvsp
  set sU_l := recoverSURawList vs0u vs1u vsp
  have hsU_b := hsU.1
  have hsU_len := hsU.2.1
  have hsU_v := hsU.2.2
  have hq_val : lval (ofNat q 8) = q := lval_ofNat_of_lt q_lt_base8
  have h2q_9 : 2 * q < base ^ 9 := by
    have : 2 * q < 2 ^ 255 := by decide
    exact lt_trans this (pow2_lt_base_pow 255 9 (by norm_num))
  have hxP_8 : vxP < base ^ 8 := lt_trans hxP (pow2_lt_base_pow 254 8 (by norm_num))
  have hxQ_8 : vxQ < base ^ 8 := lt_trans hxQ (pow2_lt_base_pow 254 8 (by norm_num))
  have hy0_8 : vy0 < base ^ 8 := lt_trans hy0 q_lt_base8
  have hvyQU_lt2q : vyQU < 2 * q := by rw [abs_lt] at hyQ_abs; omega
  have hyQU_8 : vyQU < base ^ 8 := by
    have : 2 * q < 2 ^ 255 := by decide
    exact lt_trans (lt_trans hvyQU_lt2q this) (pow2_lt_base_pow 255 8 (by norm_num))
  have hsU_lt544 : lval sU_l < 2 ^ 544 := by
    rw [abs_lt] at hSabs
    have h1 : (2 ^ 513 : ℤ) + 2 ^ 516 < 2 ^ 544 := by
      have a1 : (2 ^ 513 : ℤ) < 2 ^ 516 := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 513 < 516)
      have a2 : (2 ^ 517 : ℤ) < 2 ^ 544 := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 517 < 544)
      have a3 : (2 ^ 516 : ℤ) + 2 ^ 516 = 2 ^ 517 := by rw [pow_succ]; omega
      omega
    have : (lval sU_l : ℤ) < 2 ^ 544 := by omega
    exact_mod_cast this
  have hdm_s1 := divmod_spec (ofNat q 8) sU_l 544 17 9 (bounded_ofNat _ _) hsU_b
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega) hsU_lt544 (pow2_le_base_pow 544 17 (by norm_num))
  set sMod1_l := (divmod (ofNat q 8) sU_l 17 9 544).2
  have hsMod1_v : lval sMod1_l = lval sU_l % q := by rw [hdm_s1.2.2.2.2.2, hq_val]
  have hsh_lt : shiftS516ModQ < q := by unfold shiftS516ModQ; decide
  have hsh_8 : shiftS516ModQ < base ^ 8 := lt_trans hsh_lt q_lt_base8
  have hsModPlus_b := bounded_addc _ _ 0 hdm_s1.2.1 (bounded_ofNat q 8) base_pos
  have hsModPlus_v : lval (addc sMod1_l (ofNat q 8) 0) = lval sMod1_l + q := by rw [lval_addc, hq_val, Nat.add_zero]
  have hsModSub := lval_subb_of_le hsModPlus_b (bounded_ofNat shiftS516ModQ 8)
    (by rw [length_addc, hdm_s1.2.2.2.1, length_ofNat, length_ofNat]; omega)
    (by rw [hsModPlus_v, lval_ofNat_of_lt hsh_8]; omega)
  have hsModSub_lt : lval (subb (addc sMod1_l (ofNat q 8) 0) (ofNat shiftS516ModQ 8) 0) < 2 ^ 288 := by
    rw [hsModSub.2, hsModPlus_v, lval_ofNat_of_lt hsh_8, hsMod1_v]
    have : lval sU_l % q < q := Nat.mod_lt _ (by decide)
    have h2q : 2 * q < 2 ^ 288 := lt_trans (by decide : 2 * q < 2 ^ 255) (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    omega
  have hdm_s := divmod_spec (ofNat q 8) _ 288 9 9 (bounded_ofNat _ _) hsModSub.1
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega) hsModSub_lt (pow2_le_base_pow 288 9 (by norm_num))
  set sMod_l := (divmod (ofNat q 8) _ 9 9 288).2
  have hsMod_v : lval sMod_l = (lval sMod1_l + q - shiftS516ModQ) % q := by
    rw [hdm_s.2.2.2.2.2, hsModSub.2, hsModPlus_v, lval_ofNat_of_lt hsh_8, hq_val]
  have hsMod_lt : lval sMod_l < q := by rw [hsMod_v]; exact Nat.mod_lt _ (by decide)
  have hsMod_fq : (lval sMod_l : Fq) = (S_int : Fq) := by
    rw [hsMod_v, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
      hsMod1_v, ZMod.natCast_mod]
    have h1 : (lval sU_l : Fq) = (S_int + 2 ^ 516 : ℤ) := by
      have := congrArg (fun z : ℤ => (z : Fq)) hsU_v; simpa using this
    have h2 : (shiftS516ModQ : Fq) = (2 ^ 516 : Fq) := by
      rw [← shiftS516ModQ_spec, ZMod.natCast_mod]; push_cast; rfl
    rw [h1, h2]; push_cast; ring
  -- numRaw_l spec (both sign cases)
  set numRaw_l := if sign then
    subb (addc (ofNat vyQU 8) (ofNat (2 * q) 9) 0) (addc (ofNat vy0 8) sMod_l 0) 0
  else
    addc (addc (ofNat vyQU 8) (ofNat vy0 8) 0) sMod_l 0
  have hnumRaw : Bounded numRaw_l ∧ lval numRaw_l < 2 ^ 320 ∧
      (lval numRaw_l : Fq) = ((yQ_int - (if sign then (1 : ℤ) else -1) * ((vy0 : ℤ) + S_int) : ℤ) : Fq) := by
    have h4q : 4 * q < 2 ^ 320 := lt_trans (by decide : 4 * q < 2 ^ 256) (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    have hyQU_fq : (vyQU : Fq) = (yQ_int : Fq) := by
      have := congrArg (fun z : ℤ => (z : Fq)) hvyQU
      rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero] at this
      exact this
    cases sign
    · simp only [numRaw_l, Bool.false_eq_true, ↓reduceIte]
      have hb := bounded_addc _ _ 0 (bounded_addc _ _ 0 (bounded_ofNat vyQU 8) (bounded_ofNat vy0 8) base_pos) hdm_s.2.1 base_pos
      have hv : lval (addc (addc (ofNat vyQU 8) (ofNat vy0 8) 0) sMod_l 0) = vyQU + vy0 + lval sMod_l := by
        rw [lval_addc, lval_addc, lval_ofNat_of_lt hyQU_8, lval_ofNat_of_lt hy0_8, Nat.add_zero, Nat.add_zero]
      refine ⟨hb, by rw [hv]; omega, ?_⟩
      rw [hv]; push_cast [hyQU_fq, hsMod_fq]; ring
    · simp only [numRaw_l, ↓reduceIte]
      have ha1_b := bounded_addc _ _ 0 (bounded_ofNat vyQU 8) (bounded_ofNat (2 * q) 9) base_pos
      have ha1_v : lval (addc (ofNat vyQU 8) (ofNat (2 * q) 9) 0) = vyQU + 2 * q := by
        rw [lval_addc, lval_ofNat_of_lt hyQU_8, lval_ofNat_of_lt h2q_9, Nat.add_zero]
      have ha2_b := bounded_addc _ _ 0 (bounded_ofNat vy0 8) hdm_s.2.1 base_pos
      have ha2_v : lval (addc (ofNat vy0 8) sMod_l 0) = vy0 + lval sMod_l := by
        rw [lval_addc, lval_ofNat_of_lt hy0_8, Nat.add_zero]
      have hlen_a : (addc (ofNat vy0 8) sMod_l 0).length ≤ (addc (ofNat vyQU 8) (ofNat (2 * q) 9) 0).length := by
        rw [length_addc, length_addc, hdm_s.2.2.2.1, length_ofNat, length_ofNat, length_ofNat]
      have hle_a : vy0 + lval sMod_l ≤ vyQU + 2 * q := by omega
      have hsub := lval_subb_of_le ha1_b ha2_b hlen_a (by rw [ha1_v, ha2_v]; exact hle_a)
      refine ⟨hsub.1, by rw [hsub.2, ha1_v, ha2_v]; omega, ?_⟩
      rw [hsub.2, ha1_v, ha2_v, Nat.cast_sub hle_a, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, mul_zero, add_zero, hyQU_fq, hsMod_fq]
      push_cast; ring
  have hdm_num := divmod_spec (ofNat q 8) numRaw_l 320 10 9 (bounded_ofNat _ _) hnumRaw.1
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega) hnumRaw.2.1 (pow2_le_base_pow 320 10 (by norm_num))
  -- denMod_l spec
  have hd1_b := bounded_addc _ _ 0 (bounded_ofNat vxQ 8) (bounded_ofNat (2 * q) 9) base_pos
  have hd1_v : lval (addc (ofNat vxQ 8) (ofNat (2 * q) 9) 0) = vxQ + 2 * q := by
    rw [lval_addc, lval_ofNat_of_lt hxQ_8, lval_ofNat_of_lt h2q_9, Nat.add_zero]
  have hle_d : vxP ≤ vxQ + 2 * q := by
    have : 2 ^ 254 ≤ 2 * q := by decide
    omega
  have hdSub := lval_subb_of_le hd1_b (bounded_ofNat vxP 8)
    (by rw [length_addc, length_ofNat, length_ofNat, length_ofNat]; omega)
    (by rw [hd1_v, lval_ofNat_of_lt hxP_8]; exact hle_d)
  have hdSub_lt : lval (subb (addc (ofNat vxQ 8) (ofNat (2 * q) 9) 0) (ofNat vxP 8) 0) < 2 ^ 320 := by
    rw [hdSub.2, hd1_v, lval_ofNat_of_lt hxP_8]
    have : 2 ^ 254 + 2 * q < 2 ^ 320 := lt_trans (by decide : 2 ^ 254 + 2 * q < 2 ^ 256) (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
    omega
  have hdm_den := divmod_spec (ofNat q 8) _ 320 10 9 (bounded_ofNat _ _) hdSub.1
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; omega) hdSub_lt (pow2_le_base_pow 320 10 (by norm_num))
  -- quotientLimbs
  have hnm_lt : lval (divmod (ofNat q 8) numRaw_l 10 9 320).2 < base ^ 8 := by
    rw [hdm_num.2.2.2.2.2, hq_val]; exact lt_trans (Nat.mod_lt _ (by decide)) q_lt_base8
  have hdn_lt : lval (divmod (ofNat q 8) (subb (addc (ofNat vxQ 8) (ofNat (2 * q) 9) 0) (ofNat vxP 8) 0) 10 9 320).2 < base ^ 8 := by
    rw [hdm_den.2.2.2.2.2, hq_val]; exact lt_trans (Nat.mod_lt _ (by decide)) q_lt_base8
  have hnm_rs := ofNat_8_spec hnm_lt
  have hdn_rs := ofNat_8_spec hdn_lt
  have hnm_read := MontIR.limbsOfDigits_spec hnm_rs.1 hnm_rs.2.1
  have hdn_read := MontIR.limbsOfDigits_spec hdn_rs.1 hdn_rs.2.1
  have hqspec := MontFermat.quotientLimbs_spec
    (MontIR.limbsOfDigits (ofNat (lval (divmod (ofNat q 8) numRaw_l 10 9 320).2) 8))
    (MontIR.limbsOfDigits (ofNat (lval (divmod (ofNat q 8) (subb (addc (ofNat vxQ 8) (ofNat (2 * q) 9) 0) (ofNat vxP 8) 0) 10 9 320).2) 8))
    hnm_read.1 hdn_read.1
  set lam_l := MontIR.digitsOfLimbs (MontFermat.quotientLimbs _ _)
  have hlam_b : Bounded lam_l := bounded_digitsOfLimbs hqspec.1
  have hlam_len : lam_l.length = 8 := rfl
  have hlam_ne : lam_l ≠ [] := by intro h; rw [h] at hlam_len; simp at hlam_len
  have hden_fq : (lval (subb (addc (ofNat vxQ 8) (ofNat (2 * q) 9) 0) (ofNat vxP 8) 0) : Fq) = (vxQ : Fq) - (vxP : Fq) := by
    rw [hdSub.2, hd1_v, lval_ofNat_of_lt hxP_8, Nat.cast_sub hle_d, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, add_zero]
  have hlam_v : lval lam_l =
      (((yQ_int - (if sign then (1 : ℤ) else -1) * ((vy0 : ℤ) + S_int) : ℤ) : Fq) * ((vxQ : Fq) - (vxP : Fq))⁻¹).val := by
    rw [MontIR.lval_digitsOfLimbs, hqspec.2, hnm_read.2, hnm_rs.2.2, hdn_read.2, hdn_rs.2.2,
      hdm_num.2.2.2.2.2, hdm_den.2.2.2.2.2, hq_val, ZMod.natCast_mod, ZMod.natCast_mod,
      hnumRaw.2.2, hden_fq]
  have hlam_lt : lval lam_l < q := by rw [hlam_v]; exact ZMod.val_lt _
  -- Now prove diff_l and k1!
  have hlamXQ_b := bounded_mul _ _ hlam_b (bounded_ofNat vxQ 8)
  have hlamXQ_v : lval (WitgenNat.mul lam_l (ofNat vxQ 8)) = lval lam_l * vxQ := by
    rw [lval_mul, lval_ofNat_of_lt hxQ_8]
  have hlamXP_b := bounded_mul _ _ hlam_b (bounded_ofNat vxP 8)
  have hlamXP_v : lval (WitgenNat.mul lam_l (ofNat vxP 8)) = lval lam_l * vxP := by
    rw [lval_mul, lval_ofNat_of_lt hxP_8]
  set s : ℤ := if sign then 1 else -1
  set E_int : ℤ := (lval lam_l : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + s * ((vy0 : ℤ) + S_int) - yQ_int
  have hE_bound : |E_int| < 2 ^ 259 * (q : ℤ) := by
    have hq_pos : (0 : ℤ) < q := by decide
    have hl_lt : (lval lam_l : ℤ) < q := by exact_mod_cast hlam_lt
    have hl_nn : (0 : ℤ) ≤ lval lam_l := Int.natCast_nonneg _
    have hxd : |(vxQ : ℤ) - (vxP : ℤ)| < 2 ^ 254 := by rw [abs_lt]; omega
    have hmul_abs : |(lval lam_l : ℤ) * ((vxQ : ℤ) - (vxP : ℤ))| < (q : ℤ) * 2 ^ 254 := by
      rw [abs_mul, abs_of_nonneg hl_nn]
      have h1 : (lval lam_l : ℤ) * |(vxQ : ℤ) - (vxP : ℤ)| ≤ (lval lam_l : ℤ) * 2 ^ 254 :=
        mul_le_mul_of_nonneg_left (le_of_lt hxd) hl_nn
      have h2 : (lval lam_l : ℤ) * 2 ^ 254 < (q : ℤ) * 2 ^ 254 :=
        mul_lt_mul_of_pos_right hl_lt (by positivity)
      linarith
    have hs_abs : |s * ((vy0 : ℤ) + S_int)| ≤ (q : ℤ) + 21 * (q : ℤ) * 2 ^ 254 := by
      have hs1 : |s| = 1 := by cases sign <;> simp [s]
      rw [abs_mul, hs1, one_mul]
      rw [abs_le] at hSbound ⊢
      constructor <;> omega
    have h259_ok : (q : ℤ) * 2 ^ 254 + ((q : ℤ) + 21 * (q : ℤ) * 2 ^ 254) + (q : ℤ) < 2 ^ 259 * (q : ℤ) := by
      have : (22 * (2 ^ 254 : ℤ) + 2) < 2 ^ 259 := by
        have h32 : (32 : ℤ) * 2 ^ 254 = 2 ^ 259 := by
          have : (32 : ℤ) = 2 ^ 5 := by norm_num
          rw [this, ← pow_add]
        have hpos : (2 : ℤ) < 2 ^ 254 := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 1 < 254)
        rw [← h32]; linarith
      have hmul := mul_lt_mul_of_pos_right this (by decide : (0 : ℤ) < q)
      have heq : (22 * (2 ^ 254 : ℤ) + 2) * (q : ℤ) = (q : ℤ) * 2 ^ 254 + ((q : ℤ) + 21 * (q : ℤ) * 2 ^ 254) + (q : ℤ) := by ring
      rwa [heq] at hmul
    rw [abs_lt] at hmul_abs hyQ_abs ⊢
    rw [abs_le] at hs_abs
    dsimp only [E_int]
    have haux : ∀ (a b c M1 M2 Q B : ℤ), M1 + M2 + Q < B → -M1 < a → a < M1 → -M2 ≤ b → b ≤ M2 → -Q < c → c < Q →
        -B < a + b - c ∧ a + b - c < B := by intros; constructor <;> linarith
    exact haux _ _ _ _ _ _ _ h259_ok hmul_abs.1 hmul_abs.2 hs_abs.1 hs_abs.2 hyQ_abs.1 hyQ_abs.2
  have hc1_17 : 2 ^ 259 * q + q < base ^ 17 := by
    have h1 : 2 ^ 259 * q + q < 2 ^ 260 * 2 ^ 254 := by
      have hq254 : q < 2 ^ 254 := by decide
      have : 2 ^ 259 * q + q = (2 ^ 259 + 1) * q := by ring
      rw [this]
      have h259_lt : 2 ^ 259 + 1 < 2 ^ 260 := by
        have h1 : 1 < 2 ^ 259 := Nat.one_lt_pow (by norm_num) (by norm_num : 1 < 2)
        have h2 : 2 ^ 259 + 2 ^ 259 = 2 ^ 260 := by rw [← two_mul, ← pow_succ']
        exact lt_of_lt_of_le (Nat.add_lt_add_left h1 _) (le_of_eq h2)
      exact Nat.mul_lt_mul_of_lt_of_lt h259_lt hq254
    rw [← pow_add] at h1
    exact lt_trans h1 (pow2_lt_base_pow 514 17 (by norm_num))
  have hc2_32 : 2 ^ 516 + 2 ^ 259 * q + q < base ^ 32 := by
    have h1 : 2 ^ 516 + (2 ^ 259 * q + q) < 2 ^ 517 := by
      have h2 : 2 ^ 259 * q + q < 2 ^ 516 := by
        have hq254 : q < 2 ^ 254 := by decide
        have h259_lt : 2 ^ 259 + 1 < 2 ^ 260 := by
          have h1 : 1 < 2 ^ 259 := Nat.one_lt_pow (by norm_num) (by norm_num : 1 < 2)
          have h2 : 2 ^ 259 + 2 ^ 259 = 2 ^ 260 := by rw [← two_mul, ← pow_succ']
          exact lt_of_lt_of_le (Nat.add_lt_add_left h1 _) (le_of_eq h2)
        have : (2 ^ 259 + 1) * q < 2 ^ 260 * 2 ^ 254 := Nat.mul_lt_mul_of_lt_of_lt h259_lt hq254
        rw [← pow_add] at this
        have h514 : 2 ^ 514 < 2 ^ 516 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
        have heq : 2 ^ 259 * q + q = (2 ^ 259 + 1) * q := by ring
        rw [heq]; exact lt_trans this h514
      have h517 : 2 ^ 516 + 2 ^ 516 = 2 ^ 517 := by rw [← two_mul, ← pow_succ']
      exact lt_of_lt_of_le (Nat.add_lt_add_left h2 _) (le_of_eq h517)
    rw [Nat.add_assoc]; exact lt_trans h1 (pow2_lt_base_pow 517 32 (by norm_num))
  have h516_17 : 2 ^ 516 < base ^ 17 := pow2_lt_base_pow 516 17 (by norm_num)
  set diff_l := if sign then
    subb (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat (2 ^ 259 * q + q) 17) 0)
      (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) (ofNat vyQU 8) 0) (ofNat (2 ^ 516) 17) 0) 0
  else
    subb (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) (ofNat (2 ^ 516 + 2 ^ 259 * q + q) 32) 0)
      (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat vyQU 8) 0) 0
  have hdiff_spec : Bounded diff_l ∧ (lval diff_l : ℤ) = E_int + 2 ^ 259 * (q : ℤ) := by
    rw [abs_lt] at hE_bound
    cases sign
    · dsimp only [diff_l, Bool.false_eq_true, ↓reduceIte]
      have hp_b := bounded_addc _ _ 0 hlamXQ_b (bounded_ofNat (2 ^ 516 + 2 ^ 259 * q + q) 32) base_pos
      have hp_v : (lval (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) (ofNat (2 ^ 516 + 2 ^ 259 * q + q) 32) 0) : ℤ) =
          (lval lam_l : ℤ) * (vxQ : ℤ) + 2 ^ 516 + 2 ^ 259 * (q : ℤ) + (q : ℤ) := by
        rw [lval_addc, hlamXQ_v, lval_ofNat_of_lt hc2_32, Nat.add_zero]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
      have hn_b := bounded_addc _ _ 0 (bounded_addc _ _ 0 (bounded_addc _ _ 0 hlamXP_b hsU_b base_pos)
        (bounded_ofNat vy0 8) base_pos) (bounded_ofNat vyQU 8) base_pos
      have hn_v : (lval (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat vyQU 8) 0) : ℤ) =
          (lval lam_l : ℤ) * (vxP : ℤ) + S_int + 2 ^ 516 + (vy0 : ℤ) + yQ_int + (q : ℤ) := by
        rw [lval_addc, lval_addc, lval_addc, hlamXP_v, lval_ofNat_of_lt hy0_8, lval_ofNat_of_lt hyQU_8,
          Nat.add_zero, Nat.add_zero, Nat.add_zero]
        simp only [Nat.cast_add, Nat.cast_mul, hsU_v, hvyQU]; ring
      have hlen : (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat vyQU 8) 0).length ≤
          (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) (ofNat (2 ^ 516 + 2 ^ 259 * q + q) 32) 0).length := by
        rw [length_addc, length_addc, length_addc, length_addc,
          length_mul_eq _ _ hlam_ne, length_mul_eq _ _ hlam_ne,
          hlam_len, hsU_len, length_ofNat, length_ofNat, length_ofNat, length_ofNat, length_ofNat]
        norm_num
      have hle : lval (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat vyQU 8) 0) ≤
          lval (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) (ofNat (2 ^ 516 + 2 ^ 259 * q + q) 32) 0) := by
        have hE_eq : E_int = (lval lam_l : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) - ((vy0 : ℤ) + S_int) - yQ_int := by
          simp only [E_int, s, Bool.false_eq_true, ↓reduceIte]; ring
        have : (lval (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat vyQU 8) 0) : ℤ) ≤
            (lval (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) (ofNat (2 ^ 516 + 2 ^ 259 * q + q) 32) 0) : ℤ) := by
          linarith
        exact_mod_cast this
      have hsub := lval_subb_of_le hp_b hn_b hlen hle
      refine ⟨hsub.1, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsub.2]
      have := Nat.cast_sub (R := ℤ) hle
      have hE_eq : E_int = (lval lam_l : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) - ((vy0 : ℤ) + S_int) - yQ_int := by
        simp only [E_int, s, Bool.false_eq_true, ↓reduceIte]; ring
      linarith
    · dsimp only [diff_l, ↓reduceIte]
      have hp_b := bounded_addc _ _ 0 (bounded_addc _ _ 0 (bounded_addc _ _ 0 hlamXQ_b hsU_b base_pos)
        (bounded_ofNat vy0 8) base_pos) (bounded_ofNat (2 ^ 259 * q + q) 17) base_pos
      have hp_v : (lval (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat (2 ^ 259 * q + q) 17) 0) : ℤ) =
          (lval lam_l : ℤ) * (vxQ : ℤ) + S_int + 2 ^ 516 + (vy0 : ℤ) + 2 ^ 259 * (q : ℤ) + (q : ℤ) := by
        rw [lval_addc, lval_addc, lval_addc, hlamXQ_v, lval_ofNat_of_lt hy0_8, lval_ofNat_of_lt hc1_17,
          Nat.add_zero, Nat.add_zero, Nat.add_zero]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsU_v]; ring
      have hn_b := bounded_addc _ _ 0 (bounded_addc _ _ 0 hlamXP_b (bounded_ofNat vyQU 8) base_pos)
        (bounded_ofNat (2 ^ 516) 17) base_pos
      have hn_v : (lval (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) (ofNat vyQU 8) 0) (ofNat (2 ^ 516) 17) 0) : ℤ) =
          (lval lam_l : ℤ) * (vxP : ℤ) + yQ_int + (q : ℤ) + 2 ^ 516 := by
        rw [lval_addc, lval_addc, hlamXP_v, lval_ofNat_of_lt hyQU_8, lval_ofNat_of_lt h516_17,
          Nat.add_zero, Nat.add_zero]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hvyQU]; ring
      have hlen : (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) (ofNat vyQU 8) 0) (ofNat (2 ^ 516) 17) 0).length ≤
          (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat (2 ^ 259 * q + q) 17) 0).length := by
        rw [length_addc, length_addc, length_addc, length_addc, length_addc,
          length_mul_eq _ _ hlam_ne, length_mul_eq _ _ hlam_ne,
          hlam_len, hsU_len, length_ofNat, length_ofNat, length_ofNat, length_ofNat, length_ofNat, length_ofNat]
        norm_num
      have hle : lval (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) (ofNat vyQU 8) 0) (ofNat (2 ^ 516) 17) 0) ≤
          lval (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat (2 ^ 259 * q + q) 17) 0) := by
        have hE_eq : E_int = (lval lam_l : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + ((vy0 : ℤ) + S_int) - yQ_int := by
          simp only [E_int, s, ↓reduceIte]; ring
        have : (lval (addc (addc (WitgenNat.mul lam_l (ofNat vxP 8)) (ofNat vyQU 8) 0) (ofNat (2 ^ 516) 17) 0) : ℤ) ≤
            (lval (addc (addc (addc (WitgenNat.mul lam_l (ofNat vxQ 8)) sU_l 0) (ofNat vy0 8) 0) (ofNat (2 ^ 259 * q + q) 17) 0) : ℤ) := by
          linarith
        exact_mod_cast this
      have hsub := lval_subb_of_le hp_b hn_b hlen hle
      refine ⟨hsub.1, ?_⟩
      simp only [↓reduceIte]
      rw [hsub.2]
      have := Nat.cast_sub (R := ℤ) hle
      have hE_eq : E_int = (lval lam_l : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + ((vy0 : ℤ) + S_int) - yQ_int := by
        simp only [E_int, s, ↓reduceIte]; ring
      linarith
  have hdiff_lt544 : lval diff_l < 2 ^ 544 := by
    rw [abs_lt] at hE_bound
    have h1 : 2 * (2 ^ 259 * (q : ℤ)) < 2 ^ 544 := by
      have hq254 : (q : ℤ) < 2 ^ 254 := by decide
      have hpow : 2 * (2 ^ 259 * (2 ^ 254 : ℤ)) = 2 ^ 514 := by rw [← pow_add, ← pow_succ']
      have h514 : (2 ^ 514 : ℤ) < 2 ^ 544 := by exact_mod_cast Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 514 < 544)
      have hmul : 2 * (2 ^ 259 * (q : ℤ)) < 2 * (2 ^ 259 * (2 ^ 254 : ℤ)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hq254 (by positivity)) (by norm_num)
      exact lt_trans hmul (by rw [hpow]; exact h514)
    have : (lval diff_l : ℤ) < 2 ^ 544 := by linarith [hdiff_spec.2]
    exact_mod_cast this
  have hdm_k := divmod_spec (ofNat q 8) diff_l 544 17 9 (bounded_ofNat _ _) hdiff_spec.1
    (by rw [hq_val]; norm_num [q]) (by rw [length_ofNat]; norm_num) hdiff_lt544 (pow2_le_base_pow 544 17 (by norm_num))
  have hk_v : lval (divmod (ofNat q 8) diff_l 17 9 544).1 = lval diff_l / q := by
    rw [hdm_k.2.2.2.2.1, hq_val]
  have hdvd : (q : ℤ) ∣ (lval diff_l : ℤ) := by
    rw [hdiff_spec.2]
    have h0 : ((E_int + 2 ^ 259 * (q : ℤ) : ℤ) : Fq) = 0 := by
      have hlam_fq : (lval lam_l : Fq) = ((yQ_int : Fq) - (s : Fq) * ((vy0 : Fq) + (S_int : Fq))) * ((vxQ : Fq) - (vxP : Fq))⁻¹ := by
        rw [hlam_v, ZMod.natCast_zmod_val]; push_cast; rfl
      rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]
      dsimp only [E_int]
      push_cast
      rw [hlam_fq]
      have hcancel : ((yQ_int : Fq) - (s : Fq) * ((vy0 : Fq) + (S_int : Fq))) * ((vxQ : Fq) - (vxP : Fq))⁻¹ *
          ((vxQ : Fq) - (vxP : Fq)) = (yQ_int : Fq) - (s : Fq) * ((vy0 : Fq) + (S_int : Fq)) :=
        inv_mul_cancel_right₀ hden_ne _
      push_cast at hcancel
      rw [hcancel]; ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have hdvd_nat : q ∣ lval diff_l := Int.ofNat_dvd.mp hdvd
  refine ⟨hlam_v, ?_, ?_⟩
  · rw [hk_v]
    have hmul : (lval diff_l / q) * q = lval diff_l := Nat.div_mul_cancel hdvd_nat
    have hmul_z : ((lval diff_l / q : ℕ) : ℤ) * (q : ℤ) = (lval diff_l : ℤ) := by exact_mod_cast hmul
    rw [← hlam_v]
    have hE_def : E_int = (lval lam_l : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + s * ((vy0 : ℤ) + S_int) - yQ_int := rfl
    have hd := hdiff_spec.2
    rw [hE_def] at hd
    set sVal := s
    set Q := (q : ℤ)
    linarith only [hmul_z, hd]
  · rw [hk_v, Nat.div_lt_iff_lt_mul (by decide)]
    rw [abs_lt] at hE_bound
    have h260 : (2 ^ 260 : ℤ) * (q : ℤ) = 2 * (2 ^ 259 * (q : ℤ)) := by
      rw [show (260 : ℕ) = 259 + 1 from rfl, pow_succ']; ring
    have : (lval diff_l : ℤ) < (2 ^ 260 : ℤ) * (q : ℤ) := by
      have hd := hdiff_spec.2
      generalize lval diff_l = dv at hd ⊢
      have haux : ∀ (d e B C : ℤ), d = e + B → C = 2 * B → e < B → d < C := by intros; linarith
      exact haux (dv : ℤ) E_int (2 ^ 259 * (q : ℤ)) ((2 ^ 260 : ℤ) * (q : ℤ)) hd h260 hE_bound.2
    exact_mod_cast this

private theorem computesBig_slopeNumRawP {S : Array (Step Host)}
    (sign : Bool) (y0D yQUD sModD : List (U64Expr Host))
    {fy0 fyQU fsMod : ProverEnvironment Host → List Nat}
    (hy0 : EvalsBig S y0D fy0) (hyQU : EvalsBig S yQUD fyQU) (hsMod : EvalsBig S sModD fsMod) :
    ComputesBig S (slopeNumRawP sign y0D yQUD sModD)
      (fun env => if sign then
        subb (addc (fyQU env) (ofNat (2 * q) 9) 0) (addc (fy0 env) (fsMod env) 0) 0
      else
        addc (addc (fyQU env) (fy0 env) 0) (fsMod env) 0) := by
  cases sign
  · unfold slopeNumRawP
    refine Computes.bind (computesBig_addP _ _ _ hyQU hy0 (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S1 a1 h1 ha1
    exact computesBig_addP _ _ _ ha1 (hsMod.mono h1) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)
  · unfold slopeNumRawP
    refine Computes.bind (computesBig_addP _ _ _ hyQU (evalsBig_constDigits (2 * q) 9)
      (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S1 a1 h1 ha1
    refine Computes.bind (computesBig_addP _ _ _ (hy0.mono h1) (hsMod.mono h1)
      (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S2 a2 h2 ha2
    refine Computes.bind (computesBigU_subP _ _ _ (ha1.mono h2) ha2
      (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
    intro S3 d1 _ hd1
    exact Computes.pure hd1.1

private theorem computesBigU_slopeDiffP {S : Array (Step Host)}
    (sign : Bool) (lamXQ lamXP sU y0D yQUD : List (U64Expr Host))
    {flamXQ flamXP fsU fy0 fyQU : ProverEnvironment Host → List Nat}
    (hlamXQ : EvalsBig S lamXQ flamXQ) (hlamXP : EvalsBig S lamXP flamXP)
    (hsU : EvalsBig S sU fsU) (hy0 : EvalsBig S y0D fy0) (hyQU : EvalsBig S yQUD fyQU) :
    ComputesBigU S (slopeDiffP sign lamXQ lamXP sU y0D yQUD)
      (fun env =>
        if sign then
          let pos := addc (addc (addc (flamXQ env) (fsU env) 0) (fy0 env) 0) (ofNat (2 ^ 259 * q + q) 17) 0
          let neg := addc (addc (flamXP env) (fyQU env) 0) (ofNat (2 ^ 516) 17) 0
          (subb pos neg 0, subbOut pos neg 0)
        else
          let pos := addc (flamXQ env) (ofNat (2 ^ 516 + 2 ^ 259 * q + q) 32) 0
          let neg := addc (addc (addc (flamXP env) (fsU env) 0) (fy0 env) 0) (fyQU env) 0
          (subb pos neg 0, subbOut pos neg 0)) := by
  cases sign
  · unfold slopeDiffP; dsimp only [Bool.false_eq_true, ↓reduceIte]
    refine Computes.bind (computesBig_addP _ _ _ hlamXQ (evalsBig_constDigits (2 ^ 516 + 2 ^ 259 * q + q) 32)
      (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S1 pos h1 hpos
    refine Computes.bind (computesBig_addP _ _ _ (hlamXP.mono h1) (hsU.mono h1)
      (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S2 n1 h2 hn1
    refine Computes.bind (computesBig_addP _ _ _ hn1 (hy0.mono (h1.trans h2))
      (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S3 n2 h3 hn2
    refine Computes.bind (computesBig_addP _ _ _ hn2 (hyQU.mono (h1.trans (h2.trans h3)))
      (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S4 neg h4 hneg
    exact computesBigU_subP _ _ _ (hpos.mono (h2.trans (h3.trans h4))) hneg
      (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)
  · unfold slopeDiffP; dsimp only [↓reduceIte]
    refine Computes.bind (computesBig_addP _ _ _ hlamXQ hsU (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S1 p1 h1 hp1
    refine Computes.bind (computesBig_addP _ _ _ hp1 (hy0.mono h1) (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S2 p2 h2 hp2
    refine Computes.bind (computesBig_addP _ _ _ hp2 (evalsBig_constDigits (2 ^ 259 * q + q) 17)
      (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S3 pos h3 hpos
    have h123 := h1.trans (h2.trans h3)
    refine Computes.bind (computesBig_addP _ _ _ (hlamXP.mono h123) (hyQU.mono h123)
      (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S4 n1 h4 hn1
    refine Computes.bind (computesBig_addP _ _ _ hn1 (evalsBig_constDigits (2 ^ 516) 17)
      (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
    intro S5 neg h5 hneg
    exact computesBigU_subP _ _ _ (hpos.mono (h4.trans h5)) hneg
      (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)

theorem computesV_crt4SlopeProgram (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire) :
    ComputesV #[] (crt4SlopeProgram sign xPrev xQ y0P yQP S0 S1 SP)
      (fun env => #v[(crt4SlopeValue sign xPrev xQ y0P yQP S0 S1 SP env)[0]]) := by
  refine Computes.bind (computesBig_recoverWideXProgram xPrev) ?_
  intro S1w xPrevD _ hxPrevD
  refine Computes.bind (computesBig_recoverSUProgram S0 S1 SP) ?_
  intro S1' sU h1s hsU
  have hxPrevD := hxPrevD.mono h1s
  refine Computes.bind (computesPair_divmodP (constDigits q 8) sU 17 9 544 (evalsBig_constDigits q 8) hsU) ?_
  intro S2 sMod1 h2_pre hsMod1
  refine Computes.bind (computesBig_addP _ _ _ hsMod1.2 (evalsBig_constDigits q 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S3 sModPlus h3_pre hsModPlus
  refine Computes.bind (computesBigU_subP _ _ _ hsModPlus (evalsBig_constDigits shiftS516ModQ 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S4 sModSub h4_pre hsModSub
  refine Computes.bind (computesPair_divmodP (constDigits q 8) sModSub.1 9 9 288
    (evalsBig_constDigits q 8) hsModSub.1) ?_
  intro S5 sMod h5_pre hsMod
  refine Computes.bind (computesBig_slopeNumRawP sign _ _ _
    (evalsBig_readBitsAt_F y0P 0 256) (evalsBig_readBitsAt_F (yQP + constWire q) 0 256) hsMod.2) ?_
  intro S6 numRaw h6_pre hnumRaw
  refine Computes.bind (computesPair_divmodP (constDigits q 8) numRaw 10 9 320 (evalsBig_constDigits q 8) hnumRaw) ?_
  intro S7 numMod h7_pre hnumMod
  refine Computes.bind (computesBig_addP _ _ _ (evalsBig_readBitsAt_F xQ 0 256) (evalsBig_constDigits (2 * q) 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => base_pos)) ?_
  intro S8 denPlus h8_pre hdenPlus
  refine Computes.bind (computesBigU_subP _ _ _ hdenPlus (evalsBig_resizeDigits (hxPrevD.mono (h2_pre.trans (h3_pre.trans (h4_pre.trans (h5_pre.trans (h6_pre.trans (h7_pre.trans h8_pre))))))) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) ?_
  intro S9 denSub h9_pre hdenSub
  refine Computes.bind (computesPair_divmodP (constDigits q 8) denSub.1 10 9 320 (evalsBig_constDigits q 8) hdenSub.1) ?_
  intro S10 denMod h10_pre hdenMod
  have hnumMod10 := hnumMod.2.mono (h8_pre.trans (h9_pre.trans h10_pre))
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits hnumMod10 8) (length_resizeDigits _ 8))) ?_
  intro S11 numL8 h11_pre hnumL8
  refine Computes.bind (MontIR.computesL8_bindL8
    (MontIR.evalsL8_ofList (evalsBig_resizeDigits (hdenMod.2.mono h11_pre) 8) (length_resizeDigits _ 8))) ?_
  intro S12 denL8 h12_pre hdenL8
  refine Computes.bind (MontIR.computesL8_quotientP (hnumL8.mono h12_pre) hdenL8) ?_
  intro S13 lamo h13_pre hlamo
  have hlamD := MontIR.evalsBig_toList hlamo (fun _ => quotientLimbs_bounded_ofNat _ _)
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hnc : numChunks (0 + 256) = 8 := rfl
  have hz : i = 0 := by omega
  subst i
  refine (evalsF_limbF hlamD 0 254).congr fun env => ?_
  dsimp only [crt4SlopeValue, crt4SlopeRaw, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero]
  simp only [pow_zero, Nat.div_one, Nat.mul_one, Nat.zero_add, hnc]

def crt4SlopeIR (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire) : Witgen.WitgenIR Host 1 :=
  sealIR (crt4SlopeProgram sign xPrev xQ y0P yQP S0 S1 SP)
theorem crt4SlopeIR_eq (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire) :
    crt4SlopeIR sign xPrev xQ y0P yQP S0 S1 SP = (crt4SlopeProgram sign xPrev xQ y0P yQP S0 S1 SP).toIR := sealIR_eq _
theorem isIR_crt4SlopeIR (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire) :
    Challenge.WitgenIR.IsIR (crt4SlopeIR sign xPrev xQ y0P yQP S0 S1 SP) := isIR_sealIR _

theorem eval_crt4SlopeIR (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire) (env : ProverEnvironment Host) :
    (crt4SlopeIR sign xPrev xQ y0P yQP S0 S1 SP).eval env =
      #v[(crt4SlopeValue sign xPrev xQ y0P yQP S0 S1 SP env)[0]] :=
  eval_ir_of_eq_toIR (crt4SlopeIR_eq sign xPrev xQ y0P yQP S0 S1 SP)
    (computesV_crt4SlopeProgram sign xPrev xQ y0P yQP S0 S1 SP) env

attribute [irreducible] crt4SlopeRaw

theorem eval_crt4SlopeIR_congr (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire)
    {env env' : ProverEnvironment Host}
    (h1 : ∀ i, (xPrev i).eval env.toEnvironment = (xPrev i).eval env'.toEnvironment)
    (h2 : xQ.eval env.toEnvironment = xQ.eval env'.toEnvironment)
    (h3 : y0P.eval env.toEnvironment = y0P.eval env'.toEnvironment)
    (h4 : yQP.eval env.toEnvironment = yQP.eval env'.toEnvironment)
    (h5 : S0.eval env.toEnvironment = S0.eval env'.toEnvironment)
    (h6 : S1.eval env.toEnvironment = S1.eval env'.toEnvironment)
    (h7 : SP.eval env.toEnvironment = SP.eval env'.toEnvironment) :
    (crt4SlopeIR sign xPrev xQ y0P yQP S0 S1 SP).eval env =
      (crt4SlopeIR sign xPrev xQ y0P yQP S0 S1 SP).eval env' := by
  rw [eval_crt4SlopeIR, eval_crt4SlopeIR]
  unfold crt4SlopeValue
  have hr : crt4SlopeRaw sign (WitgenNat.lval (recoverWideXRawList (fun i => ((xPrev i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96))) ((xQ.eval env.toEnvironment).val % 2 ^ 256)
      ((y0P.eval env.toEnvironment).val % 2 ^ 256)
      (((yQP + constWire q).eval env.toEnvironment).val % 2 ^ 256)
      (((S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
      (((S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
      ((SP.eval env.toEnvironment).val % 2 ^ 256) =
      crt4SlopeRaw sign (WitgenNat.lval (recoverWideXRawList (fun i => ((xPrev i + constWire (2 ^ 72)).eval env'.toEnvironment).val % 2 ^ 96))) ((xQ.eval env'.toEnvironment).val % 2 ^ 256)
      ((y0P.eval env'.toEnvironment).val % 2 ^ 256)
      (((yQP + constWire q).eval env'.toEnvironment).val % 2 ^ 256)
      (((S0 + constWire (2 ^ 246)).eval env'.toEnvironment).val % 2 ^ 256)
      (((S1 + constWire (2 ^ 246)).eval env'.toEnvironment).val % 2 ^ 256)
      ((SP.eval env'.toEnvironment).val % 2 ^ 256) := by
    have hfn : (fun i => ((xPrev i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96) =
        (fun i => ((xPrev i + constWire (2 ^ 72)).eval env'.toEnvironment).val % 2 ^ 96) := by
      funext i; simp only [Expression.eval, constWire, h1 i]
    rw [hfn]; simp only [Expression.eval, constWire, h2, h3, h4, h5, h6, h7]
  exact congrArg (fun (p : ℕ × ℕ) => #v[((p.1 % 2 ^ 254 : ℕ) : Host)]) hr

attribute [irreducible] crt4SlopeProgram crt4SlopeIR

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Witgen
