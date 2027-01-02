import Solution.BabyJubJubScalarMulFixedBaseBLS12381.FinalCheck
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Shadow
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Witgen
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

/-! Deferred-y Montgomery step and finalization circuits using 4-limb `(66, 66, 66, 56)` CRT
with 2-carry `2^132` verification in BLS12-381 `Fr`. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq Point OnCurve add a)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Witgen
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

set_option exponentiation.threshold 1024

/-! ### Constants & Arithmetic Helpers -/

def invB132 : ℕ := (((2 ^ 132 : ℕ) : Host)⁻¹).val

private theorem b132_ne_zero_host : ((2 ^ 132 : ℕ) : Host) ≠ 0 := by decide

private theorem invB132_mul : ((invB132 : ℕ) : Host) * ((2 ^ 132 : ℕ) : Host) = 1 := by
  unfold invB132
  rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ b132_ne_zero_host]

private theorem mul_invB132 : ((2 ^ 132 : ℕ) : Host) * ((invB132 : ℕ) : Host) = 1 := by
  rw [mul_comm, invB132_mul]

abbrev q0 : ℕ := q % 2 ^ 66
abbrev q1 : ℕ := (q / 2 ^ 66) % 2 ^ 66
abbrev q2 : ℕ := (q / 2 ^ 132) % 2 ^ 66
abbrev q3 : ℕ := q / 2 ^ 198

abbrev cX3 : ℕ := 4 * q - 168698
abbrev cX3_lo : ℕ := cX3 % 2 ^ 132
abbrev cX3_hi : ℕ := cX3 / 2 ^ 132

abbrev negX4Nat : ℕ := q - x4Nat

private theorem q_decomp : q = q0 + 2 ^ 66 * q1 + 2 ^ 132 * q2 + 2 ^ 198 * q3 := by decide
private theorem cX3_decomp : cX3 = cX3_lo + 2 ^ 132 * cX3_hi := by decide
abbrev cX3_128_lo : ℕ := cX3 % 2 ^ 128
abbrev cX3_128_hi : ℕ := cX3 / 2 ^ 128
private theorem cX3_128_decomp : (cX3 : ℤ) = (cX3_128_lo : ℤ) + 2 ^ 128 * (cX3_128_hi : ℤ) := by decide
private theorem pow20_lt_p : 2 ^ 20 < scalarPrime := by decide
private theorem pow21_lt_p : 2 ^ 21 < scalarPrime := by decide
private theorem shift259_q_mod_B4 : (2 ^ 259 * q : ℤ) % (2 ^ 264 : ℤ) = (2 ^ 127 : ℤ) * 2 ^ 132 := by decide
abbrev shift255Q_hi : ℕ := (2 ^ 255 * q / 2 ^ 132) % 2 ^ 132
private theorem shift255_q_mod_B4 : (2 ^ 255 * q : ℤ) % (2 ^ 264 : ℤ) = (shift255Q_hi : ℤ) * 2 ^ 132 := by decide

private theorem negX4Nat_lt_q : negX4Nat < q := by decide
private theorem v4Nat_lt_q : v4Nat < q := by decide
private theorem negX4Nat_cast_fq : (negX4Nat : Fq) = -x4 := by
  unfold negX4Nat x4
  have hx4 : x4Nat < q := by decide
  rw [Nat.cast_sub (le_of_lt hx4), ZMod.natCast_self, zero_sub]

theorem coset_u_ne_zero {P : Point} (hP : InCosetP4 P) : (edToMont P).u ≠ 0 := by
  have hy1 : P.y ≠ 1 := coset_y_ne_one hP
  have hx0 : P.x ≠ 0 := coset_x_ne_zero hP
  have h1my : 1 - P.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have h1py : 1 + P.y ≠ 0 := by
    intro h
    have hy : P.y = -1 := eq_neg_of_add_eq_zero_right h
    have hc := hP.1
    unfold OnCurve at hc
    rw [hy] at hc
    have hmul : (a - Specs.BabyJubJub.d) * (P.x * P.x) = 0 := by linear_combination hc
    have had : a - Specs.BabyJubJub.d ≠ 0 := by decide
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact had h1
    · exact hx0 (mul_self_eq_zero.mp h2)
  dsimp only [edToMont]
  exact div_ne_zero h1py h1my

private theorem carry_step_132 {d O c : ℤ}
    (heq : ((invB132 : ℕ) : Host) * ((d : Host) + ((2 ^ 132 * O : ℤ) : Host)) = (c : Host))
    (hbound : |d + 2 ^ 132 * O - 2 ^ 132 * c| < (scalarPrime : ℤ)) :
    d = 2 ^ 132 * (c - O) := by
  have h1 := congrArg (fun z : Host => ((2 ^ 132 : ℕ) : Host) * z) heq
  simp only [← mul_assoc, mul_invB132, one_mul] at h1
  have hz : ((d + 2 ^ 132 * O - 2 ^ 132 * c : ℤ) : Host) = 0 := by
    push_cast at h1 ⊢
    linear_combination h1
  have h0 := int_eq_zero_of_zmod_and_abs hz hbound
  omega

/-! ### Pure Integer Chunk Formulas -/

def mul4Ch0Z (a0 a1 b0 b1 : ℤ) : ℤ :=
  a0 * b0 + 2 ^ 66 * (a0 * b1 + a1 * b0)

def mul4Ch1Z (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ) : ℤ :=
  (a0 * b2 + a1 * b1 + a2 * b0) + 2 ^ 66 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)

theorem mul4_mod_B4 (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ) :
    (2 ^ 264 : ℤ) ∣
      (a0 + 2 ^ 66 * a1 + 2 ^ 132 * a2 + 2 ^ 198 * a3) *
      (b0 + 2 ^ 66 * b1 + 2 ^ 132 * b2 + 2 ^ 198 * b3) -
      (mul4Ch0Z a0 a1 b0 b1 + 2 ^ 132 * mul4Ch1Z a0 a1 a2 a3 b0 b1 b2 b3) := by
  refine ⟨a1 * b3 + a2 * b2 + a3 * b1 + 2 ^ 66 * (a2 * b3 + a3 * b2) + 2 ^ 132 * (a3 * b3), ?_⟩
  unfold mul4Ch0Z mul4Ch1Z; ring

def sqr4Ch0Z (a0 a1 : ℤ) : ℤ :=
  a0 * a0 + 2 ^ 67 * (a0 * a1)

def sqr4Ch1Z (a0 a1 a2 a3 : ℤ) : ℤ :=
  (2 * (a0 * a2) + a1 * a1) + 2 ^ 67 * (a0 * a3 + a1 * a2)

theorem sqr4_mod_B4 (a0 a1 a2 a3 : ℤ) :
    (2 ^ 264 : ℤ) ∣
      (a0 + 2 ^ 66 * a1 + 2 ^ 132 * a2 + 2 ^ 198 * a3) *
      (a0 + 2 ^ 66 * a1 + 2 ^ 132 * a2 + 2 ^ 198 * a3) -
      (sqr4Ch0Z a0 a1 + 2 ^ 132 * sqr4Ch1Z a0 a1 a2 a3) := by
  refine ⟨2 * (a1 * a3) + a2 * a2 + 2 ^ 67 * (a2 * a3) + 2 ^ 132 * (a3 * a3), ?_⟩
  unfold sqr4Ch0Z sqr4Ch1Z; ring

def constMul4Ch0 (c : ℕ) (a : Limb4) : Wire :=
  let c0 := c % 2 ^ 66
  let c1 := (c / 2 ^ 66) % 2 ^ 66
  constWire c0 * a.1 + constWire (2 ^ 66) * (constWire c1 * a.1 + constWire c0 * a.2.1)

def constMul4Ch1 (c : ℕ) (a : Limb4) : Wire :=
  let c0 := c % 2 ^ 66
  let c1 := (c / 2 ^ 66) % 2 ^ 66
  let c2 := (c / 2 ^ 132) % 2 ^ 66
  let c3 := (c / 2 ^ 198) % 2 ^ 66
  (constWire c2 * a.1 + constWire c1 * a.2.1 + constWire c0 * a.2.2.1) +
    constWire (2 ^ 66) * (constWire c3 * a.1 + constWire c2 * a.2.1 + constWire c1 * a.2.2.1 + constWire c0 * a.2.2.2)

theorem constMul4Ch0_affine (c : ℕ) {a : Limb4} (ha : Limb4Affine a) :
    Affine (constMul4Ch0 c a) := by
  unfold constMul4Ch0
  exact Affine.add (ha.1.fconst_mul _)
    ((Affine.add (ha.1.fconst_mul _) (ha.2.1.fconst_mul _)).fconst_mul _)

theorem constMul4Ch1_affine (c : ℕ) {a : Limb4} (ha : Limb4Affine a) :
    Affine (constMul4Ch1 c a) := by
  unfold constMul4Ch1
  exact Affine.add
    (Affine.add (Affine.add (ha.1.fconst_mul _) (ha.2.1.fconst_mul _)) (ha.2.2.1.fconst_mul _))
    ((Affine.add (Affine.add (Affine.add (ha.1.fconst_mul _) (ha.2.1.fconst_mul _))
      (ha.2.2.1.fconst_mul _)) (ha.2.2.2.fconst_mul _)).fconst_mul _)

theorem constMul4Ch0_reads (c : ℕ) {n : ℕ} {a : Limb4} (ha : Limb4Reads n a) :
    Access.Reads n (constMul4Ch0 c a) := by
  unfold constMul4Ch0
  exact Access.plus (Access.times (Access.constReads n _) ha.1)
    (Access.times (Access.constReads n _) (Access.plus (Access.times (Access.constReads n _) ha.1) (Access.times (Access.constReads n _) ha.2.1)))

theorem constMul4Ch1_reads (c : ℕ) {n : ℕ} {a : Limb4} (ha : Limb4Reads n a) :
    Access.Reads n (constMul4Ch1 c a) := by
  unfold constMul4Ch1
  exact Access.plus
    (Access.plus (Access.plus (Access.times (Access.constReads n _) ha.1) (Access.times (Access.constReads n _) ha.2.1))
      (Access.times (Access.constReads n _) ha.2.2.1))
    (Access.times (Access.constReads n _)
      (Access.plus (Access.plus (Access.plus (Access.times (Access.constReads n _) ha.1) (Access.times (Access.constReads n _) ha.2.1))
        (Access.times (Access.constReads n _) ha.2.2.1)) (Access.times (Access.constReads n _) ha.2.2.2)))

theorem constMul4Ch0_eval (env : Environment Host) (c : ℕ) (a : Limb4) (a0 a1 : ℤ)
    (h0 : a.1.eval env = (a0 : Host)) (h1 : a.2.1.eval env = (a1 : Host)) :
    (constMul4Ch0 c a).eval env =
      (mul4Ch0Z a0 a1 (c % 2 ^ 66 : ℕ) ((c / 2 ^ 66) % 2 ^ 66 : ℕ) : Host) := by
  unfold constMul4Ch0 mul4Ch0Z
  simp only [Expression.eval, constWire, h0, h1, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  ring

theorem constMul4Ch1_eval (env : Environment Host) (c : ℕ) (a : Limb4) (a0 a1 a2 a3 : ℤ)
    (h0 : a.1.eval env = (a0 : Host)) (h1 : a.2.1.eval env = (a1 : Host))
    (h2 : a.2.2.1.eval env = (a2 : Host)) (h3 : a.2.2.2.eval env = (a3 : Host)) :
    (constMul4Ch1 c a).eval env =
      (mul4Ch1Z a0 a1 a2 a3 (c % 2 ^ 66 : ℕ) ((c / 2 ^ 66) % 2 ^ 66 : ℕ)
        ((c / 2 ^ 132) % 2 ^ 66 : ℕ) ((c / 2 ^ 198) % 2 ^ 66 : ℕ) : Host) := by
  unfold constMul4Ch1 mul4Ch1Z
  simp only [Expression.eval, constWire, h0, h1, h2, h3, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  ring

theorem nat_decomp4_of_lt {c : ℕ} (hc : c < 2 ^ 264) :
    (c : ℤ) = (c % 2 ^ 66 : ℕ) + 2 ^ 66 * ((c / 2 ^ 66) % 2 ^ 66 : ℕ) +
      2 ^ 132 * ((c / 2 ^ 132) % 2 ^ 66 : ℕ) + 2 ^ 198 * ((c / 2 ^ 198) % 2 ^ 66 : ℕ) := by
  have hnat : c = c % 2 ^ 66 + 2 ^ 66 * ((c / 2 ^ 66) % 2 ^ 66) +
      2 ^ 132 * ((c / 2 ^ 132) % 2 ^ 66) + 2 ^ 198 * ((c / 2 ^ 198) % 2 ^ 66) := by
    have h3 : c / 2 ^ 198 < 2 ^ 66 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      exact hc
    rw [Nat.mod_eq_of_lt h3]
    omega
  exact_mod_cast hnat

/-! ### Helper Gadget 1: `mulWire` -/

def mulWire (a b : Wire) : Circuit Host Wire := do
  let m ← Circuit.witnessField (.expr (a * b))
  a * b === m
  return m

instance mulWireCost (a b : Wire) : Cost.HasCost (mulWire a b) ⟨1, 1⟩ := by
  unfold mulWire; infer_instance

instance mulWireMeta (a b : Wire) : Metadata.Facts (mulWire a b) := by
  unfold mulWire; infer_instance

theorem mulWire_checked {aff : Prop} (a b : Wire) (ha : aff → Affine a) (hb : aff → Affine b) :
    Shape.Checked aff (mulWire a b) Affine := by
  unfold mulWire
  apply Shape.Checked.bind (Shape.witnessField_checked _)
  intro m hm
  apply Shape.Checked.bind (Shape.eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (ha h) (hb h) (hm h))
  intro _ _
  exact Shape.Checked.pure _ hm

theorem mulWire_safe {n : Nat} {a b : Wire} (ha : Access.Reads n a) (hb : Access.Reads n b) :
    Access.Safe n (mulWire a b) Access.Reads := by
  unfold mulWire
  apply Access.Safe.bind (Access.exprSafe (Access.times ha hb))
  intro k _ m hm
  apply Access.Safe.bind (Access.equalitySafe _ _)
  intro k' hk' _ _
  exact Access.Safe.pure _ fun _ h => Access.readsLater hm (hk'.trans h)

theorem mulWire_sound (env : Environment Host) (a b : Wire) :
    soundJudge env (mulWire a b) (fun m => m.eval env = a.eval env * b.eval env) := by
  unfold mulWire
  apply soundJudge.bind (witnessExpr_sound env _)
  intro m _
  apply soundJudge.bind (eq_sound env _ _)
  intro _ heq
  exact soundJudge.pure m (by simpa [Expression.eval] using heq.symm)

theorem mulWire_complete (env : ProverEnvironment Host) (a b : Wire) :
    completeJudge env (mulWire a b) (fun m => m.eval env.toEnvironment = a.eval env.toEnvironment * b.eval env.toEnvironment) := by
  unfold mulWire
  apply completeJudge.bind (witnessExpr_complete env _)
  intro m hm
  apply completeJudge.bind (eq_complete env _ _ (by simpa [Expression.eval] using hm.symm))
  intro _ _
  exact completeJudge.pure m (by simpa [Expression.eval] using hm)

/-! ### Helper Gadget 2: two low chunks with six products

For radix z = 2^66 set L = a₀ + za₁ and H = a₂ + za₃ on each side.
Subtract the terms in z² before using either chunk in a carry equation.
No bound on an intermediate product is required for this field identity.
-/

def mul4Limbs (a b : Limb4) : Circuit Host (Wire × Wire) := do
  let ll ← mulWire (a.1 + constWire (2 ^ 66) * a.2.1) (b.1 + constWire (2 ^ 66) * b.2.1)
  let lh ← mulWire (a.1 + constWire (2 ^ 66) * a.2.1) (b.2.2.1 + constWire (2 ^ 66) * b.2.2.2)
  let hl ← mulWire (a.2.2.1 + constWire (2 ^ 66) * a.2.2.2) (b.1 + constWire (2 ^ 66) * b.2.1)
  let p11 ← mulWire a.2.1 b.2.1
  let p13 ← mulWire a.2.1 b.2.2.2
  let p31 ← mulWire a.2.2.2 b.2.1
  return (ll - constWire (2 ^ 132) * p11, p11 + lh + hl - constWire (2 ^ 132) * (p13 + p31))

instance mul4LimbsCost (a b : Limb4) : Cost.HasCost (mul4Limbs a b) ⟨6, 6⟩ := by
  unfold mul4Limbs; infer_instance

instance mul4LimbsMeta (a b : Limb4) : Metadata.Facts (mul4Limbs a b) := by
  unfold mul4Limbs; infer_instance

theorem mul4Limbs_checked {aff : Prop} (a b : Limb4)
    (ha : aff → Limb4Affine a) (hb : aff → Limb4Affine b) :
    Shape.Checked aff (mul4Limbs a b) H2Affine := by
  unfold mul4Limbs
  have hla := fun h : aff => Affine.add (ha h).1 ((ha h).2.1.fconst_mul (2 ^ 66))
  have hlb := fun h : aff => Affine.add (hb h).1 ((hb h).2.1.fconst_mul (2 ^ 66))
  have hha := fun h : aff => Affine.add (ha h).2.2.1 ((ha h).2.2.2.fconst_mul (2 ^ 66))
  have hhb := fun h : aff => Affine.add (hb h).2.2.1 ((hb h).2.2.2.fconst_mul (2 ^ 66))
  apply Shape.Checked.bind (mulWire_checked _ _ hla hlb)
  intro ll hll
  apply Shape.Checked.bind (mulWire_checked _ _ hla hhb)
  intro lh hlh
  apply Shape.Checked.bind (mulWire_checked _ _ hha hlb)
  intro hl hhl
  apply Shape.Checked.bind (mulWire_checked _ _ (fun h => (ha h).2.1) (fun h => (hb h).2.1))
  intro p11 h11
  apply Shape.Checked.bind (mulWire_checked _ _ (fun h => (ha h).2.1) (fun h => (hb h).2.2.2))
  intro p13 h13
  apply Shape.Checked.bind (mulWire_checked _ _ (fun h => (ha h).2.2.2) (fun h => (hb h).2.1))
  intro p31 h31
  exact Shape.Checked.pure _ fun h =>
    ⟨Affine.sub (hll h) ((h11 h).fconst_mul _),
     Affine.sub (Affine.add (Affine.add (h11 h) (hlh h)) (hhl h))
       ((Affine.add (h13 h) (h31 h)).fconst_mul _)⟩

theorem mul4Limbs_safe {n : Nat} {a b : Limb4} (ha : Limb4Reads n a) (hb : Limb4Reads n b) :
    Access.Safe n (mul4Limbs a b) H2Reads := by
  unfold mul4Limbs
  have hla := Access.plus ha.1 (Access.times (Access.constReads n (2 ^ 66)) ha.2.1)
  have hlb := Access.plus hb.1 (Access.times (Access.constReads n (2 ^ 66)) hb.2.1)
  have hha := Access.plus ha.2.2.1 (Access.times (Access.constReads n (2 ^ 66)) ha.2.2.2)
  have hhb := Access.plus hb.2.2.1 (Access.times (Access.constReads n (2 ^ 66)) hb.2.2.2)
  apply Access.Safe.bind (mulWire_safe hla hlb)
  intro k1 hk1 ll hll
  apply Access.Safe.bind (mulWire_safe (Access.readsLater hla hk1) (Access.readsLater hhb hk1))
  intro k2 hk2 lh hlh
  apply Access.Safe.bind (mulWire_safe (Access.readsLater hha (by omega : n ≤ k2))
    (Access.readsLater hlb (by omega : n ≤ k2)))
  intro k3 hk3 hl hhl
  apply Access.Safe.bind (mulWire_safe (Access.readsLater ha.2.1 (by omega : n ≤ k3))
    (Access.readsLater hb.2.1 (by omega : n ≤ k3)))
  intro k4 hk4 p11 h11
  apply Access.Safe.bind (mulWire_safe (Access.readsLater ha.2.1 (by omega : n ≤ k4))
    (Access.readsLater hb.2.2.2 (by omega : n ≤ k4)))
  intro k5 hk5 p13 h13
  apply Access.Safe.bind (mulWire_safe (Access.readsLater ha.2.2.2 (by omega : n ≤ k5))
    (Access.readsLater hb.2.1 (by omega : n ≤ k5)))
  intro k6 hk6 p31 h31
  exact Access.Safe.pure _ fun k hk =>
    ⟨Access.minus (Access.readsLater hll (by omega))
      (Access.times (Access.constReads k _) (Access.readsLater h11 (by omega))),
     Access.minus
      (Access.plus (Access.plus (Access.readsLater h11 (by omega)) (Access.readsLater hlh (by omega)))
        (Access.readsLater hhl (by omega)))
      (Access.times (Access.constReads k _)
        (Access.plus (Access.readsLater h13 (by omega)) (Access.readsLater h31 (by omega))))⟩

theorem mul4Limbs_sound (env : Environment Host) (a b : Limb4)
    (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ)
    (ha0 : a.1.eval env = (a0 : Host)) (ha1 : a.2.1.eval env = (a1 : Host))
    (ha2 : a.2.2.1.eval env = (a2 : Host)) (ha3 : a.2.2.2.eval env = (a3 : Host))
    (hb0 : b.1.eval env = (b0 : Host)) (hb1 : b.2.1.eval env = (b1 : Host))
    (hb2 : b.2.2.1.eval env = (b2 : Host)) (hb3 : b.2.2.2.eval env = (b3 : Host)) :
    soundJudge env (mul4Limbs a b) (fun ch =>
      ch.1.eval env = (mul4Ch0Z a0 a1 b0 b1 : Host) ∧
      ch.2.eval env = (mul4Ch1Z a0 a1 a2 a3 b0 b1 b2 b3 : Host)) := by
  unfold mul4Limbs
  apply soundJudge.bind (mulWire_sound env _ _); intro ll hll
  apply soundJudge.bind (mulWire_sound env _ _); intro lh hlh
  apply soundJudge.bind (mulWire_sound env _ _); intro hl hhl
  apply soundJudge.bind (mulWire_sound env _ _); intro p11 h11
  apply soundJudge.bind (mulWire_sound env _ _); intro p13 h13
  apply soundJudge.bind (mulWire_sound env _ _); intro p31 h31
  apply soundJudge.pure
  refine ⟨?_, ?_⟩
  · unfold mul4Ch0Z
    simp only [eval_sub, Expression.eval, constWire, hll, h11, ha0, ha1, hb0, hb1]
    push_cast; ring
  · unfold mul4Ch1Z
    simp only [eval_sub, Expression.eval, constWire, hlh, hhl, h11, h13, h31,
      ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    push_cast; ring

theorem mul4Limbs_complete (env : ProverEnvironment Host) (a b : Limb4)
    (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ)
    (ha0 : a.1.eval env.toEnvironment = (a0 : Host)) (ha1 : a.2.1.eval env.toEnvironment = (a1 : Host))
    (ha2 : a.2.2.1.eval env.toEnvironment = (a2 : Host)) (ha3 : a.2.2.2.eval env.toEnvironment = (a3 : Host))
    (hb0 : b.1.eval env.toEnvironment = (b0 : Host)) (hb1 : b.2.1.eval env.toEnvironment = (b1 : Host))
    (hb2 : b.2.2.1.eval env.toEnvironment = (b2 : Host)) (hb3 : b.2.2.2.eval env.toEnvironment = (b3 : Host)) :
    completeJudge env (mul4Limbs a b) (fun ch =>
      ch.1.eval env.toEnvironment = (mul4Ch0Z a0 a1 b0 b1 : Host) ∧
      ch.2.eval env.toEnvironment = (mul4Ch1Z a0 a1 a2 a3 b0 b1 b2 b3 : Host)) := by
  unfold mul4Limbs
  apply completeJudge.bind (mulWire_complete env _ _); intro ll hll
  apply completeJudge.bind (mulWire_complete env _ _); intro lh hlh
  apply completeJudge.bind (mulWire_complete env _ _); intro hl hhl
  apply completeJudge.bind (mulWire_complete env _ _); intro p11 h11
  apply completeJudge.bind (mulWire_complete env _ _); intro p13 h13
  apply completeJudge.bind (mulWire_complete env _ _); intro p31 h31
  apply completeJudge.pure
  refine ⟨?_, ?_⟩
  · unfold mul4Ch0Z
    simp only [eval_sub, Expression.eval, constWire, hll, h11, ha0, ha1, hb0, hb1]
    push_cast; ring
  · unfold mul4Ch1Z
    simp only [eval_sub, Expression.eval, constWire, hlh, hhl, h11, h13, h31,
      ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    push_cast; ring

/-! ### Helper Gadget 3: `sqr4Limbs` (6 allocs, 6 constraints) -/

def sqr4Limbs (a : Limb4) : Circuit Host (Wire × Wire) := do
  let p00 ← mulWire a.1 a.1
  let p01 ← mulWire a.1 a.2.1
  let p02 ← mulWire a.1 a.2.2.1
  let p11 ← mulWire a.2.1 a.2.1
  let p03 ← mulWire a.1 a.2.2.2
  let p12 ← mulWire a.2.1 a.2.2.1
  let ch0 := p00 + constWire (2 ^ 67) * p01
  let ch1 := (constWire 2 * p02 + p11) + constWire (2 ^ 67) * (p03 + p12)
  return (ch0, ch1)

instance sqr4LimbsCost (a : Limb4) : Cost.HasCost (sqr4Limbs a) ⟨6, 6⟩ := by
  unfold sqr4Limbs; infer_instance

instance sqr4LimbsMeta (a : Limb4) : Metadata.Facts (sqr4Limbs a) := by
  unfold sqr4Limbs; infer_instance

theorem sqr4Limbs_checked {aff : Prop} (a : Limb4) (ha : aff → Limb4Affine a) :
    Shape.Checked aff (sqr4Limbs a) H2Affine := by
  unfold sqr4Limbs
  apply Shape.Checked.bind (mulWire_checked a.1 a.1 (fun h => (ha h).1) (fun h => (ha h).1))
  intro p00 hp00
  apply Shape.Checked.bind (mulWire_checked a.1 a.2.1 (fun h => (ha h).1) (fun h => (ha h).2.1))
  intro p01 hp01
  apply Shape.Checked.bind (mulWire_checked a.1 a.2.2.1 (fun h => (ha h).1) (fun h => (ha h).2.2.1))
  intro p02 hp02
  apply Shape.Checked.bind (mulWire_checked a.2.1 a.2.1 (fun h => (ha h).2.1) (fun h => (ha h).2.1))
  intro p11 hp11
  apply Shape.Checked.bind (mulWire_checked a.1 a.2.2.2 (fun h => (ha h).1) (fun h => (ha h).2.2.2))
  intro p03 hp03
  apply Shape.Checked.bind (mulWire_checked a.2.1 a.2.2.1 (fun h => (ha h).2.1) (fun h => (ha h).2.2.1))
  intro p12 hp12
  exact Shape.Checked.pure _ fun h =>
    ⟨Affine.add (hp00 h) ((hp01 h).fconst_mul _),
     Affine.add (Affine.add ((hp02 h).fconst_mul _) (hp11 h))
       ((Affine.add (hp03 h) (hp12 h)).fconst_mul _)⟩

theorem sqr4Limbs_safe {n : Nat} {a : Limb4} (ha : Limb4Reads n a) :
    Access.Safe n (sqr4Limbs a) H2Reads := by
  unfold sqr4Limbs
  apply Access.Safe.bind (mulWire_safe ha.1 ha.1); intro k1 hk1 p00 hp00
  apply Access.Safe.bind (mulWire_safe (Access.readsLater ha.1 hk1) (Access.readsLater ha.2.1 hk1)); intro k2 hk2 p01 hp01
  apply Access.Safe.bind (mulWire_safe (Access.readsLater ha.1 (hk1.trans hk2)) (Access.readsLater ha.2.2.1 (hk1.trans hk2))); intro k3 hk3 p02 hp02
  apply Access.Safe.bind (mulWire_safe (Access.readsLater ha.2.1 (hk1.trans (hk2.trans hk3))) (Access.readsLater ha.2.1 (hk1.trans (hk2.trans hk3)))); intro k4 hk4 p11 hp11
  apply Access.Safe.bind (mulWire_safe (Access.readsLater ha.1 (hk1.trans (hk2.trans (hk3.trans hk4)))) (Access.readsLater ha.2.2.2 (hk1.trans (hk2.trans (hk3.trans hk4))))); intro k5 hk5 p03 hp03
  apply Access.Safe.bind (mulWire_safe (Access.readsLater ha.2.1 (hk1.trans (hk2.trans (hk3.trans (hk4.trans hk5))))) (Access.readsLater ha.2.2.1 (hk1.trans (hk2.trans (hk3.trans (hk4.trans hk5)))))); intro k6 hk6 p12 hp12
  exact Access.Safe.pure _ fun k hk =>
    ⟨Access.plus (Access.readsLater hp00 (by omega)) (Access.times (Access.constReads k _) (Access.readsLater hp01 (by omega))),
     Access.plus (Access.plus (Access.times (Access.constReads k _) (Access.readsLater hp02 (by omega))) (Access.readsLater hp11 (by omega)))
       (Access.times (Access.constReads k _) (Access.plus (Access.readsLater hp03 (by omega)) (Access.readsLater hp12 (by omega))))⟩

theorem sqr4Limbs_sound (env : Environment Host) (a : Limb4) (a0 a1 a2 a3 : ℤ)
    (ha0 : a.1.eval env = (a0 : Host)) (ha1 : a.2.1.eval env = (a1 : Host))
    (ha2 : a.2.2.1.eval env = (a2 : Host)) (ha3 : a.2.2.2.eval env = (a3 : Host)) :
    soundJudge env (sqr4Limbs a) (fun ch =>
      ch.1.eval env = (sqr4Ch0Z a0 a1 : Host) ∧
      ch.2.eval env = (sqr4Ch1Z a0 a1 a2 a3 : Host)) := by
  unfold sqr4Limbs
  apply soundJudge.bind (mulWire_sound env a.1 a.1); intro p00 h00
  apply soundJudge.bind (mulWire_sound env a.1 a.2.1); intro p01 h01
  apply soundJudge.bind (mulWire_sound env a.1 a.2.2.1); intro p02 h02
  apply soundJudge.bind (mulWire_sound env a.2.1 a.2.1); intro p11 h11
  apply soundJudge.bind (mulWire_sound env a.1 a.2.2.2); intro p03 h03
  apply soundJudge.bind (mulWire_sound env a.2.1 a.2.2.1); intro p12 h12
  apply soundJudge.pure
  refine ⟨?_, ?_⟩
  · unfold sqr4Ch0Z; simp only [Expression.eval, constWire, h00, h01, ha0, ha1]; push_cast; ring
  · unfold sqr4Ch1Z; simp only [Expression.eval, constWire, h02, h11, h03, h12, ha0, ha1, ha2, ha3]; push_cast; ring

theorem sqr4Limbs_complete (env : ProverEnvironment Host) (a : Limb4) (a0 a1 a2 a3 : ℤ)
    (ha0 : a.1.eval env.toEnvironment = (a0 : Host)) (ha1 : a.2.1.eval env.toEnvironment = (a1 : Host))
    (ha2 : a.2.2.1.eval env.toEnvironment = (a2 : Host)) (ha3 : a.2.2.2.eval env.toEnvironment = (a3 : Host)) :
    completeJudge env (sqr4Limbs a) (fun ch =>
      ch.1.eval env.toEnvironment = (sqr4Ch0Z a0 a1 : Host) ∧
      ch.2.eval env.toEnvironment = (sqr4Ch1Z a0 a1 a2 a3 : Host)) := by
  unfold sqr4Limbs
  apply completeJudge.bind (mulWire_complete env a.1 a.1); intro p00 h00
  apply completeJudge.bind (mulWire_complete env a.1 a.2.1); intro p01 h01
  apply completeJudge.bind (mulWire_complete env a.1 a.2.2.1); intro p02 h02
  apply completeJudge.bind (mulWire_complete env a.2.1 a.2.1); intro p11 h11
  apply completeJudge.bind (mulWire_complete env a.1 a.2.2.2); intro p03 h03
  apply completeJudge.bind (mulWire_complete env a.2.1 a.2.2.1); intro p12 h12
  apply completeJudge.pure
  refine ⟨?_, ?_⟩
  · unfold sqr4Ch0Z; simp only [Expression.eval, constWire, h00, h01, ha0, ha1]; push_cast; ring
  · unfold sqr4Ch1Z; simp only [Expression.eval, constWire, h02, h11, h03, h12, ha0, ha1, ha2, ha3]; push_cast; ring

/-! ### Helper Gadget 4: `check2Carry` (`2 * cBits` allocs, `2 * (cBits + 1)` constraints) -/

def check2Carry (cBits : ℕ) (hm : 2 ^ cBits < scalarPrime) (ch0 ch1 : Wire) : Circuit Host Unit := do
  let c0_u := constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1)))
  let _ ← compactBits cBits hm c0_u
  let c1_u := constWire invB132 * (ch1 + (c0_u - constWire (2 ^ (cBits - 1))) + constWire (2 ^ (132 + cBits - 1)))
  let _ ← compactBits cBits hm c1_u
  return ()

instance check2CarryCost (cBits : ℕ) (hm : 2 ^ cBits < scalarPrime) (ch0 ch1 : Wire) :
    Cost.HasCost (check2Carry cBits hm ch0 ch1) ⟨(cBits - 1) + (cBits - 1), (cBits - 1 + 1) + (cBits - 1 + 1)⟩ := by
  unfold check2Carry; infer_instance

instance check2CarryMeta (cBits : ℕ) (hm : 2 ^ cBits < scalarPrime) (ch0 ch1 : Wire) :
    Metadata.Facts (check2Carry cBits hm ch0 ch1) := by
  unfold check2Carry; infer_instance

theorem check2Carry_checked {aff : Prop} (cBits : ℕ) (hm : 2 ^ cBits < scalarPrime) (ch0 ch1 : Wire)
    (h0 : aff → Affine ch0) (h1 : aff → Affine ch1) :
    Shape.Checked aff (check2Carry cBits hm ch0 ch1) (fun _ => True) := by
  unfold check2Carry
  have hc0 : aff → Affine (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1)))) := fun h =>
    (Affine.add (h0 h) (Affine.const _)).fconst_mul _
  have hc1 : aff → Affine (constWire invB132 * (ch1 + (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1))) - constWire (2 ^ (cBits - 1))) + constWire (2 ^ (132 + cBits - 1)))) := fun h =>
    (Affine.add (Affine.add (h1 h) (Affine.sub (hc0 h) (Affine.const _))) (Affine.const _)).fconst_mul _
  apply Shape.Checked.bind (CrtCore.compactBits_checked cBits hm _ hc0)
  intro _ _
  apply Shape.Checked.bind (CrtCore.compactBits_checked cBits hm _ hc1)
  intro _ _
  exact Shape.Checked.pure () (fun _ => trivial)

theorem check2Carry_safe {n : Nat} (cBits : ℕ) (hm : 2 ^ cBits < scalarPrime) {ch0 ch1 : Wire}
    (h0 : Access.Reads n ch0) (h1 : Access.Reads n ch1) :
    Access.Safe n (check2Carry cBits hm ch0 ch1) (fun _ _ => True) := by
  unfold check2Carry
  have hc0 : Access.Reads n (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1)))) :=
    Access.times (Access.constReads n _) (Access.plus h0 (Access.constReads n _))
  apply Access.Safe.bind (CrtCore.compactBits_safe cBits hm hc0)
  intro k1 hk1 _ _
  have hc1 : Access.Reads k1 (constWire invB132 * (ch1 + (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1))) - constWire (2 ^ (cBits - 1))) + constWire (2 ^ (132 + cBits - 1)))) :=
    Access.times (Access.constReads k1 _)
      (Access.plus (Access.plus (Access.readsLater h1 hk1) (Access.minus (Access.readsLater hc0 hk1) (Access.constReads k1 _))) (Access.constReads k1 _))
  apply Access.Safe.bind (CrtCore.compactBits_safe cBits hm hc1)
  intro k2 _ _ _
  exact Access.Safe.pure () (fun _ _ => trivial)

theorem check2Carry_sound (env : Environment Host) (cBits : ℕ) (hm : 2 ^ cBits < scalarPrime)
    (ch0 ch1 : Wire) (ch0_z ch1_z : ℤ)
    (hcBits_pos : 1 ≤ cBits) (hcBits_le : cBits ≤ 80)
    (h0 : ch0.eval env = (ch0_z : Host)) (h1 : ch1.eval env = (ch1_z : Host))
    (hb0 : |ch0_z| < 2 ^ (132 + cBits - 1))
    (hb1 : |ch1_z| + 2 ^ (cBits - 1) < 2 ^ (132 + cBits - 1)) :
    soundJudge env (check2Carry cBits hm ch0 ch1) (fun _ =>
      (2 ^ 264 : ℤ) ∣ ch0_z + 2 ^ 132 * ch1_z) := by
  unfold check2Carry
  have h132_eq : 132 + cBits - 1 = 132 + (cBits - 1) := by omega
  have hpow_split : (2 ^ (132 + cBits - 1) : ℤ) = 2 ^ 132 * 2 ^ (cBits - 1) := by
    rw [h132_eq, pow_add]
  have hpow_cBits : (2 ^ cBits : ℤ) = 2 * 2 ^ (cBits - 1) := by
    have : cBits = (cBits - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h3_lt : (3 : ℤ) * 2 ^ (132 + cBits - 1) < (scalarPrime : ℤ) := by
    have hle : 132 + cBits - 1 ≤ 211 := by omega
    have h2 : (2 ^ (132 + cBits - 1) : ℤ) ≤ 2 ^ 211 := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hle
    have h3 : (3 : ℤ) * 2 ^ 211 < scalarPrime := by decide
    linarith
  apply soundJudge.bind (CrtCore.compactBits_sound env cBits hm _)
  intro _ ⟨hc0_lt, _⟩
  apply soundJudge.bind (CrtCore.compactBits_sound env cBits hm _)
  intro _ ⟨hc1_lt, _⟩
  apply soundJudge.pure ()
  set c0_u := (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1)))).eval env
  set c1_u := (constWire invB132 * (ch1 + (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1))) - constWire (2 ^ (cBits - 1))) + constWire (2 ^ (132 + cBits - 1)))).eval env
  have heq0 : ((invB132 : ℕ) : Host) * ((ch0_z : Host) + ((2 ^ 132 * (2 ^ (cBits - 1) : ℤ) : ℤ) : Host)) =
      ((c0_u.val : ℤ) : Host) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    dsimp only [c0_u]
    simp only [Expression.eval, constWire, h0]
    rw [← hpow_split]; push_cast; rfl
  have hc0_bound : |ch0_z + 2 ^ 132 * (2 ^ (cBits - 1) : ℤ) - 2 ^ 132 * (c0_u.val : ℤ)| < (scalarPrime : ℤ) := by
    have hc0_z : (c0_u.val : ℤ) < 2 ^ cBits := by exact_mod_cast hc0_lt
    have hc0_nn : (0 : ℤ) ≤ c0_u.val := Int.natCast_nonneg _
    rw [abs_lt] at hb0 ⊢
    have hprod_lt : (2 ^ 132 : ℤ) * (c0_u.val : ℤ) < 2 * 2 ^ (132 + cBits - 1) := by
      rw [hpow_split]; nlinarith
    have hprod_nn : (0 : ℤ) ≤ (2 ^ 132 : ℤ) * (c0_u.val : ℤ) := by positivity
    constructor <;> linarith
  have hch0_eq : ch0_z = 2 ^ 132 * ((c0_u.val : ℤ) - 2 ^ (cBits - 1)) :=
    carry_step_132 heq0 hc0_bound
  set c0_z : ℤ := (c0_u.val : ℤ) - 2 ^ (cBits - 1)
  have hc0_abs : |c0_z| ≤ 2 ^ (cBits - 1) := by
    have hc0_z : (c0_u.val : ℤ) < 2 ^ cBits := by exact_mod_cast hc0_lt
    have hc0_nn : (0 : ℤ) ≤ c0_u.val := Int.natCast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have heq1 : ((invB132 : ℕ) : Host) * (((ch1_z + c0_z : ℤ) : Host) + ((2 ^ 132 * (2 ^ (cBits - 1) : ℤ) : ℤ) : Host)) =
      ((c1_u.val : ℤ) : Host) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    dsimp only [c1_u]
    have hc0_cast : (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1)))).eval env = (c0_u.val : Host) := by
      exact (ZMod.natCast_zmod_val c0_u).symm
    simp only [circuit_norm, Expression.eval, constWire] at hc0_cast ⊢
    rw [h1, hc0_cast, ← hpow_split]
    dsimp only [c0_z]; push_cast; rw [ZMod.natCast_zmod_val]
  have hc1_bound : |(ch1_z + c0_z) + 2 ^ 132 * (2 ^ (cBits - 1) : ℤ) - 2 ^ 132 * (c1_u.val : ℤ)| < (scalarPrime : ℤ) := by
    have hc1_z : (c1_u.val : ℤ) < 2 ^ cBits := by exact_mod_cast hc1_lt
    have hc1_nn : (0 : ℤ) ≤ c1_u.val := Int.natCast_nonneg _
    rw [abs_lt] at ⊢
    have hch1_c0 : |ch1_z + c0_z| < 2 ^ (132 + cBits - 1) :=
      lt_of_le_of_lt (abs_add_le ch1_z c0_z) (by linarith)
    rw [abs_lt] at hch1_c0
    have hprod_lt : (2 ^ 132 : ℤ) * (c1_u.val : ℤ) < 2 * 2 ^ (132 + cBits - 1) := by
      rw [hpow_split]; nlinarith
    have hprod_nn : (0 : ℤ) ≤ (2 ^ 132 : ℤ) * (c1_u.val : ℤ) := by positivity
    constructor <;> linarith
  have hch1_eq : ch1_z + c0_z = 2 ^ 132 * ((c1_u.val : ℤ) - 2 ^ (cBits - 1)) :=
    carry_step_132 heq1 hc1_bound
  refine ⟨(c1_u.val : ℤ) - 2 ^ (cBits - 1), ?_⟩
  linear_combination hch0_eq + 2 ^ 132 * hch1_eq

theorem check2Carry_complete (env : ProverEnvironment Host) (cBits : ℕ) (hm : 2 ^ cBits < scalarPrime)
    (ch0 ch1 : Wire) (ch0_z ch1_z : ℤ)
    (hcBits_pos : 1 ≤ cBits)
    (h0 : ch0.eval env.toEnvironment = (ch0_z : Host)) (h1 : ch1.eval env.toEnvironment = (ch1_z : Host))
    (hb0 : |ch0_z| < 2 ^ (132 + cBits - 1))
    (hb1 : |ch1_z| + 2 ^ (cBits - 1) < 2 ^ (132 + cBits - 1))
    (hdvd : (2 ^ 264 : ℤ) ∣ ch0_z + 2 ^ 132 * ch1_z) :
    completeJudge env (check2Carry cBits hm ch0 ch1) (fun _ => True) := by
  unfold check2Carry
  have h132_eq : 132 + cBits - 1 = 132 + (cBits - 1) := by omega
  have hpow_split : (2 ^ (132 + cBits - 1) : ℤ) = 2 ^ 132 * 2 ^ (cBits - 1) := by
    rw [h132_eq, pow_add]
  have hpow_cBits : (2 ^ cBits : ℤ) = 2 * 2 ^ (cBits - 1) := by
    have : cBits = (cBits - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  obtain ⟨c1_z, hc1_eq⟩ := hdvd
  have h264 : (2 ^ 264 : ℤ) = 2 ^ 132 * 2 ^ 132 := by norm_num
  have hdvd0 : (2 ^ 132 : ℤ) ∣ ch0_z := by
    refine ⟨2 ^ 132 * c1_z - ch1_z, ?_⟩
    linear_combination hc1_eq - c1_z * h264
  obtain ⟨c0_z, hc0_eq⟩ := hdvd0
  have hc0_abs : |c0_z| < 2 ^ (cBits - 1) := by
    rw [hc0_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 132), hpow_split] at hb0
    exact lt_of_mul_lt_mul_left hb0 (by positivity)
  have hch1_eq : ch1_z + c0_z = 2 ^ 132 * c1_z := by
    have : (2 ^ 132 : ℤ) * (ch1_z + c0_z) = (2 ^ 132 : ℤ) * (2 ^ 132 * c1_z) := by
      linear_combination hc1_eq - hc0_eq - c1_z * h264
    exact mul_left_cancel₀ (by positivity) this
  have hc1_abs : |c1_z| < 2 ^ (cBits - 1) := by
    have hlt : |ch1_z + c0_z| < 2 ^ (132 + cBits - 1) :=
      lt_of_le_of_lt (abs_add_le ch1_z c0_z) (by linarith)
    rw [hch1_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 132), hpow_split] at hlt
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  set c0_u_nat : ℕ := (c0_z + 2 ^ (cBits - 1)).toNat
  set c1_u_nat : ℕ := (c1_z + 2 ^ (cBits - 1)).toNat
  have hc0_u_lt : c0_u_nat < 2 ^ cBits := by
    rw [abs_lt] at hc0_abs
    have : (c0_u_nat : ℤ) < 2 ^ cBits := by dsimp only [c0_u_nat]; linarith [Int.toNat_of_nonneg (by linarith : 0 ≤ c0_z + 2 ^ (cBits - 1))]
    exact_mod_cast this
  have hc1_u_lt : c1_u_nat < 2 ^ cBits := by
    rw [abs_lt] at hc1_abs
    have : (c1_u_nat : ℤ) < 2 ^ cBits := by dsimp only [c1_u_nat]; linarith [Int.toNat_of_nonneg (by linarith : 0 ≤ c1_z + 2 ^ (cBits - 1))]
    exact_mod_cast this
  have hc0_u_cast : (c0_u_nat : ℤ) = c0_z + 2 ^ (cBits - 1) := by
    rw [abs_lt] at hc0_abs; dsimp only [c0_u_nat]; omega
  have hc1_u_cast : (c1_u_nat : ℤ) = c1_z + 2 ^ (cBits - 1) := by
    rw [abs_lt] at hc1_abs; dsimp only [c1_u_nat]; omega
  have hc0_eval : (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1)))).eval env.toEnvironment = (c0_u_nat : Host) := by
    simp only [Expression.eval, constWire, h0]
    have hsum : (ch0_z : Host) + ((2 ^ (132 + cBits - 1) : ℕ) : Host) = ((2 ^ 132 : ℕ) : Host) * (c0_u_nat : Host) := by
      have hz : ch0_z + (2 ^ (132 + cBits - 1) : ℤ) = 2 ^ 132 * (c0_u_nat : ℤ) := by
        rw [hc0_eq, hpow_split, hc0_u_cast]; ring
      have := congrArg (fun z : ℤ => (z : Host)) hz
      simpa using this
    rw [hsum, ← mul_assoc, invB132_mul, one_mul]
  have hc0_val_lt : ((constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1)))).eval env.toEnvironment).val < 2 ^ cBits := by
    rw [hc0_eval, ZMod.val_natCast_of_lt (lt_trans hc0_u_lt hm)]; exact hc0_u_lt
  have hc1_eval : (constWire invB132 * (ch1 + (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1))) - constWire (2 ^ (cBits - 1))) + constWire (2 ^ (132 + cBits - 1)))).eval env.toEnvironment = (c1_u_nat : Host) := by
    simp only [circuit_norm, Expression.eval, constWire] at hc0_eval ⊢
    rw [h1, hc0_eval]
    have hsum : (ch1_z : Host) + ((c0_u_nat : Host) - ((2 ^ (cBits - 1) : ℕ) : Host)) + ((2 ^ (132 + cBits - 1) : ℕ) : Host) =
        ((2 ^ 132 : ℕ) : Host) * (c1_u_nat : Host) := by
      have hz : ch1_z + ((c0_u_nat : ℤ) - 2 ^ (cBits - 1)) + 2 ^ (132 + cBits - 1) = 2 ^ 132 * (c1_u_nat : ℤ) := by
        rw [hc0_u_cast, hc1_u_cast, hpow_split]; linear_combination hch1_eq
      have := congrArg (fun z : ℤ => (z : Host)) hz
      simpa using this
    rw [hsum, ← mul_assoc, invB132_mul, one_mul]
  have hc1_val_lt : ((constWire invB132 * (ch1 + (constWire invB132 * (ch0 + constWire (2 ^ (132 + cBits - 1))) - constWire (2 ^ (cBits - 1))) + constWire (2 ^ (132 + cBits - 1)))).eval env.toEnvironment).val < 2 ^ cBits := by
    rw [hc1_eval, ZMod.val_natCast_of_lt (lt_trans hc1_u_lt hm)]; exact hc1_u_lt
  apply completeJudge.bind (CrtCore.compactBits_complete env cBits hm _ hc0_val_lt)
  intro _ _
  apply completeJudge.bind (CrtCore.compactBits_complete env cBits hm _ hc1_val_lt)
  intro _ _
  exact completeJudge.pure () trivial

/-! ### Deferred-y Montgomery Accumulator & `montStep` -/

structure MontAcc where
  x  : Limb4
  y0 : H2
  S0 : Wire
  S1 : Wire
  SP : Wire

def MontAccAffine (acc : MontAcc) : Prop :=
  Limb4Affine acc.x ∧ H2Affine acc.y0 ∧ Affine acc.S0 ∧ Affine acc.S1 ∧ Affine acc.SP

def MontAccReads (n : ℕ) (acc : MontAcc) : Prop :=
  Limb4Reads n acc.x ∧ H2Reads n acc.y0 ∧ Access.Reads n acc.S0 ∧ Access.Reads n acc.S1 ∧ Access.Reads n acc.SP

theorem MontAccReads_later {n k : ℕ} {acc : MontAcc} (h : MontAccReads n acc) (hk : n ≤ k) :
    MontAccReads k acc :=
  ⟨Limb4Reads_later h.1 hk, H2Reads_later h.2.1 hk,
   Access.readsLater h.2.2.1 hk, Access.readsLater h.2.2.2.1 hk, Access.readsLater h.2.2.2.2 hk⟩

private theorem folded_delta_bound {a b : ℤ} (ha : |a| < 401091735847043972775273738248354185589541867248185091691223449) (hb : |b| < 401091735847043972775273738248354185589541867248185091691223449) :
    |a + 2 ^ 127 * b| ≤ (q:ℤ) * 2 ^ 254 := by
  rw [abs_lt] at ha hb
  have hq : 2 ^ 253 < (q:ℤ) := by decide
  rw [abs_le]; omega

def MontAccAt (env : Environment Host) (acc : MontAcc) (step : ℕ) (P : Point)
    (y0_nat : ℕ) (S_int S0_int S1_int : ℤ) : Prop :=
  InCosetP4 P ∧
  (∃ vx : ℕ, Limb4At env acc.x vx ∧ (vx : Fq) = (edToMont P).u) ∧
  y0_nat < q ∧ H2AtSigned env acc.y0 (y0_nat : ℤ) ∧
  (((if step % 2 = 0 then (1 : ℤ) else -1) * ((y0_nat : ℤ) + S_int) : ℤ) : Fq) = (edToMont P).v ∧
  |S_int| ≤ (step : ℤ) * 2 ^ 508 ∧
  |S0_int| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134 ∧
  |S1_int| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134 ∧
  S_int = S0_int + 2 ^ 127 * S1_int ∧
  acc.S0.eval env = (S0_int : Host) ∧
  acc.S1.eval env = (S1_int : Host) ∧
  acc.SP.eval env = (S_int : Host)

private theorem pow74_lt_p : 2 ^ 74 < scalarPrime := by decide
private theorem pow70_lt_p : 2 ^ 70 < scalarPrime := by decide


/-- The raw wire is a prover hint only. All constraints on the x coordinate
are expressed directly in terms of the four redundant digits. -/
structure WideAcc where
  x : WideX
  y0 : H2
  S0 : Wire
  S1 : Wire
  SP : Wire

def WideAccAffine (acc : WideAcc) : Prop :=
  (∀ i, Affine (acc.x i)) ∧ H2Affine acc.y0 ∧
    Affine acc.S0 ∧ Affine acc.S1 ∧ Affine acc.SP

def WideAccReads (n : ℕ) (acc : WideAcc) : Prop :=
  (∀ i, Access.Reads n (acc.x i)) ∧ H2Reads n acc.y0 ∧
    Access.Reads n acc.S0 ∧ Access.Reads n acc.S1 ∧ Access.Reads n acc.SP

theorem WideAccReads_later {n k : ℕ} {acc : WideAcc} (h : WideAccReads n acc) (hk : n ≤ k) :
    WideAccReads k acc :=
  ⟨fun i => Access.readsLater (h.1 i) hk, H2Reads_later h.2.1 hk,
   Access.readsLater h.2.2.1 hk, Access.readsLater h.2.2.2.1 hk, Access.readsLater h.2.2.2.2 hk⟩

def WideAccAt (env : Environment Host) (acc : WideAcc) (step : ℕ) (P : Point)
    (y0_nat : ℕ) (S_int S0_int S1_int : ℤ) : Prop :=
  InCosetP4 P ∧
  WideAt env acc.x step (edToMont P).u ∧
  y0_nat < q ∧ H2AtSigned env acc.y0 (y0_nat : ℤ) ∧
  (((if step % 2 = 0 then (1 : ℤ) else -1) * ((y0_nat : ℤ) + S_int) : ℤ) : Fq) = (edToMont P).v ∧
  |S_int| ≤ (step : ℤ) * 2 ^ 508 ∧
  |S0_int| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134 ∧
  |S1_int| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134 ∧
  S_int = S0_int + 2 ^ 127 * S1_int ∧
  acc.S0.eval env = (S0_int : Host) ∧
  acc.S1.eval env = (S1_int : Host) ∧
  acc.SP.eval env = (S_int : Host)

def toWide (acc : MontAcc) : WideAcc :=
  ⟨digits acc.x, acc.y0, acc.S0, acc.S1, acc.SP⟩

theorem toWide_affine {acc : MontAcc} (h : MontAccAffine acc) : WideAccAffine (toWide acc) :=
  ⟨digits_affine h.1,h.2⟩

theorem toWide_reads {k : ℕ} {acc : MontAcc} (h : MontAccReads k acc) : WideAccReads k (toWide acc) :=
  ⟨digits_reads h.1,h.2⟩

theorem toWide_at {env : Environment Host} {acc : MontAcc} {P : Point} {y : ℕ} {S a b : ℤ}
    (h : MontAccAt env acc 0 P y S a b) :
    WideAccAt env (toWide acc) 0 P y S a b := by
  obtain ⟨v,hv,he⟩ := h.2.1
  refine ⟨h.1, ?_, h.2.2⟩
  rw [← he]; exact digits_at hv


instance witnessIR1Cost (ir : Witgen.WitgenIR Host 1) : Cost.HasCost (witnessIR (fields 1) ir) ⟨1, 0⟩ :=
  ⟨CostIs.witnessIR (fields 1) ir⟩
instance witnessIR1Meta (ir : Witgen.WitgenIR Host 1) : Metadata.Facts (witnessIR (fields 1) ir) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]

private theorem witnessIR1_checked {aff : Prop} (ir : Witgen.WitgenIR Host 1) (h : IsIR ir) :
    Shape.Checked aff (witnessIR (fields 1) ir) (fun w => Affine w[0]) :=
  ⟨fun _ => IsR1CSCirc.witnessIR (fields 1) ir, UsesIRCirc.witnessIR (fields 1) ir h,
   fun n _ => Affine.var ⟨n⟩⟩

private theorem witnessIR1_safe {n : Nat} (ir : Witgen.WitgenIR Host 1)
    (hcongr : ∀ k, n ≤ k → ∀ e e' : ProverEnvironment Host, e.AgreesBelow k e' → ir.eval e = ir.eval e') :
    Access.Safe n (witnessIR (fields 1) ir) (fun k w => Access.Reads k w[0]) := by
  intro k hk
  constructor
  · intro e e'
    exact ⟨hcongr k hk e e', trivial⟩
  · intro e e' he
    change Expression.eval e.toEnvironment (var ⟨k⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨k⟩ : Wire)
    apply he; change k < k + 1; omega

private theorem witnessIR1_sound (env : Environment Host) (ir : Witgen.WitgenIR Host 1) :
    soundJudge env (witnessIR (fields 1) ir) (fun _ => True) := by
  intro n _; trivial

private theorem witnessIR1_complete (env : ProverEnvironment Host) (ir : Witgen.WitgenIR Host 1) :
    completeJudge env (witnessIR (fields 1) ir)
      (fun v => ∀ i : Fin 1, (v[i]).eval env.toEnvironment = (ir.eval env)[i]) := by
  intro n h
  simp only [circuit_norm] at h ⊢
  exact h

/- The first member of a pair carries a pending residue and bounded
   provisional coordinates.  The second verifies both residues together.
   Completeness uses the genuine coordinates throughout. -/
structure PairedAcc extends WideAcc where
  side : Paired.Side
  pending : H2
  tube : Last.Twelve

def PairedAffine (_last : Bool) (acc : PairedAcc) : Prop :=
  ((∀ i, Affine (acc.x i)) ∧ H2Affine acc.y0) ∧
    Paired.SideAffine acc.side ∧ H2Affine acc.pending ∧ (∀ i, Affine (acc.tube i))

theorem PairedAffine.loose {last : Bool} {acc : PairedAcc} (h : PairedAffine last acc) :
    PairedAffine false acc := h

def PairedReads (n : ℕ) (acc : PairedAcc) : Prop :=
  WideAccReads n acc.toWideAcc ∧ Paired.SideReads n acc.side ∧ H2Reads n acc.pending ∧
    (∀ i, Access.Reads n (acc.tube i))

theorem PairedReads_later {n k : ℕ} {acc : PairedAcc} (h : PairedReads n acc) (hk : n ≤ k) :
    PairedReads k acc :=
  ⟨WideAccReads_later h.1 hk,Paired.SideReads_later h.2.1 hk,H2Reads_later h.2.2.1 hk,
    fun i => Access.readsLater (h.2.2.2 i) hk⟩

def toPair (acc : MontAcc) : PairedAcc :=
  ⟨toWide acc,Paired.embed (Paired.scaled true acc.y0),Paired.empty,fun _ => constWire 0⟩

theorem toPair_affine {acc : MontAcc} (h : MontAccAffine acc) : PairedAffine false (toPair acc) :=
  ⟨⟨(toWide_affine h).1,h.2.1⟩, Paired.embed_affine (Paired.scaled_affine true h.2.1),
    ⟨Affine.const _,Affine.const _⟩,fun _ => Affine.const _⟩

theorem toPair_reads {k : ℕ} {acc : MontAcc} (h : MontAccReads k acc) : PairedReads k (toPair acc) :=
  ⟨toWide_reads h, Paired.embed_reads (Paired.scaled_reads true h.2.1), ⟨Access.constReads _ _,Access.constReads _ _⟩,
    fun _ => Access.constReads _ _⟩

def PairedAt (env : Environment Host) (acc : PairedAcc) (step : ℕ) (P : Point) (y0_nat : ℕ) : Prop :=
  ∃ X Y E : Fq, WideAt env acc.x step X ∧
    (step ≠ 20 → Paired.CachedAt env (decide (step % 2 = 0)) acc.x acc.side Y) ∧
    Paired.RowAt env true acc.pending E ∧ (step % 2 = 0 → E = 0) ∧
    (step = 20 → Last.TAt env acc.tube Y) ∧
    (E = 0 → X = (edToMont P).u ∧ Y = (edToMont P).v ∧
      ∃ S S0 S1, WideAccAt env acc.toWideAcc step P y0_nat S S0 S1)

def PairStrong (env : Environment Host) (acc : PairedAcc) (step : ℕ) (P : Point) (y0_nat : ℕ) : Prop :=
  ∃ S S0 S1 : ℤ, WideAccAt env acc.toWideAcc step P y0_nat S S0 S1 ∧
    |S| ≤ (step:ℤ) * (q:ℤ) * 2^254 ∧
    (step ≠ 20 → Paired.CachedAt env (decide (step % 2 = 0)) acc.x acc.side (edToMont P).v) ∧ Paired.RowAt env true acc.pending 0 ∧
    (step = 20 → Last.TAt env acc.tube (edToMont P).v)

theorem toPair_at {env : Environment Host} {acc : MontAcc} {P : Point} {y : ℕ}
    (h : MontAccAt env acc 0 P y 0 0 0) :
    PairedAt env (toPair acc) 0 P y ∧ PairStrong env (toPair acc) 0 P y := by
  have ha := toWide_at h
  have hY : ((y:ℤ):Fq) = (edToMont P).v := by simpa using ha.2.2.2.2.1
  have hs := Paired.embed_at (toWide acc).x (Paired.scaled_side ha.2.2.2.1)
  rw [hY] at hs
  exact ⟨⟨_,_,0,ha.2.1,fun _ => hs,Paired.empty_at env,fun _ => rfl,by simp,fun _ => ⟨rfl,rfl,0,0,0,ha⟩⟩,
    ⟨0,0,0,ha,by simp,fun _ => hs,Paired.empty_at env,by simp⟩⟩

private theorem next_parity {step : ℕ} {s : Bool} (h : s = decide (step%2=0)) :
    decide ((step+1)%2=0) = (!s) := by
  rw [h]
  by_cases he : step%2=0
  · have ho : (step+1)%2 ≠ 0 := by omega
    simp [he,ho]
  · have ho : (step+1)%2 = 0 := by omega
    simp [he,ho]

def montStepB (cBits : ℕ) (hc : 2 ^ cBits < scalarPrime) (sign last : Bool) (acc : PairedAcc) (xQ : Paired.LiftX) (yQ : Paired.LiftY) (yt : Last.Four) : Circuit Host PairedAcc := do
  -- Witness the slope
  let slW ← witnessIR (fields 1) (crt4SlopeIR sign acc.x (xQ.2) (pack2 acc.y0) (pack2 yQ.2) acc.S0 acc.S1 acc.SP)
  let (lam, lam16) ← unpack4_16 slW[0]
  let pending ← Paired.slope sign lam16 xQ.1 acc.x acc.side yQ.1 acc.pending
  -- Advance wide x limbs directly (no raw hint wire)
  let xNew ← advance lam16 acc.x xQ.1
  -- Read the line through Q directly, keeping just its most recent contribution.
  let dS ← shadowDelta false lam16 (digits xQ.1) xNew
  let side ← Paired.nextSide last (!sign) lam16 xQ.1 xNew yQ.1
  let tube ← Last.emit last lam16 xQ.1 xNew yt
  let S0_new := (if sign then yQ.2.1 - dS.1 else dS.1 - yQ.2.1) - acc.y0.1
  let S1_new := (if sign then (align yQ.2).2 - dS.2 else dS.2 - (align yQ.2).2) - (align acc.y0).2
  let SP_new := S0_new + constWire (2 ^ 127) * S1_new
  return ⟨⟨xNew, acc.y0, S0_new, S1_new, SP_new⟩,side,pending,tube⟩

abbrev montStep := montStepB 74 pow74_lt_p


instance witnessIR2Cost (ir : Witgen.WitgenIR Host 2) : Cost.HasCost (witnessIR (fields 2) ir) ⟨2, 0⟩ :=
  ⟨CostIs.witnessIR (fields 2) ir⟩
instance witnessIR3Cost (ir : Witgen.WitgenIR Host 3) : Cost.HasCost (witnessIR (fields 3) ir) ⟨3, 0⟩ :=
  ⟨CostIs.witnessIR (fields 3) ir⟩
instance witnessIR2Meta (ir : Witgen.WitgenIR Host 2) : Metadata.Facts (witnessIR (fields 2) ir) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]
instance witnessIR3Meta (ir : Witgen.WitgenIR Host 3) : Metadata.Facts (witnessIR (fields 3) ir) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]

instance montStepBCost (cBits : ℕ) (hc : 2 ^ cBits < scalarPrime) (sign last : Bool) (acc : PairedAcc) (xQ : Paired.LiftX) (yQ : Paired.LiftY) (yt : Last.Four) :
    Cost.HasCost (montStepB cBits hc sign last acc xQ yQ yt) ⟨(if sign then 311 else 558) + (if last then 88 else 0),
      (if sign then 311 else 561) + (if last then 88 else 0)⟩ := by
  cases sign <;> cases last
  · constructor
    unfold montStepB; dsimp only
    refine CostIs.bind (K₁ := ⟨1, 0⟩) (K₂ := ⟨557, 561⟩) Cost.HasCost.count fun slW => ?_
    refine CostIs.bind (K₁ := ⟨253, 254⟩) (K₂ := ⟨304, 307⟩) Cost.HasCost.count fun lamPair => ?_
    refine CostIs.bind (K₁ := ⟨263, 266⟩) (K₂ := ⟨41, 41⟩) Cost.HasCost.count fun pending => ?_
    refine CostIs.bind (K₁ := ⟨33, 33⟩) (K₂ := ⟨8, 8⟩) Cost.HasCost.count fun xNew => ?_
    refine CostIs.bind (K₁ := ⟨0, 0⟩) (K₂ := ⟨8, 8⟩) Cost.HasCost.count fun dS => ?_
    refine CostIs.bind (K₁ := ⟨8, 8⟩) (K₂ := ⟨0, 0⟩) Cost.HasCost.count fun side => ?_
    refine CostIs.bind (K₁ := ⟨0, 0⟩) (K₂ := ⟨0, 0⟩) Cost.HasCost.count fun tube => ?_
    exact CostIs.pure _

  · constructor
    unfold montStepB; dsimp only
    refine CostIs.bind (K₁ := ⟨1, 0⟩) (K₂ := ⟨645, 649⟩) Cost.HasCost.count fun slW => ?_
    refine CostIs.bind (K₁ := ⟨253, 254⟩) (K₂ := ⟨392, 395⟩) Cost.HasCost.count fun lamPair => ?_
    refine CostIs.bind (K₁ := ⟨263, 266⟩) (K₂ := ⟨129, 129⟩) Cost.HasCost.count fun pending => ?_
    refine CostIs.bind (K₁ := ⟨33, 33⟩) (K₂ := ⟨96, 96⟩) Cost.HasCost.count fun xNew => ?_
    refine CostIs.bind (K₁ := ⟨0, 0⟩) (K₂ := ⟨96, 96⟩) Cost.HasCost.count fun dS => ?_
    refine CostIs.bind (K₁ := ⟨0, 0⟩) (K₂ := ⟨96, 96⟩) Cost.HasCost.count fun side => ?_
    refine CostIs.bind (K₁ := ⟨96, 96⟩) (K₂ := ⟨0, 0⟩) Cost.HasCost.count fun tube => ?_
    exact CostIs.pure _

  · constructor
    unfold montStepB; dsimp only
    refine CostIs.bind (K₁ := ⟨1, 0⟩) (K₂ := ⟨310, 311⟩) Cost.HasCost.count fun slW => ?_
    refine CostIs.bind (K₁ := ⟨253, 254⟩) (K₂ := ⟨57, 57⟩) Cost.HasCost.count fun lamPair => ?_
    refine CostIs.bind (K₁ := ⟨16, 16⟩) (K₂ := ⟨41, 41⟩) Cost.HasCost.count fun pending => ?_
    refine CostIs.bind (K₁ := ⟨33, 33⟩) (K₂ := ⟨8, 8⟩) Cost.HasCost.count fun xNew => ?_
    refine CostIs.bind (K₁ := ⟨0, 0⟩) (K₂ := ⟨8, 8⟩) Cost.HasCost.count fun dS => ?_
    refine CostIs.bind (K₁ := ⟨8, 8⟩) (K₂ := ⟨0, 0⟩) Cost.HasCost.count fun side => ?_
    refine CostIs.bind (K₁ := ⟨0, 0⟩) (K₂ := ⟨0, 0⟩) Cost.HasCost.count fun tube => ?_
    exact CostIs.pure _

  · constructor
    unfold montStepB; dsimp only
    refine CostIs.bind (K₁ := ⟨1, 0⟩) (K₂ := ⟨398, 399⟩) Cost.HasCost.count fun slW => ?_
    refine CostIs.bind (K₁ := ⟨253, 254⟩) (K₂ := ⟨145, 145⟩) Cost.HasCost.count fun lamPair => ?_
    refine CostIs.bind (K₁ := ⟨16, 16⟩) (K₂ := ⟨129, 129⟩) Cost.HasCost.count fun pending => ?_
    refine CostIs.bind (K₁ := ⟨33, 33⟩) (K₂ := ⟨96, 96⟩) Cost.HasCost.count fun xNew => ?_
    refine CostIs.bind (K₁ := ⟨0, 0⟩) (K₂ := ⟨96, 96⟩) Cost.HasCost.count fun dS => ?_
    refine CostIs.bind (K₁ := ⟨0, 0⟩) (K₂ := ⟨96, 96⟩) Cost.HasCost.count fun side => ?_
    refine CostIs.bind (K₁ := ⟨96, 96⟩) (K₂ := ⟨0, 0⟩) Cost.HasCost.count fun tube => ?_
    exact CostIs.pure _

instance montStepBMeta (cBits : ℕ) (hc : 2 ^ cBits < scalarPrime) (sign last : Bool) (acc : PairedAcc) (xQ : Paired.LiftX) (yQ : Paired.LiftY) (yt : Last.Four) :
    Metadata.Facts (montStepB cBits hc sign last acc xQ yQ yt) := by
  unfold montStepB; dsimp only
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  refine Metadata.bindMetadata (hf := fun _ => ?_)
  infer_instance


/-! ### Generic `witnessIR` Checked & Safety + Chunk Magnitude Lemmas -/

private theorem witnessIR2_checked {aff : Prop} (ir : Witgen.WitgenIR Host 2) (h : IsIR ir) :
    Shape.Checked aff (witnessIR (fields 2) ir) (fun w => Affine w[0] ∧ Affine w[1]) :=
  ⟨fun _ => IsR1CSCirc.witnessIR (fields 2) ir, UsesIRCirc.witnessIR (fields 2) ir h,
   fun n _ => ⟨Affine.var ⟨n⟩, Affine.var ⟨n + 1⟩⟩⟩

private theorem witnessIR3_checked {aff : Prop} (ir : Witgen.WitgenIR Host 3) (h : IsIR ir) :
    Shape.Checked aff (witnessIR (fields 3) ir) (fun w => Affine w[0] ∧ Affine w[1] ∧ Affine w[2]) :=
  ⟨fun _ => IsR1CSCirc.witnessIR (fields 3) ir, UsesIRCirc.witnessIR (fields 3) ir h,
   fun n _ => ⟨Affine.var ⟨n⟩, Affine.var ⟨n + 1⟩, Affine.var ⟨n + 2⟩⟩⟩

private theorem witnessIR2_safe {n : Nat} (ir : Witgen.WitgenIR Host 2)
    (hcongr : ∀ k, n ≤ k → ∀ e e' : ProverEnvironment Host, e.AgreesBelow k e' → ir.eval e = ir.eval e') :
    Access.Safe n (witnessIR (fields 2) ir) (fun k w => Access.Reads k w[0] ∧ Access.Reads k w[1]) := by
  intro k hk
  constructor
  · intro e e'
    exact ⟨hcongr k hk e e', trivial⟩
  · constructor
    · intro e e' he
      change Expression.eval e.toEnvironment (var ⟨k⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨k⟩ : Wire)
      apply he; change k < k + 2; omega
    · intro e e' he
      change Expression.eval e.toEnvironment (var ⟨k + 1⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨k + 1⟩ : Wire)
      apply he; change k + 1 < k + 2; omega

private theorem witnessIR3_safe {n : Nat} (ir : Witgen.WitgenIR Host 3)
    (hcongr : ∀ k, n ≤ k → ∀ e e' : ProverEnvironment Host, e.AgreesBelow k e' → ir.eval e = ir.eval e') :
    Access.Safe n (witnessIR (fields 3) ir) (fun k w => Access.Reads k w[0] ∧ Access.Reads k w[1] ∧ Access.Reads k w[2]) := by
  intro k hk
  constructor
  · intro e e'
    exact ⟨hcongr k hk e e', trivial⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro e e' he
      change Expression.eval e.toEnvironment (var ⟨k⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨k⟩ : Wire)
      apply he; change k < k + 3; omega
    · intro e e' he
      change Expression.eval e.toEnvironment (var ⟨k + 1⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨k + 1⟩ : Wire)
      apply he; change k + 1 < k + 3; omega
    · intro e e' he
      change Expression.eval e.toEnvironment (var ⟨k + 2⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨k + 2⟩ : Wire)
      apply he; change k + 2 < k + 3; omega

private theorem mul4Ch0Z_abs_lt {a0 a1 b0 b1 : ℤ}
    (ha0 : 0 ≤ a0 ∧ a0 < 2 ^ 66) (ha1 : 0 ≤ a1 ∧ a1 < 2 ^ 66)
    (hb0 : |b0| ≤ 2 ^ 66) (hb1 : |b1| < 2 ^ 66) :
    |mul4Ch0Z a0 a1 b0 b1| < 67 * 2 ^ 193 := by
  unfold mul4Ch0Z
  have h1 : |a0 * b0| ≤ 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha0.1]; nlinarith [abs_nonneg b0]
  have h2 : |a0 * b1| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha0.1]; nlinarith [abs_nonneg b1]
  have h3 : |a1 * b0| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha1.1]; nlinarith [abs_nonneg b0]
  have htri := abs_add_le (a0 * b0) (2 ^ 66 * (a0 * b1 + a1 * b0))
  rw [abs_mul (2 ^ 66 : ℤ), abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 66)] at htri
  have htri2 := abs_add_le (a0 * b1) (a1 * b0)
  have h132 : (2 ^ 132 : ℤ) < 2 ^ 198 := by norm_num
  have h66 : (2 ^ 66 : ℤ) * (2 * 2 ^ 132) = 2 * 2 ^ 198 := by norm_num
  linarith

private theorem mul4Ch1Z_abs_lt {a0 a1 a2 a3 b0 b1 b2 b3 : ℤ}
    (ha0 : 0 ≤ a0 ∧ a0 < 2 ^ 66) (ha1 : 0 ≤ a1 ∧ a1 < 2 ^ 66)
    (ha2 : 0 ≤ a2 ∧ a2 < 2 ^ 66) (ha3 : 0 ≤ a3 ∧ a3 < 2 ^ 62)
    (hb0 : |b0| ≤ 2 ^ 66) (hb1 : |b1| < 2 ^ 66)
    (hb2 : |b2| < 2 ^ 66) (hb3 : |b3| < 2 ^ 56) :
    |mul4Ch1Z a0 a1 a2 a3 b0 b1 b2 b3| < 67 * 2 ^ 193 := by
  unfold mul4Ch1Z
  have hm02 : |a0 * b2| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha0.1]; nlinarith [abs_nonneg b2]
  have hm11 : |a1 * b1| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha1.1]; nlinarith [abs_nonneg b1]
  have hm20 : |a2 * b0| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha2.1]; nlinarith [abs_nonneg b0]
  have hm03 : |a0 * b3| < 2 ^ 122 := by
    rw [abs_mul, abs_of_nonneg ha0.1]; nlinarith [abs_nonneg b3]
  have hm12 : |a1 * b2| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha1.1]; nlinarith [abs_nonneg b2]
  have hm21 : |a2 * b1| < 2 ^ 132 := by
    rw [abs_mul, abs_of_nonneg ha2.1]; nlinarith [abs_nonneg b1]
  have hm30 : |a3 * b0| < 2 ^ 128 := by
    rw [abs_mul, abs_of_nonneg ha3.1]; nlinarith [abs_nonneg b0]
  have h1 : |a0 * b2 + a1 * b1 + a2 * b0| < 3 * 2 ^ 132 := by
    have := abs_add_le (a0 * b2 + a1 * b1) (a2 * b0)
    have := abs_add_le (a0 * b2) (a1 * b1)
    linarith
  have h2 : |a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0| < 2 * 2 ^ 132 + 2 ^ 128 + 2 ^ 122 := by
    have := abs_add_le (a0 * b3 + a1 * b2 + a2 * b1) (a3 * b0)
    have := abs_add_le (a0 * b3 + a1 * b2) (a2 * b1)
    have := abs_add_le (a0 * b3) (a1 * b2)
    linarith
  have htri := abs_add_le (a0 * b2 + a1 * b1 + a2 * b0) (2 ^ 66 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0))
  rw [abs_mul (2 ^ 66 : ℤ), abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 66)] at htri
  have hnum : 3 * (2 ^ 132 : ℤ) + 2 ^ 66 * (2 * 2 ^ 132 + 2 ^ 128 + 2 ^ 122) < 67 * 2 ^ 193 := by norm_num
  linarith

private theorem sqr4Ch0Z_abs_lt {a0 a1 : ℤ}
    (ha0 : 0 ≤ a0 ∧ a0 < 2 ^ 66) (ha1 : 0 ≤ a1 ∧ a1 < 2 ^ 66) :
    |sqr4Ch0Z a0 a1| < 67 * 2 ^ 193 := by
  unfold sqr4Ch0Z
  have h1 : 0 ≤ a0 * a0 ∧ a0 * a0 < 2 ^ 132 := ⟨mul_nonneg ha0.1 ha0.1, by nlinarith⟩
  have h2 : 0 ≤ a0 * a1 ∧ a0 * a1 < 2 ^ 132 := ⟨mul_nonneg ha0.1 ha1.1, by nlinarith⟩
  rw [abs_of_nonneg (by linarith)]
  have hnum : (2 ^ 132 : ℤ) + 2 ^ 67 * 2 ^ 132 < 67 * 2 ^ 193 := by norm_num
  linarith

private theorem sqr4Ch1Z_abs_lt {a0 a1 a2 a3 : ℤ}
    (ha0 : 0 ≤ a0 ∧ a0 < 2 ^ 66) (ha1 : 0 ≤ a1 ∧ a1 < 2 ^ 66)
    (ha2 : 0 ≤ a2 ∧ a2 < 2 ^ 66) (ha3 : 0 ≤ a3 ∧ a3 < 2 ^ 56) :
    |sqr4Ch1Z a0 a1 a2 a3| < 67 * 2 ^ 193 := by
  unfold sqr4Ch1Z
  have h02 : 0 ≤ a0 * a2 ∧ a0 * a2 < 2 ^ 132 := ⟨mul_nonneg ha0.1 ha2.1, by nlinarith⟩
  have h11 : 0 ≤ a1 * a1 ∧ a1 * a1 < 2 ^ 132 := ⟨mul_nonneg ha1.1 ha1.1, by nlinarith⟩
  have h03 : 0 ≤ a0 * a3 ∧ a0 * a3 < 2 ^ 122 := ⟨mul_nonneg ha0.1 ha3.1, by nlinarith⟩
  have h12 : 0 ≤ a1 * a2 ∧ a1 * a2 < 2 ^ 132 := ⟨mul_nonneg ha1.1 ha2.1, by nlinarith⟩
  rw [abs_of_nonneg (by linarith)]
  have hnum : (2 * 2 ^ 132 + 2 ^ 132 : ℤ) + 2 ^ 67 * (2 ^ 122 + 2 ^ 132) < 67 * 2 ^ 193 := by norm_num
  linarith

/-! ### `montStep` Shape & Access Safety -/

instance montStepMeta (sign last : Bool) (acc : PairedAcc) (xQ : Paired.LiftX) (yQ : Paired.LiftY) (yt : Last.Four) :
    Metadata.Facts (montStep sign last acc xQ yQ yt) := montStepBMeta 74 pow74_lt_p sign last acc xQ yQ yt

theorem montStepB_checked {aff : Prop} (cBits : ℕ) (hc : 2 ^ cBits < scalarPrime) (sign last : Bool) (acc : PairedAcc) (xQ : Paired.LiftX) (yQ : Paired.LiftY) (yt : Last.Four)
    (hpair : aff → PairedAffine false acc) (hxQ : aff → Limb4Affine xQ.1) (hyQ : aff → H2Affine yQ.1) (hyt : aff → ∀ i, Affine (yt i)) :
    Shape.Checked aff (montStepB cBits hc sign last acc xQ yQ yt) (PairedAffine last) := by
  have hacc := fun h => (hpair h).1
  unfold montStepB; dsimp only
  apply Shape.Checked.bind (witnessIR1_checked _ (isIR_crt4SlopeIR _ _ _ _ _ _ _ _))
  intro slW hslW
  apply Shape.Checked.bind (unpack4_16_checked slW[0] (fun h => hslW h))
  intro lamPair hlamPair
  have hlam : aff → Limb4Affine lamPair.1 := fun h => (hlamPair h).1
  have hlam16 : aff → LamAffine lamPair.2 := fun h => (hlamPair h).2
  apply Shape.Checked.bind (Paired.slope_checked sign hlam16 hxQ (fun h => (hacc h).1)
    (fun h => (hpair h).2.1) hyQ (fun h => (hpair h).2.2.1))
  intro pending hPending
  apply Shape.Checked.bind (advance_checked hlam16 (fun h => (hacc h).1) hxQ)
  intro xNew hxNew
  apply Shape.Checked.bind (shadowDelta_checked false _ _ _ hlam16 (fun h => digits_affine (hxQ h)) hxNew)
  intro dS hdS
  apply Shape.Checked.bind (Paired.nextSide_checked last (!sign) hlam16 hxQ hxNew hyQ)
  intro side hSide
  apply Shape.Checked.bind (Last.emit_checked last hlam16 hxQ hxNew hyt)
  intro tube hTube
  exact Shape.Checked.pure _ fun h =>
    ⟨⟨hxNew h,(hacc h).2⟩,hSide h,hPending h,hTube h⟩

theorem montStepB_safe {n : Nat} (cBits : ℕ) (hc : 2 ^ cBits < scalarPrime) (sign last : Bool) {acc : PairedAcc} {xQ : Paired.LiftX} {yQ : Paired.LiftY} {yt : Last.Four}
    (hpair : PairedReads n acc) (hxQ : Paired.LiftXReads n xQ) (hyQ : Paired.LiftYReads n yQ) (hyt : ∀ i, Access.Reads n (yt i)) :
    Access.Safe n (montStepB cBits hc sign last acc xQ yQ yt) PairedReads := by
  have hacc := hpair.1
  unfold montStepB; dsimp only
  apply Access.Safe.bind (witnessIR1_safe _ fun k hk e e' he =>
    eval_crt4SlopeIR_congr sign _ _ _ _ _ _ _
      (fun i => Access.readsLater (hacc.1 i) hk e e' he)
      (Access.readsLater hxQ.2 hk e e' he)
      (Access.readsLater (pack2_reads hacc.2.1) hk e e' he)
      (Access.readsLater (pack2_reads hyQ.2) hk e e' he)
      (Access.readsLater hacc.2.2.1 hk e e' he)
      (Access.readsLater hacc.2.2.2.1 hk e e' he)
      (Access.readsLater hacc.2.2.2.2 hk e e' he))
  intro k1 hk1 slW hslW
  apply Access.Safe.bind (unpack4_16_safe hslW)
  intro k2 hk2 lamPair hlamPair
  let lam := lamPair.1
  have hlam : Limb4Reads k2 lam := hlamPair.1
  have hlam16 : LamReads k2 lamPair.2 := hlamPair.2
  have hacc2 := WideAccReads_later hacc (show n ≤ k2 by omega)
  apply Access.Safe.bind (Paired.slope_safe sign hlam16 (Limb4Reads_later hxQ.1 (by omega)) hacc2.1
    (Paired.SideReads_later hpair.2.1 (by omega)) (H2Reads_later hyQ.1 (by omega)) (H2Reads_later hpair.2.2.1 (by omega)))
  intro k6 hk6 pending hPending
  have hk06 : n ≤ k6 := by omega
  have hk26 : k2 ≤ k6 := by omega
  have hacc6 := WideAccReads_later hacc hk06
  have hxQ6 := Access.readsLater hxQ.2 hk06
  have hlam6 := Limb4Reads_later hlam hk26
  apply Access.Safe.bind (advance_safe (LamReads_later hlam16 (show k2 ≤ k6 by omega))
    hacc6.1 (Limb4Reads_later hxQ.1 (by omega)))
  intro k8 hk8 xNew hxNew
  have hacc8 := WideAccReads_later hacc (show n ≤ k8 by omega)
  apply Access.Safe.bind (shadowDelta_safe false (LamReads_later hlam16 (show k2 ≤ k8 by omega)) (digits_reads (Limb4Reads_later hxQ.1 (by omega))) hxNew)
  intro k13 hk13 dS hdS
  apply Access.Safe.bind (Paired.nextSide_safe last (!sign) (LamReads_later hlam16 (show k2 ≤ k13 by omega))
    (Limb4Reads_later hxQ.1 (by omega)) (fun i => Access.readsLater (hxNew i) (by omega)) (H2Reads_later hyQ.1 (by omega)))
  intro k14 hk14 side hSide
  apply Access.Safe.bind (Last.emit_safe last (LamReads_later hlam16 (show k2 ≤ k14 by omega))
    (Limb4Reads_later hxQ.1 (by omega)) (fun i => Access.readsLater (hxNew i) (by omega))
    (fun i => Access.readsLater (hyt i) (by omega)))
  intro k15 hk15 tube hTube
  apply Access.Safe.pure
  intro k hk
  have haccK := WideAccReads_later hacc (show n ≤ k by omega)
  have hdSK := H2Reads_later hdS (by omega : k13 ≤ k)
  have hyQK := H2Reads_later hyQ.2 (show n ≤ k by omega)
  have hlo : Access.Reads k ((if sign then yQ.2.1 - dS.1 else dS.1 - yQ.2.1) - acc.y0.1) := by
    apply Access.minus _ haccK.2.1.1
    split
    · exact Access.minus hyQK.1 hdSK.1
    · exact Access.minus hdSK.1 hyQK.1
  have hhi : Access.Reads k ((if sign then (align yQ.2).2 - dS.2 else dS.2 - (align yQ.2).2) - (align acc.y0).2) := by
    apply Access.minus _ (align_reads haccK.2.1).2
    split
    · exact Access.minus (align_reads hyQK).2 hdSK.2
    · exact Access.minus hdSK.2 (align_reads hyQK).2
  exact ⟨⟨fun i => Access.readsLater (hxNew i) (by omega),
    haccK.2.1, hlo, hhi, Access.plus hlo (Access.times (Access.constReads _ _) hhi)⟩,
    Paired.SideReads_later hSide (by omega),H2Reads_later hPending (by omega),fun i => Access.readsLater (hTube i) hk⟩

/-! ### `montStep` Soundness & Completeness -/

private theorem eval_sWire (env : Environment Host) (sign : Bool) :
    (constWire (if sign then 1 else scalarPrime - 1)).eval env =
      ((if sign then (1 : ℤ) else -1) : Host) := by
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, constWire, Expression.eval]
    decide
  · simp [constWire, Expression.eval]

private theorem q_sub_one_dvd_32 : (32 : ℤ) ∣ ((q : ℤ) - 1) := by decide

private theorem shift259_mod_B4 : (2 ^ 264 : ℤ) ∣ (2 ^ 259 * (q : ℤ) - 2 ^ 132 * 2 ^ 127) := by
  obtain ⟨m, hm⟩ := q_sub_one_dvd_32
  refine ⟨m, ?_⟩
  have h1 : (2 ^ 259 : ℤ) * 32 = 2 ^ 264 := by norm_num
  have h2 : (2 ^ 132 : ℤ) * 2 ^ 127 = 2 ^ 259 := by norm_num
  nlinarith
private theorem cX3_mod_q : ((cX3 : ℤ) : Fq) = -(A_mont : Fq) := by decide

private theorem constMul4Ch0Z_q_abs_lt {k0 k1 : ℤ}
    (hk0 : 0 ≤ k0 ∧ k0 < 2 ^ 66) (hk1 : 0 ≤ k1 ∧ k1 < 2 ^ 66) :
    |mul4Ch0Z (q % 2 ^ 66 : ℕ) (q / 2 ^ 66 % 2 ^ 66 : ℕ) k0 k1| < 67 * 2 ^ 193 := by
  have hq0 : (0 : ℤ) ≤ (q % 2 ^ 66 : ℕ) ∧ ((q % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 := ⟨by positivity, by decide⟩
  have hq1 : (0 : ℤ) ≤ (q / 2 ^ 66 % 2 ^ 66 : ℕ) ∧ ((q / 2 ^ 66 % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 := ⟨by positivity, by decide⟩
  exact mul4Ch0Z_abs_lt hq0 hq1 (by rw [abs_of_nonneg hk0.1]; linarith) (by rw [abs_of_nonneg hk1.1]; exact hk1.2)

private theorem constMul4Ch1Z_q_abs_lt {k0 k1 k2 k3 : ℤ}
    (hk0 : 0 ≤ k0 ∧ k0 < 2 ^ 66) (hk1 : 0 ≤ k1 ∧ k1 < 2 ^ 66)
    (hk2 : 0 ≤ k2 ∧ k2 < 2 ^ 66) (hk3 : 0 ≤ k3 ∧ k3 < 2 ^ 62) :
    |mul4Ch1Z (q % 2 ^ 66 : ℕ) (q / 2 ^ 66 % 2 ^ 66 : ℕ)
      (q / 2 ^ 132 % 2 ^ 66 : ℕ) (q / 2 ^ 198 : ℕ) k0 k1 k2 k3| < 67 * 2 ^ 193 := by
  have hq0 : (0 : ℤ) ≤ (q % 2 ^ 66 : ℕ) ∧ ((q % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 := ⟨by positivity, by decide⟩
  have hq1 : (0 : ℤ) ≤ (q / 2 ^ 66 % 2 ^ 66 : ℕ) ∧ ((q / 2 ^ 66 % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 := ⟨by positivity, by decide⟩
  have hq2 : (0 : ℤ) ≤ (q / 2 ^ 132 % 2 ^ 66 : ℕ) ∧ ((q / 2 ^ 132 % 2 ^ 66 : ℕ) : ℤ) < 2 ^ 66 := ⟨by positivity, by decide⟩
  have hq3 : (0 : ℤ) ≤ (q / 2 ^ 198 : ℕ) ∧ ((q / 2 ^ 198 : ℕ) : ℤ) < 2 ^ 56 := ⟨by positivity, by decide⟩
  -- Swap roles of a and b using commutativity of mul4Ch1Z
  have hcomm : mul4Ch1Z (q % 2 ^ 66 : ℕ) (q / 2 ^ 66 % 2 ^ 66 : ℕ)
      (q / 2 ^ 132 % 2 ^ 66 : ℕ) (q / 2 ^ 198 : ℕ) k0 k1 k2 k3 =
      mul4Ch1Z k0 k1 k2 k3 (q % 2 ^ 66 : ℕ) (q / 2 ^ 66 % 2 ^ 66 : ℕ)
      (q / 2 ^ 132 % 2 ^ 66 : ℕ) (q / 2 ^ 198 : ℕ) := by
    unfold mul4Ch1Z; ring
  rw [hcomm]
  exact mul4Ch1Z_abs_lt hk0 hk1 hk2 hk3
    (by rw [abs_of_nonneg hq0.1]; linarith) (by rw [abs_of_nonneg hq1.1]; exact hq1.2)
    (by rw [abs_of_nonneg hq2.1]; exact hq2.2) (by rw [abs_of_nonneg hq3.1]; exact hq3.2)

private theorem q_decomp4_eq :
    ((q % 2 ^ 66 : ℕ) : ℤ) + 2 ^ 66 * ((q / 2 ^ 66 % 2 ^ 66 : ℕ) : ℤ) +
    2 ^ 132 * ((q / 2 ^ 132 % 2 ^ 66 : ℕ) : ℤ) + 2 ^ 198 * ((q / 2 ^ 198 : ℕ) : ℤ) = (q : ℤ) := by
  decide

private theorem witnessIR2_sound (env : Environment Host) (ir : Witgen.WitgenIR Host 2) :
    soundJudge env (witnessIR (fields 2) ir) (fun _ => True) := by
  intro n _; trivial

private theorem witnessIR3_sound (env : Environment Host) (ir : Witgen.WitgenIR Host 3) :
    soundJudge env (witnessIR (fields 3) ir) (fun _ => True) := by
  intro n _; trivial

private theorem witnessIR2_complete (env : ProverEnvironment Host) (ir : Witgen.WitgenIR Host 2) :
    completeJudge env (witnessIR (fields 2) ir)
      (fun v => ∀ i : Fin 2, (v[i]).eval env.toEnvironment = (ir.eval env)[i]) := by
  intro n h
  simp only [circuit_norm] at h ⊢
  exact h

private theorem witnessIR3_complete (env : ProverEnvironment Host) (ir : Witgen.WitgenIR Host 3) :
    completeJudge env (witnessIR (fields 3) ir)
      (fun v => ∀ i : Fin 3, (v[i]).eval env.toEnvironment = (ir.eval env)[i]) := by
  intro n h
  simp only [circuit_norm] at h ⊢
  exact h

private theorem D1_abs_lt {vlam vxP vxQ y0_nat vk1 step : ℕ} {s S_int vyQ_int : ℤ}
    (hstep : step ≤ 21) (hs : |s| = 1)
    (hlam : vlam < 2 ^ 254) (hxP : vxP < 2 ^ 254) (hxQ : vxQ < 2 ^ 254)
    (hy0 : y0_nat < q) (hS : |S_int| ≤ (step : ℤ) * 2 ^ 508)
    (hyQ : |vyQ_int| < q) (hk1 : vk1 < 2 ^ 260) :
    |(vlam : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + s * ((y0_nat : ℤ) + S_int) - vyQ_int - ((vk1 : ℤ) - 2 ^ 259) * (q : ℤ)| <
      (2 ^ 264 : ℤ) * (scalarPrime : ℤ) := by
  have h1 : |(vlam : ℤ) * ((vxQ : ℤ) - (vxP : ℤ))| < 2 ^ 508 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hdx_b : |(vxQ : ℤ) - (vxP : ℤ)| < 2 ^ 254 := by rw [abs_lt]; omega
    have hlam_z : (vlam : ℤ) < 2 ^ 254 := by exact_mod_cast hlam
    have := mul_lt_mul'' hlam_z hdx_b (by positivity) (abs_nonneg _)
    linarith [show (2 ^ 254 : ℤ) * 2 ^ 254 = 2 ^ 508 by norm_num]
  have hstep_z : (step : ℤ) ≤ 21 := by exact_mod_cast hstep
  have hS21 : |S_int| ≤ 21 * 2 ^ 508 := by
    have : (step : ℤ) * 2 ^ 508 ≤ 21 * 2 ^ 508 := mul_le_mul_of_nonneg_right hstep_z (by positivity)
    linarith
  have h2 : |s * ((y0_nat : ℤ) + S_int)| ≤ (q : ℤ) + 21 * 2 ^ 508 := by
    rw [abs_mul, hs, one_mul]
    have := abs_add_le (y0_nat : ℤ) S_int
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℤ) y0_nat)] at this
    have hy0_z : (y0_nat : ℤ) < q := by exact_mod_cast hy0
    linarith
  have h3 : |((vk1 : ℤ) - 2 ^ 259) * (q : ℤ)| ≤ 2 ^ 259 * (q : ℤ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) q)]
    have : |(vk1 : ℤ) - 2 ^ 259| ≤ 2 ^ 259 := by rw [abs_le]; omega
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (α := ℤ) q)
  have htri1 := abs_sub ((vlam : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + s * ((y0_nat : ℤ) + S_int) - vyQ_int) (((vk1 : ℤ) - 2 ^ 259) * (q : ℤ))
  have htri2 := abs_sub ((vlam : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + s * ((y0_nat : ℤ) + S_int)) vyQ_int
  have htri3 := abs_add_le ((vlam : ℤ) * ((vxQ : ℤ) - (vxP : ℤ))) (s * ((y0_nat : ℤ) + S_int))
  have hq_254 : (q : ℤ) < 2 ^ 254 := by decide
  have hsp_gt : (2 ^ 254 : ℤ) < scalarPrime := by decide
  have hq_mul : (2 ^ 259 : ℤ) * (q : ℤ) < 2 ^ 259 * 2 ^ 254 :=
    mul_lt_mul_of_pos_left hq_254 (by positivity)
  have hsp_mul : (2 ^ 264 : ℤ) * 2 ^ 254 < (2 ^ 264 : ℤ) * (scalarPrime : ℤ) :=
    mul_lt_mul_of_pos_left hsp_gt (by positivity)
  have hnum : (2 ^ 508 : ℤ) + (2 ^ 254 + 21 * 2 ^ 508) + 2 ^ 254 + 2 ^ 259 * 2 ^ 254 < 2 ^ 264 * 2 ^ 254 := by norm_num
  linarith

private theorem crt16_unique {D : ℤ} (habs : |D| < (2 ^ 256 : ℤ) * (scalarPrime : ℤ))
    (hp : (D : Host) = 0) (hb : (2 ^ 256 : ℤ) ∣ D) : D = 0 := by
  have hp_dvd : (scalarPrime : ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd D scalarPrime).mp hp
  have hcop : IsCoprime (2 ^ 256 : ℤ) (scalarPrime : ℤ) := by
    have hcop_nat : Nat.Coprime (2 ^ 256) scalarPrime := by decide
    exact_mod_cast hcop_nat.isCoprime
  have hprod_dvd : (2 ^ 256 : ℤ) * (scalarPrime : ℤ) ∣ D := hcop.mul_dvd hb hp_dvd
  by_contra hne
  have hle : (2 ^ 256 : ℤ) * (scalarPrime : ℤ) ≤ |D| := Int.le_abs_of_dvd hne hprod_dvd
  omega

private theorem D2_abs_lt_256 {vlam vxP vxQ vxNew vk2 : ℕ}
    (hlam : vlam < 2 ^ 254) (hxP : vxP < 2 ^ 254) (hxQ : vxQ < 2 ^ 254)
    (hxNew : vxNew < 2 ^ 254) (hk2 : vk2 < 2 ^ 254) :
    |(vlam : ℤ) * (vlam : ℤ) + (cX3 : ℤ) - (vxP : ℤ) - (vxQ : ℤ) - (vxNew : ℤ) - (vk2 : ℤ) * (q : ℤ)| <
      (2 ^ 256 : ℤ) * (scalarPrime : ℤ) := by
  have h1 : (0 : ℤ) ≤ (vlam : ℤ) * (vlam : ℤ) ∧ (vlam : ℤ) * (vlam : ℤ) < 2 ^ 508 := by
    have hlam_z : (vlam : ℤ) < 2 ^ 254 := by exact_mod_cast hlam
    exact ⟨by positivity, by
      have := mul_lt_mul'' hlam_z hlam_z (by positivity) (by positivity)
      linarith [show (2 ^ 254 : ℤ) * 2 ^ 254 = 2 ^ 508 by norm_num]⟩
  have hcX3_b : (0 : ℤ) ≤ (cX3 : ℤ) ∧ (cX3 : ℤ) < 4 * 2 ^ 254 := ⟨by positivity, by decide⟩
  have hk2q_b : (0 : ℤ) ≤ (vk2 : ℤ) * (q : ℤ) ∧ (vk2 : ℤ) * (q : ℤ) < 2 ^ 508 := by
    have hvk2_z : (vk2 : ℤ) < 2 ^ 254 := by exact_mod_cast hk2
    have hq_254 : (q : ℤ) < 2 ^ 254 := by decide
    exact ⟨by positivity, by
      have := mul_lt_mul'' hvk2_z hq_254 (by positivity) (by positivity)
      linarith [show (2 ^ 254 : ℤ) * 2 ^ 254 = 2 ^ 508 by norm_num]⟩
  have hsp : (2 ^ 254 : ℤ) < scalarPrime := by decide
  have hsp_mul : (2 ^ 256 : ℤ) * 2 ^ 254 < (2 ^ 256 : ℤ) * (scalarPrime : ℤ) :=
    mul_lt_mul_of_pos_left hsp (by positivity)
  have hnum : (2 ^ 508 : ℤ) + 4 * 2 ^ 254 + 2 ^ 508 + 3 * 2 ^ 254 < 2 ^ 256 * 2 ^ 254 := by norm_num
  rw [abs_lt]; constructor <;> linarith

private theorem D2_abs_lt {vlam vxP vxQ vxNew vk2 : ℕ}
    (hlam : vlam < 2 ^ 254) (hxP : vxP < 2 ^ 254) (hxQ : vxQ < 2 ^ 254)
    (hxNew : vxNew < 2 ^ 254) (hk2 : vk2 < 2 ^ 254) :
    |(vlam : ℤ) * (vlam : ℤ) + (cX3 : ℤ) - (vxP : ℤ) - (vxQ : ℤ) - (vxNew : ℤ) - (vk2 : ℤ) * (q : ℤ)| <
      (2 ^ 264 : ℤ) * (scalarPrime : ℤ) := by
  have h1 : (0 : ℤ) ≤ (vlam : ℤ) * (vlam : ℤ) ∧ (vlam : ℤ) * (vlam : ℤ) < 2 ^ 508 := by
    have hlam_z : (vlam : ℤ) < 2 ^ 254 := by exact_mod_cast hlam
    exact ⟨by positivity, by
      have := mul_lt_mul'' hlam_z hlam_z (by positivity) (by positivity)
      linarith [show (2 ^ 254 : ℤ) * 2 ^ 254 = 2 ^ 508 by norm_num]⟩
  have hcX3_b : (0 : ℤ) ≤ (cX3 : ℤ) ∧ (cX3 : ℤ) < 4 * 2 ^ 254 := ⟨by positivity, by decide⟩
  have hk2q_b : (0 : ℤ) ≤ (vk2 : ℤ) * (q : ℤ) ∧ (vk2 : ℤ) * (q : ℤ) < 2 ^ 508 := by
    have hvk2_z : (vk2 : ℤ) < 2 ^ 254 := by exact_mod_cast hk2
    have hq_254 : (q : ℤ) < 2 ^ 254 := by decide
    exact ⟨by positivity, by
      have := mul_lt_mul'' hvk2_z hq_254 (by positivity) (by positivity)
      linarith [show (2 ^ 254 : ℤ) * 2 ^ 254 = 2 ^ 508 by norm_num]⟩
  have hxP_z : (0 : ℤ) ≤ vxP ∧ (vxP : ℤ) < 2 ^ 254 := ⟨by positivity, by exact_mod_cast hxP⟩
  have hxQ_z : (0 : ℤ) ≤ vxQ ∧ (vxQ : ℤ) < 2 ^ 254 := ⟨by positivity, by exact_mod_cast hxQ⟩
  have hxN_z : (0 : ℤ) ≤ vxNew ∧ (vxNew : ℤ) < 2 ^ 254 := ⟨by positivity, by exact_mod_cast hxNew⟩
  have hsp_gt : (2 ^ 254 : ℤ) < scalarPrime := by decide
  have hsp_mul : (2 ^ 264 : ℤ) * 2 ^ 254 < (2 ^ 264 : ℤ) * (scalarPrime : ℤ) :=
    mul_lt_mul_of_pos_left hsp_gt (by positivity)
  have hnum : (2 ^ 508 : ℤ) + 4 * 2 ^ 254 + 3 * 2 ^ 254 + 2 ^ 508 < 2 ^ 264 * 2 ^ 254 := by norm_num
  rw [abs_lt]; constructor <;> linarith

private theorem wire_sub_eval_z (env : Environment Host) (a b : Wire) :
    (a - b).eval env = (((((a.eval env).val : ℤ) - ((b.eval env).val : ℤ)) : ℤ) : Host) := by
  simp only [circuit_norm, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem wire_eval_z (env : Environment Host) (a : Wire) :
    a.eval env = (((a.eval env).val : ℤ) : Host) := by
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem limb4_lt_254 {env : Environment Host} {x : Limb4} {v : ℕ} (hx : Limb4At env x v) :
    v < 2 ^ 254 := by
  have := hx.1; have := hx.2.1; have := hx.2.2.1; have := hx.2.2.2.1; have := hx.2.2.2.2; omega

private theorem limb4Wide_lt_260 {env : Environment Host} {x : Limb4} {v : ℕ} (hx : Limb4AtWide env x v) :
    v < 2 ^ 260 := by
  have := hx.1; have := hx.2.1; have := hx.2.2.1; have := hx.2.2.2.1; have := hx.2.2.2.2; omega

set_option maxHeartbeats 1600000 in
theorem montStepB_sound (env : Environment Host) (cBits : ℕ) (hc : 2 ^ cBits < scalarPrime) (hc_lo : 1 ≤ cBits) (hc_hi : cBits ≤ 80)
    (sign last : Bool) (acc : PairedAcc) (xQ : Paired.LiftX) (yQ : Paired.LiftY) (yt : Last.Four)
    (step : ℕ) (hslt : step < 20) (hsign : sign = decide (step % 2 = 0)) (hlast : last = decide (step+1=20))
    (hnum0 : (67 * 2 ^ 193 : ℤ) + 2 ^ 132 + (step : ℤ) * (67 * 2 ^ 193) + 2 ^ 132 + 67 * 2 ^ 193 < 2 ^ (132 + cBits - 1))
    (hnum1 : (67 * 2 ^ 193 : ℤ) + 2 ^ 122 + (step : ℤ) * (67 * 2 ^ 193) + 2 ^ 122 + 67 * 2 ^ 193 + 2 ^ 127 + 2 ^ (cBits - 1) < 2 ^ (132 + cBits - 1))
    (P Q : Point) (y0_nat : ℕ)
    (hpair : PairedAt env acc step P y0_nat)
    (hQ_sub : InSubgroupG Q) (hQ_ne : Q ≠ Specs.BabyJubJub.zero)
    (vxQ : ℕ) (hxQ : Paired.LiftXAt env xQ vxQ) (hxQ_eq : (vxQ : Fq) = (edToMont Q).u)
    (vyQ_int : ℤ) (hyQ_abs : |vyQ_int| < q) (hyQ : Paired.LiftYAt env yQ vyQ_int)
    (hyQ_eq : (vyQ_int : Fq) = (edToMont Q).v)
    (hyt : last = true → Parts env yt 88 (vyQ_int:Fq)) :
    soundJudge env (montStepB cBits hc sign last acc xQ yQ yt) (fun accNew =>
      PairedAt env accNew (step + 1) (add P Q) y0_nat) := by
  obtain ⟨X,Y,E,hxP',hSide,hPending,hE,_,hlegal⟩ := hpair
  have hstep : step ≤ 21 := by omega
  obtain ⟨hxQ,hpack_xQ,hvxQ_lt⟩ := hxQ
  obtain ⟨hyQAt,hyQ⟩ := hyQ
  specialize hSide (by omega)
  rw [← hsign] at hSide
  unfold montStepB; dsimp only
  apply soundJudge.bind (witnessIR1_sound env _)
  intro slW _
  apply soundJudge.bind (unpack4_16_sound env slW[0])
  intro lamPair ⟨hlam, hlam16⟩
  let lam := lamPair.1
  let vlam := (slW[0].eval env).val
  apply soundJudge.bind (Paired.slope_sound env sign hlam16 hxQ hxP' (by omega) hSide hyQAt hPending
    (fun he => hE (by simpa [he] using hsign.symm)))
  intro pending ⟨f,hf,hf0,hstepOK⟩
  apply soundJudge.bind (advance_sound env hlam16 hxP' hxQ)
  intro xNew hxNew'
  apply soundJudge.bind (shadowDelta_sound env false hlam16 hxQ hxNew' (by omega))
  intro dS ⟨dS0_int,dS1_int,hdS0,hdS1,hdS0_b,hdS1_b,hdSeq⟩
  apply soundJudge.bind (Paired.nextSide_sound env last (!sign) hlam16 hxQ hxNew' (by omega) hyQAt)
  intro side hSideNew
  apply soundJudge.bind (Last.emit_sound env last hlam16 hxQ hxNew' (by omega) hyt)
  intro tube hTube
  apply soundJudge.pure
  rw [← next_parity hsign] at hSideNew
  refine ⟨_,_,f,hxNew',fun hn => hSideNew (by simp [hlast,hn]),hf,?_,fun eq => hTube (by simp [hlast, eq]),?_⟩
  · intro he
    exact hf0 (by rw [hsign]; simp; omega)
  intro hF
  obtain ⟨he,hD1_fq⟩ := hstepOK hF
  obtain ⟨rfl,rfl,S_int,S0_int,S1_int,hacc⟩ := hlegal he
  obtain ⟨hP_coset, hxP, hy0_lt, hy0_at, hvP_eq,
          hS_bound, hS0_bound, hS1_bound, hS_mod, hS0_eval, hS1_eval, hSP_eval⟩ := hacc
  have hSum := sum_at (step:=step) (by omega) hS0_eval hS1_eval hS0_bound hS1_bound hS_mod
  have hy0At := hy0_at
  obtain ⟨y0_lo, y0_hi, hy0_lo_b, hy0_hi_b, hy0_sum, hy0_1, hy0_2⟩ := hy0_at
  obtain ⟨yQ_lo, yQ_hi, hyQ_lo_b, hyQ_hi_b, hyQ_sum, hyQ_1, hyQ_2⟩ := hyQ
  have hPQ_coset : InCosetP4 (add P Q) := coset_add_subgroup hP_coset hQ_sub
  have hu_ne : (edToMont P).u ≠ (edToMont Q).u := coset_u_ne_subgroup hP_coset hQ_sub hQ_ne
  have hmont_add : edToMont (add P Q) = montAdd (edToMont P) (edToMont Q) :=
    edToMont_add hP_coset.1 hQ_sub.1 (coset_y_ne_one hP_coset) (coset_x_ne_zero hP_coset)
      (subgroup_y_ne_one hQ_sub hQ_ne) (subgroup_x_ne_zero hQ_sub hQ_ne)
      (coset_y_ne_one hPQ_coset) (coset_x_ne_zero hPQ_coset) hu_ne
  have hs_eq : (if sign then (1 : ℤ) else -1) = (if step % 2 = 0 then (1 : ℤ) else -1) := by
    rw [hsign]; by_cases h : step % 2 = 0 <;> simp [h]
  let s : ℤ := if sign then 1 else -1
  have hs_abs : |s| = 1 := by cases sign <;> simp [s]
  have hs_sq : s * s = 1 := by cases sign <;> simp [s]
  have hlam_fq : (vlam : Fq) = ((edToMont Q).v - (edToMont P).v) / ((edToMont Q).u - (edToMont P).u) := by
    rw [hxQ_eq,hyQ_eq] at hD1_fq
    rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hu_ne))]
    change ((edToMont Q).u - (edToMont P).u) * (vlam:Fq) + _ - _ = 0 at hD1_fq
    linear_combination hD1_fq
  have heb : (vlam:Fq)*vlam - (edToMont P).u - vxQ - 168698 = (edToMont (add P Q)).u := by
    rw [hmont_add,hxQ_eq,hlam_fq]; dsimp only [montAdd, A_mont]; ring
  have hxNew : WideAt env xNew (step+1) (edToMont (add P Q)).u := by rw [← heb]; exact hxNew'
  change ((dS0_int + 2 ^ 127 * dS1_int : ℤ):Fq) = ((vxQ:Fq) - ((vlam:Fq)*vlam - (edToMont P).u - vxQ - 168698))*vlam at hdSeq
  rw [heb] at hdSeq
  refine ⟨heb,?_,?_⟩
  · change ((vxQ:Fq) - ((vlam:Fq)*vlam - (edToMont P).u - vxQ - 168698))*vlam - vyQ_int = _
    rw [heb,hxQ_eq,hyQ_eq,hmont_add]; dsimp only [montAdd]; rw [← hlam_fq]
    have hz := (eq_div_iff (sub_ne_zero.mpr (Ne.symm hu_ne))).mp hlam_fq
    linear_combination hz
  let dS_int : ℤ := dS0_int + 2 ^ 127 * dS1_int
  change |dS0_int| < 401091735847043972775273738248354185589541867248185091691223449 at hdS0_b
  change |dS1_int| < 401091735847043972775273738248354185589541867248185091691223449 at hdS1_b
  let S0_new := s * (yQ_lo - dS0_int) - y0_lo
  let S1_new := s * (32*yQ_hi - dS1_int) - 32*y0_hi
  let S_new := S0_new + 2 ^ 127 * S1_new
  have h0 : |S0_new| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134 := by
    rw [abs_lt] at hy0_lo_b hyQ_lo_b hdS0_b
    rw [abs_le]
    cases sign <;> simp only [S0_new,s,Bool.false_eq_true,if_false,if_true] <;> omega
  have h1 : |S1_new| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134 := by
    rw [abs_lt] at hy0_hi_b hyQ_hi_b hdS1_b
    rw [abs_le]
    cases sign <;> simp only [S1_new,s,Bool.false_eq_true,if_false,if_true] <;> omega
  have hSnew : |S_new| ≤ (q:ℤ) * 2 ^ 254 := by
    rw [abs_le] at h0 h1 ⊢
    have hq : 2 ^ 253 < (q:ℤ) := by decide
    dsimp only [S_new]; omega
  refine ⟨S_new, S0_new, S1_new, hPQ_coset, hxNew, hy0_lt,
    ⟨y0_lo, y0_hi, hy0_lo_b, hy0_hi_b, hy0_sum, hy0_1, hy0_2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsign_next : (if (step + 1) % 2 = 0 then (1 : ℤ) else -1) = -s := by
      dsimp only [s]; rw [hs_eq]
      by_cases h : step % 2 = 0
      · have h1 : (step + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (step + 1) % 2 = 0 := by omega
        simp [h, h1]
    rw [hsign_next, hmont_add]; dsimp only [montAdd]
    have hval : (-s) * ((y0_nat : ℤ) + S_new) = dS_int - vyQ_int := by
      rw [← hy0_sum, ← hyQ_sum]
      dsimp only [S_new,S0_new,S1_new,dS_int]
      cases sign <;> simp only [s,Bool.false_eq_true,if_false,if_true] <;> ring
    rw [hval, Int.cast_sub,hyQ_eq]
    have hdS_fq : (dS_int : Fq) = (vlam : Fq) * ((edToMont Q).u - (edToMont (add P Q)).u) := by
      rw [mul_comm, ← hxQ_eq]; exact hdSeq
    have hz := (eq_div_iff (sub_ne_zero.mpr (Ne.symm hu_ne))).mp hlam_fq
    rw [hdS_fq,hmont_add]; dsimp only [montAdd]
    rw [← hlam_fq]
    linear_combination hz
  · have hq : (q:ℤ) * 2 ^ 254 ≤ 2 ^ 508 := by unfold q; norm_num
    omega
  · exact h0
  · exact h1
  · rfl
  · cases sign <;> simp only [s,S0_new,circuit_norm,hy0_1,hyQ_1,hdS0,Bool.false_eq_true,if_true,if_false] <;> push_cast <;> ring
  · cases sign <;> simp only [s,S1_new,align,circuit_norm,constWire,hy0_2,hyQ_2,hdS1,Bool.false_eq_true,if_true,if_false] <;> push_cast <;> ring
  · cases sign <;> simp only [s,S_new,S0_new,S1_new,align,circuit_norm,constWire,hy0_1,hy0_2,hyQ_1,hyQ_2,hdS0,hdS1,Bool.false_eq_true,if_true,if_false] <;> push_cast <;> ring

private theorem host_val_mod256_of_lt {n : ℕ} (hn : n < 2 ^ 254) :
    ((n : Host).val % 2 ^ 256) = n := by
  have hp : n < scalarPrime := lt_trans hn (by decide)
  rw [ZMod.val_natCast_of_lt hp, Nat.mod_eq_of_lt (lt_trans hn (by norm_num))]

private theorem host_val_add_shift {z : ℤ} {B : ℕ} (hB : 2 * B < scalarPrime) (hB256 : 2 * B < 2 ^ 256)
    (hz : |z| < (B : ℤ)) :
    ((((z : Host) + (B : Host)).val % 2 ^ 256 : ℕ) : ℤ) = z + (B : ℤ) := by
  have hnn : 0 ≤ z + (B : ℤ) := by rw [abs_lt] at hz; omega
  have hlt : (z + (B : ℤ)).toNat < 2 * B := by rw [abs_lt] at hz; omega
  have hcast : ((z : Host) + (B : Host)) = (((z + (B : ℤ)).toNat : ℕ) : Host) := by
    have h1 : ((z + (B : ℤ)).toNat : ℤ) = z + (B : ℤ) := Int.toNat_of_nonneg hnn
    have h2 : (((z + (B : ℤ)).toNat : ℕ) : Host) = (((z + (B : ℤ)).toNat : ℤ) : Host) := (Int.cast_natCast _).symm
    rw [h2, h1, Int.cast_add, Int.cast_natCast]
  rw [hcast, ZMod.val_natCast_of_lt (lt_trans hlt hB), Nat.mod_eq_of_lt (lt_trans hlt hB256)]
  exact Int.toNat_of_nonneg hnn

private theorem vk2_div_lt_254 {vlam vxP vxQ : ℕ} (hlam : vlam < q) :
    (vlam * vlam + cX3 - (vxP + vxQ)) / q < 2 ^ 254 := by
  have hq_pos : 0 < q := by decide
  have h1 : vlam * vlam < q * q := Nat.mul_lt_mul'' hlam hlam
  have h2 : cX3 < 4 * q := by decide
  have h3 : q + 4 < 2 ^ 254 := by decide
  have h4 : vlam * vlam + cX3 - (vxP + vxQ) ≤ vlam * vlam + cX3 := Nat.sub_le _ _
  have h5 : vlam * vlam + cX3 < (q + 4) * q := by nlinarith
  have h6 : (q + 4) * q < 2 ^ 254 * q := Nat.mul_lt_mul_of_pos_right h3 hq_pos
  exact Nat.div_lt_of_lt_mul (by linarith)

private theorem S_abs_lt_513 {S_int : ℤ} {step : ℕ} (hstep : step ≤ 21)
    (hS : |S_int| ≤ (step : ℤ) * (q : ℤ) * 2 ^ 254) :
    |S_int| ≤ 21 * (q : ℤ) * 2 ^ 254 ∧ |S_int| < 2 ^ 513 := by
  have h21 : |S_int| ≤ 21 * (q : ℤ) * 2 ^ 254 := by
    have : (step : ℤ) * ((q : ℤ) * 2 ^ 254) ≤ 21 * ((q : ℤ) * 2 ^ 254) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hstep) (by positivity)
    linarith
  have hq254 : (q : ℤ) < 2 ^ 254 := by decide
  have hlt1 : 21 * (q : ℤ) * 2 ^ 254 < 21 * 2 ^ 254 * 2 ^ 254 := by
    have := mul_lt_mul_of_pos_left hq254 (by positivity : (0 : ℤ) < 21)
    exact mul_lt_mul_of_pos_right this (by positivity)
  have hlt2 : (21 : ℤ) * 2 ^ 254 * 2 ^ 254 < 2 ^ 513 := by norm_num
  exact ⟨h21, by linarith⟩

private theorem crt4Slope_get0 (env : ProverEnvironment Host)
    (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire)
    (slW : Vector Wire 1)
    (hslW : ∀ i : Fin 1, (slW[i]).eval env.toEnvironment = ((crt4SlopeIR sign xPrev xQ y0P yQP S0 S1 SP).eval env)[i]) :
    (slW[0]).eval env.toEnvironment = (crt4SlopeValue sign xPrev xQ y0P yQP S0 S1 SP env)[0] := by
  have h0 := hslW ⟨0, by omega⟩
  rw [eval_crt4SlopeIR] at h0
  exact h0

private theorem crt4Slope_hsl0_of_eq {a : Host} {r : ℕ × ℕ} {v : Vector Host 3}
    (h1 : a = v[0])
    (h2 : v = #v[((r.1 % 2 ^ 254 : ℕ) : Host), ((r.2 % 2 ^ 132 : ℕ) : Host), (((r.2 / 2 ^ 132) % 2 ^ 128 : ℕ) : Host)])
    (hlam : r.1 < 2 ^ 254) :
    a = (r.1 : Host) := by
  subst h2
  change a = ((r.1 % 2 ^ 254 : ℕ) : Host) at h1
  rw [h1, Nat.mod_eq_of_lt hlam]

private theorem crt4SlopeValue_eq_vec (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire) (env : ProverEnvironment Host) :
    crt4SlopeValue sign xPrev xQ y0P yQP S0 S1 SP env =
      let r := crt4SlopeRaw sign
        (WitgenNat.lval (recoverWideXRawList (fun i => ((xPrev i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96)))
        ((xQ.eval env.toEnvironment).val % 2 ^ 256)
        ((y0P.eval env.toEnvironment).val % 2 ^ 256)
        (((yQP + constWire q).eval env.toEnvironment).val % 2 ^ 256)
        (((S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
        (((S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
        ((SP.eval env.toEnvironment).val % 2 ^ 256)
      #v[((r.1 % 2 ^ 254 : ℕ) : Host), ((r.2 % 2 ^ 132 : ℕ) : Host), (((r.2 / 2 ^ 132) % 2 ^ 128 : ℕ) : Host)] := rfl

private theorem crt4Slope_hsl0_val_direct {a : Host} {v : Vector Host 3} {r r' : ℕ × ℕ}
    (h1 : a = v[0])
    (h2 : v = #v[((r'.1 % 2 ^ 254 : ℕ) : Host), ((r'.2 % 2 ^ 132 : ℕ) : Host), (((r'.2 / 2 ^ 132) % 2 ^ 128 : ℕ) : Host)])
    (hr : r' = r)
    (hlam : r.1 < 2 ^ 254) :
    a.val = r.1 := by
  subst hr; subst h2
  change a = ((r'.1 % 2 ^ 254 : ℕ) : Host) at h1
  rw [h1, Nat.mod_eq_of_lt hlam]
  exact ZMod.val_natCast_of_lt (lt_trans hlam (by decide))

private theorem crt4Slope_hsl0_val_of_eq {a : Host} {r : ℕ × ℕ} {v : Vector Host 3}
    (h1 : a = v[0])
    (h2 : v = #v[((r.1 % 2 ^ 254 : ℕ) : Host), ((r.2 % 2 ^ 132 : ℕ) : Host), (((r.2 / 2 ^ 132) % 2 ^ 128 : ℕ) : Host)])
    (hlam : r.1 < 2 ^ 254) :
    a.val = r.1 := by
  have h := crt4Slope_hsl0_of_eq h1 h2 hlam
  rw [h]; exact ZMod.val_natCast_of_lt (lt_trans hlam (by decide))

private theorem crt4Slope_eval_eq (env : ProverEnvironment Host)
    (sign : Bool) (xPrev : Fin 8 → Wire) (xQ y0P yQP S0 S1 SP : Wire)
    (vxP vxQ y0_nat vyQU vs0u vs1u vsp : ℕ)
    (hxPrev : WitgenNat.lval (recoverWideXRawList (fun i => ((xPrev i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96)) = vxP)
    (hxQ : (xQ.eval env.toEnvironment).val % 2 ^ 256 = vxQ)
    (hy0 : (y0P.eval env.toEnvironment).val % 2 ^ 256 = y0_nat)
    (hvyQU : ((yQP + constWire q).eval env.toEnvironment).val % 2 ^ 256 = vyQU)
    (hvs0 : ((S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256 = vs0u)
    (hvs1 : ((S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256 = vs1u)
    (hvsp : (SP.eval env.toEnvironment).val % 2 ^ 256 = vsp)
    (slW : Vector Wire 1)
    (hslW : ∀ i : Fin 1, (slW[i]).eval env.toEnvironment = ((crt4SlopeIR sign xPrev xQ y0P yQP S0 S1 SP).eval env)[i])
    (hlam_lt : (crt4SlopeRaw sign vxP vxQ y0_nat vyQU vs0u vs1u vsp).1 < 2 ^ 254) :
    (slW[0].eval env.toEnvironment).val = (crt4SlopeRaw sign vxP vxQ y0_nat vyQU vs0u vs1u vsp).1 := by
  have h0 := crt4Slope_get0 env sign xPrev xQ y0P yQP S0 S1 SP slW hslW
  have hv := crt4SlopeValue_eq_vec sign xPrev xQ y0P yQP S0 S1 SP env
  rw [h0, hv]
  dsimp only []
  rw [hxPrev, hxQ, hy0, hvyQU, hvs0, hvs1, hvsp]
  change (((crt4SlopeRaw sign vxP vxQ y0_nat vyQU vs0u vs1u vsp).1 % 2 ^ 254 : ℕ) : Host).val = _
  rw [Nat.mod_eq_of_lt hlam_lt]
  exact ZMod.val_natCast_of_lt (lt_trans hlam_lt (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem montStepB_complete (env : ProverEnvironment Host) (cBits : ℕ) (hc : 2 ^ cBits < scalarPrime) (hc_lo : 1 ≤ cBits) (hc_hi : cBits ≤ 80)
    (sign last : Bool) (acc : PairedAcc) (xQ : Paired.LiftX) (yQ : Paired.LiftY) (yt : Last.Four)
    (step : ℕ) (hslt : step < 20) (hsign : sign = decide (step % 2 = 0)) (hlast : last = decide (step+1=20))
    (hnum0 : (67 * 2 ^ 193 : ℤ) + 2 ^ 132 + (step : ℤ) * (67 * 2 ^ 193) + 2 ^ 132 + 67 * 2 ^ 193 < 2 ^ (132 + cBits - 1))
    (hnum1 : (67 * 2 ^ 193 : ℤ) + 2 ^ 122 + (step : ℤ) * (67 * 2 ^ 193) + 2 ^ 122 + 67 * 2 ^ 193 + 2 ^ 127 + 2 ^ (cBits - 1) < 2 ^ (132 + cBits - 1))
    (P Q : Point) (y0_nat : ℕ)
    (hpair : PairStrong env.toEnvironment acc step P y0_nat)
    (hQ_sub : InSubgroupG Q) (hQ_ne : Q ≠ Specs.BabyJubJub.zero)
    (vxQ : ℕ) (hxQ : Paired.LiftXAt env.toEnvironment xQ vxQ) (hxQ_eq : (vxQ : Fq) = (edToMont Q).u)
    (vyQ_int : ℤ) (hyQ_abs : |vyQ_int| < q) (hyQ : Paired.LiftYAt env.toEnvironment yQ vyQ_int)
    (hyQ_eq : (vyQ_int : Fq) = (edToMont Q).v)
    (hyt : last = true → Parts env.toEnvironment yt 88 (vyQ_int:Fq)) :
    completeJudge env (montStepB cBits hc sign last acc xQ yQ yt) (fun accNew =>
      PairStrong env.toEnvironment accNew (step + 1) (add P Q) y0_nat) := by
  obtain ⟨S_int,S0_int,S1_int,hacc,hS_tight,hSide,hPending,_⟩ := hpair
  have hstep : step ≤ 21 := by omega
  obtain ⟨hxQ,hpack_xQ,hvxQ_lt⟩ := hxQ
  obtain ⟨hyQAt,hyQ⟩ := hyQ
  specialize hSide (by omega)
  rw [← hsign] at hSide
  obtain ⟨hP_coset, hxP, hy0_lt, hy0_at, hvP_eq,
          hS_bound, hS0_bound, hS1_bound, hS_mod, hS0_eval, hS1_eval, hSP_eval⟩ := hacc
  have hSum := sum_at (step:=step) (by omega) hS0_eval hS1_eval hS0_bound hS1_bound hS_mod
  have hy0At := hy0_at
  obtain ⟨y0_lo, y0_hi, hy0_lo_b, hy0_hi_b, hy0_sum, hy0_1, hy0_2⟩ := hy0_at
  obtain ⟨yQ_lo, yQ_hi, hyQ_lo_b, hyQ_hi_b, hyQ_sum, hyQ_1, hyQ_2⟩ := hyQ
  have hPQ_coset : InCosetP4 (add P Q) := coset_add_subgroup hP_coset hQ_sub
  have hu_ne : (edToMont P).u ≠ (edToMont Q).u := coset_u_ne_subgroup hP_coset hQ_sub hQ_ne
  have hmont_add : edToMont (add P Q) = montAdd (edToMont P) (edToMont Q) :=
    edToMont_add hP_coset.1 hQ_sub.1 (coset_y_ne_one hP_coset) (coset_x_ne_zero hP_coset)
      (subgroup_y_ne_one hQ_sub hQ_ne) (subgroup_x_ne_zero hQ_sub hQ_ne)
      (coset_y_ne_one hPQ_coset) (coset_x_ne_zero hPQ_coset) hu_ne
  have hs_eq : (if sign then (1 : ℤ) else -1) = (if step % 2 = 0 then (1 : ℤ) else -1) := by
    rw [hsign]; by_cases h : step % 2 = 0 <;> simp [h]
  let s : ℤ := if sign then 1 else -1
  have hs_abs : |s| = 1 := by cases sign <;> simp [s]
  have hs_sq : s * s = 1 := by cases sign <;> simp [s]
  have ⟨vW, hvW_ev, hvW_b, hvW_fq⟩ := hxP
  let vsW : Fin 8 → ℕ := fun i => ((acc.x i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96
  have hvW_72 : ∀ i, |vW i| < 2 ^ 72 := fun i => by
    have hb := hvW_b i; have hst : (step : ℤ) ≤ 20 := by omega
    have : (2 ^ 66 + (step : ℤ) * (2 ^ 67 + 2 ^ 66 + 2 ^ 33) : ℤ) < 2 ^ 72 := by nlinarith
    exact lt_trans hb this
  have hvsW : ∀ i, (vsW i : ℤ) = vW i + 2 ^ 72 := fun i => by
    have hlt := abs_lt.mp (hvW_72 i)
    have hnn : 0 ≤ vW i + 2 ^ 72 := by omega
    have hlt73 : vW i + 2 ^ 72 < 2 ^ 73 := by omega
    have hcast : (acc.x i + constWire (2 ^ 72)).eval env.toEnvironment = (((vW i + 2 ^ 72).toNat : ℕ) : Host) := by
      simp only [Expression.eval, constWire, hvW_ev i]
      have htn : ((vW i + 2 ^ 72).toNat : ℤ) = vW i + 2 ^ 72 := Int.toNat_of_nonneg hnn
      have hcastZ : (((vW i + 2 ^ 72).toNat : ℕ) : Host) = ((vW i + 2 ^ 72 : ℤ) : Host) := by
        conv_rhs => rw [← htn]
        exact (Int.cast_natCast (R := Host) (vW i + 2 ^ 72).toNat).symm
      rw [hcastZ]; push_cast; ring
    dsimp only [vsW]
    have hval_eq : (((vW i + 2 ^ 72).toNat : ℕ) : Host).val = (vW i + 2 ^ 72).toNat :=
      ZMod.val_natCast_of_lt (lt_trans (by omega : (vW i + 2 ^ 72).toNat < 2 ^ 73) (by norm_num [scalarPrime]))
    rw [hcast, hval_eq, Nat.mod_eq_of_lt (by omega)]
    exact Int.toNat_of_nonneg hnn
  have hxRec := recoverWideXRawList_spec hvW_72 hvsW hvW_fq
  let vxP : ℕ := WitgenNat.lval (recoverWideXRawList vsW)
  have hvxP_lt : vxP < 2 ^ 254 := lt_trans hxRec.2.2.1 (by norm_num [q])
  have hxP_eq : (vxP : Fq) = (edToMont P).u := hxRec.2.2.2
  have hpack_y0 : (pack2 acc.y0).eval env.toEnvironment = (y0_nat : Host) := by
    simp only [pack2, circuit_norm, constWire, hy0_1, hy0_2]
    have : ((y0_lo + (2 ^ 132 : ℤ) * y0_hi : ℤ) : Host) = (y0_nat : Host) := by rw [hy0_sum]; simp
    rw [← this]; push_cast; ring
  have hpack_yQ : (pack2 yQ.2).eval env.toEnvironment = (vyQ_int : Host) := by
    simp only [pack2, circuit_norm, constWire, hyQ_1, hyQ_2]
    rw [← hyQ_sum]; push_cast; ring
  have hy0_lt254 : y0_nat < 2 ^ 254 := lt_trans hy0_lt (by decide)
  unfold montStepB; dsimp only
  -- 1. crt4SlopeIR
  apply completeJudge.bind (witnessIR1_complete env (crt4SlopeIR sign acc.x xQ.2 (pack2 acc.y0) (pack2 yQ.2) acc.S0 acc.S1 acc.SP))
  intro slW hslW
  have hslW_val :=
    crt4Slope_get0 env sign acc.x xQ.2 (pack2 acc.y0) (pack2 yQ.2) acc.S0 acc.S1 acc.SP slW hslW
  have hxQ_256 : ((xQ.2).eval env.toEnvironment).val % 2 ^ 256 = vxQ := by rw [hpack_xQ]; exact host_val_mod256_of_lt hvxQ_lt
  have hy0_256 : ((pack2 acc.y0).eval env.toEnvironment).val % 2 ^ 256 = y0_nat := by rw [hpack_y0]; exact host_val_mod256_of_lt hy0_lt254
  let vyQU := (((pack2 yQ.2 + constWire q).eval env.toEnvironment).val % 2 ^ 256)
  let vs0u := (((acc.S0 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
  let vs1u := (((acc.S1 + constWire (2 ^ 246)).eval env.toEnvironment).val % 2 ^ 256)
  let vsp := ((acc.SP.eval env.toEnvironment).val % 2 ^ 256)
  have hvyQU : (vyQU : ℤ) = vyQ_int + (q : ℤ) := by
    dsimp only [vyQU]; simp only [circuit_norm, constWire, hpack_yQ]
    exact host_val_add_shift (by decide) (by decide) hyQ_abs
  have hS0_206 : |S0_int| < 2 ^ 246 := by omega
  have hS1_206 : |S1_int| < 2 ^ 246 := by omega
  have hvs0 : (vs0u : ℤ) = S0_int + 2 ^ 246 := by
    dsimp only [vs0u]; simp only [circuit_norm, constWire, hS0_eval]
    exact host_val_add_shift (by decide) (by norm_num) hS0_206
  have hvs1 : (vs1u : ℤ) = S1_int + 2 ^ 246 := by
    dsimp only [vs1u]; simp only [circuit_norm, constWire, hS1_eval]
    exact host_val_add_shift (by decide) (by norm_num) hS1_206
  have hvsp_eq : vsp = (acc.SP.eval env.toEnvironment).val := by
    dsimp only [vsp]; exact Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt _) (by decide))
  have hvsp_lt : vsp < scalarPrime := by rw [hvsp_eq]; exact ZMod.val_lt _
  have hvsp_host : (vsp : Host) = (S_int : Host) := by rw [hvsp_eq, ZMod.natCast_zmod_val, hSP_eval]
  have ⟨hS_21, hS_513⟩ := S_abs_lt_513 hstep hS_tight
  have hden_ne : ((vxQ : Fq) - (vxP : Fq)) ≠ 0 := by rw [hxQ_eq, hxP_eq]; exact sub_ne_zero.mpr (Ne.symm hu_ne)
  have hslSpec := crt4SlopeRaw_spec (sign := sign) hvxP_lt hvxQ_lt hy0_lt hyQ_abs hvyQU hS_513 hS_21 hS0_206 hS1_206 (by rw [hS_mod, sub_self]; exact dvd_zero _) hvs0 hvs1 hvsp_lt hvsp_host hden_ne
  let rSl := crt4SlopeRaw sign vxP vxQ y0_nat vyQU vs0u vs1u vsp
  have hlam_lt_q : rSl.1 < q := by rw [hslSpec.1]; exact ZMod.val_lt _
  have hlam_lt : rSl.1 < 2 ^ 254 := lt_trans hlam_lt_q (by decide)
  have hk1_lt : rSl.2 < 2 ^ 260 := hslSpec.2.2
  have hk1_hi_lt : rSl.2 / 2 ^ 132 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hk1_lt)
  have hsl0_val : (slW[0].eval env.toEnvironment).val = rSl.1 := by
    have h0 := crt4Slope_get0 env sign acc.x xQ.2 (pack2 acc.y0) (pack2 yQ.2) acc.S0 acc.S1 acc.SP slW hslW
    have hv := crt4SlopeValue_eq_vec sign acc.x xQ.2 (pack2 acc.y0) (pack2 yQ.2) acc.S0 acc.S1 acc.SP env
    rw [h0, hv]
    dsimp only []
    have hxP_eq' : WitgenNat.lval (recoverWideXRawList (fun i => ((acc.x i + constWire (2 ^ 72)).eval env.toEnvironment).val % 2 ^ 96)) = vxP := rfl
    rw [hxP_eq', hxQ_256, hy0_256]
    change ((rSl.1 % 2 ^ 254 : ℕ) : Host).val = rSl.1
    rw [Nat.mod_eq_of_lt hlam_lt]
    exact ZMod.val_natCast_of_lt (lt_trans hlam_lt (by decide))
  apply completeJudge.bind (unpack4_16_complete env slW[0] (by rw [hsl0_val]; exact hlam_lt))
  intro lamPair ⟨hlam', hlam16'⟩
  let lam := lamPair.1
  let lam16 := lamPair.2
  have hlam : Limb4At env.toEnvironment lam rSl.1 := by rw [hsl0_val] at hlam'; exact hlam'
  have hlam16 : LamAt env.toEnvironment lam16 rSl.1 := by rw [hsl0_val] at hlam16'; exact hlam16'
  have hpack_lam := pack4_eval_of_at env.toEnvironment lam rSl.1 hlam
  dsimp only [lam] at hpack_lam
  let vlam := rSl.1
  let vk1 := rSl.2
  have hD1_zero : (vlam : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + s * ((y0_nat : ℤ) + S_int) - vyQ_int - ((vk1 : ℤ) - 2 ^ 259) * (q : ℤ) = 0 := by
    have h1 := hslSpec.2.1
    have hlam_eq : vlam = (((vyQ_int - (if sign = true then (1 : ℤ) else -1) * ((y0_nat : ℤ) + S_int) : ℤ) : Fq) * ((vxQ : Fq) - (vxP : Fq))⁻¹).val := hslSpec.1
    dsimp only [vlam, vk1, s] at hlam_eq ⊢
    rw [hlam_eq]
    linarith
  have hlam_fq : (vlam : Fq) = ((edToMont Q).v - (edToMont P).v) / ((edToMont Q).u - (edToMont P).u) := by
    have hD1_fq : (((vlam : ℤ) * ((vxQ : ℤ) - (vxP : ℤ)) + s * ((y0_nat : ℤ) + S_int) - vyQ_int - ((vk1 : ℤ) - 2 ^ 259) * (q : ℤ) : ℤ) : Fq) = 0 := by
      rw [hD1_zero]; simp
    have hq_fq : (q : Fq) = 0 := ZMod.natCast_self q
    rw [Int.cast_sub, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      hq_fq, mul_zero, sub_zero, ← Int.cast_mul] at hD1_fq
    rw [show s * ((y0_nat : ℤ) + S_int) = (if step % 2 = 0 then (1 : ℤ) else -1) * ((y0_nat : ℤ) + S_int) from by dsimp only [s]; rw [hs_eq],
      hxQ_eq, hxP_eq, hvP_eq, hyQ_eq] at hD1_fq
    have hden_ne' : (edToMont Q).u - (edToMont P).u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu_ne)
    rw [eq_div_iff hden_ne']
    linear_combination hD1_fq
  apply completeJudge.bind (Paired.slope_complete env sign hlam16 hxQ hxP (by omega) hSide hyQAt hPending (by
    rw [hxQ_eq,hyQ_eq]
    have hz := (eq_div_iff (sub_ne_zero.mpr (Ne.symm hu_ne))).mp hlam_fq
    change ((edToMont Q).u - (edToMont P).u) * (vlam:Fq) + _ - _ = 0
    linear_combination hz))
  intro pending hPendingNew
  apply completeJudge.bind (advance_complete env hlam16 hxP hxQ)
  intro xNew hxNew'
  have hxNew : WideAt env.toEnvironment xNew (step+1) (edToMont (add P Q)).u := by
    have he : (vlam:Fq)*vlam - (edToMont P).u - vxQ - 168698 = (edToMont (add P Q)).u := by
      rw [hmont_add, hxQ_eq, hlam_fq]; dsimp only [montAdd, A_mont]; ring
    rw [← he]
    exact hxNew'
  apply completeJudge.bind (shadowDelta_complete env false hlam16 hxQ hxNew (by omega))
  intro dS ⟨dS0_int,dS1_int,hdS0,hdS1,hdS0_b,hdS1_b,hdSeq⟩
  apply completeJudge.bind (Paired.nextSide_complete env last (!sign) hlam16 hxQ hxNew (by omega) hyQAt)
  intro side hSideNew
  apply completeJudge.bind (Last.emit_complete env last hlam16 hxQ hxNew (by omega) hyt)
  intro tube hTube
  have he : ((vxQ:Fq) - (edToMont (add P Q)).u)*vlam - vyQ_int = (edToMont (add P Q)).v := by
    rw [hxQ_eq,hyQ_eq,hmont_add]; dsimp only [montAdd]; rw [← hlam_fq]
    have hz := (eq_div_iff (sub_ne_zero.mpr (Ne.symm hu_ne))).mp hlam_fq
    linear_combination hz
  rw [he] at hTube
  have hSideNext : step + 1 ≠ 20 → Paired.CachedAt env.toEnvironment (decide ((step+1)%2=0)) xNew side (edToMont (add P Q)).v := by
    rw [next_parity hsign,← he]
    exact fun hn => hSideNew (by simp [hlast,hn])
  apply completeJudge.pure
  let dS_int : ℤ := dS0_int + 2 ^ 127 * dS1_int
  change |dS0_int| < 401091735847043972775273738248354185589541867248185091691223449 at hdS0_b
  change |dS1_int| < 401091735847043972775273738248354185589541867248185091691223449 at hdS1_b
  let S0_new := s * (yQ_lo - dS0_int) - y0_lo
  let S1_new := s * (32*yQ_hi - dS1_int) - 32*y0_hi
  let S_new := S0_new + 2 ^ 127 * S1_new
  have h0 : |S0_new| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134 := by
    rw [abs_lt] at hy0_lo_b hyQ_lo_b hdS0_b
    rw [abs_le]
    cases sign <;> simp only [S0_new,s,Bool.false_eq_true,if_false,if_true] <;> omega
  have h1 : |S1_new| ≤ 401091735847043972775273738248354185589541867248185091691223449 + 2 ^ 134 := by
    rw [abs_lt] at hy0_hi_b hyQ_hi_b hdS1_b
    rw [abs_le]
    cases sign <;> simp only [S1_new,s,Bool.false_eq_true,if_false,if_true] <;> omega
  have hSnew : |S_new| ≤ (q:ℤ) * 2 ^ 254 := by
    rw [abs_le] at h0 h1 ⊢
    have hq : 2 ^ 253 < (q:ℤ) := by decide
    dsimp only [S_new]; omega
  refine ⟨S_new, S0_new, S1_new, ⟨hPQ_coset, hxNew, hy0_lt,
    ⟨y0_lo, y0_hi, hy0_lo_b, hy0_hi_b, hy0_sum, hy0_1, hy0_2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hSideNext,hPendingNew,fun eq => hTube (by simp [hlast, eq])⟩
  · have hsign_next : (if (step + 1) % 2 = 0 then (1 : ℤ) else -1) = -s := by
      dsimp only [s]; rw [hs_eq]
      by_cases h : step % 2 = 0
      · have h1 : (step + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (step + 1) % 2 = 0 := by omega
        simp [h, h1]
    rw [hsign_next, hmont_add]; dsimp only [montAdd]
    have hval : (-s) * ((y0_nat : ℤ) + S_new) = dS_int - vyQ_int := by
      rw [← hy0_sum, ← hyQ_sum]
      dsimp only [S_new,S0_new,S1_new,dS_int]
      cases sign <;> simp only [s,Bool.false_eq_true,if_false,if_true] <;> ring
    rw [hval, Int.cast_sub,hyQ_eq]
    have hdS_fq : (dS_int : Fq) = (vlam : Fq) * ((edToMont Q).u - (edToMont (add P Q)).u) := by
      rw [mul_comm, ← hxQ_eq]; exact hdSeq
    have hz := (eq_div_iff (sub_ne_zero.mpr (Ne.symm hu_ne))).mp hlam_fq
    rw [hdS_fq,hmont_add]; dsimp only [montAdd]
    rw [← hlam_fq]
    linear_combination hz
  · have hq : (q:ℤ) * 2 ^ 254 ≤ 2 ^ 508 := by unfold q; norm_num
    omega
  · exact h0
  · exact h1
  · rfl
  · cases sign <;> simp only [s,S0_new,circuit_norm,hy0_1,hyQ_1,hdS0,Bool.false_eq_true,if_true,if_false] <;> push_cast <;> ring
  · cases sign <;> simp only [s,S1_new,align,circuit_norm,constWire,hy0_2,hyQ_2,hdS1,Bool.false_eq_true,if_true,if_false] <;> push_cast <;> ring
  · cases sign <;> simp only [s,S_new,S0_new,S1_new,align,circuit_norm,constWire,hy0_1,hy0_2,hyQ_1,hyQ_2,hdS0,hdS1,Bool.false_eq_true,if_true,if_false] <;> push_cast <;> ring
  · rw [mul_assoc]; exact hSnew.trans (le_mul_of_one_le_left (by positivity) (by omega))

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont
