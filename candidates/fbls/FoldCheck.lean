import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core

/-! A two-channel folded residue.  The pair carries an integer linear combination
of reduced coefficients, each split at the channel radix.  Test for zero in
the foreign field with two short signed range checks. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def FoldSpec (env : Environment Host) (val : H2) (n : ℕ) (x : Fq) : Prop :=
  ∃ l h : ℤ, val.1.eval env = (l : Host) ∧ val.2.eval env = (h : Host) ∧
    |l| < 2 ^ (127 + n) ∧ |h| < 2 ^ (127 + n) ∧ ((l + 2 ^ 127 * h : ℤ) : Fq) = x

abbrev slack : ℕ := 1

private abbrev radix : ℕ := 2 ^ 127
private abbrev qlo : ℕ := q % radix
private abbrev qhi : ℕ := q / radix

private def combined (v : H2) : Wire :=
  v.1 + constWire (2 ^ 127) * v.2

private theorem combined_affine (v : H2) (h : H2Affine v) : Affine (combined v) :=
  h.1.add (h.2.fconst_mul _)

private theorem combined_reads {n : ℕ} {v : H2} (h : H2Reads n v) : Access.Reads n (combined v) :=
  Access.plus h.1 (Access.times (Access.constReads n _) h.2)

private def quotient (v : H2) : Wire :=
  constWire ((q : Host)⁻¹).val * combined v

private def carry (v : H2) : Wire :=
  constWire ((radix : Host)⁻¹).val * (v.1 - constWire qlo * quotient v)

private def shift (a : ℕ) (w : Wire) : Wire := w + constWire (2 ^ a)

private theorem small {n : ℕ} (hn : n ≤ 117) {m : ℕ} (hm : m ≤ n + slack + 2) :
    2 ^ m < scalarPrime := by
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show m ≤ 120 by unfold slack at hm; omega)) (by decide)

/-- Both divisions are affine in the host. The only constraints bound the two
    signed results, which suffices to lift both rows to integer equalities. -/
def check (n : ℕ) (hn : n ≤ 117) (val : H2) : Circuit Host Unit := do
  let _ ← compactBits (n + slack + 1) (small hn (by omega)) (shift (n + slack) (quotient val))
  let _ ← compactBits (n + slack + 1) (small hn (by omega)) (shift (n + slack) (carry val))
  return ()

instance checkCost (n : ℕ) (hn : n ≤ 117) (val : H2) :
    Cost.HasCost (check n hn val)
      ⟨(n + slack) + (n + slack), (n + slack + 1) + (n + slack + 1)⟩ := by
  unfold check; infer_instance

instance checkMeta (n : ℕ) (hn : n ≤ 117) (val : H2) :
    Metadata.Facts (check n hn val) := by
  unfold check; infer_instance

theorem check_checked {aff : Prop} (n : ℕ) (hn : n ≤ 117) (val : H2)
    (h : aff → H2Affine val) :
    Shape.Checked aff (check n hn val) (fun _ => True) := by
  have hk : aff → Affine (quotient val) := fun a => (combined_affine _ (h a)).fconst_mul _
  have hc : aff → Affine (carry val) :=
    fun a => ((h a).1.sub ((hk a).fconst_mul _)).fconst_mul _
  unfold check
  apply Shape.Checked.bind (compactBits_checked _ _ _ (fun a => (hk a).add (Affine.const _)))
  intro _ _
  apply Shape.Checked.bind (compactBits_checked _ _ _ (fun a => (hc a).add (Affine.const _)))
  intro _ _
  exact Shape.Checked.pure () (fun _ => trivial)

theorem check_safe {m : ℕ} (n : ℕ) (hn : n ≤ 117) {val : H2} (h : H2Reads m val) :
    Access.Safe m (check n hn val) (fun _ _ => True) := by
  have hk : Access.Reads m (quotient val) := Access.times (Access.constReads m _) (combined_reads h)
  have hc : Access.Reads m (carry val) := Access.times (Access.constReads m _)
    (Access.minus h.1 (Access.times (Access.constReads m _) hk))
  unfold check
  apply Access.Safe.bind (compactBits_safe _ _ (Access.plus hk (Access.constReads m _)))
  intro k hmk _ _
  apply Access.Safe.bind (compactBits_safe _ _ (Access.plus (Access.readsLater hc hmk) (Access.constReads k _)))
  intro _ _ _ _
  exact Access.Safe.pure () (fun _ _ => trivial)

private theorem unshift (env : Environment Host) (a : ℕ) (w : Wire)
    (h : ((shift a w).eval env).val < 2 ^ (a+1)) :
    ∃ z : ℤ, w.eval env = (z : Host) ∧ |z| ≤ 2 ^ a := by
  let z := (((shift a w).eval env).val : ℤ) - 2 ^ a
  refine ⟨z, ?_, ?_⟩
  · unfold z
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [shift, Expression.eval, constWire]
    push_cast; ring
  · have hh : (((shift a w).eval env).val : ℤ) < 2 ^ (a+1) := by exact_mod_cast h
    rw [pow_succ] at hh
    rw [abs_le]; unfold z; omega

private theorem shifted (env : Environment Host) (a : ℕ) (w : Wire) (z : ℤ)
    (hz : w.eval env = (z : Host)) (hb : |z| < 2 ^ a) :
    ((shift a w).eval env).val < 2 ^ (a+1) := by
  let t := z + 2 ^ a
  have ht : 0 ≤ t := by unfold t; rw [abs_lt] at hb; omega
  have hu : t < (2 ^ (a+1) : ℕ) := by
    unfold t; push_cast; rw [pow_succ, show (2 : ℤ) ^ a * 2 = 2 ^ a + 2 ^ a by ring]
    rw [abs_lt] at hb; omega
  have he : (shift a w).eval env = (t.toNat : Host) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ht]
    simp only [shift, Expression.eval, constWire, hz, t]
    push_cast; rfl
  rw [he, ZMod.val_natCast]
  apply lt_of_le_of_lt (Nat.mod_le _ _)
  omega


private theorem q_ne : (q : Host) ≠ 0 := by decide
private theorem rad_ne : (radix : Host) ≠ 0 := by decide
private theorem q_parts : (qlo : ℤ) + (radix : ℤ) * qhi = q := by decide

private theorem quot_row (env : Environment Host) (val : H2) :
    (q : Host) * (quotient val).eval env = val.1.eval env + (radix : Host) * val.2.eval env := by
  simp only [quotient, combined, Expression.eval, constWire, ZMod.natCast_zmod_val]
  rw [← mul_assoc, mul_inv_cancel₀ q_ne, one_mul]

private theorem carry_row (env : Environment Host) (val : H2) :
    (radix : Host) * (carry val).eval env = val.1.eval env - (qlo : Host) * (quotient val).eval env := by
  simp only [carry, Expression.eval, constWire, ZMod.natCast_zmod_val]
  rw [← mul_assoc, mul_inv_cancel₀ rad_ne, one_mul]
  simp only [circuit_norm]

private theorem row_bounds {n : ℕ} (hn : n ≤ 117) {l h k c : ℤ}
    (hl : |l| < 2 ^ (127 + n)) (hh : |h| < 2 ^ (127 + n))
    (hk : |k| ≤ 2 ^ (n + slack)) (hc : |c| ≤ 2 ^ (n + slack)) :
    |l - (qlo : ℤ) * k - (radix : ℤ) * c| < (scalarPrime : ℤ) ∧
    |h + c - (qhi : ℤ) * k| < (scalarPrime : ℤ) := by
  have hu : (2 : ℤ) ^ n ≤ 2 ^ 117 := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  rw [abs_lt, pow_add] at hl hh
  rw [abs_le, pow_add] at hk
  rw [abs_le, pow_add] at hc
  norm_num [abs_lt, radix, qlo, qhi, q, Specs.BabyJubJub.q, scalarPrime, slack] at *
  omega

private theorem witness_bounds {n : ℕ} {l h k c : ℤ}
    (hl : |l| < 2 ^ (127 + n)) (hh : |h| < 2 ^ (127 + n))
    (hk : l + (radix : ℤ) * h = (q : ℤ) * k)
    (hc : l - (qlo : ℤ) * k = (radix : ℤ) * c) :
    |k| < 2 ^ (n + slack) ∧ |c| < 2 ^ (n + slack) := by
  rw [abs_lt, pow_add] at hl hh
  have hN : 0 < (2 : ℤ) ^ n := by positivity
  rw [pow_add]
  norm_num [abs_lt, radix, qlo, q, Specs.BabyJubJub.q, slack] at *
  omega

theorem check_sound (env : Environment Host) (n : ℕ) (hn : n ≤ 117) (val : H2)
    (x : Fq) (h : FoldSpec env val n x) :
    soundJudge env (check n hn val) (fun _ => x = 0) := by
  obtain ⟨l, hi, hl, hh, hbl, hbh, hval⟩ := h
  unfold check
  apply soundJudge.bind (compactBits_sound env _ _ _)
  intro _ ⟨hk, _⟩
  apply soundJudge.bind (compactBits_sound env _ _ _)
  intro _ ⟨hc, _⟩
  apply soundJudge.pure ()
  obtain ⟨k, hke, hkb⟩ := unshift env _ _ hk
  obtain ⟨c, hce, hcb⟩ := unshift env _ _ hc
  obtain ⟨hb0, hb1⟩ := row_bounds hn hbl hbh hkb hcb
  have hkq := quot_row env val
  rw [hke, hl, hh] at hkq
  have hcr := carry_row env val
  rw [hce, hl, hke] at hcr
  have hr0 : l - (qlo : ℤ) * k - (radix : ℤ) * c = 0 := by
    apply int_eq_zero_of_zmod_and_abs _ hb0
    push_cast; exact sub_eq_zero.mpr hcr.symm
  have hr1 : hi + c - (qhi : ℤ) * k = 0 := by
    apply int_eq_zero_of_zmod_and_abs _ hb1
    have hparts : (qlo : Host) + (radix : Host) * qhi = q := by
      have he := congrArg (fun z : ℤ => (z : Host)) q_parts
      push_cast at he
      exact he
    push_cast
    apply mul_left_cancel₀ rad_ne
    linear_combination -hkq + hcr - (k : Host) * hparts
  rw [← hval]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr
  refine ⟨k, ?_⟩
  change l + (radix : ℤ) * hi = (q : ℤ) * k
  linear_combination hr0 + (radix : ℤ) * hr1 + k * q_parts

theorem check_complete (env : ProverEnvironment Host) (n : ℕ) (hn : n ≤ 117) (val : H2)
    (x : Fq) (h : FoldSpec env.toEnvironment val n x) (hx : x = 0) :
    completeJudge env (check n hn val) (fun _ => True) := by
  obtain ⟨l, hi, hl, hh, hbl, hbh, hval⟩ := h
  rw [hx] at hval
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hval
  change l + (radix : ℤ) * hi = (q : ℤ) * k at hk
  let c := (qhi : ℤ) * k - hi
  have hc : l - (qlo : ℤ) * k = (radix : ℤ) * c := by
    unfold c
    linear_combination hk - k * q_parts
  obtain ⟨hkb, hcb⟩ := witness_bounds hbl hbh hk hc
  have hke : (quotient val).eval env.toEnvironment = (k : Host) := by
    apply mul_left_cancel₀ q_ne
    rw [quot_row, hl, hh]
    have he := congrArg (fun z : ℤ => (z : Host)) hk
    push_cast at he
    exact he
  have hce : (carry val).eval env.toEnvironment = (c : Host) := by
    apply mul_left_cancel₀ rad_ne
    rw [carry_row, hl, hke]
    have he := congrArg (fun z : ℤ => (z : Host)) hc
    push_cast at he
    exact he
  unfold check
  apply completeJudge.bind (compactBits_complete env _ _ _ (shifted _ _ _ _ hke hkb))
  intro _ _
  apply completeJudge.bind (compactBits_complete env _ _ _ (shifted _ _ _ _ hce hcb))
  intro _ _
  exact completeJudge.pure () trivial

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding
