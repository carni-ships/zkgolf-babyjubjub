import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer

/- Source-only proof attempts: UNCHECKED and UNELABORATED. P2Producer itself
   is an unelaborated draft; this import requires arranging that draft on the
   module search path. None of these is a checked circuit correctness theorem. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.P2WordBridge

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer

/-- The constant-word bridge does not require evaluating the large constant. -/
theorem middle_constant_value (env : Environment K) :
    wordVal env (constWord 28 middleConstant) = middleConstant := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt]
  exact Nat.mod_lt _ (by positivity)

/-- The natural middle equation casts without dropping its carry term. -/
theorem middle_equation_int (env : Environment K) (a : Word 31)
    (r : Word 28 × Wire)
    (h : wordVal env (middle a) + 2 ^ 28 = wordVal env r.1 +
      wordVal env (constWord 28 middleConstant) + 2 ^ 28 * (r.2.eval env).val) :
    (wordVal env (middle a) : ℤ) + 2 ^ 28 = (wordVal env r.1 : ℤ) +
      (middleConstant : ℤ) + 2 ^ 28 * ((r.2.eval env).val : ℤ) := by
  rw [middle_constant_value] at h
  exact_mod_cast h

/-- Bounds apply to every environment, independently of witness generation. -/
theorem wire_value_bound (env : Environment K) (w : Wire) :
    (0 : ℤ) ≤ ((w.eval env).val : ℤ) ∧ ((w.eval env).val : ℤ) ≤ 1 := by
  have h := f2_val_lt (w.eval env)
  constructor <;> omega

theorem middle_word_bounds (env : Environment K) (a : Word 31) (r : Word 28) :
    ((0 : ℤ) ≤ (wordVal env (middle a) : ℤ) ∧
      (wordVal env (middle a) : ℤ) < 2 ^ 28) ∧
    ((0 : ℤ) ≤ (wordVal env r : ℤ) ∧ (wordVal env r : ℤ) < 2 ^ 28) := by
  have ha := wordVal_lt env (middle a)
  have hr := wordVal_lt env r
  constructor <;> constructor <;> omega

/-- Exact value before the zero-padding push. -/
theorem assembled_unpadded_value (env : Environment K) (a : Word 31)
    (r : Word 28 × Wire) :
    wordVal env ((#v[a[0]] ++ r.1).push (highBit a r.2)) =
      (a[0].eval env).val + 2 * wordVal env r.1 +
        2 ^ 29 * ((highBit a r.2).eval env).val := by
  rw [wordVal_push, wordVal_append]
  have hone : wordVal env (#v[a[0]] : Word 1) = (a[0].eval env).val := by
    rw [wordVal_pop, wordVal_zero_n]
    simp
  rw [hone]
  norm_num

/-- The input decomposition follows from an explicit reconstruction of the
    original vector; its top bit becomes the arithmetic lemma's `xUpper`. -/
theorem input_decomposition_of_projection (env : Environment K) (a : Word 31)
    (hprojection : a = (((#v[a[0]] ++ middle a).push a[29]).push a[30])) :
    (wordVal env a : ℤ) = ((a[0].eval env).val : ℤ) +
      2 * (wordVal env (middle a) : ℤ) +
      2 ^ 29 * ((a[29].eval env).val : ℤ) +
      2 ^ 30 * ((a[30].eval env).val : ℤ) := by
  have hn : wordVal env a = (a[0].eval env).val +
      2 * wordVal env (middle a) + 2 ^ 29 * (a[29].eval env).val +
      2 ^ 30 * (a[30].eval env).val := by
    conv_lhs => rw [hprojection]
    rw [wordVal_push, wordVal_push, wordVal_append]
    have hone : wordVal env (#v[a[0]] : Word 1) = (a[0].eval env).val := by
      rw [wordVal_pop, wordVal_zero_n]
      simp
    rw [hone]
    norm_num
  exact_mod_cast hn

/-- The only remaining step for the low-slice value is this explicit vector
    projection, not a hypothesis about its arithmetic value. -/
theorem assembled_low_value_of_projection (env : Environment K) (a : Word 31)
    (r : Word 28 × Wire)
    (hprojection : sliceWord 0 30 (assemble a r) =
      ((#v[a[0]] ++ r.1).push (highBit a r.2))) :
    wordVal env (sliceWord 0 30 (assemble a r)) =
      (a[0].eval env).val + 2 * wordVal env r.1 +
        2 ^ 29 * ((highBit a r.2).eval env).val := by
  rw [hprojection]
  exact assembled_unpadded_value env a r

/-- F2 addition has exactly the required parity, with no witness condition. -/
theorem high_bit_parity (env : Environment K) (a : Word 31) (carry : Wire) :
    (((highBit a carry).eval env).val : ℤ) % 2 =
      (((a[29].eval env).val : ℤ) +
        (((constBit (GF2Mont.negX4Nat.testBit 29)).eval env).val : ℤ) +
        1 + ((carry.eval env).val : ℤ)) % 2 := by
  rcases f2_cases (a[29].eval env) with ha | ha <;>
  rcases f2_cases (carry.eval env) with hc | hc <;>
  cases hb : GF2Mont.negX4Nat.testBit 29 <;>
  norm_num [highBit, Expression.eval, constBit, hb, ha, hc]
  all_goals decide

end Solution.BabyJubJubScalarMulFixedBaseGF2.P2WordBridge
