import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Arithmetic
import Solution.BabyJubJubScalarMulFixedBaseGF2.P2WordBridge
import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Projections

/- SOURCE-ONLY DRAFT: imports, declarations, and proofs are UNELABORATED and
   UNCHECKED. No assembled producer correctness is claimed. The explicit
   release-constant decomposition below remains a hypothesis. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.P2Semantic

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
open Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer
open Solution.BabyJubJubScalarMulFixedBaseGF2.P2Arithmetic
open Solution.BabyJubJubScalarMulFixedBaseGF2.P2WordBridge
open Solution.BabyJubJubScalarMulFixedBaseGF2.P2Projections

/-- Exact missing decomposition of the actual release constant, including the
    evaluated constant-bit wire and every bit above bit 29. -/
def ConstantDecomposition (env : Environment K) : Prop :=
  (negX4Nat : ℤ) = 2 * (middleConstant : ℤ) +
    2 ^ 29 * (((constBit (negX4Nat.testBit 29)).eval env).val : ℤ) +
    2 ^ 30 * ((negX4Nat / 2 ^ 30 : ℕ) : ℤ)

/-- Source-only draft deriving the constant decomposition from the arithmetic
    module's unelaborated low-bit facts and Euclidean division. -/
theorem constantDecomposition_of_source (env : Environment K) :
    ConstantDecomposition env := by
  have hmiddle : middleConstant = 156704637 := by
    simpa [middleConstant] using negX4_middle
  have hbit : (((constBit (negX4Nat.testBit 29)).eval env).val : ℤ) = 0 := by
    rw [negX4_bit29]
    simp [constBit, Expression.eval]
  have hdiv := Nat.mod_add_div negX4Nat (2 ^ 30)
  rw [negX4_low30] at hdiv
  have hdivZ : (313409274 : ℤ) + (2 ^ 30 : ℤ) *
      ((negX4Nat / 2 ^ 30 : ℕ) : ℤ) = (negX4Nat : ℤ) := by
    exact_mod_cast hdiv
  unfold ConstantDecomposition
  rw [hmiddle, hbit]
  norm_num at hdivZ ⊢
  omega

/-- Conditional assembly from the primitive's full no-borrow equation. -/
theorem assembled_low30_of_middle (env : Environment K) (a : Word 31)
    (r : Word 28 × Wire) (hconstant : ConstantDecomposition env)
    (hsub : wordVal env (middle a) + 2 ^ 28 = wordVal env r.1 +
      wordVal env (constWord 28 middleConstant) + 2 ^ 28 * (r.2.eval env).val) :
    Low30Represents env a (assemble a r) := by
  have hwords := middle_word_bounds env a r.1
  have hcNat : middleConstant < 2 ^ 28 := by
    unfold middleConstant
    exact Nat.mod_lt _ (by positivity)
  have hc : (0 : ℤ) ≤ (middleConstant : ℤ) ∧ (middleConstant : ℤ) < 2 ^ 28 := by
    constructor <;> omega
  have hinput := input_decomposition_of_projection env a (input_projection a)
  have houtput := assembled_low_value_of_projection env a r (assembled_low_projection a r)
  have hresult := low30_subtraction
    (wordVal env a : ℤ) (negX4Nat : ℤ) ((a[0].eval env).val : ℤ)
    (wordVal env (middle a) : ℤ) (wordVal env r.1 : ℤ) (middleConstant : ℤ)
    ((a[29].eval env).val : ℤ)
    (((constBit (negX4Nat.testBit 29)).eval env).val : ℤ)
    ((r.2.eval env).val : ℤ) (((highBit a r.2).eval env).val : ℤ)
    ((a[30].eval env).val : ℤ) ((negX4Nat / 2 ^ 30 : ℕ) : ℤ)
    (wire_value_bound env a[0]) hwords.1 hwords.2 hc
    (wire_value_bound env a[29])
    (wire_value_bound env (constBit (negX4Nat.testBit 29)))
    (wire_value_bound env r.2) (wire_value_bound env (highBit a r.2))
    hinput hconstant (middle_equation_int env a r hsub)
    (high_bit_parity env a r.2)
  unfold Low30Represents
  rw [houtput]
  exact_mod_cast hresult

/-- Conditional sound binding, preserving the sound primitive's equation. -/
theorem subtractLow30_sound_conditional (env : Environment K) (a : Word 31)
    (hconstant : ConstantDecomposition env) :
    soundJudge env (subtractLow30 a) (Low30Represents env a) := by
  unfold subtractLow30
  refine soundJudge.bind (middle_sound env a) fun r hr => ?_
  exact soundJudge.pure _ (assembled_low30_of_middle env a r hconstant hr)

/-- Conditional complete binding, independently using the complete primitive. -/
theorem subtractLow30_complete_conditional (env : ProverEnvironment K) (a : Word 31)
    (hconstant : ConstantDecomposition env.toEnvironment) :
    completeJudge env (subtractLow30 a) (Low30Represents env.toEnvironment a) := by
  unfold subtractLow30
  refine completeJudge.bind (middle_complete env a) fun r hr => ?_
  exact completeJudge.pure _
    (assembled_low30_of_middle env.toEnvironment a r hconstant hr)

/-- Unelaborated wrappers using the source-constant decomposition draft. -/
theorem subtractLow30_sound_draft (env : Environment K) (a : Word 31) :
    soundJudge env (subtractLow30 a) (Low30Represents env a) :=
  subtractLow30_sound_conditional env a (constantDecomposition_of_source env)

theorem subtractLow30_complete_draft (env : ProverEnvironment K) (a : Word 31) :
    completeJudge env (subtractLow30 a) (Low30Represents env.toEnvironment a) :=
  subtractLow30_complete_conditional env a (constantDecomposition_of_source env.toEnvironment)

end Solution.BabyJubJubScalarMulFixedBaseGF2.P2Semantic
