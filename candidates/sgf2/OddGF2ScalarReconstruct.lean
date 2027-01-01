import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OddGF2Reconstruct
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2BatchTileTree
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The constrained recoder outputs follow the integer recurrence, including
its final carry. The top request is not constrained by this theorem. -/
theorem scalarSelector_reconstruct (e : Environment K) (T : Eight63Table)
    (a b : Word 126) (top : Word 8)
    (out : (List DigitOut × Wire) × Vector (Word 1134) 63)
    (h : ScalarSelectorFacts e T a b top out) :
    DigitSequence e (scalarDigits a b) (0 : K) out.1.1 (out.1.2.eval e) ∧
    out.1.2.eval e = finalCarry e (scalarDigits a b) 0 ∧
    oddOutput e (scalarDigits a b) + 4 ^ (scalarDigits a b).length =
      1 + oddInput e (scalarDigits a b) ∧
    evenInput e (scalarDigits a b) = evenOutput e (scalarDigits a b) 0 +
      4 ^ (scalarDigits a b).length * ((out.1.2.eval e).val : ℤ) := by
  have hd : DigitSequence e (scalarDigits a b) (0 : K) out.1.1 (out.1.2.eval e) := by
    exact recodeRun_meaning e (scalarDigits a b) 0 out.1.1 out.1.2 h.1
  have hc := digitSequence_final e (scalarDigits a b) 0 out.1.1 (out.1.2.eval e) hd
  refine ⟨hd, hc, odd_reconstruct e (scalarDigits a b), ?_⟩
  have he := even_reconstruct e (scalarDigits a b) 0
  rw [← hc] at he
  simpa only [ZMod.val_zero, Nat.cast_zero, add_zero] using he
end GF2OddTransfer
