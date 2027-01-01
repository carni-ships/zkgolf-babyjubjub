import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GroupLaw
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
import Solution.BabyJubJubScalarMulGF2.OddGF2SignedHorner
import Solution.BabyJubJubScalarMulGF2.ShortMath

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- The asserted low bit removes the discrepancy in the odd coefficient. -/
theorem rowWords_reverse_horner_odd (e : Environment K) (a b : Word 126)
    (rows : List (Fin 8 × Wire)) (seed : Fin 8) (overflow : Wire)
    (hlen : rows.length = 62) (hz : overflow.eval e = 0) (hodd : a[0].eval e = 1)
    (ha : 1 + ((wordVal e a : ℕ) : ℤ) = ((a[0].eval e).val : ℤ) + rowOdd e rows +
      (4 : ℤ)^62 * (1 + 2 * ((seed.val % 2 : ℕ) : ℤ)))
    (hb : ((wordVal e b : ℕ) : ℤ) = rowEven e rows + (4 : ℤ)^62 *
      (((seed.val / 2 : ℕ) : ℤ) + 4 * ((overflow.eval e).val : ℤ))) :
    rows.reverse.foldl (fun x r => 4 * x + selectedSign e r.2 *
      (1 + 2 * ((r.1.val % 2 : ℕ) : ℤ))) (1 + 2 * ((seed.val % 2 : ℕ) : ℤ)) =
      ((wordVal e a : ℕ) : ℤ) ∧
    rows.reverse.foldl (fun x r => 4 * x + selectedSign e r.2 *
      ((r.1.val / 2 : ℕ) : ℤ)) ((seed.val / 2 : ℕ) : ℤ) = ((wordVal e b : ℕ) : ℤ) := by
  have h := rowWords_reverse_horner e a b rows seed overflow hlen hz ha hb
  have hv : ((a[0].eval e).val : ℤ) = 1 := by
    rw [hodd]
    rfl
  constructor
  · rw [h.1, hv]
    ring
  · exact h.2

/-- Exchanging both axes and coefficients preserves the uncorrected joint. -/
theorem oddJoint_swap (P Q : Specs.BabyJubJub.Point) (v b : ℕ) (keep : Bool) :
    joint (if keep then P else Q) (if keep then Q else P)
      (if keep then v else b) (if keep then b else v) = joint P Q v b := by
  cases keep with
  | false => exact Solution.BabyJubJubScalarMulGF2.GroupLaw.add_comm _ _
  | true => rfl



end GF2BatchTileTree
