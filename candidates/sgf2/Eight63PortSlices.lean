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
import Solution.BabyJubJubScalarMulGF2.Sparse63SelectedSlices
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem eight63Port_x549 (e : Environment K) (T : Eight63Table) (f : Eight63Flags)
    (signs : Word 63) (out : Vector (Word 1134) 63) (h : Eight63PortFacts e T f signs out)
    (r d i : ℕ) (hr : r < 63) (hd : d < 8) (hi : i < 549)
    (hf : ∀ p (hp : p < 8), (f[r][p]).eval e = if p = d then 1 else 0) :
    ((sliceWord 0 549 out[r])[i]).eval e = ((sliceWord 0 549 T[d])[i]).eval e := by
  simp only [sliceWord, Vector.getElem_ofFn, dif_pos (show 0+i < 1134 by omega)]
  simpa [show ¬ 550 ≤ i by omega] using h r i d hr (by omega) hd hf

theorem eight63Port_y549 (e : Environment K) (T : Eight63Table) (f : Eight63Flags)
    (signs : Word 63) (out : Vector (Word 1134) 63) (h : Eight63PortFacts e T f signs out)
    (r d i : ℕ) (hr : r < 63) (hd : d < 8) (hi : i < 549)
    (hf : ∀ p (hp : p < 8), (f[r][p]).eval e = if p = d then 1 else 0)
    (negative : Bool) (hsign : signs[r].eval e = if negative then 1 else 0) :
    ((sliceWord 550 549 out[r])[i]).eval e =
      ((if negative then notWord (sliceWord 550 549 T[d]) else sliceWord 550 549 T[d])[i]).eval e := by
  have hs := h r (550+i) d hr (by omega) hd hf
  have hupper : 550+i < 1100 := by omega
  have hupper' : i+550 < 1100 := by omega
  cases negative with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sliceWord, Vector.getElem_ofFn, dif_pos (show 550+i < 1134 by omega)]
    simpa [hi, hupper, hsign] using hs
  | true =>
    simp only [↓reduceIte, notWord, Vector.getElem_map, sliceWord, Vector.getElem_ofFn, dif_pos (show 550+i < 1134 by omega)]
    simpa [hi, hupper, hupper', hsign, Expression.eval, add_comm] using hs

end GF2BatchTileTree
