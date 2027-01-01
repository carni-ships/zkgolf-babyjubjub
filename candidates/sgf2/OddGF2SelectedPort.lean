import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.Eight63PortSlices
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
import Solution.BabyJubJubScalarMulGF2.NineComplementFinal
import Solution.BabyJubJubScalarMulGF2.OddGF2UnpaddedTable
import Solution.BabyJubJubScalarMulGF2.RnsPackFieldsRoundtrip
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem oddSelectedPort_x (e : Environment K) (g : OddGridOutput)
    (T : Vector (RnsVal × RnsVal) 8) (f : Eight63Flags) (signs : Word 63)
    (out : Vector (Word 1134) 63) (h : Eight63PortFacts e (oddPackedTable g T) f signs out)
    (r d i : ℕ) (hr : r < 63) (hd : d < 8) (hi : i < 549)
    (hf : ∀ p (hp : p < 8), (f[r][p]).eval e = if p = d then 1 else 0) :
    ((sliceWord 0 549 out[r])[i]).eval e = ((packRnsFields T[d].1)[i]).eval e := by
  have hs := eight63Port_x549 e (oddPackedTable g T) f signs out h r d i hr hd hi hf
  rw [oddPackedTable_x549 g T d hd] at hs
  exact hs

theorem oddSelectedPort_y (e : Environment K) (g : OddGridOutput)
    (T : Vector (RnsVal × RnsVal) 8) (f : Eight63Flags) (signs : Word 63)
    (out : Vector (Word 1134) 63) (h : Eight63PortFacts e (oddPackedTable g T) f signs out)
    (r d i : ℕ) (hr : r < 63) (hd : d < 8) (hi : i < 549)
    (hf : ∀ p (hp : p < 8), (f[r][p]).eval e = if p = d then 1 else 0)
    (negative : Bool) (hsign : signs[r].eval e = if negative then 1 else 0) :
    ((sliceWord 550 549 out[r])[i]).eval e =
      ((if negative then notWord (packRnsFields T[d].2) else packRnsFields T[d].2)[i]).eval e := by
  have hs := eight63Port_y549 e (oddPackedTable g T) f signs out h r d i hr hd hi hf negative hsign
  rw [oddPackedTable_y549 g T d hd] at hs
  exact hs

end GF2BatchTileTree

end

section




namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem oddSelectedPort_x_rep (e : Environment K) (g : OddGridOutput)
    (T : Vector (RnsVal × RnsVal) 8) (f : Eight63Flags) (signs : Word 63)
    (out : Vector (Word 1134) 63) (h : Eight63PortFacts e (oddPackedTable g T) f signs out)
    (r d : ℕ) (hr : r < 63) (hd : d < 8)
    (hf : ∀ p (hp : p < 8), (f[r][p]).eval e = if p = d then 1 else 0)
    (x : ℤ) (hx : RnsRepresents e T[d].1 x) :
    RnsRepresents e (unpackRnsFields (sliceWord 0 549 out[r])) x := by
  apply unpack_selected_rep e _ _ _ _ hx
  intro i hi
  exact oddSelectedPort_x e g T f signs out h r d i hr hd hi hf

theorem oddSelectedPort_y_rep (e : Environment K) (g : OddGridOutput)
    (T : Vector (RnsVal × RnsVal) 8) (f : Eight63Flags) (signs : Word 63)
    (out : Vector (Word 1134) 63) (h : Eight63PortFacts e (oddPackedTable g T) f signs out)
    (r d : ℕ) (hr : r < 63) (hd : d < 8)
    (hf : ∀ p (hp : p < 8), (f[r][p]).eval e = if p = d then 1 else 0)
    (negative : Bool) (hsign : signs[r].eval e = if negative then 1 else 0)
    (y : ℤ) (hy : RnsRepresents e T[d].2 (y + (offset : ℤ))) :
    RnsRepresents e (unpackRnsFields (sliceWord 550 549 out[r]))
      ((if negative then (Specs.BabyJubJub.q : ℤ) - y else y) + (offset : ℤ)) := by
  have hs (i : ℕ) (hi : i < 549) :=
    oddSelectedPort_y e g T f signs out h r d i hr hd hi hf negative hsign
  cases negative with
  | true =>
    simp only [↓reduceIte] at hs ⊢
    apply (unpack_rep_congr e _ (notWord (packRnsFields T[d].2)) _ hs).mpr
    exact nine_complement_rns e _ y hy
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    exact unpack_selected_rep e _ _ _ hs hy
end GF2BatchTileTree

end
