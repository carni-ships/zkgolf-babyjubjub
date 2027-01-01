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
import Solution.BabyJubJubScalarMulGF2.OddGF2CheapShadow
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTopRows
import Solution.BabyJubJubScalarMulGF2.OddGF2RawAligned
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.ShadowHighLoopSelected
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree.ShadowSelectedRow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
attribute [local irreducible] scalarFlags scalarSigns shadow508IR oddSelectorNegative

private theorem columns_x (p : MontWire) (j : ℕ) (hj : j < 254) :
    (oddShadowColumns p)[j]'(by omega) = p.1[j] := by
  simp only [oddShadowColumns, Vector.getElem_ofFn, dif_pos hj]

private theorem columns_y (p : MontWire) (j : ℕ) (hj : j < 254) :
    (oddShadowColumns p)[254+j]'(by omega) = p.2.1[j] := by
  simp only [oddShadowColumns, Vector.getElem_ofFn,
    dif_neg (show ¬ 254+j < 254 by omega), Nat.add_sub_cancel_left]

def rowPointwise (e : ProverEnvironment K) (flags : Word 8) (sign : Wire)
    (rows : Vector (MontWire × MontWire) 8) (p : MontWire) : Prop :=
  (∀ j (hj : j < 254), ((shadow508IR flags sign rows).eval e)[j]'(by omega) = p.1[j].eval e.toEnvironment) ∧
  (∀ j (hj : j < 254), ((shadow508IR flags sign rows).eval e)[254+j]'(by omega) = p.2.1[j].eval e.toEnvironment)

theorem rowPointwise_selected (e : ProverEnvironment K) (flags : Word 8) (sign : Wire)
    (rows : Vector (MontWire × MontWire) 8) (d : Fin 8) (neg : Bool)
    (hf : ∀ j : ℕ, j < 8 → Expression.eval e.toEnvironment flags[j]! = if j = d.val then 1 else 0)
    (hs : Expression.eval e.toEnvironment sign = if neg then 1 else 0) :
    rowPointwise e flags sign rows (if neg then rows[d].2 else rows[d].1) := by
  constructor
  · intro j hj
    have he := shadow508IR_eval flags sign rows e d neg hf hs ⟨j, by omega⟩
    change ((shadow508IR flags sign rows).eval e)[j]'(by omega) =
      Expression.eval e.toEnvironment ((oddShadowColumns (if neg then rows[d].2 else rows[d].1))[j]'(by omega)) at he
    rw [columns_x _ j hj] at he
    exact he
  · intro j hj
    have he := shadow508IR_eval flags sign rows e d neg hf hs ⟨254+j, by omega⟩
    change ((shadow508IR flags sign rows).eval e)[254+j]'(by omega) =
      Expression.eval e.toEnvironment ((oddShadowColumns (if neg then rows[d].2 else rows[d].1))[254+j]'(by omega)) at he
    rw [columns_y _ j hj] at he
    exact he

theorem oddGrid_rowPointwise (e : ProverEnvironment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e.toEnvironment P Q Qorig a b out)
    (rows : Vector (MontWire × MontWire) 8) (r : Fin 63) :
    ∃ d : Fin 8,
      (∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[r.val][i].eval e.toEnvironment = if i = d.val then 1 else 0) ∧
      rowPointwise e ((scalarFlags out.2.1.1 out.2.2.1.1)[r.val])
        ((scalarSigns out.2.1.1 out.2.2.1.1)[r.val]) rows
        (if oddSelectorNegative e.toEnvironment out r then rows[d].2 else rows[d].1) := by
  obtain ⟨d, hf⟩ := oddGridBoundTop_onehot e.toEnvironment P Q Qorig a b out h r
  refine ⟨d, hf, rowPointwise_selected e _ _ rows d _ ?_ (oddSelectorNegative_spec e.toEnvironment out r)⟩
  intro j hj
  rw [getElem!_pos ((scalarFlags out.2.1.1 out.2.2.1.1)[r.val]) j hj]
  exact hf j hj



end GF2BatchTileTree.ShadowSelectedRow
