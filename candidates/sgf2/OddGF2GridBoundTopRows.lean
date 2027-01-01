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
import Solution.BabyJubJubScalarMulGF2.OddGF2BoundTopFacts
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem oddGridBoundTop_onehot (e : Environment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e P Q Qorig a b out) (r : Fin 63) :
    ∃ d : Fin 8, ∀ i (hi : i < 8),
      (scalarFlags out.2.1.1 out.2.2.1.1)[r.val][i].eval e = if i = d.val then 1 else 0 := by
  by_cases hz : r.val = 0
  · let d : Fin 8 := ⟨topRowIndex e a b out.2.2.1.2, topRowIndex_bound e a b out.2.2.1.2⟩
    refine ⟨d, ?_⟩
    intro i hi
    have ht := (boundTopSelector_top e (oddPackedTable out.1.1 out.1.2) a b out.2 h.2.2).1 i hi
    simpa only [hz, scalarFlags, scalarRequest, Vector.getElem_ofFn, Fin.isValue, ite_true] using ht
  · exact scalarSelector_lower_onehot e a b out.2.1.1 out.2.2.1.1 out.2.2.1.2 h.2.2.2.1 r (Nat.pos_of_ne_zero hz)

theorem oddGridBoundTop_selected (e : Environment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e P Q Qorig a b out) (r : Fin 63) :
    ∃ d : Fin 8, ∀ c (hc : c < 1100), (out.2.2.2[r.val][c]).eval e =
      ((oddPackedTable out.1.1 out.1.2)[d.val][c]).eval e +
        (if 550 ≤ c ∧ c < 1100 then (scalarSigns out.2.1.1 out.2.2.1.1)[r.val].eval e else 0) := by
  obtain ⟨d, hd⟩ := oddGridBoundTop_onehot e P Q Qorig a b out h r
  exact ⟨d, fun c hc => h.2.2.2.2 r.val c d.val r.isLt hc d.isLt hd⟩
end GF2BatchTileTree
