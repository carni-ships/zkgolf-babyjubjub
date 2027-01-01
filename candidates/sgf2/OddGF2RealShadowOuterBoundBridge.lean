import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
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
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2LoopSelectedTagged
import Solution.BabyJubJubScalarMulGF2.OddGF2RawAligned
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.ShortMath
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble
import Solution.BabyJubJubScalarMulGF2.TagMath

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2WitgenRns
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def OddRealShadowBoundResult (e : Environment K) (P Q : Point) (out : OddGridBoundTopOutput) (acc : MontRnsWire) : Prop :=
  ∃ d : Fin 8, (∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[0][i].eval e = if i = d.val then 1 else 0) ∧
    ∃ D : ℕ → Point, (∃ row : Fin 63 → Fin 8,
      (∀ r : Fin 63, ∀ i (hi : i < 8),
        (scalarFlags out.2.1.1 out.2.2.1.1)[r.val][i].eval e = if i = (row r).val then 1 else 0) ∧
      (∀ i (hi : i < 62), D i =
        if oddSelectorNegative e out ⟨i+1, by omega⟩ then
          edNeg (joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))
        else joint P Q (1 + 2 * ((row ⟨i+1, by omega⟩).val % 2)) ((row ⟨i+1, by omega⟩).val / 2))) ∧
    (∀ i, i < 62 → OnCurve (D i)) ∧
    ∃ A, Tagged (oddLoopAccumulator (joint P Q (1 + 2 * (d.val % 2)) (d.val / 2)) D 62) A ∧ WeierLoose e A acc


end GF2BatchTileTree
