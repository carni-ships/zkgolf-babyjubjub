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
import Solution.BabyJubJubScalarMulGF2.OddGF2CandidateSignedValid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2ShadowInputMatch
import Solution.BabyJubJubScalarMulGF2.OddGF2SignedRowTag
import Solution.BabyJubJubScalarMulGF2.SelectedShadowRnsComplete
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedRowPointwise
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree.ShadowSelectedRow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GroupLaw MontCurve GF2OddAxisIntegrate
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
attribute [local irreducible] scalarFlags scalarSigns oddLoopXs oddLoopYs oddSelectorNegative

theorem selectedRow_facts (e : Environment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e P Q Qorig a b out)
    (rows : Vector (MontWire × MontWire) 8)
    (hr : ∀ d : Fin 8, OddRawCandidateFacts e P Q out.1.1 d rows[d])
    (r : Fin 63) (d : Fin 8)
    (hf : ∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[r.val][i].eval e = if i = d.val then 1 else 0) :
    let neg := oddSelectorNegative e out r
    let raw := if neg then rows[d].2 else rows[d].1
    WeierWireValid e (if neg then edNeg (oddGridPoints P Q)[d] else (oddGridPoints P Q)[d]) raw ∧
    RnsRepresents e (oddLoopXs out)[r.val] (wordVal e raw.1) ∧
    RnsRepresents e (oddLoopYs out)[r.val] ((wordVal e raw.2.1 : ℤ) + (NineRow.offset : ℤ)) := by
  let neg := oddSelectorNegative e out r
  have hm := oddShadowInput_match e P Q out r d rows[d] neg hf (hr d)
  have hrns := selectedShadow_rns e P Q Qorig a b out h r neg (oddSelectorNegative_spec e out r) _ hm
  exact ⟨oddCandidate_signed_valid e P Q out.1.1 d rows[d] neg (hr d), hrns⟩


end GF2BatchTileTree.ShadowSelectedRow
