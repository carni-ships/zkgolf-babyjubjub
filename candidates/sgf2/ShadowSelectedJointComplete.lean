import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.OddGF2BoundTopSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2LoopSelectedTagged
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2SemanticWords
import Solution.BabyJubJubScalarMulGF2.OddGF2SequenceFold
import Solution.BabyJubJubScalarMulGF2.OddGF2WordsJoint
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedGridComplete
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2Core GF2Arith GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GroupLaw MontCurve
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem selectedHighLoop_joint_complete (e : ProverEnvironment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e.toEnvironment P Q Qorig a b out)
    (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (rows : Vector (MontWire × MontWire) 8)
    (hr : ∀ d : Fin 8, OddRawCandidateFacts e.toEnvironment P Q out.1.1 d rows[d])
    (start : MontRnsWire)
    (hs : ∃ d : Fin 8, (∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[0][i].eval e.toEnvironment = if i = d.val then 1 else 0) ∧
      ∃ B, Tagged (joint P Q (1 + 2 * (d.val % 2)) (d.val / 2)) B ∧ WeierRnsWireValid e.toEnvironment B start)
    (hodd : a[0].eval e.toEnvironment = 1) (hz : out.2.1.2.eval e.toEnvironment = 0) :
    completeJudge e (GF2BatchTileTree.HighWindowLoopSelected.actualLoop out rows start)
      (fun acc => ∃ A, Tagged (joint P Q (wordVal e.toEnvironment a) (wordVal e.toEnvironment b)) A ∧ WeierRnsWireValid e.toEnvironment A acc) := by
  obtain ⟨d, hflags, B, ht, hv⟩ := hs
  obtain ⟨D, row, hf, hd, hon, hloop⟩ := selectedGridLoop_rows_complete e P Q Qorig a b out h hP hQ ann rows hr _ (joint_on hP hQ _ _) start ⟨B, ht, hv⟩
  obtain ⟨rs, hlen, hw, htop, ha, hb⟩ := boundTopSelector_semantic_words e.toEnvironment (oddPackedTable out.1.1 out.1.2) a b out.2 h.2.2 row hf
  have hj := oddLoopAccumulator_words_joint e.toEnvironment P Q hP hQ out D row rs d
    (topRowIndex e.toEnvironment a b out.2.2.1.2) a b hlen hflags htop hz hodd hd hw ha hb
  exact completeJudge.weaken hloop (fun acc hacc => by
    obtain ⟨A, ht, hv⟩ := hacc
    exact ⟨A, hj ▸ ht, hv⟩)



end GF2OddAxisIntegrate
