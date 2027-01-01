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
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2LoopSelectedTagged
import Solution.BabyJubJubScalarMulGF2.OddGF2OuterSemanticWords
import Solution.BabyJubJubScalarMulGF2.OddGF2RawAligned
import Solution.BabyJubJubScalarMulGF2.OddGF2WordsJoint
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble
import Solution.BabyJubJubScalarMulGF2.TagMath
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2WitgenRns
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- The bound grid accumulator is tagged as the reconstructed joint, when the asserted bits hold. -/
theorem oddRealShadowBound_accumulator_joint (e : Environment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput) (acc : MontRnsWire)
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hg : OddGridBoundTopFacts e P Q Qorig a b out)
    (hb : OddRealShadowBoundResult e P Q out acc)
    (ho : a[0].eval e = 1) (hz : out.2.1.2.eval e = 0) :
    ∃ A, Tagged (joint P Q (wordVal e a) (wordVal e b)) A ∧ WeierLoose e A acc := by
  obtain ⟨seed, D, row, rows, hlen, hs, _, hd, hr, ht, ha, hb, _, A, htag, hacc⟩ :=
    oddRealShadowBound_semantic_words_with_seed e P Q Qorig a b out acc hg hb
  have hj := oddLoopAccumulator_words_joint e P Q hP hQ out D row rows seed
    (topRowIndex e a b out.2.2.1.2) a b hlen hs ht hz ho hd hr ha hb
  exact ⟨A, hj ▸ htag, hacc⟩


end GF2BatchTileTree
