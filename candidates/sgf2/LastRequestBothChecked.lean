import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.Eight63OutputMetadata
import Solution.BabyJubJubScalarMulGF2.FastOddGridHigh
import Solution.BabyJubJubScalarMulGF2.LastRequestBothGrid
import Solution.BabyJubJubScalarMulGF2.LastRequestBoundMetadata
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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridSetupMetadata
import Solution.BabyJubJubScalarMulGF2.OddPackedMetadata

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2MontHelpers GF2MontRnsStep GF2RnsVec Short WeierCurve WeierRnsAdd GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] oddSetupFast lastRequestBoundTopSelector



theorem lastRequestBothBoundTopRns_checked {aff : Prop} (p q : MontRnsWire) (a b : Word 126)
    (hp : aff → AffineMR p) (hq : aff → AffineMR q)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (lastRequestBothBoundTopRns p q a b) (fun out =>
      OddGridSetupAffine out.1.1 ∧
      (GF2Core.AffineW out.1.2.1.1 ∧ Affine out.1.2.1.2) ∧
      ((∀ d ∈ out.1.2.2.1.1, GF2Core.AffineW d.1 ∧ Affine d.2) ∧ Affine out.1.2.2.1.2) ∧
      Eight63WordsAffine out.1.2.2.2 ∧ AffineMR out.2) := by
  unfold lastRequestBothBoundTopRns
  refine Checked.bind (OptOther10.oddGridBothHighRnsFast_checked p q hp hq) fun g hg => ?_
  have hgsetup : aff → OddSetupAffine g.1 := by
    intro h
    exact ⟨(hg h).1, (hg h).2.1, (hg h).2.2.1, (hg h).2.2.2.1, (hg h).2.2.2.2.1,
      (hg h).2.2.2.2.2.1, (hg h).2.2.2.2.2.2.1, (hg h).2.2.2.2.2.2.2.1⟩
  refine Checked.bind (oddSetupFast_checked g.1 hgsetup) fun t ht => ?_
  have hpacked : aff → ∀ i (hi : i < 8), GF2Core.AffineW (oddPackedTable g.1 t)[i] := by
    intro h
    exact oddPackedTable_affine (g.1,t) ⟨hgsetup h, (hg h).2.2.2.2.2.2.2.2.1,
      (hg h).2.2.2.2.2.2.2.2.2.1, ht h⟩
  refine Checked.bind (lastRequestBoundTopSelector_checked (oddPackedTable g.1 t) a b hpacked ha hb) fun selected hs => ?_
  apply Checked.pure
  intro h
  exact ⟨⟨hgsetup h, (hg h).2.2.2.2.2.2.2.2.1, (hg h).2.2.2.2.2.2.2.2.2.1, ht h⟩,
    (hs h).1, (hs h).2.1, (hs h).2.2, (hg h).2.2.2.2.2.2.2.2.2.2⟩





end GF2OddAxisIntegrate
