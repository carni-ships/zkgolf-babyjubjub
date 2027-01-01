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
import Solution.BabyJubJubScalarMulGF2.OddPackedMetadata

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core Short GF2MontHelpers GF2MontRnsStep WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer GF2RnsVec GF2RnsOps
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] oddSetupFast lastRequestBoundTopSelector



theorem lastRequestBothBoundTopRns_grid_safe (p q : MontRnsWire) (a b : Word 126) {n : ℕ}
    (hp : ReadsMR n p) (hq : ReadsMR n q) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (lastRequestBothBoundTopRns p q a b) (fun m out =>
      OddSetupReads m out.1.1.1 ∧ ReadsMR m out.1.1.1.qdouble ∧ ReadsMR m out.2 ∧
      (ReadsW m out.1.2.1.1 ∧ Reads m out.1.2.1.2) ∧
      ((∀ d ∈ out.1.2.2.1.1, ReadsW m d.1 ∧ Reads m d.2) ∧ Reads m out.1.2.2.1.2) ∧
      Eight63WordsReads m out.1.2.2.2) := by
  unfold lastRequestBothBoundTopRns
  refine Safe.bind (OptOther10.oddGridBothHighRnsFast_safe p q hp hq) fun j hj g hg => ?_
  have hgrid : OddSetupReads j g.1 :=
    ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1,
      hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1⟩
  refine Safe.bind (oddSetupFast_safe g.1 hgrid) fun k hk t ht => ?_
  have hgrid' : OddSetupReads k g.1 := by
    rcases hgrid with ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨readsMR_mono a hk, readsMR_mono b hk, readsMR_mono c hk, readsMR_mono d hk,
      readsMR_mono e hk, readsMR_mono f hk, readsMR_mono g hk, readsMR_mono h hk⟩
  have htable := oddPackedTable_reads (g.1,t) ⟨hgrid', readsMR_mono hg.2.2.2.2.2.2.2.2.1 hk,
    readsMR_mono hg.2.2.2.2.2.2.2.2.2.1 hk, ht⟩
  refine Safe.bind (lastRequestBoundTopSelector_safe (oddPackedTable g.1 t) a b htable
    (ha.mono (by omega)) (hb.mono (by omega))) fun l hl sel hs => ?_
  apply Safe.pure
  intro m hm
  have grid : OddSetupReads m g.1 := by
    rcases hgrid with ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨readsMR_mono a (by omega), readsMR_mono b (by omega), readsMR_mono c (by omega), readsMR_mono d (by omega), readsMR_mono e (by omega), readsMR_mono f (by omega), readsMR_mono g (by omega), readsMR_mono h (by omega)⟩
  refine ⟨grid, readsMR_mono hg.2.2.2.2.2.2.2.2.2.1 (by omega), readsMR_mono hg.2.2.2.2.2.2.2.2.2.2 (by omega), ?_, ?_, ?_⟩
  · exact ⟨hs.1.1.mono hm, hs.1.2.mono hm⟩
  · exact ⟨fun d hd => ⟨(hs.2.1.1 d hd).1.mono hm, (hs.2.1.1 d hd).2.mono hm⟩, hs.2.1.2.mono hm⟩
  · exact fun i hi => (hs.2.2 i hi).mono hm





end GF2OddAxisIntegrate
