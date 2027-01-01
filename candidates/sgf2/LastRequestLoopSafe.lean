import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FastSeedMeta
import Solution.BabyJubJubScalarMulGF2.LastRequestBothSafe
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

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core Short GF2MontHelpers GF2MontRnsStep GF2RnsVec WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] oddRawCandidates oddSelectedSeedStart oddSelectedSeedStartFast 

theorem lastRequest_grid_reads_mono {n m : ℕ} {g : OddGridOutput}
    (h : OddSetupReads n g) (hn : n ≤ m) : OddSetupReads m g := by
  rcases h with ⟨a,b,c,d,e,f,g,h⟩
  exact ⟨readsMR_mono a hn, readsMR_mono b hn, readsMR_mono c hn, readsMR_mono d hn,
    readsMR_mono e hn, readsMR_mono f hn, readsMR_mono g hn, readsMR_mono h hn⟩









end GF2OddAxisIntegrate
