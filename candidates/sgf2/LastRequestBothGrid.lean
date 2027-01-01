import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FastOddGridHigh
import Solution.BabyJubJubScalarMulGF2.FastSeedDef
import Solution.BabyJubJubScalarMulGF2.FastSetupOffset
import Solution.BabyJubJubScalarMulGF2.LastRequestBoundTop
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
import Solution.BabyJubJubScalarMulGF2.OddQDoubleSelect

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000







theorem lastRequestBothGridLoop._proof_1 : ¬(62 : Nat) ≤ 62 → False := by decide
theorem lastRequestBothGridLoop._proof_2 : (62 : Nat) ≤ 62 := by decide






def lastRequestBothBoundTopRns (p q : MontRnsWire) (a b : Word 126) := do
  let g ← OptOther10.oddGridBothHighRnsFast p q
  let t ← oddSetupFast g.1
  let selected ← lastRequestBoundTopSelector (oddPackedTable g.1 t) a b
  pure (((g.1,t),selected),g.2)

def lastRequestBothBoundTopRnsCostA : ℕ := 934133
def lastRequestBothBoundTopRnsCostC : ℕ := 935382

theorem lastRequestBothBoundTopRns_cost (p q : MontRnsWire) (a b : Word 126) :
    CostIs (lastRequestBothBoundTopRns p q a b) ⟨lastRequestBothBoundTopRnsCostA, lastRequestBothBoundTopRnsCostC⟩ := by
  unfold lastRequestBothBoundTopRns
  exact costIs_eq (CostIs.bind (OptOther10.oddGridBothHighRnsFast_cost p q) fun g =>
    CostIs.bind (oddSetupFast_cost g.1) fun t =>
    CostIs.bind (lastRequestBoundTopSelector_cost (oddPackedTable g.1 t) a b) fun selected =>
    CostIs.pure (((g.1,t),selected),g.2)) (by decide +kernel)

theorem lastRequestBothBoundTopRns_elab (p q : MontRnsWire) (a b : Word 126) :
    ElabSpec (lastRequestBothBoundTopRns p q a b) lastRequestBothBoundTopRnsCostA := by
  unfold lastRequestBothBoundTopRns lastRequestBothBoundTopRnsCostA
  exact (ElabSpec.bind (OptOther10.oddGridBothHighRnsFast_elab p q) fun g =>
    ElabSpec.bind (oddSetupFast_elab g.1) fun t =>
    ElabSpec.bind (lastRequestBoundTopSelector_elab (oddPackedTable g.1 t) a b) fun selected =>
    ElabSpec.pure (((g.1,t),selected),g.2)).eq (by decide +kernel)



def lastRequestBothGridLoopRnsCostA : ℕ := 11038325
def lastRequestBothGridLoopRnsCostC : ℕ := 10991896














end GF2OddAxisIntegrate
