import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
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
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep
import Solution.BabyJubJubScalarMulGF2.WeierTable17


section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2WitgenRns
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Decode three row bits from a one-hot flag word. -/
def oddSeedFlagBits (f : Word 8) : Wire × Wire × Wire :=
  (f[1] + f[3] + f[5] + f[7], f[2] + f[3] + f[6] + f[7],
    f[4] + f[5] + f[6] + f[7])

/-- Decode the actual request-zero one-hot wires. -/
def oddSeedBits (out : OddGridBoundTopOutput) : Wire × Wire × Wire :=
  oddSeedFlagBits ((scalarFlags out.2.1.1 out.2.2.1.1)[0])

def oddSeedMux (bits : Wire × Wire × Wire) (cells : Vector MontWire 8) : Circuit K MontWire := do
  let lo ← muxWeier4 bits.1 bits.2.1 cells[0] cells[1] cells[2] cells[3]
  let hi ← muxWeier4 bits.1 bits.2.1 cells[4] cells[5] cells[6] cells[7]
  muxMont bits.2.2 hi lo

/-- Select a positive raw cell using the request-zero flags. -/
def oddSeedSelect (out : OddGridBoundTopOutput) : Circuit K MontWire :=
  oddSeedMux (oddSeedBits out) (Vector.ofFn fun i => project (oddGridCells out.1.1)[i])

theorem oddSeedSelect_cost (out : OddGridBoundTopOutput) :
    CostIs (oddSeedSelect out) ⟨3563, 3563⟩ := by
  unfold oddSeedSelect oddSeedMux
  exact costIs_eq (CostIs.bind (muxWeier4_cost _ _ _ _ _ _) fun lo =>
    CostIs.bind (muxWeier4_cost _ _ _ _ _ _) fun hi =>
    muxMont_cost _ hi lo) (by decide +kernel)

def oddSelectedSeedStart (out : OddGridBoundTopOutput) : Circuit K MontRnsWire := do
  let raw ← oddSeedSelect out
  toMontRns raw

theorem oddSelectedSeedStart_cost (out : OddGridBoundTopOutput) :
    CostIs (oddSelectedSeedStart out) ⟨10273, 10273⟩ := by
  unfold oddSelectedSeedStart
  exact costIs_eq (CostIs.bind (oddSeedSelect_cost out) fun raw => toMontRns_cost raw) (by decide +kernel)




end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def oddSeedMuxPoint (e : Environment K) (bits : Wire × Wire × Wire) (p : Fin 8 → Point) : Point :=
  let lo := match (bits.1.eval e).val + 2 * (bits.2.1.eval e).val with
    | 0 => p 0 | 1 => p 1 | 2 => p 2 | _ => p 3
  let hi := match (bits.1.eval e).val + 2 * (bits.2.1.eval e).val with
    | 0 => p 4 | 1 => p 5 | 2 => p 6 | _ => p 7
  if bits.2.2.eval e = 1 then hi else lo

theorem oddSeedMux_sound (e : Environment K) (bits : Wire × Wire × Wire)
    (cells : Vector MontWire 8) (p : Fin 8 → Point)
    (h : ∀ d : Fin 8, WeierWireValid e (p d) cells[d]) :
    soundJudge e (oddSeedMux bits cells) (WeierWireValid e (oddSeedMuxPoint e bits p)) := by
  unfold oddSeedMux oddSeedMuxPoint
  apply soundJudge.bind (muxWeier4_sound e _ _ _ _ _ _ _ _ _ _ (h 0) (h 1) (h 2) (h 3)); intro lo hlo
  apply soundJudge.bind (muxWeier4_sound e _ _ _ _ _ _ _ _ _ _ (h 4) (h 5) (h 6) (h 7)); intro hi hhi
  exact muxWeier_sound e _ _ _ hi lo hhi hlo
end GF2BatchTileTree

end
