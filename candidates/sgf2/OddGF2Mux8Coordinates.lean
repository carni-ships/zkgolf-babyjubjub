import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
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
import Solution.BabyJubJubScalarMulGF2.OddGF2MuxCoordinates
import Solution.BabyJubJubScalarMulGF2.WeierTable17


section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def mux8Chosen (e : Environment K) (bits : Wire × Wire × Wire) (cells : Vector MontWire 8) : MontWire :=
  if bits.2.2.eval e = 1 then mux4Chosen e bits.1 bits.2.1 cells[4] cells[5] cells[6] cells[7]
  else mux4Chosen e bits.1 bits.2.1 cells[0] cells[1] cells[2] cells[3]

theorem mux8Coords_sound (e : Environment K) (bits : Wire × Wire × Wire) (cells : Vector MontWire 8) :
    soundJudge e (oddSeedMux bits cells) (fun z => muxCoords e z (mux8Chosen e bits cells)) := by
  unfold oddSeedMux
  apply soundJudge.bind (mux4Coords_sound e _ _ _ _ _ _); intro lo hlo
  apply soundJudge.bind (mux4Coords_sound e _ _ _ _ _ _); intro hi hhi
  apply soundJudge.weaken (muxCoords_sound e bits.2.2 hi lo); intro z hz
  by_cases h : bits.2.2.eval e = 1 <;> simp_all [muxCoords, mux8Chosen]

theorem mux8Coords_complete (e : ProverEnvironment K) (bits : Wire × Wire × Wire) (cells : Vector MontWire 8) :
    completeJudge e (oddSeedMux bits cells) (fun z => muxCoords e.toEnvironment z (mux8Chosen e.toEnvironment bits cells)) := by
  unfold oddSeedMux
  apply completeJudge.bind (mux4Coords_complete e _ _ _ _ _ _); intro lo hlo
  apply completeJudge.bind (mux4Coords_complete e _ _ _ _ _ _); intro hi hhi
  apply completeJudge.weaken (muxCoords_complete e bits.2.2 hi lo); intro z hz
  by_cases h : bits.2.2.eval e.toEnvironment = 1 <;> simp_all [muxCoords, mux8Chosen]

theorem mux8Chosen_onehot (e : Environment K) (f : Word 8) (cells : Vector MontWire 8) (d : Fin 8)
    (h : ∀ i (hi : i < 8), f[i].eval e = if i = d.val then 1 else 0) :
    mux8Chosen e (oddSeedFlagBits f) cells = cells[d] := by
  have hone : (1 : K).val = 1 := by decide
  have hi := oddSeedFlagBits_onehot e f d h
  rcases f2_cases ((oddSeedFlagBits f).1.eval e) with h0 | h0 <;>
  rcases f2_cases ((oddSeedFlagBits f).2.1.eval e) with h1 | h1 <;>
  rcases f2_cases ((oddSeedFlagBits f).2.2.eval e) with h2 | h2 <;>
    fin_cases d <;> simp_all [mux8Chosen, mux4Chosen, hone] <;> omega
end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000




end GF2BatchTileTree

end
