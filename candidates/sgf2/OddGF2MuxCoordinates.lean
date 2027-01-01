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
import Solution.BabyJubJubScalarMulGF2.OddGF2SeedMuxRow
import Solution.BabyJubJubScalarMulGF2.WeierTable17


section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def muxCoords (e : Environment K) (a b : MontWire) : Prop :=
  wordVal e a.1 = wordVal e b.1 ∧ wordVal e a.2.1 = wordVal e b.2.1

theorem muxCoords_sound (e : Environment K) (s : Wire) (x y : MontWire) :
    soundJudge e (muxMont s x y) (fun z => muxCoords e z (if s.eval e = 1 then x else y)) := by
  apply soundJudge.weaken (muxMont_sound e s x y)
  intro z h
  by_cases hs : s.eval e = 1 <;> simp_all [muxCoords]

theorem muxCoords_complete (e : ProverEnvironment K) (s : Wire) (x y : MontWire) :
    completeJudge e (muxMont s x y) (fun z => muxCoords e.toEnvironment z (if s.eval e.toEnvironment = 1 then x else y)) := by
  apply completeJudge.weaken (muxMont_complete e s x y)
  intro z h
  by_cases hs : s.eval e.toEnvironment = 1 <;> simp_all [muxCoords]

end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def mux4Chosen (e : Environment K) (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire) : MontWire :=
  if b1.eval e = 1 then (if b0.eval e = 1 then m3 else m2)
  else (if b0.eval e = 1 then m1 else m0)

theorem mux4Coords_sound (e : Environment K) (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire) :
    soundJudge e (muxWeier4 b0 b1 m0 m1 m2 m3) (fun z => muxCoords e z (mux4Chosen e b0 b1 m0 m1 m2 m3)) := by
  unfold muxWeier4
  apply soundJudge.bind (muxCoords_sound e b0 m1 m0); intro lo hlo
  apply soundJudge.bind (muxCoords_sound e b0 m3 m2); intro hi hhi
  apply soundJudge.weaken (muxCoords_sound e b1 hi lo); intro z hz
  by_cases h0 : b0.eval e = 1 <;> by_cases h1 : b1.eval e = 1 <;>
    simp_all [muxCoords, mux4Chosen]

theorem mux4Coords_complete (e : ProverEnvironment K) (b0 b1 : Wire) (m0 m1 m2 m3 : MontWire) :
    completeJudge e (muxWeier4 b0 b1 m0 m1 m2 m3) (fun z => muxCoords e.toEnvironment z (mux4Chosen e.toEnvironment b0 b1 m0 m1 m2 m3)) := by
  unfold muxWeier4
  apply completeJudge.bind (muxCoords_complete e b0 m1 m0); intro lo hlo
  apply completeJudge.bind (muxCoords_complete e b0 m3 m2); intro hi hhi
  apply completeJudge.weaken (muxCoords_complete e b1 hi lo); intro z hz
  by_cases h0 : b0.eval e.toEnvironment = 1 <;> by_cases h1 : b1.eval e.toEnvironment = 1 <;>
    simp_all [muxCoords, mux4Chosen]
end GF2BatchTileTree

end
