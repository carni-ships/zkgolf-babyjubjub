import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.TagGridFastMux
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep WeierRnsStep WeierRnsAdd WeierCurve
open WeierTable17 WeierTable17.PairTree
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Selector one picks the second axis; selector zero picks the first. -/
def oddQDoubleSelect (s : Wire) (p2 q2 : MontRnsWire) : Circuit K MontRnsWire :=
  fastMux s q2 p2

theorem oddQDoubleSelect_cost (s : Wire) (p2 q2 : MontRnsWire) :
    CostIs (oddQDoubleSelect s p2 q2) ⟨fastMuxA, fastMuxA⟩ :=
  fastMux_cost s q2 p2

theorem oddQDoubleSelect_sound (e : Environment K) (s : Wire) (Q Paxis Qaxis : Point)
    (p2 q2 : MontRnsWire)
    (hp : WeierRnsWireValid e (smul 2 Paxis) p2)
    (hq : WeierRnsWireValid e (smul 2 Qaxis) q2)
    (haxis : (if s.eval e = 1 then Qaxis else Paxis) = Q) :
    soundJudge e (oddQDoubleSelect s p2 q2) (fun r => WeierRnsWireValid e (smul 2 Q) r) := by
  have h := fastMux_sound e s (smul 2 Qaxis) (smul 2 Paxis) q2 p2 hq hp
  unfold oddQDoubleSelect
  split at haxis <;> split at h <;> simp_all

theorem oddQDoubleSelect_complete (e : ProverEnvironment K) (s : Wire) (Q Paxis Qaxis : Point)
    (p2 q2 : MontRnsWire)
    (hp : WeierRnsWireValid e.toEnvironment (smul 2 Paxis) p2)
    (hq : WeierRnsWireValid e.toEnvironment (smul 2 Qaxis) q2)
    (haxis : (if s.eval e.toEnvironment = 1 then Qaxis else Paxis) = Q) :
    completeJudge e (oddQDoubleSelect s p2 q2) (fun r => WeierRnsWireValid e.toEnvironment (smul 2 Q) r) := by
  have h := fastMux_complete e s (smul 2 Qaxis) (smul 2 Paxis) q2 p2 hq hp
  unfold oddQDoubleSelect
  split at haxis <;> split at h <;> simp_all












theorem oddQDoubleSelect_size : fastMuxA = 1607 := by decide

example : (76174 + 76277) - (1607 + 1607) = 149237 := by decide
example : 23860935 + (1607 + 1607) = 23864149 := by decide





end Solution.BabyJubJubScalarMulGF2.Short
