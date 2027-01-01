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
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Solution.BabyJubJubScalarMulGF2.OddQDoubleSelect
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SelectedAxis
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer GroupLaw
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem selected_double_sound (e : Environment K) (s : Wire) (P Q : Point) (p2 q2 : MontRnsWire)
    (hp : WeierRnsWireValid e (smul 2 (if s.eval e = 1 then P else Q)) p2)
    (hq : WeierRnsWireValid e (smul 2 (if s.eval e = 1 then Q else P)) q2) :
    soundJudge e (oddQDoubleSelect s p2 q2) (fun r => WeierRnsWireValid e (smul 2 Q) r) :=
  oddQDoubleSelect_sound e s Q _ _ p2 q2 hp hq (selected_axis_identity s e P Q)


end GF2OddAxisIntegrate
