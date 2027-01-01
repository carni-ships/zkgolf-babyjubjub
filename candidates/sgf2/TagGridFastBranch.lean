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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagGridFastMath
import Solution.BabyJubJubScalarMulGF2.TagGridFastMux


section



namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Witgen GF2WitgenRns GF2RnsExtra WeierWitgen
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192




end Solution.BabyJubJubScalarMulGF2.Short

end

section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Witgen GF2WitgenRns GF2RnsExtra WeierWitgen
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def fastGridFallback (p : MontRnsWire) : Circuit K MontRnsWire := fastMux p.2.2.1 fastOrder2 p

theorem fastGridFallback_cost (p : MontRnsWire) : CostIs (fastGridFallback p) ⟨fastMuxA, fastMuxA⟩ := fastMux_cost _ _ _
theorem fastGridFallback_elab (p : MontRnsWire) : ElabSpec (fastGridFallback p) fastMuxA := fastMux_elab _ _ _
theorem fastGridFallback_checked {aff : Prop} (p : MontRnsWire) (hp : aff → AffineMR p) : Checked aff (fastGridFallback p) AffineMR :=
  fastMux_checked _ _ _ (fun h => (hp h).2.2.1) (fun _ => fastOrder2_affine) hp
theorem fastGridFallback_safe {n : ℕ} (p : MontRnsWire) (hp : ReadsMR n p) : Safe n (fastGridFallback p) ReadsMR :=
  fastMux_safe _ _ _ hp.2.2.1 (fastOrder2_reads n) hp

theorem fastGrid_inf_iff (e : Environment K) (X : Point) (p : MontRnsWire) (hp : WeierRnsWireValid e X p) :
    p.2.2.1.eval e = 1 ↔ X = zero := by
  have hh := montRepValid_isInf_iff (weierRepValid_iff.mp hp.2.2.1)
  simpa only [montRepOfEnv, decide_eq_true_eq] using hh

theorem fastGridFallback_sound (e : Environment K) (X : Point) (p : MontRnsWire) (hp : WeierRnsWireValid e X p) :
    soundJudge e (fastGridFallback p) (fun r => WeierRnsWireValid e (if p.2.2.1.eval e = 1 then order2 else X) r) :=
  fastMux_sound e _ order2 X _ _ (fastOrder2_valid e) hp

theorem fastGridFallback_complete (e : ProverEnvironment K) (X : Point) (p : MontRnsWire) (hp : WeierRnsWireValid e.toEnvironment X p) :
    completeJudge e (fastGridFallback p) (fun r => WeierRnsWireValid e.toEnvironment (if p.2.2.1.eval e.toEnvironment = 1 then order2 else X) r) :=
  fastMux_complete e _ order2 X _ _ (fastOrder2_valid e.toEnvironment) hp
end Solution.BabyJubJubScalarMulGF2.Short

end
