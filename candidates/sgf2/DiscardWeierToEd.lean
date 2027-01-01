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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep
import Solution.BabyJubJubScalarMulGF2.WeierToEdSelect

namespace Solution.BabyJubJubScalarMulGF2.WeierWindow5Signed

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierRnsAdd
open Solution.BabyJubJubScalarMulGF2.WeierTable17
open Solution.BabyJubJubScalarMulGF2.DiscardCarry

def weierToEdDiscardCostA : ℕ := OptOther14.weierToEdDiscardSelCostA
def weierToEdDiscardCostC : ℕ := OptOther14.weierToEdDiscardSelCostC

def weierToEdCircuitDiscard (acc : MontRnsWire) : Circuit K (Word 254 × Word 254) :=
  OptOther14.weierToEdCircuitDiscardSel acc

theorem weierToEdCircuitDiscard_cost (acc : MontRnsWire) :
    CostIs (weierToEdCircuitDiscard acc) ⟨weierToEdDiscardCostA, weierToEdDiscardCostC⟩ :=
  OptOther14.weierToEdCircuitDiscardSel_cost acc

theorem weierToEdCircuitDiscard_elab (acc : MontRnsWire) :
    ElabSpec (weierToEdCircuitDiscard acc) weierToEdDiscardCostA :=
  OptOther14.weierToEdCircuitDiscardSel_elab acc

theorem weierToEdCircuitDiscard_checked {aff : Prop} (acc : MontRnsWire) (hacc : aff → AffineMR acc) :
    Checked aff (weierToEdCircuitDiscard acc) (fun xy => GF2Core.AffineW xy.1 ∧ GF2Core.AffineW xy.2) :=
  OptOther14.weierToEdCircuitDiscardSel_checked acc hacc

theorem weierToEdCircuitDiscard_safe {n : ℕ} (acc : MontRnsWire) (hacc : ReadsMR n acc) :
    Safe n (weierToEdCircuitDiscard acc) (fun m xy => ReadsW m xy.1 ∧ ReadsW m xy.2) :=
  OptOther14.weierToEdCircuitDiscardSel_safe acc hacc

theorem weierToEdCircuitDiscard_sound (env : Environment K) (R : Point) (acc : MontRnsWire)
    (hR : OnCurve R) (hacc : WeierRnsWireValid env R acc) :
    soundJudge env (weierToEdCircuitDiscard acc) (fun xy =>
      wordVal env xy.1 = R.x.val ∧ wordVal env xy.2 = R.y.val) :=
  OptOther14.weierToEdCircuitDiscardSel_sound env R acc hR hacc

theorem weierToEdCircuitDiscard_complete (env : ProverEnvironment K) (R : Point) (acc : MontRnsWire)
    (hR : OnCurve R) (hacc : WeierRnsWireValid env.toEnvironment R acc) :
    completeJudge env (weierToEdCircuitDiscard acc) (fun _ => True) :=
  OptOther14.weierToEdCircuitDiscardSel_complete env R acc hR hacc

end Solution.BabyJubJubScalarMulGF2.WeierWindow5Signed
