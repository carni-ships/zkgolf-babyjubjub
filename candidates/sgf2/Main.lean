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
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedMainCompleteWrapper
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedMainInterfaces
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedMainSoundWrapper

namespace Solution.BabyJubJubScalarMulGF2
open Challenge.F2Bits Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Challenge.CostR1CS Challenge.WitgenIR
open GF2OddAxisIntegrate Solution.BabyJubJubScalarMulGF2.GF2Core

@[noinline] def main : Var Input (F p2) → Circuit (F p2) (Var Output (F p2)) := lastRequestSelectedMainDiscard
@[reducible] def allocations : Nat := 11615791
@[reducible] def constraints : Nat := 11633390

noncomputable instance elaborated : ElaboratedCircuit (F p2) Input Output main := lastRequestSelectedDiscardElaborated

theorem requirementsChannelsLawful : ∀ input offset,
    ((main input).operations offset).RequirementsChannelsLawful
      elaborated.channelsWithGuarantees [] :=
  fun input offset => lastRequestSelectedDiscard_channels input offset

theorem soundness : GeneralFormalCircuit.Soundness (F p2) main Assumptions Spec :=
  lastRequestSelectedDiscard_soundness

theorem completeness : GeneralFormalCircuit.Completeness (F p2) main ProverAssumptions ProverSpec :=
  lastRequestSelectedDiscard_completeness

theorem mainCost : Challenge.CostR1CS.circuitCost main ⟨allocations, constraints⟩ :=
  lastRequestSelectedMainDiscard_cost

theorem isR1CS : Challenge.CostR1CS.isR1CS main :=
  lastRequestSelectedDiscard_isR1CS

theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main :=
  lastRequestSelectedDiscard_witgenIsIR

theorem computableWitness : ∀ n input,
    ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F p2) => eval env input) →
    Circuit.ComputableWitnesses (main input) n := lastRequestSelectedDiscard_computableWitness

#print axioms main
#print axioms allocations
#print axioms constraints
#print axioms requirementsChannelsLawful
#print axioms elaborated
#print axioms soundness
#print axioms completeness
#print axioms mainCost
#print axioms isR1CS
#print axioms witgenIsIR
#print axioms computableWitness
end Solution.BabyJubJubScalarMulGF2
