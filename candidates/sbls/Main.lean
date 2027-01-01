import Solution.BabyJubJubScalarMulBLS12381.GridTripleViewMainTheorems

namespace Solution.BabyJubJubScalarMulBLS12381

open Specs.BLS12381Fr
open Challenge.Instances.BabyJubJubScalarMulBLS12381.Interface

def main : Var Input (F scalarPrime) → Circuit (F scalarPrime) (Var Output (F scalarPrime)) :=
  GridTripleViewGridAll.main

noncomputable instance elaborated : ElaboratedCircuit (F scalarPrime) Input Output main :=
  GridTripleViewGridAll.elaborated

@[reducible] def allocations : Nat := 91421
@[reducible] def constraints : Nat := 91614

theorem soundness : GeneralFormalCircuit.Soundness (F scalarPrime) main Assumptions Spec :=
  GridTripleViewGridAll.soundness

theorem completeness :
    GeneralFormalCircuit.Completeness (F scalarPrime) main ProverAssumptions ProverSpec :=
  GridTripleViewGridAll.completeness

theorem mainCost : Challenge.CostR1CS.circuitCost main ⟨allocations, constraints⟩ :=
  GridTripleViewGridAll.mainCost

theorem isR1CS : Challenge.CostR1CS.isR1CS main := GridTripleViewGridAll.mainR1CS

theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main := GridTripleViewGridAll.mainIR

theorem computableWitness : ∀ n input,
    ProverEnvironment.OnlyAccessedBelow n
      (fun env : ProverEnvironment (F scalarPrime) => eval env input) →
    Circuit.ComputableWitnesses (main input) n := GridTripleViewGridAll.mainSafe

theorem requirementsChannelsLawful : ∀ input offset,
    ((main input).operations offset).RequirementsChannelsLawful
      elaborated.channelsWithGuarantees [] :=
  GridTripleViewGridAll.requirementsChannelsLawful

end Solution.BabyJubJubScalarMulBLS12381
