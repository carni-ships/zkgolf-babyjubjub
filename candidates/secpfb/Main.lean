import Solution.Secp256k1ScalarMulFixedBase.RouteSetup
import Solution.Secp256k1ScalarMulFixedBase.CoupledSparsePlans
import Solution.Secp256k1ScalarMulFixedBase.CoupledChainRows
import Solution.Secp256k1ScalarMulFixedBase.CoupledChainWitnesses
import Solution.Secp256k1ScalarMulFixedBase.FinalHost
import Solution.Secp256k1ScalarMulFixedBase.FinalShift
set_option linter.all false

set_option maxHeartbeats 8000000


/- Consolidated from Solution.Secp256k1ScalarMulFixedBase.IRMainCertificates. -/
section
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace Solution.Secp256k1ScalarMulFixedBase
open Challenge.WitgenIR
attribute [local irreducible] operationsUseIR flatOperationsUseIR IsIR

namespace CoupledSlope
theorem ir (t : Var CoupledSeed.Tables CoupledMod.K) : UsesIRCirc (main t) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.witnessIR _ _ (Radix16BinarySeed.lamIR_isIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.assertion (NormalizeImplicit.main_usesIR _ _)) fun _ => UsesIRCirc.pure _
end CoupledSlope

namespace CoupledCore
theorem ir (c : ℕ) (i : Var Input CoupledMod.K) : UsesIRCirc (main c i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16SexticSquare.main_usesIR _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16PencilIntercept.main_usesIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (CoupledSparse.ir _ _)) fun _ => UsesIRCirc.pure _
theorem ir11 (c : ℕ) (pl : CoupledSparse.SparsePlan 11) (hm : CoupledSparse.planMatches pl (CoupledSeed.forms c)) (i : Var Input CoupledMod.K) : UsesIRCirc (main11 c pl hm i) := by
  unfold main11
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16SexticSquare.main_usesIR _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16PencilIntercept.main_usesIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (CoupledSparse.ir11 _ _)) fun _ => UsesIRCirc.pure _
theorem ir10 (c : ℕ) (pl : CoupledSparse.SparsePlan 10) (hm : CoupledSparse.planMatches pl (CoupledSeed.forms c)) (i : Var Input CoupledMod.K) : UsesIRCirc (main10 c pl hm i) := by
  unfold main10
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16SexticSquare.main_usesIR _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16PencilIntercept.main_usesIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (CoupledSparse.ir10 _ _)) fun _ => UsesIRCirc.pure _
end CoupledCore
namespace TripleCore
theorem ir (i : Var CoupledCore.Input CoupledMod.K) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16SexticSquare.main_usesIR _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16PencilIntercept.main_usesIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (CoupledSparse.ir11 _ _)) fun _ => UsesIRCirc.pure _
end TripleCore
namespace HostCore
theorem ir (i : Var CoupledCore.Input CoupledMod.K) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16SexticSquare.main_usesIR _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16PencilIntercept.main_usesIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (CoupledSparse.ir9 _ _)) fun _ => UsesIRCirc.pure _
end HostCore
namespace PairCheck
theorem ir (x : Var (fields 4) CoupledMod.K) : UsesIRCirc (main x) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  exact UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)
end PairCheck
namespace CoupledPair
theorem ir (i : Var Inputs CoupledMod.K) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (CoupledSlope.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (CoupledSlope.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (TripleCore.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (CoupledCore.ir _ _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.assertion (PairCheck.ir _)) fun _ => UsesIRCirc.pure _
end CoupledPair

namespace HostShift
theorem ir (h : UnitRanges.HostCfg) (s : Vector CoupledMod.K 2) (x : Var (fields 4) CoupledMod.K) :
    UsesIRCirc (main h s x) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  exact UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)
end HostShift
namespace FinalShift
theorem ir (s : Vector CoupledMod.K 2) (x : Var (fields 6) CoupledMod.K) :
    UsesIRCirc (main s x) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  exact UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)
end FinalShift
namespace HostMerge
theorem ir (k : Fin 22) (i : Var Inputs CoupledMod.K) : UsesIRCirc (main k i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (CoupledSlope.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (HostCore.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.witnessIR _ _ (Radix16QuartetMergeCircuit.lamIR_isIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (NormalizeImplicit.main_usesIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16BinaryNative.main_usesIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.assertion (HostShift.ir _ _ _)) fun _ => UsesIRCirc.pure _
end HostMerge
namespace TripleCheck
theorem ir (x : Var (fields 6) CoupledMod.K) : UsesIRCirc (main x) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)) fun _ => ?_
  exact UsesIRCirc.assertion (RangeCheck.main_usesIR _ _)
end TripleCheck
namespace TripleSeed
theorem ir (i : Var Inputs CoupledMod.K) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (CoupledSlope.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (CoupledSlope.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (CoupledSlope.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (TripleCore.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (CoupledCore.ir10 _ _ CoupledSparsePlans.plan8_matches _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (CoupledCore.ir11 _ _ CoupledSparsePlans.plan12_matches _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.assertion (TripleCheck.ir _)) fun _ => UsesIRCirc.pure _
end TripleSeed
namespace SelfHost
theorem ir (k : Fin 22) (i : Var Inputs CoupledMod.K) : UsesIRCirc (main k i) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (CoupledSlope.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (HostCore.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.witnessIR _ _ (Radix16QuartetMergeCircuit.lamIR_isIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.assertion (NormalizeImplicit.main_usesIR _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16BinaryNative.main_usesIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.assertion (HostShift.ir _ _ _)) fun _ => UsesIRCirc.pure _
end SelfHost
namespace CoupledChain
theorem main_usesIR (p : Var Radix16Points.Points CoupledMod.K) : UsesIRCirc (main p) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (TripleSeed.ir _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (HostMerge.ir _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (HostMerge.ir _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (HostMerge.ir _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (HostMerge.ir _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (HostMerge.ir _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (HostMerge.ir _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (HostMerge.ir _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (SelfHost.ir _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16QuartetMergeCircuit.main_usesIR _ _)) fun _ => ?_
  exact UsesIRCirc.subcircuit (Radix16QuartetMergeCircuit.main_usesIR _ _)
end CoupledChain

end Solution.Secp256k1ScalarMulFixedBase
end
/- Consolidated from Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredMain. -/
section
/- Consolidated from Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredFusedCW. -/
section
/- Consolidated from Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredFusedCost. -/
section
/- Consolidated from Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredFused. -/
section
/- Consolidated from Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredRaw. -/
section

set_option backward.isDefEq.respectTransparency false





namespace Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredRaw

open Radix16Points (Points)
open Radix16OddState (State)
open Specs.ShortWeierstrass
open Radix16BinaryOutputBridge (root)
open Radix16BinaryDescriptor (context StrongBounds)
open Radix16BinaryContext (point)
open Specs.Secp256k1 (Fp curve)
open Challenge.CostR1CS

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

attribute [local irreducible] CoupledChain.main Radix16FactoredSelectAll.main
attribute [local irreducible] NativeTable.circuit BooleanBasis.circuit

def partialScalar (db : fields 256 (F circomPrime)) : ℤ :=
  Layout22Schedule.partialScalar Radix16Top11Recode.layout (Radix16Top11Recode.digit db) 21

def Spec (db : fields 256 (F circomPrime)) (out : State (F circomPrime)) : Prop :=
  StrongBounds root out ∧ OnCurve curve (point (context root) out) ∧
    GroupLaw.zsmul (partialScalar db) (.affine Tables.Gpt) = .affine (point (context root) out) ∧
    Odd (partialScalar db) ∧ |partialScalar db| < 2^245

theorem selected_matches (db : fields 256 (F circomPrime)) (points : Points (F circomPrime))
    (hb : Radix16Top11Recode.Assumptions db) (hs : Radix16FactoredSelectAll.Spec db points) :
    Radix16QuartetChainBase.Matches points (Radix16Top11Recode.digit db) := by
  intro i
  simpa only [Radix16Top11Recode.offset,Radix16Top11Tables.offset,Tables.Gpt,Specs.Secp256k1.G] using
    (Radix16Top11ScheduleBridge.selected_spec db points hb hs i).2

theorem chain_assumptions (db : fields 256 (F circomPrime)) (points : Points (F circomPrime))
    (hb : Radix16Top11Recode.Assumptions db) (hs : Radix16FactoredSelectAll.Spec db points) :
    CoupledChain.Assumptions points := by
  refine ⟨⟨?_,⟨Radix16Top11Recode.digit db,Radix16Top11Recode.digits db hb,selected_matches db points hb hs⟩⟩,
    fun i => Radix16BinaryTableBounds.selected_tight db points hb hs i⟩
  intro i
  have h := (Radix16Top11ScheduleBridge.selected_spec db points hb hs i).1
  exact ⟨h.1,h.2,Radix16BinaryTableBounds.selected_support db points hb hs i⟩

theorem chain_spec (db : fields 256 (F circomPrime)) (points : Points (F circomPrime))
    (out : State (F circomPrime)) (hb : Radix16Top11Recode.Assumptions db)
    (hs : Radix16FactoredSelectAll.Spec db points)
    (ho : Radix16QuartetChainBase.NodeSpec ⟨20,by decide⟩ points out) : Spec db out := by
  have hx := Radix16QuartetChainBase.value_scalar Radix16BinaryNodes.nodes[20] points
    (Radix16Top11Recode.digit db) (selected_matches db points hb hs)
  rw [Radix16BinaryNodes.root_eq,Radix16BinarySchedule.chosen_scalar_eq_prefix] at hx
  have he := ho.2.2.1
  rw [Radix16BinaryNodes.root_eq] at he
  exact ⟨ho.1,ho.2.1,hx.trans he.symm,Radix16Top11ScheduleBridge.scalar_facts db points hb hs⟩

def main (db : Var (fields 256) (F circomPrime)) :
    Circuit (F circomPrime) (Var State (F circomPrime)) := do
  let points ← subcircuit Radix16FactoredSelectAll.circuit db
  subcircuit CoupledChain.circuit points

theorem select_length (input : Var (fields 256) (F circomPrime)) :
    Radix16FactoredSelectAll.circuit.localLength input = 3043 := rfl

theorem chain_length (input : Var Points (F circomPrime)) :
    CoupledChain.circuit.localLength input = 8056 := CoupledChain.localLength input

attribute [local circuit_norm] select_length chain_length

instance elaborated : ElaboratedCircuit (F circomPrime) (fields 256) State main where
  localLength _ := 11099
  localLength_eq := by intros; simp only [main, circuit_norm]
  output input offset := (main input).output offset
  output_eq := by intros; rfl
  subcircuitsConsistent := by intros; simp only [main, circuit_norm, Nat.add_comm]
  channelsWithGuarantees := Radix16FactoredSelectAll.circuit.channelsWithGuarantees ++ CoupledChain.circuit.channelsWithGuarantees
  channelsLawful := by intros; simp only [main, circuit_norm] <;> constructor <;> exact List.Subset.refl _

theorem soundness : Soundness (F circomPrime) main Radix16Top11Recode.Assumptions Spec := by
  circuit_proof_start_core
  rw [← ElaboratedCircuit.output_eq]
  simp only [main, circuit_norm, h_input] at h_holds ⊢
  have hs := h_holds.1 h_assumptions
  have ha := chain_assumptions input _ h_assumptions hs
  have hf := h_holds.2 ha
  exact ⟨chain_spec input _ _ h_assumptions hs hf, Or.inr h_assumptions, Or.inr ha⟩

theorem completeness : Completeness (F circomPrime) main Radix16Top11Recode.Assumptions := by
  circuit_proof_start_core
  simp only [main, circuit_norm, h_input] at h_env ⊢
  exact ⟨h_assumptions, chain_assumptions input _ h_assumptions (h_env.1 h_assumptions)⟩

attribute [local irreducible] main

def circuit : FormalCircuit (F circomPrime) (fields 256) State where
  main := main
  elaborated := elaborated
  channelsWithRequirements := Radix16FactoredSelectAll.circuit.channelsWithRequirements ++ CoupledChain.circuit.channelsWithRequirements
  requirementsChannelsLawful := by
    intro input offset
    simp only [main, elaborated, circuit_norm, List.Subset.refl]
  Assumptions := Radix16Top11Recode.Assumptions
  Spec := Spec
  soundness := soundness
  completeness := completeness
  exposedChannels_eq := by intro _ _ exposed h; simp at h

theorem main_cost (input : Var (fields 256) (F circomPrime)) : CostIs (main input) ⟨11099, 11131⟩ := by
  rw [show (⟨11099, 11131⟩ : Count) = ⟨3043, 3043⟩ + ⟨8056, 8088⟩ from by decide]
  unfold main
  refine CostIs.bind (CostIs.subcircuit (fun n => Radix16FactoredSelectAll.main_cost input n)) fun points => ?_
  exact CostIs.subcircuit (fun n => CoupledChain.main_cost points n)

attribute [local irreducible] isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS

theorem main_r1cs (input : Var (fields 256) (F circomPrime)) (hi : AffineW input) :
    IsR1CSCirc (main input) := by
  unfold main
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (fun n => Radix16FactoredSelectAll.main_r1cs input hi n)) fun n => ?_
  have hp : Radix16Points.AffinePoints ((subcircuit Radix16FactoredSelectAll.circuit input).output n) := by
    rw [show (subcircuit Radix16FactoredSelectAll.circuit input).output n = (Radix16FactoredSelectAll.main input).output n from
      (ElaboratedCircuit.output_eq (main := Radix16FactoredSelectAll.main) _ _).symm]
    exact Radix16FactoredSelectAll.affine_output input n
  exact IsR1CSCirc.subcircuit (fun k =>
    CoupledChain.main_r1cs ((subcircuit Radix16FactoredSelectAll.circuit input).output n) hp k)

theorem select_output (input : Var (fields 256) (F circomPrime)) (n : ℕ) :
    Radix16FactoredSelectAll.circuit.output input n = Radix16FactoredSelectAll.output input n :=
  (ElaboratedCircuit.output_eq (main := Radix16FactoredSelectAll.main) input n).symm.trans
    (Radix16FactoredSelectAll.main_output input n)

theorem main_output (input : Var (fields 256) (F circomPrime)) (n : ℕ) :
    (main input).output n =
      (CoupledChain.main (Radix16FactoredSelectAll.output input n)).output (n+3043) := by
  unfold main
  change CoupledChain.circuit.output (Radix16FactoredSelectAll.circuit.output input n) (n+3043) = _
  rw [select_output]
  exact (ElaboratedCircuit.output_eq (main := CoupledChain.main) _ _).symm

theorem affine_output (input : Var (fields 256) (F circomPrime)) (n : ℕ) :
    AffineW ((main input).output n).x ∧ AffineW ((main input).output n).lam ∧
    AffineW ((main input).output n).intercept := by
  rw [main_output]
  have hp := Radix16FactoredSelectAll.affine_output input n
  rw [Radix16FactoredSelectAll.main_output] at hp
  exact CoupledChain.affine_output _ hp _

open Challenge.Utils.ComputableWitnessLemmas in
theorem computableWitnesses : circuit.ComputableWitnesses := by
  intro offset input env env'
  change Operations.forAllFlat offset
    (FormalCircuitBase.computableWitnessCondition input env env')
    ((main input).operations offset)
  apply FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
  simp only [main, Circuit.bind_structuralComputableWitnesses_iff,
    FormalCircuit.subcircuit_structuralComputableWitnesses_iff]
  constructor
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
    · intro k e e' hk hag hi
      exact hi
    · exact Radix16FactoredSelectAll.computableWitnesses
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
    · intro k e e' hk hag hi
      change offset+3043 ≤ k at hk
      change eval e (Radix16FactoredSelectAll.circuit.output input offset) =
        eval e' (Radix16FactoredSelectAll.circuit.output input offset)
      rw [select_output]
      exact Radix16FactoredSelectAll.output_stable input offset k e e' hk hag
    · exact CoupledChain.computableWitnesses

theorem output_stable (input : Var (fields 256) (F circomPrime)) (offset k : ℕ)
    (env env' : ProverEnvironment (F circomPrime)) (hk : offset+11099 ≤ k)
    (hag : env.AgreesBelow k env') :
    eval env ((main input).output offset) = eval env' ((main input).output offset) := by
  rw [main_output]
  apply CoupledChain.output_stable _ (offset+3043) k env env' (by omega) hag
  exact Radix16FactoredSelectAll.output_stable input offset k env env' (by omega) hag


end Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredRaw
end



set_option backward.isDefEq.respectTransparency false






end
end
end
end
end

section
set_option backward.isDefEq.respectTransparency false
namespace Solution.Secp256k1ScalarMulFixedBase.Radix16RouteChord
open Radix16OddState (State)
open Specs.ShortWeierstrass Challenge.CostR1CS Cost
open Specs.Secp256k1 (Fp curve)
open Radix16CRTChord (Inputs stepInput stepInput_eval stepInput_stable)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def outputInput {α : Type} (input : Inputs α) (s : State α) :
    Radix16RouteOutput.Inputs α :=
  ⟨input.enabled,s,input.special,input.table,input.state.x⟩

def inputSum (input : Inputs (F circomPrime)) : GroupPoint Fp :=
  add curve (.affine (Radix16BinaryContext.point
    (Radix16BinaryDescriptor.context Radix16BinaryOutputBridge.root) input.state))
    (.affine (Radix16TablePoint.point input.table))

def Spec (input : Inputs (F circomPrime)) (out : Radix16CRTOutput.Output (F circomPrime)) : Prop :=
  IsBool input.enabled ∧ Radix16CRTChord.Spec input out

def baseAssumptions (input : Inputs (F circomPrime)) (_data : ProverData (F circomPrime)) : Prop :=
  (IsBool input.enabled ∨ inputSum input = .infinity) ∧
    Radix16RouteWitt.Assumptions (stepInput input) _data ∧
    (input.enabled ≠ 1 → Fe.Valid input.special.x ∧ Fe.Valid input.special.y) ∧
    (input.enabled = 1 → Radix16TablePoint.Bounds input.table ∧
      Radix16TableNormField.FieldWithin Radix16EndpointNorm.topSupport input.table)

def Assumptions (input : Inputs (F circomPrime)) (data : ProverData (F circomPrime)) : Prop :=
  input.enabled = 1 ∧ baseAssumptions input data

def ProverAssumptions (input : Inputs (F circomPrime)) (_data : ProverData (F circomPrime))
    (_hint : ProverHint (F circomPrime)) : Prop := input.enabled = 1 ∧ Radix16CRTChord.Assumptions input

theorem assumptions_weaken (input : Inputs (F circomPrime)) (data : ProverData (F circomPrime))
    (ha : input.enabled = 1 ∧ Radix16CRTChord.Assumptions input) : Assumptions input data :=
  ⟨ha.1, Or.inl ha.2.1.1, Radix16RouteWitt.assumptions_weaken _ data ha.2.1, ha.2.2⟩

theorem old_step_spec (input : Inputs (F circomPrime)) (s : State (F circomPrime))
    (hs : Radix16BinaryCondRelation.Spec (Radix16BinaryCond.plain (stepInput input)) s) :
    Radix16BinaryCond.Spec (stepInput input) s := fun _ => hs

open Radix16Repr (add)
open Radix16SexticOps (affine_add add_eval)
open BalancedProductZero32 (combine combine_eval affine_combine)
open Radix16OddCacheProjection (toProjection toProjectionExpr toProjectionExpr_eval affine_toProjectionExpr)

abbrev fshift := Radix16SignedShift.offset16 (Radix16BinaryCertificates.params Radix16BinaryCondZero.last)

def prodInput (input : Var Inputs (F circomPrime)) (s : Var State (F circomPrime)) :
    Var Radix16OddProduct.Inputs (F circomPrime) :=
  ⟨add (Radix16Slope.coeffExpr s.lam) (Radix16Slope.coeffExpr input.state.lam), input.state.x⟩

def sparseInput (input : Var Inputs (F circomPrime)) (s : Var State (F circomPrime))
    (out : Var Radix16CRTOutput.Output (F circomPrime)) : Var CoupledSparse.Inputs (F circomPrime) :=
  ⟨Radix16Slope.coeffExpr s.lam,
    Radix16OddOutputRelation.sub6 input.table.x (Radix16ByteChunks.pointExpr out.bx out.byy).x⟩

def xprodInput (s : Var State (F circomPrime)) : Var Radix16OddProduct.Inputs (F circomPrime) :=
  ⟨Radix16Slope.coeffExpr s.lam, Radix16Slope.coeffExpr s.lam⟩

def xW (o : Fin 2) : Vector ℕ 16 := if o.val = 0 then HostRotate.original else FinalHost.xLowW

theorem xW_eq : ∀ o : Fin 2, ∀ i : Fin 16, (xW o)[i.val] = XProduct.projectionWeight o i := by decide +kernel

def xrestE (input : Var Inputs (F circomPrime)) (out : Var Radix16CRTOutput.Output (F circomPrime)) :
    Var (BigInt 16) (F circomPrime) :=
  add (add input.state.x (Radix16Table.embed input.table.x))
    (Radix16Table.embed (Radix16ByteChunks.pointExpr out.bx out.byy).x)

def xpinE (o : Fin 2) (input : Var Inputs (F circomPrime)) (out : Var Radix16CRTOutput.Output (F circomPrime))
    (px : Var (fields 2) (F circomPrime)) : Expression (F circomPrime) :=
  px[o.val] - CrtSparse32.linearExpr (xW o) (xrestE input out) +
    ((FinalHost.biasX (xW o) : F circomPrime) : Expression (F circomPrime))

def ypinE (o : Fin 2) (input : Var Inputs (F circomPrime)) (out : Var Radix16CRTOutput.Output (F circomPrime))
    (pr : Var (fields 2) (F circomPrime)) : Expression (F circomPrime) :=
  pr[o.val] - HostCore.ypE (HostModel.weight o) input.table.y -
    HostCore.ypE (HostModel.weight o) (Radix16ByteChunks.pointExpr out.bx out.byy).y +
    ((FinalHost.biasY (HostModel.weight o) : F circomPrime) : Expression (F circomPrime))

def fpinsE (input : Var Inputs (F circomPrime)) (s : Var State (F circomPrime))
    (p : Var (fields 2) (F circomPrime)) : Var (fields 2) (F circomPrime) :=
  combine false p (toProjectionExpr s.intercept) (toProjectionExpr input.state.intercept)

def pinsE (input : Var Inputs (F circomPrime)) (s : Var State (F circomPrime))
    (p : Var (fields 2) (F circomPrime)) (out : Var Radix16CRTOutput.Output (F circomPrime))
    (pr : Var (fields 2) (F circomPrime)) (px : Var (fields 2) (F circomPrime)) : Var (fields 6) (F circomPrime) :=
  #v[(fpinsE input s p)[0], (fpinsE input s p)[1], xpinE 0 input out px, xpinE 1 input out px,
    ypinE 0 input out pr, ypinE 1 input out pr]

def xrest (input : Inputs (F circomPrime)) (out : Radix16CRTOutput.Output (F circomPrime)) : Vector (F circomPrime) 16 :=
  add (add input.state.x (Radix16Table.embed input.table.x))
    (Radix16Table.embed (Radix16ByteChunks.point out.bx out.byy).x)

def xpin (o : Fin 2) (input : Inputs (F circomPrime)) (out : Radix16CRTOutput.Output (F circomPrime))
    (pxv : Vector (F circomPrime) 2) : F circomPrime :=
  pxv[o.val] - CrtSparse32.linear (xW o) (xrest input out) + FinalHost.biasX (xW o)

def ypin (o : Fin 2) (input : Inputs (F circomPrime)) (out : Radix16CRTOutput.Output (F circomPrime))
    (pr : Vector (F circomPrime) 2) : F circomPrime :=
  pr[o.val] - HostModel.yp (HostModel.weight o) input.table.y -
    HostModel.yp (HostModel.weight o) (Radix16ByteChunks.point out.bx out.byy).y +
    FinalHost.biasY (HostModel.weight o)

def fpins (input : Inputs (F circomPrime)) (s : State (F circomPrime)) (pv : Vector (F circomPrime) 2) :
    Vector (F circomPrime) 2 :=
  combine false pv (toProjection s.intercept) (toProjection input.state.intercept)

theorem w0 : HostModel.weight 0 = HostRotate.rotated := rfl
theorem w1 : HostModel.weight 1 = HostRotate.lowPart := rfl
theorem x0 : xW 0 = HostRotate.original := rfl
theorem x1 : xW 1 = FinalHost.xLowW := rfl

theorem lin_add (w : Vector ℕ 16) (a b : Vector (F circomPrime) 16) :
    TriProjection.lin w (Radix16Repr.add a b) = TriProjection.lin w a + TriProjection.lin w b := by
  unfold TriProjection.lin Radix16Repr.add
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Vector.getElem_ofFn]
  ring

theorem linear_eq (w : Vector ℕ 16) (v : Vector (F circomPrime) 16) :
    CrtSparse32.linear w v = TriProjection.lin w v := by
  unfold CrtSparse32.linear TriProjection.lin
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem xPin_eq (input : Inputs (F circomPrime)) (s : State (F circomPrime))
    (out : Radix16CRTOutput.Output (F circomPrime)) (pxv : Vector (F circomPrime) 2)
    (hpx : XProduct.Spec ⟨Radix16Slope.coeff s.lam, Radix16Slope.coeff s.lam⟩ pxv)
    (hsx : s.x = Radix16Repr.sub (Radix16Repr.sub (Radix16.multiply (Radix16Slope.coeff s.lam) (Radix16Slope.coeff s.lam))
      input.state.x) (Radix16OddTable.embed input.table.x))
    (o : Fin 2) :
    xpin o input out pxv = TriProjection.lin (xW o)
      ((Radix16OddOutputRelation.xInteger s (Radix16ByteChunks.point out.bx out.byy)).map (Int.castRingHom (F circomPrime))) +
        FinalHost.biasX (xW o) := by
  rw [← Radix16OddOutputRelation.x_repr]
  unfold Radix16OddOutputRelation.xRelation xpin xrest
  rw [hsx, FinalHost.lin_sub, FinalHost.lin_sub, FinalHost.lin_sub, linear_eq, lin_add, lin_add]
  have h : pxv[o.val] = TriProjection.lin (xW o) (Radix16.multiply (Radix16Slope.coeff s.lam) (Radix16Slope.coeff s.lam)) := by
    rw [hpx]
    simp only [Vector.getElem_ofFn, TriProjection.lin]
    apply Finset.sum_congr rfl
    intro i _
    rw [xW_eq]
  rw [h, show Radix16OddTable.embed input.table.x = Radix16Table.embed input.table.x from rfl]
  ring

theorem pins_decode (input : Inputs (F circomPrime)) (data : ProverData (F circomPrime))
    (s : State (F circomPrime)) (pv : Vector (F circomPrime) 2) (out : Radix16CRTOutput.Output (F circomPrime))
    (prv pxv : Vector (F circomPrime) 2)
    (ha : Assumptions input data)
    (hs : Radix16RouteWitt.Spec (stepInput input) s data)
    (hp : pv = Radix16OddEncoding.project (Radix16.multiply
        (add (Radix16Slope.coeff s.lam) (Radix16Slope.coeff input.state.lam)) input.state.x))
    (ho : Radix16RouteOutput.Assumptions (outputInput input s) data →
        Radix16RouteOutput.GSpec (outputInput input s) out data)
    (hpr : CoupledSparse.Spec HostModel.forms ⟨Radix16Slope.coeff s.lam,
        Radix16OddOutputRelation.sub6 input.table.x (Radix16ByteChunks.point out.bx out.byy).x⟩ prv)
    (hpx : XProduct.Spec ⟨Radix16Slope.coeff s.lam, Radix16Slope.coeff s.lam⟩ pxv) :
    let pl := Radix16BinaryCond.plain (stepInput input)
    let pt := Radix16ByteChunks.point out.bx out.byy
    let yz := Radix16OddOutputRelation.yInteger s input.table pt
    let xz := Radix16OddOutputRelation.xInteger s pt
    Radix16WeakCancelRelation.Assumptions pl ∧ BigInt.Normalized 16 s.lam ∧
    s = Radix16OddState.update pl s.lam ∧
    Radix16RouteOutput.GSpec (outputInput input s) out data ∧
    Radix16OddCache.cacheValue s.intercept =
      Radix16OddState.lamValue s*Radix16TablePoint.xValue input.table - Radix16TablePoint.yValue input.table ∧
    (FinalHost.Ranges3 ((fpins input s pv)[0] + fshift[0]) ((fpins input s pv)[1] + fshift[1])
        (xpin 0 input out pxv) (xpin 1 input out pxv) (ypin 0 input out prv) (ypin 1 input out prv) ↔
      Radix16SignedShift.Spec (Radix16BinaryCertificates.config Radix16BinaryCondZero.last) fshift
        (Radix16OddBaseRelation.relation pl s.lam) ∧ Radix16Repr.fpValue xz = 0 ∧ Radix16Repr.fpValue yz = 0) := by
  intro pl pt yz xz
  obtain ⟨hen, hbase⟩ := ha
  obtain ⟨-, hwa, hspecial, htab⟩ := hbase
  have hw : Radix16WeakCancelRelation.Assumptions pl := hwa (by change input.enabled ≠ 0; rw [hen]; exact one_ne_zero)
  obtain ⟨hsx, hsu, hnorm⟩ := hs
  obtain ⟨htb, hts⟩ := htab hen
  have hfree := FinalHost.final_free pl s.lam hw.1 hw.2.1 hnorm
  rw [← hsu] at hfree
  have hoa : Radix16RouteOutput.Assumptions (outputInput input s) data := by
    refine ⟨hen, ⟨⟨⟨?_, fun _ => hfree.1, hspecial, fun _ => ⟨htb, hfree.2⟩⟩, fun _ => hts⟩, hsx⟩⟩
    change IsBool input.enabled
    rw [hen]; exact Or.inr rfl
  have ho' := ho hoa
  have hob := ho'.1 hen
  have hyb := Radix16EndpointBounds.final_residual_bound s input.table pt hfree.1 htb hob hts
  have hxb := Radix16FinalXRankTwoXZero.x_bound s pt hfree.1 hob
  have hint : s.intercept = (Radix16OddState.update pl s.lam).intercept := congrArg State.intercept hsu
  have hrel : fpins input s pv = Radix16OddBaseRelation.relation pl s.lam := by
    unfold fpins
    rw [hp, hint]
    rfl
  refine ⟨hw, hnorm, hsu, ho', hfree.2, ?_⟩
  have e0 := FinalHost.yPin_eq s input.table pt prv hpr 0
  have e1 := FinalHost.yPin_eq s input.table pt prv hpr 1
  have hy0 : ypin 0 input out prv = TriProjection.lin HostRotate.rotated (yz.map (Int.castRingHom (F circomPrime))) +
      FinalHost.biasY HostRotate.rotated := by
    unfold ypin; rw [e0]; rfl
  have hy1 : ypin 1 input out prv = TriProjection.lin HostRotate.lowPart (yz.map (Int.castRingHom (F circomPrime))) +
      FinalHost.biasY HostRotate.lowPart := by
    unfold ypin; rw [e1]; rfl
  have hx0 : xpin 0 input out pxv = TriProjection.lin HostRotate.original (xz.map (Int.castRingHom (F circomPrime))) +
      FinalHost.biasX HostRotate.original := xPin_eq input s out pxv hpx hsx 0
  have hx1 : xpin 1 input out pxv = TriProjection.lin FinalHost.xLowW (xz.map (Int.castRingHom (F circomPrime))) +
      FinalHost.biasX FinalHost.xLowW := xPin_eq input s out pxv hpx hsx 1
  rw [hrel, hx0, hx1, hy0, hy1]
  exact FinalHost.final_iff3 pl s.lam hw.1 hw.2.1 hnorm xz hxb yz hyb

theorem sound_core (input : Inputs (F circomPrime)) (data : ProverData (F circomPrime))
    (s : State (F circomPrime)) (pv : Vector (F circomPrime) 2) (out : Radix16CRTOutput.Output (F circomPrime))
    (prv pxv : Vector (F circomPrime) 2)
    (ha : Assumptions input data)
    (hs : Radix16RouteWitt.Spec (stepInput input) s data)
    (hp : pv = Radix16OddEncoding.project (Radix16.multiply
        (add (Radix16Slope.coeff s.lam) (Radix16Slope.coeff input.state.lam)) input.state.x))
    (ho : Radix16RouteOutput.Assumptions (outputInput input s) data →
        Radix16RouteOutput.GSpec (outputInput input s) out data)
    (hpr : CoupledSparse.Spec HostModel.forms ⟨Radix16Slope.coeff s.lam,
        Radix16OddOutputRelation.sub6 input.table.x (Radix16ByteChunks.point out.bx out.byy).x⟩ prv)
    (hpx : XProduct.Spec ⟨Radix16Slope.coeff s.lam, Radix16Slope.coeff s.lam⟩ pxv)
    (hz : FinalHost.Ranges3 ((fpins input s pv)[0] + fshift[0]) ((fpins input s pv)[1] + fshift[1])
        (xpin 0 input out pxv) (xpin 1 input out pxv) (ypin 0 input out prv) (ypin 1 input out prv)) :
    Spec input out := by
  obtain ⟨hw, hnorm, hsu, ho', hline, hiff⟩ := pins_decode input data s pv out prv pxv ha hs hp ho hpr hpx
  obtain ⟨hF, hX, hY⟩ := hiff.mp hz
  have hcs := Radix16WeakCancelRelation.update_spec _ s.lam hw hnorm hF
  rw [← hsu] at hcs
  have hxc := (FinalHost.x_iff s _).mp hX
  have hyc := (FinalHost.y_iff s input.table _ hxc hline).mp hY
  have hospec := ho'.2 (fun _ => ⟨hxc, hyc, hcs.2.1⟩)
  refine ⟨?_, Radix16CRTChord.output_spec input s out (old_step_spec input s hcs) hospec⟩
  rw [ha.1]; exact Or.inr rfl

theorem complete_core (input : Inputs (F circomPrime)) (data : ProverData (F circomPrime))
    (s : State (F circomPrime)) (pv : Vector (F circomPrime) 2) (out : Radix16CRTOutput.Output (F circomPrime))
    (prv pxv : Vector (F circomPrime) 2)
    (ha : Assumptions input data)
    (hs : Radix16RouteWitt.Spec (stepInput input) s data)
    (hF : Radix16SignedShift.Spec (Radix16BinaryCertificates.config Radix16BinaryCondZero.last) fshift
        (Radix16OddBaseRelation.relation (Radix16BinaryCond.plain (stepInput input)) s.lam))
    (hp : pv = Radix16OddEncoding.project (Radix16.multiply
        (add (Radix16Slope.coeff s.lam) (Radix16Slope.coeff input.state.lam)) input.state.x))
    (ho : Radix16RouteOutput.Assumptions (outputInput input s) data →
        Radix16RouteOutput.GSpec (outputInput input s) out data)
    (hy : input.enabled = 1 → Radix16TablePoint.xValue (Radix16ByteChunks.point out.bx out.byy) =
      Radix16OddState.xValue Radix16OddOutputRelation.finalState s ∧
      Radix16TablePoint.yValue (Radix16ByteChunks.point out.bx out.byy) =
      Radix16OddState.yValue Radix16OddOutputRelation.finalState s)
    (hpr : CoupledSparse.Spec HostModel.forms ⟨Radix16Slope.coeff s.lam,
        Radix16OddOutputRelation.sub6 input.table.x (Radix16ByteChunks.point out.bx out.byy).x⟩ prv)
    (hpx : XProduct.Spec ⟨Radix16Slope.coeff s.lam, Radix16Slope.coeff s.lam⟩ pxv) :
    FinalHost.Ranges3 ((fpins input s pv)[0] + fshift[0]) ((fpins input s pv)[1] + fshift[1])
        (xpin 0 input out pxv) (xpin 1 input out pxv) (ypin 0 input out prv) (ypin 1 input out prv) := by
  obtain ⟨hw, hnorm, hsu, ho', hline, hiff⟩ := pins_decode input data s pv out prv pxv ha hs hp ho hpr hpx
  have hh := hy ha.1
  exact hiff.mpr ⟨hF, (FinalHost.x_iff s _).mpr hh.1, (FinalHost.y_iff s input.table _ hh.1 hline).mpr hh.2⟩

theorem output_assumptions (input : Inputs (F circomPrime))
    (s : State (F circomPrime)) (data : ProverData (F circomPrime)) (ha : Assumptions input data)
    (hs : Radix16RouteWitt.Spec (stepInput input) s data) :
    Radix16RouteOutput.Assumptions (outputInput input s) data := by
  obtain ⟨hen, hbase⟩ := ha
  obtain ⟨-, hwa, hspecial, htab⟩ := hbase
  have hw := hwa (by change input.enabled ≠ 0; rw [hen]; exact one_ne_zero)
  obtain ⟨hsx, hsu, hnorm⟩ := hs
  obtain ⟨htb, hts⟩ := htab hen
  have hfree := FinalHost.final_free (Radix16BinaryCond.plain (stepInput input)) s.lam hw.1 hw.2.1 hnorm
  rw [← hsu] at hfree
  refine ⟨hen, ⟨⟨⟨?_, fun _ => hfree.1, hspecial, fun _ => ⟨htb, hfree.2⟩⟩, fun _ => hts⟩, hsx⟩⟩
  change IsBool input.enabled
  rw [hen]; exact Or.inr rfl

def main (input : Var Inputs (F circomPrime)) :
    Circuit (F circomPrime) (Var Radix16CRTOutput.Output (F circomPrime)) := do
  let s ← subcircuitWithAssertion Radix16RouteWitt.circuit (stepInput input)
  let p ← subcircuit Radix16OddProduct.circuit (prodInput input s)
  let out ← subcircuitWithAssertion Radix16RouteOutput.circuit (outputInput input s)
  let pr ← subcircuit (CoupledSparse.circuit9 HostModel.planHost HostModel.forms HostModel.planHost_matches) (sparseInput input s out)
  let px ← subcircuit XProduct.circuit (xprodInput s)
  FinalShift.circuit fshift (pinsE input s p out pr px)
  return out

instance elaborated :
    ElaboratedCircuit (F circomPrime) Inputs Radix16CRTOutput.Output main := by
  elaborate_circuit

@[simp] theorem out_bx (env : Environment (F circomPrime)) (o : Var Radix16CRTOutput.Output (F circomPrime)) :
    (ProvableStruct.eval env o).bx = o.bx.map (Expression.eval env) := by
  rcases o with ⟨⟨x,y⟩,bx,byy⟩
  simp only [circuit_norm]

@[simp] theorem out_byy (env : Environment (F circomPrime)) (o : Var Radix16CRTOutput.Output (F circomPrime)) :
    (ProvableStruct.eval env o).byy = o.byy.map (Expression.eval env) := by
  rcases o with ⟨⟨x,y⟩,bx,byy⟩
  simp only [circuit_norm]

theorem outputInput_eval (env : Environment (F circomPrime)) (iv : Var Inputs (F circomPrime))
    (sv : Var State (F circomPrime)) :
    eval env (outputInput iv sv) = outputInput (eval env iv) (eval env sv) := by
  rcases iv with ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩
  rcases sv with ⟨x,l,c⟩
  simp only [outputInput, circuit_norm]

theorem prodInput_eval (env : Environment (F circomPrime)) (iv : Var Inputs (F circomPrime))
    (sv : Var State (F circomPrime)) :
    eval env (prodInput iv sv) = (Radix16OddProduct.Inputs.mk (add (Radix16Slope.coeff (eval env sv).lam)
      (Radix16Slope.coeff (eval env iv).state.lam)) (eval env iv).state.x : Radix16OddProduct.Inputs (F circomPrime)) := by
  rcases iv with ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩
  rcases sv with ⟨x,l,c⟩
  simp only [prodInput, circuit_norm, add_eval, Radix16Slope.coeff_eval]

theorem xprodInput_eval (env : Environment (F circomPrime)) (sv : Var State (F circomPrime)) :
    eval env (xprodInput sv) = (Radix16OddProduct.Inputs.mk (Radix16Slope.coeff (eval env sv).lam)
      (Radix16Slope.coeff (eval env sv).lam) : Radix16OddProduct.Inputs (F circomPrime)) := by
  rcases sv with ⟨x,l,c⟩
  simp only [xprodInput, circuit_norm, Radix16Slope.coeff_eval]

theorem sparseInput_eval (env : Environment (F circomPrime)) (iv : Var Inputs (F circomPrime))
    (sv : Var State (F circomPrime)) (ov : Var Radix16CRTOutput.Output (F circomPrime)) :
    eval env (sparseInput iv sv ov) = (Radix16OddTable.Inputs.mk (Radix16Slope.coeff (eval env sv).lam)
      (Radix16OddOutputRelation.sub6 (eval env iv).table.x
        (Radix16ByteChunks.point (eval env ov).bx (eval env ov).byy).x) : CoupledSparse.Inputs (F circomPrime)) := by
  rcases iv with ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩
  rcases sv with ⟨x,l,c⟩
  rcases ov with ⟨⟨ox,oy⟩,bx,byy⟩
  simp only [sparseInput, circuit_norm, Radix16Slope.coeff_eval, Radix16OddOutputRelation.sub6_eval,
    Radix16ByteChunks.pointExpr, Radix16ByteChunks.point, Radix16ByteChunks.assembleExpr_eval]

theorem map6 {α β : Type} (f : α → β) (a b c d e g : α) :
    (#v[a,b,c,d,e,g] : Vector α 6).map f = #v[f a, f b, f c, f d, f e, f g] := by simp

theorem pinsE_map (env : Environment (F circomPrime)) (iv : Var Inputs (F circomPrime))
    (sv : Var State (F circomPrime)) (pv : Var (fields 2) (F circomPrime))
    (ov : Var Radix16CRTOutput.Output (F circomPrime)) (prv pxv : Var (fields 2) (F circomPrime)) :
    (pinsE iv sv pv ov prv pxv).map (Expression.eval env) =
      #v[(fpins (eval env iv) (eval env sv) (pv.map (Expression.eval env)))[0],
        (fpins (eval env iv) (eval env sv) (pv.map (Expression.eval env)))[1],
        xpin 0 (eval env iv) (eval env ov) (pxv.map (Expression.eval env)),
        xpin 1 (eval env iv) (eval env ov) (pxv.map (Expression.eval env)),
        ypin 0 (eval env iv) (eval env ov) (prv.map (Expression.eval env)),
        ypin 1 (eval env iv) (eval env ov) (prv.map (Expression.eval env))] := by
  rcases iv with ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩
  rcases sv with ⟨x,l,c⟩
  rcases ov with ⟨⟨ox,oy⟩,bx,byy⟩
  have hc := combine_eval false pv (toProjectionExpr c) (toProjectionExpr sc) env
  have h0 : (fpinsE ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩ ⟨x,l,c⟩ pv)[0].eval env =
      (fpins (eval env (⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩ : Var Inputs (F circomPrime)))
        (eval env (⟨x,l,c⟩ : Var State (F circomPrime))) (pv.map (Expression.eval env)))[0] := by
    have := congrArg (fun v : Vector (F circomPrime) 2 => v[0]) hc
    simpa only [fpinsE, fpins, Vector.getElem_map, toProjectionExpr_eval, circuit_norm] using this
  have h1 : (fpinsE ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩ ⟨x,l,c⟩ pv)[1].eval env =
      (fpins (eval env (⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩ : Var Inputs (F circomPrime)))
        (eval env (⟨x,l,c⟩ : Var State (F circomPrime))) (pv.map (Expression.eval env)))[1] := by
    have := congrArg (fun v : Vector (F circomPrime) 2 => v[1]) hc
    simpa only [fpinsE, fpins, Vector.getElem_map, toProjectionExpr_eval, circuit_norm] using this
  have hy (o : Fin 2) : (ypinE o ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩ ⟨⟨ox,oy⟩,bx,byy⟩ prv).eval env =
      ypin o (eval env (⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩ : Var Inputs (F circomPrime)))
        (eval env (⟨⟨ox,oy⟩,bx,byy⟩ : Var Radix16CRTOutput.Output (F circomPrime))) (prv.map (Expression.eval env)) := by
    simp only [ypinE, ypin, eval_add, eval_sub, Expression.eval, HostCore.yp_eval, Vector.getElem_map,
      Radix16ByteChunks.pointExpr, Radix16ByteChunks.point, Radix16ByteChunks.assembleExpr_eval, circuit_norm]
  have hx (o : Fin 2) : (xpinE o ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩ ⟨⟨ox,oy⟩,bx,byy⟩ pxv).eval env =
      xpin o (eval env (⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩ : Var Inputs (F circomPrime)))
        (eval env (⟨⟨ox,oy⟩,bx,byy⟩ : Var Radix16CRTOutput.Output (F circomPrime))) (pxv.map (Expression.eval env)) := by
    simp only [xpinE, xpin, xrestE, xrest, eval_add, eval_sub, Expression.eval, CrtSparse32.linearExpr_eval,
      Vector.getElem_map, add_eval, Radix16Table.embed_eval, Radix16ByteChunks.pointExpr, Radix16ByteChunks.point,
      Radix16ByteChunks.assembleExpr_eval, circuit_norm]
  rw [pinsE, map6, h0, h1, hx 0, hx 1, hy 0, hy 1]

theorem sound_wrap3 (input : Inputs (F circomPrime)) (data : ProverData (F circomPrime))
    (s : State (F circomPrime)) (pi : Radix16OddProduct.Inputs (F circomPrime)) (pv : Vector (F circomPrime) 2)
    (o : Radix16CRTOutput.Output (F circomPrime)) (si : Radix16OddTable.Inputs (F circomPrime))
    (prv : Vector (F circomPrime) 2) (xi : Radix16OddProduct.Inputs (F circomPrime)) (pxv : Vector (F circomPrime) 2)
    (wi : Radix16BinaryCond.Inputs (F circomPrime)) (oi : Radix16RouteOutput.Inputs (F circomPrime))
    (hwi : wi = stepInput input) (hoi : oi = outputInput input s)
    (hpi : pi = ⟨add (Radix16Slope.coeff s.lam) (Radix16Slope.coeff input.state.lam), input.state.x⟩)
    (hsi : si = ⟨Radix16Slope.coeff s.lam,
      Radix16OddOutputRelation.sub6 input.table.x (Radix16ByteChunks.point o.bx o.byy).x⟩)
    (hxi : xi = ⟨Radix16Slope.coeff s.lam, Radix16Slope.coeff s.lam⟩)
    (ha : Assumptions input data)
    (h1 : Radix16RouteWitt.circuit.Assumptions wi data → Radix16RouteWitt.circuit.Spec wi s data)
    (h2 : Radix16OddProduct.circuit.Assumptions pi → Radix16OddProduct.circuit.Spec pi pv)
    (h3 : Radix16RouteOutput.circuit.Assumptions oi data → Radix16RouteOutput.circuit.Spec oi o data)
    (h4 : (CoupledSparse.circuit9 HostModel.planHost HostModel.forms HostModel.planHost_matches).Assumptions si → (CoupledSparse.circuit9 HostModel.planHost HostModel.forms HostModel.planHost_matches).Spec si prv)
    (h5 : XProduct.circuit.Assumptions xi → XProduct.circuit.Spec xi pxv)
    (hz : FinalHost.Ranges3 ((fpins input s pv)[0] + fshift[0]) ((fpins input s pv)[1] + fshift[1])
        (xpin 0 input o pxv) (xpin 1 input o pxv) (ypin 0 input o prv) (ypin 1 input o prv)) :
    Spec input o := by
  subst hpi hsi hwi hoi hxi
  have hs := h1 ha.2.2.1
  have hp := Radix16OddCacheProjection.projection_spec _ _ (h2 trivial)
  exact sound_core input data s pv o prv pxv ha hs hp h3 (h4 trivial) (h5 trivial) hz

@[local circuit_norm] theorem FSA (s) (x : fields 6 (F circomPrime)) : (FinalShift.circuit s).Assumptions x = True := rfl
@[local circuit_norm] theorem FSS (s) (x : fields 6 (F circomPrime)) : (FinalShift.circuit s).Spec x = FinalShift.Spec s x := rfl

theorem soundness : GeneralFormalCircuit.Soundness (F circomPrime) main Assumptions
    (fun input out _ => Spec input out) := by
  circuit_proof_start_core
  subst input
  rcases input_var with ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩
  rw [← ElaboratedCircuit.output_eq]
  simp only [main,circuit_norm] at h_holds ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h_holds
  simp only [circuit_norm] at h_assumptions
  have hz := h6
  rw [FinalShift.Spec, pinsE_map] at hz
  simp only [circuit_norm] at hz
  refine ⟨sound_wrap3 _ env.data _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ h_assumptions h1 h2 h3 h4 h5 hz, ?_⟩
  · simp only [stepInput, circuit_norm]
  · simp only [outputInput, circuit_norm]
  · simp only [prodInput, circuit_norm, add_eval, Radix16Slope.coeff_eval]
  · simp only [sparseInput, circuit_norm, Radix16Slope.coeff_eval, Radix16OddOutputRelation.sub6_eval,
      Radix16ByteChunks.pointExpr, Radix16ByteChunks.point, Radix16ByteChunks.assembleExpr_eval]
    rw [out_bx]
  · simp only [xprodInput, circuit_norm, Radix16Slope.coeff_eval]
  · exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩

theorem complete_wrap2 (input : Inputs (F circomPrime)) (data : ProverData (F circomPrime))
    (hint : ProverHint (F circomPrime))
    (s : State (F circomPrime)) (pi : Radix16OddProduct.Inputs (F circomPrime)) (pv : Vector (F circomPrime) 2)
    (o : Radix16CRTOutput.Output (F circomPrime)) (si : Radix16OddTable.Inputs (F circomPrime))
    (prv : Vector (F circomPrime) 2) (xi : Radix16OddProduct.Inputs (F circomPrime)) (pxv : Vector (F circomPrime) 2)
    (wi : Radix16BinaryCond.Inputs (F circomPrime))
    (oi : Radix16RouteOutput.Inputs (F circomPrime)) (x6 : Vector (F circomPrime) 6)
    (hwi : wi = stepInput input) (hoi : oi = outputInput input s)
    (hpi : pi = ⟨add (Radix16Slope.coeff s.lam) (Radix16Slope.coeff input.state.lam), input.state.x⟩)
    (hsi : si = ⟨Radix16Slope.coeff s.lam,
      Radix16OddOutputRelation.sub6 input.table.x (Radix16ByteChunks.point o.bx o.byy).x⟩)
    (hxi : xi = ⟨Radix16Slope.coeff s.lam, Radix16Slope.coeff s.lam⟩)
    (hx6 : FinalShift.Spec fshift x6 ↔
      FinalHost.Ranges3 ((fpins input s pv)[0] + fshift[0]) ((fpins input s pv)[1] + fshift[1])
        (xpin 0 input o pxv) (xpin 1 input o pxv) (ypin 0 input o prv) (ypin 1 input o prv))
    (hpa : ProverAssumptions input data hint)
    (h1 : Radix16RouteWitt.circuit.ProverAssumptions wi data hint →
      (Radix16RouteWitt.circuit.Assumptions wi data → Radix16RouteWitt.circuit.Spec wi s data) ∧
        Radix16RouteWitt.circuit.ProverSpec wi s hint)
    (h2 : Radix16OddProduct.circuit.Assumptions pi → Radix16OddProduct.circuit.Spec pi pv)
    (h3 : Radix16RouteOutput.circuit.ProverAssumptions oi data hint →
      (Radix16RouteOutput.circuit.Assumptions oi data → Radix16RouteOutput.circuit.Spec oi o data) ∧
        Radix16RouteOutput.circuit.ProverSpec oi o hint)
    (h4 : (CoupledSparse.circuit9 HostModel.planHost HostModel.forms HostModel.planHost_matches).Assumptions si → (CoupledSparse.circuit9 HostModel.planHost HostModel.forms HostModel.planHost_matches).Spec si prv)
    (h5 : XProduct.circuit.Assumptions xi → XProduct.circuit.Spec xi pxv) :
    Radix16RouteWitt.circuit.ProverAssumptions wi data hint ∧ Radix16OddProduct.circuit.Assumptions pi ∧
      Radix16RouteOutput.circuit.ProverAssumptions oi data hint ∧
      (CoupledSparse.circuit9 HostModel.planHost HostModel.forms HostModel.planHost_matches).Assumptions si ∧ XProduct.circuit.Assumptions xi ∧
      FinalShift.Spec fshift x6 := by
  subst hwi hoi hpi hsi hxi
  have ha := assumptions_weaken input data hpa
  have hne : input.enabled ≠ 0 := ne_of_eq_of_ne hpa.1 one_ne_zero
  have hwp : Radix16RouteWitt.circuit.ProverAssumptions (stepInput input) data hint := And.intro hne hpa.2.1
  obtain ⟨hws, hwP⟩ := h1 hwp
  have hs := hws ha.2.2.1
  have hoa := output_assumptions input s data ha hs
  obtain ⟨hos, hoP⟩ := h3 hoa
  have hp := Radix16OddCacheProjection.projection_spec _ _ (h2 trivial)
  refine ⟨hwp, trivial, hoa, trivial, trivial, hx6.mpr ?_⟩
  exact complete_core input data s pv o prv pxv ha hs hwP hp hos hoP (h4 trivial) (h5 trivial)

theorem completeness : GeneralFormalCircuit.Completeness (F circomPrime) main ProverAssumptions
    (fun _ _ _ => True) := by
  circuit_proof_start_core
  subst input
  rcases input_var with ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩
  simp only [main, circuit_norm] at h_env ⊢
  obtain ⟨h1,h2,h3,h4,h5⟩ := h_env
  simp only [circuit_norm] at h_assumptions
  refine complete_wrap2 _ env.data env.hint _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ h_assumptions h1 h2 h3 h4 h5
  · simp only [stepInput, circuit_norm]
  · simp only [outputInput, circuit_norm]
  · simp only [prodInput, circuit_norm, add_eval, Radix16Slope.coeff_eval]
  · simp only [sparseInput, circuit_norm, Radix16Slope.coeff_eval, Radix16OddOutputRelation.sub6_eval,
      Radix16ByteChunks.pointExpr, Radix16ByteChunks.point, Radix16ByteChunks.assembleExpr_eval]
    rw [out_bx]
  · simp only [xprodInput, circuit_norm, Radix16Slope.coeff_eval]
  · rw [FinalShift.Spec, pinsE_map]
    simp only [circuit_norm]

attribute [local irreducible] main

def circuit : GeneralFormalCircuit (F circomPrime) Inputs Radix16CRTOutput.Output where
  main := main
  elaborated := elaborated
  Assumptions := Assumptions
  Spec input out _ := Spec input out
  ProverAssumptions := ProverAssumptions
  ProverSpec _ _ _ := True
  soundness := soundness
  completeness := completeness
  exposedChannels_eq := by intro _ _ exposed h; simp at h

attribute [local semireducible] main

theorem main_cost (input : Var Inputs (F circomPrime)) :
    CostIs (main input) ⟨1013, 1017⟩ := by
  rw [show (⟨1013, 1017⟩ : Count) = ⟨266,266⟩ + (⟨17,17⟩ + (⟨518,518⟩ + (⟨9,9⟩ +
    (⟨17,17⟩ + (⟨186,190⟩ + Count.zero))))) from by decide]
  unfold main
  refine CostIs.bind (CostIs.subcircuitWithAssertion (fun n => Radix16RouteWitt.main_cost _ n)) fun s => ?_
  refine CostIs.bind (CostIs.subcircuit (fun n => Radix16OddProduct.main_cost _ n)) fun p => ?_
  refine CostIs.bind (CostIs.subcircuitWithAssertion (fun n => Radix16RouteOutput.main_cost _ n)) fun out => ?_
  refine CostIs.bind (CostIs.subcircuit (CoupledSparse.main9_cost _ _)) fun pr => ?_
  refine CostIs.bind (CostIs.subcircuit (fun n => XProduct.main_cost _ n)) fun px => ?_
  exact CostIs.bind (CostIs.assertion (fun n => FinalShift.cost _ _ n)) fun _ => CostIs.pure _

attribute [local irreducible] isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS
  Radix16RouteWitt.main Radix16RouteOutput.main Radix16OddProduct.main CoupledSparse.main9 FinalShift.main
  XProduct.main

theorem pins_affine (input : Var Inputs (F circomPrime)) (s : Var State (F circomPrime))
    (p : Var (fields 2) (F circomPrime)) (out : Var Radix16CRTOutput.Output (F circomPrime))
    (pr px : Var (fields 2) (F circomPrime))
    (hx : AffineW input.state.x) (hb : AffineW input.state.intercept) (htx : AffineW input.table.x)
    (hty : AffineW input.table.y) (hsi : AffineW s.intercept)
    (hp : AffineW p) (hpt : AffineW (Radix16ByteChunks.pointExpr out.bx out.byy).x ∧
      AffineW (Radix16ByteChunks.pointExpr out.bx out.byy).y) (hpr : AffineW pr) (hpx : AffineW px) :
    AffineW (pinsE input s p out pr px) := by
  have hf := affine_combine false _ _ _ hp (affine_toProjectionExpr _ hsi) (affine_toProjectionExpr _ hb)
  have hr : AffineW (xrestE input out) :=
    affine_add _ _ (affine_add _ _ hx (Radix16Table.affine_embed _ htx)) (Radix16Table.affine_embed _ hpt.1)
  have hxp (o : Fin 2) : Affine (xpinE o input out px) :=
    Affine.add (Affine.sub (hpx o.val o.isLt) (CrtSparse32.affine_linearExpr _ _ hr)) (Affine.const _)
  have hy (o : Fin 2) : Affine (ypinE o input out pr) :=
    Affine.add (Affine.sub (Affine.sub (hpr o.val o.isLt) (TripleCore.ayp _ _ hty)) (TripleCore.ayp _ _ hpt.2))
      (Affine.const _)
  intro i hi
  interval_cases i
  · exact hf 0 (by decide)
  · exact hf 1 (by decide)
  · exact hxp 0
  · exact hxp 1
  · exact hy 0
  · exact hy 1

theorem main_r1cs (input : Var Inputs (F circomPrime))
    (he : Affine input.enabled) (hx : AffineW input.state.x) (hl : AffineW input.state.lam)
    (hb : AffineW input.state.intercept) (htx : AffineW input.table.x) (hty : AffineW input.table.y)
    (hsx : AffineW input.special.x) (hsy : AffineW input.special.y) : IsR1CSCirc (main input) := by
  unfold main
  refine Cost.IsR1CSCirc.bind_out_inv
    (fun s : Var State (F circomPrime) => AffineW s.lam ∧ AffineW s.intercept)
    (IsR1CSCirc.subcircuitWithAssertion (fun n => Radix16RouteWitt.main_r1cs (stepInput input) he hx hl hb htx hty n))
    (fun n => by
      have hs := Radix16RouteWitt.affine_outputs (stepInput input) n hty
      rw [ElaboratedCircuit.output_eq (main := Radix16RouteWitt.main)] at hs
      exact hs) fun s hs => ?_
  refine Cost.IsR1CSCirc.bind_out_inv AffineW
    (IsR1CSCirc.subcircuit (fun n => Radix16OddProduct.main_r1cs (prodInput input s)
      (affine_add _ _ (Radix16Slope.coeff_affine _ hs.1) (Radix16Slope.coeff_affine _ hl)) hx n))
    (fun n => by
      have hp := Radix16OddProduct.affine_output (prodInput input s) n
      rw [ElaboratedCircuit.output_eq (main := Radix16OddProduct.main)] at hp
      exact hp) fun p hp => ?_
  refine Cost.IsR1CSCirc.bind_out_inv
    (fun o : Var Radix16CRTOutput.Output (F circomPrime) => AffineW o.bx ∧ AffineW o.byy)
    (IsR1CSCirc.subcircuitWithAssertion (fun n =>
      Radix16RouteOutput.main_r1cs (outputInput input s) he hx hs.1 hs.2 hsx hsy htx hty n))
    (fun n => by
      have ho := Radix16RouteOutput.affine_output (outputInput input s) n
      rw [ElaboratedCircuit.output_eq (main := Radix16RouteOutput.main)] at ho
      exact ⟨ho.2.2.1, ho.2.2.2⟩) fun out ho => ?_
  have hpt := Radix16ByteChunks.pointExpr_affine out.bx out.byy ho.1 ho.2
  refine Cost.IsR1CSCirc.bind_out_inv AffineW
    (IsR1CSCirc.subcircuit (fun n => CoupledSparse.main9_r1cs HostModel.planHost (sparseInput input s out)
      (Radix16Slope.coeff_affine _ hs.1) (Radix16OddOutputRelation.sub6_affine _ _ htx hpt.1) n))
    (fun n => by
      have h := CoupledSparse.affine_output9 HostModel.planHost (sparseInput input s out) n
      rw [ElaboratedCircuit.output_eq (main := CoupledSparse.main9 HostModel.planHost)] at h
      exact h) fun pr hpr => ?_
  refine Cost.IsR1CSCirc.bind_out_inv AffineW
    (IsR1CSCirc.subcircuit (fun n => XProduct.main_r1cs (xprodInput s)
      (Radix16Slope.coeff_affine _ hs.1) (Radix16Slope.coeff_affine _ hs.1) n))
    (fun n => by
      have h := XProduct.affine_output (xprodInput s) n
      rw [ElaboratedCircuit.output_eq (main := XProduct.main)] at h
      exact h) fun px hpx => ?_
  exact IsR1CSCirc.bind (IsR1CSCirc.assertion (fun n => FinalShift.rows _ _
    (pins_affine input s p out pr px hx hb htx hty hs.2 hp hpt hpr hpx) n)) fun _ => IsR1CSCirc.pure _

attribute [local semireducible] Radix16RouteWitt.main Radix16RouteOutput.main Radix16OddProduct.main
  CoupledSparse.main9 FinalShift.main XProduct.main

theorem main_output (input : Var Inputs (F circomPrime)) (offset : ℕ) :
    (main input).output offset =
      (Radix16RouteOutput.main (outputInput input
        ((Radix16RouteWitt.main (stepInput input)).output offset))).output (offset+283) := by
  unfold main
  rfl

theorem affine_output (input : Var Inputs (F circomPrime)) (offset : ℕ) :
    AffineW ((main input).output offset).point.x ∧ AffineW ((main input).output offset).point.y ∧
    AffineW ((main input).output offset).bx ∧ AffineW ((main input).output offset).byy := by
  rw [main_output]
  exact Radix16RouteOutput.affine_output _ _

open Challenge.Utils.ComputableWitnessLemmas in
theorem computableWitnesses : (circuit).ComputableWitnesses := by
  intro offset input env env'
  rcases input with ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩
  let input : Var Inputs (F circomPrime) := ⟨en,⟨sx,sl,sc⟩,⟨tx,ty⟩,⟨px,py⟩⟩
  change Operations.forAllFlat offset
    (FormalCircuitBase.computableWitnessCondition input env env') ((main input).operations offset)
  apply FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
  simp only [main, Circuit.bind_structuralComputableWitnesses_iff,
    FormalCircuit.subcircuit_structuralComputableWitnesses_iff,
    FormalAssertion.assertion_structuralComputableWitnesses_iff,
    Circuit.pure_structuralComputableWitnesses_iff, and_true]
  let sv := Radix16RouteWitt.circuit.output (stepInput input) offset
  have hsv (k : ℕ) (e e' : ProverEnvironment (F circomPrime)) (hk : offset+266 ≤ k)
      (hag : e.AgreesBelow k e') (hi : eval e input = eval e' input) : eval e sv = eval e' sv :=
    Radix16RouteWitt.output_stable (stepInput input) (offset := offset) hag hk (stepInput_stable input e e' hi)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [subcircuitWithAssertion, Circuit.operations,
      FormalCircuitBase.Operations.StructuralComputableWitnesses, and_true]
    apply GeneralFormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition (Radix16RouteWitt.circuit)
    · intro k e e' hk hag hi
      exact stepInput_stable input e e' hi
    · exact Radix16RouteWitt.computableWitnesses
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition Radix16OddProduct.circuit
    · intro k e e' hk hag hi
      have hs := hsv k e e' (by change offset+266 ≤ k at hk; omega) hag hi
      change eval e (prodInput input sv) = eval e' (prodInput input sv)
      rw [CircuitType.eval_var_prover_to_verifier, CircuitType.eval_var_prover_to_verifier] at hs hi ⊢
      rw [prodInput_eval, prodInput_eval, hs, hi]
    · exact Radix16OddProduct.computableWitnesses
  · simp only [subcircuitWithAssertion, Circuit.operations,
      FormalCircuitBase.Operations.StructuralComputableWitnesses, and_true]
    apply GeneralFormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition Radix16RouteOutput.circuit
    · intro k e e' hk hag hi
      have hs := hsv k e e' (by change offset+266+17 ≤ k at hk; omega) hag hi
      change eval e (outputInput input sv) = eval e' (outputInput input sv)
      rw [CircuitType.eval_var_prover_to_verifier, CircuitType.eval_var_prover_to_verifier] at hs hi ⊢
      rw [outputInput_eval, outputInput_eval, hs, hi]
    · exact Radix16RouteOutput.computableWitnesses
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition (CoupledSparse.circuit9 HostModel.planHost HostModel.forms HostModel.planHost_matches)
    · intro k e e' hk hag hi
      have hs := hsv k e e' (by change offset+266+17+518 ≤ k at hk; omega) hag hi
      have ho := Radix16RouteOutput.output_stable (outputInput input sv) (offset+266+17) k e e'
        (by change offset+266+17+518 ≤ k at hk; omega) hag
      rw [ElaboratedCircuit.output_eq (main := Radix16RouteOutput.main)] at ho
      let ov := (Radix16RouteOutput.main (outputInput input sv)).output (offset+266+17)
      change eval e (sparseInput input sv ov) = eval e' (sparseInput input sv ov)
      rw [CircuitType.eval_var_prover_to_verifier, CircuitType.eval_var_prover_to_verifier] at hs hi ho ⊢
      have ho' : eval e.toEnvironment ov = eval e'.toEnvironment ov := ho
      rw [sparseInput_eval, sparseInput_eval, hs, hi, ho']
    · exact CoupledSparse.computableWitnesses9 _ _ _
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition XProduct.circuit
    · intro k e e' hk hag hi
      have hs := hsv k e e' (by change offset+266+17+518+9 ≤ k at hk; omega) hag hi
      change eval e (xprodInput sv) = eval e' (xprodInput sv)
      rw [CircuitType.eval_var_prover_to_verifier, CircuitType.eval_var_prover_to_verifier] at hs ⊢
      rw [xprodInput_eval, xprodInput_eval, hs]
    · exact XProduct.computableWitnesses
  · apply FormalAssertion.assertion_flatStructuralComputableWitnesses_of_condition
      (FinalShift.circuit fshift)
    · intro k e e' hk hag hi
      have hs := hsv k e e' (by change offset+266+17+518+9+17 ≤ k at hk; omega) hag hi
      have hp := Radix16OddProduct.output_stable (prodInput input sv) (offset+266) k e e'
        (by change offset+266+17+518+9+17 ≤ k at hk; omega) hag
      have ho := Radix16RouteOutput.output_stable (outputInput input sv) (offset+266+17) k e e'
        (by change offset+266+17+518+9+17 ≤ k at hk; omega) hag
      have hr := CoupledSparse.output_stable9 HostModel.planHost
        (sparseInput input sv ((Radix16RouteOutput.main (outputInput input sv)).output (offset+266+17)))
        (offset+266+17+518) k e e' (by change offset+266+17+518+9+17 ≤ k at hk; omega) hag
      have hx := XProduct.output_stable (xprodInput sv) (offset+266+17+518+9) k e e'
        (by change offset+266+17+518+9+17 ≤ k at hk; omega) hag
      let pv := (Radix16OddProduct.main (prodInput input sv)).output (offset+266)
      let ov := (Radix16RouteOutput.main (outputInput input sv)).output (offset+266+17)
      let prv := (CoupledSparse.main9 HostModel.planHost (sparseInput input sv ov)).output (offset+266+17+518)
      let pxv := (XProduct.main (xprodInput sv)).output (offset+266+17+518+9)
      rw [CircuitType.eval_var_fields_prover, CircuitType.eval_var_fields_prover]
      change (pinsE input sv pv ov prv pxv).map (Expression.eval e.toEnvironment) =
        (pinsE input sv pv ov prv pxv).map (Expression.eval e'.toEnvironment)
      rw [CircuitType.eval_var_prover_to_verifier, CircuitType.eval_var_prover_to_verifier] at hs hi ho
      rw [pinsE_map, pinsE_map, hs, hi, hp, ho, hr, hx]
    · exact FinalShift.cw _

theorem output_stable (input : Var Inputs (F circomPrime)) (offset k : ℕ)
    (env env' : ProverEnvironment (F circomPrime)) (hk : offset+1013 ≤ k)
    (hag : env.AgreesBelow k env') :
    eval env ((main input).output offset) = eval env' ((main input).output offset) := by
  rw [main_output]
  exact Radix16RouteOutput.output_stable _ (offset+283) k env env' (by omega) hag

end Solution.Secp256k1ScalarMulFixedBase.Radix16RouteChord


namespace Solution.Secp256k1ScalarMulFixedBase
open Challenge.WitgenIR
attribute [local irreducible] operationsUseIR flatOperationsUseIR IsIR
namespace Radix16RouteChord
open Radix16CRTChord (Inputs)
theorem main_usesIR (input : Var Inputs (F circomPrime)) : UsesIRCirc (main input) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (Radix16RouteWitt.main_usesIR _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16OddProduct.main_usesIR _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (Radix16RouteOutput.main_usesIR _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (CoupledSparse.ir9 _ _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (XProduct.main_usesIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.assertion (FinalShift.ir _ _)) fun _ => UsesIRCirc.pure _
end Radix16RouteChord
end Solution.Secp256k1ScalarMulFixedBase

end

section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
namespace Solution.Secp256k1ScalarMulFixedBase.Radix16RouteFinal
open Specs.ShortWeierstrass Specs.Secp256k1 GroupLaw
open Challenge.CostR1CS Cost
open Radix16RouteData Radix16RouteCanonical
attribute [local irreducible] GroupLaw.zsmul GroupLaw.nsmulSpec
abbrev Inputs := Radix16FinalXRankTwoFinal.Inputs
abbrev Output := Radix16FinalXRankTwoFinal.Output
abbrev Spec := Radix16FinalXRankTwoFinal.Spec

def correctValue {n : ℕ} (flags : fields 4 K) (base : fields n K)
    (target dummy : Fin 4 → fields n K) : fields n K :=
  Vector.ofFn fun j => base[j.val]+((target 0)[j.val]-(dummy 0)[j.val])*flags[0]+
    ((target 1)[j.val]-(dummy 1)[j.val])*flags[1]+((target 2)[j.val]-(dummy 2)[j.val])*flags[2]+
    ((target 3)[j.val]-(dummy 3)[j.val])*flags[3]

def correctExpr {n : ℕ} (flags : Var (fields 4) K) (base : Var (fields n) K)
    (target dummy : Fin 4 → fields n K) : Var (fields n) K :=
  Vector.ofFn fun j => base[j.val]+((target 0)[j.val]-(dummy 0)[j.val] : K)*flags[0]+
    ((target 1)[j.val]-(dummy 1)[j.val] : K)*flags[1]+((target 2)[j.val]-(dummy 2)[j.val] : K)*flags[2]+
    ((target 3)[j.val]-(dummy 3)[j.val] : K)*flags[3]

theorem correct_eval {n : ℕ} (env : Environment K) (flags : Var (fields 4) K) (base : Var (fields n) K)
    (target dummy : Fin 4 → fields n K) :
    (correctExpr flags base target dummy).map (Expression.eval env) =
      correctValue (flags.map (Expression.eval env)) (base.map (Expression.eval env)) target dummy := by
  ext j hj
  simp only [correctExpr,correctValue,Vector.getElem_map,Vector.getElem_ofFn,Expression.eval]

theorem correct_affine {n : ℕ} (flags : Var (fields 4) K) (base : Var (fields n) K)
    (target dummy : Fin 4 → fields n K) (hf : AffineW flags) (hb : AffineW base) :
    AffineW (correctExpr flags base target dummy) := by
  intro j hj
  change Affine ((correctExpr flags base target dummy)[j]'hj)
  rw [correctExpr,Vector.getElem_ofFn]
  exact Affine.add (Affine.add (Affine.add (Affine.add (hb j hj) (Affine.fconst_mul _ (hf 0 (by decide))))
    (Affine.fconst_mul _ (hf 1 (by decide)))) (Affine.fconst_mul _ (hf 2 (by decide))))
    (Affine.fconst_mul _ (hf 3 (by decide)))

theorem correct_zero {n : ℕ} (base : fields n K) (target dummy : Fin 4 → fields n K) :
    correctValue Radix16RouteFlags.zeros base target dummy = base := by
  ext j hj
  simp [correctValue,Radix16RouteFlags.zeros]

theorem correct_hot {n : ℕ} (i : Fin 4) (target dummy : Fin 4 → fields n K) :
    correctValue (Radix16RouteFlags.oneHot i) (dummy i) target dummy = target i := by
  fin_cases i <;> ext j hj <;> simp [correctValue,Radix16RouteFlags.oneHot]

def routedValue (flags : fields 4 K) (t : Radix16TablePoint.Table K) : Radix16TablePoint.Table K :=
  ⟨correctValue flags t.x (fun _ => safeTable.x) (fun i => (topTable i).x),
    correctValue flags t.y (fun _ => safeTable.y) (fun i => (topTable i).y)⟩

def routedExpr (flags : Var (fields 4) K) (t : Var Radix16TablePoint.Table K) : Var Radix16TablePoint.Table K :=
  ⟨correctExpr flags t.x (fun _ => safeTable.x) (fun i => (topTable i).x),
    correctExpr flags t.y (fun _ => safeTable.y) (fun i => (topTable i).y)⟩

theorem routed_eval (env : Environment K) (flags : Var (fields 4) K) (t : Var Radix16TablePoint.Table K) :
    eval env (routedExpr flags t) = routedValue (eval env flags) (eval env t) := by
  cases t
  simp only [routedExpr,routedValue,circuit_norm,correct_eval]

theorem routed_zero (t : Radix16TablePoint.Table K) : routedValue Radix16RouteFlags.zeros t = t := by
  cases t
  simp [routedValue,correct_zero]

theorem routed_hot (i : Fin 4) : routedValue (Radix16RouteFlags.oneHot i) (topTable i) = safeTable := by
  simp only [routedValue,correct_hot i (fun _ => safeTable.x) (fun i => (topTable i).x),
    correct_hot i (fun _ => safeTable.y) (fun i => (topTable i).y)]

def dummyOutput (i : Fin 4) : Radix16CRTOutput.Output K :=
  ⟨coordPoint (dummyPoint i),bytesOfNat (dummyPoint i).x.val,bytesOfNat (dummyPoint i).y.val⟩

def targetOutput (i : Fin 4) : Output K :=
  ⟨⟨(coordPoint (targetPoint i)).x,(coordPoint (targetPoint i)).y,if i.val < 2 then 1 else 0⟩,
    bytesOfNat (targetPoint i).x.val,bytesOfNat (targetPoint i).y.val⟩

def correctedValue (flags : fields 4 K) (out : Radix16CRTOutput.Output K) : Output K :=
  ⟨⟨correctValue flags out.point.x (fun i => (targetOutput i).point.x) (fun i => (dummyOutput i).point.x),
     correctValue flags out.point.y (fun i => (targetOutput i).point.y) (fun i => (dummyOutput i).point.y),
     flags[0]+flags[1]⟩,
    correctValue flags out.bx (fun i => (targetOutput i).bx) (fun i => (dummyOutput i).bx),
    correctValue flags out.byy (fun i => (targetOutput i).byy) (fun i => (dummyOutput i).byy)⟩

def correctedExpr (flags : Var (fields 4) K) (out : Var Radix16CRTOutput.Output K) : Var Output K :=
  ⟨⟨correctExpr flags out.point.x (fun i => (targetOutput i).point.x) (fun i => (dummyOutput i).point.x),
     correctExpr flags out.point.y (fun i => (targetOutput i).point.y) (fun i => (dummyOutput i).point.y),
     flags[0]+flags[1]⟩,
    correctExpr flags out.bx (fun i => (targetOutput i).bx) (fun i => (dummyOutput i).bx),
    correctExpr flags out.byy (fun i => (targetOutput i).byy) (fun i => (dummyOutput i).byy)⟩

theorem corrected_eval (env : Environment K) (flags : Var (fields 4) K) (out : Var Radix16CRTOutput.Output K) :
    eval env (correctedExpr flags out) = correctedValue (eval env flags) (eval env out) := by
  rcases out with ⟨⟨x,y⟩,bx,byy⟩
  simp only [correctedExpr,correctedValue,circuit_norm,correct_eval,Vector.getElem_map]

theorem corrected_zero (out : Radix16CRTOutput.Output K) :
    correctedValue Radix16RouteFlags.zeros out = Radix16FinalXRankTwoFinal.package out 0 := by
  simp only [correctedValue,
    correct_zero out.point.x (fun i => (targetOutput i).point.x) (fun i => (dummyOutput i).point.x),
    correct_zero out.point.y (fun i => (targetOutput i).point.y) (fun i => (dummyOutput i).point.y),
    correct_zero out.bx (fun i => (targetOutput i).bx) (fun i => (dummyOutput i).bx),
    correct_zero out.byy (fun i => (targetOutput i).byy) (fun i => (dummyOutput i).byy)]
  simp [Radix16FinalXRankTwoFinal.package,Radix16RouteFlags.zeros]

theorem corrected_hot (i : Fin 4) :
    correctedValue (Radix16RouteFlags.oneHot i) (dummyOutput i) = targetOutput i := by
  simp only [correctedValue,
    correct_hot i (fun i => (targetOutput i).point.x) (fun i => (dummyOutput i).point.x),
    correct_hot i (fun i => (targetOutput i).point.y) (fun i => (dummyOutput i).point.y),
    correct_hot i (fun i => (targetOutput i).bx) (fun i => (dummyOutput i).bx),
    correct_hot i (fun i => (targetOutput i).byy) (fun i => (dummyOutput i).byy)]
  fin_cases i <;> simp [targetOutput,Radix16RouteFlags.oneHot]

def Assumptions (input : Inputs K) : Prop :=
  Radix16CRTFinalBridge.Assumptions input.state input.table input.scalarBits ∧
  ∀ i : Fin 4, FinalAdd.EncodesValue input.scalarBits (Radix16RouteData.caseScalar i) → input.table = topTable i

def chordValue (input : Inputs K) (flags : fields 4 K) : Radix16CRTChord.Inputs K :=
  ⟨1,input.state,routedValue flags input.table,Radix16Top11FinalFlags.zeroPoint⟩

def chordInput (input : Var Inputs K) (flags : Var (fields 4) K) : Var Radix16CRTChord.Inputs K :=
  ⟨1,input.state,routedExpr flags input.table,
    ⟨Vector.ofFn fun _ => 0,Vector.ofFn fun _ => 0⟩⟩

theorem chord_eval (env : Environment K) (input : Var Inputs K) (flags : Var (fields 4) K) :
    eval env (chordInput input flags) = chordValue (eval env input) (eval env flags) := by
  rcases input with ⟨⟨sx,sl,sc⟩,⟨tx,ty⟩,bits⟩
  simp only [chordInput,chordValue,routedExpr,routedValue,circuit_norm,correct_eval,
    Vector.map_ofFn,Expression.eval,Radix16Top11FinalFlags.zeroPoint]
  rfl

theorem add_right_cancel (p q t : Point Fp) (hp : OnCurve curve p) (hq : OnCurve curve q)
    (ht : OnCurve curve t)
    (h : add curve (.affine p) (.affine t) = add curve (.affine q) (.affine t)) : p = q := by
  have hpt : OnCurveOrInfinity curve (add curve (.affine p) (.affine t)) := by
    rw [GroupLaw.add_eq hp ht]
    exact GroupLaw.fromW_onCurve _
  have hqt : OnCurveOrInfinity curve (add curve (.affine q) (.affine t)) := by
    rw [GroupLaw.add_eq hq ht]
    exact GroupLaw.fromW_onCurve _
  have hw := GroupLaw.toW_congr hpt hqt h
  rw [GroupLaw.toW_add_eq hp ht,GroupLaw.toW_add_eq hq ht] at hw
  have hw := _root_.add_right_cancel hw
  have hg := congrArg GroupLaw.fromW hw
  rw [GroupLaw.fromW_toW,GroupLaw.fromW_toW] at hg
  exact GroupPoint.affine.inj hg

theorem prior_at_case (input : Inputs K) (ha : Assumptions input) (i : Fin 4)
    (hc : FinalAdd.EncodesValue input.scalarBits (Radix16RouteData.caseScalar i)) :
    Radix16BinaryContext.point (Radix16BinaryDescriptor.context Radix16BinaryOutputBridge.root) input.state = priorPoint i := by
  have htable := ha.2 i hc
  rcases ha.1 with ⟨hb,hs,hp,ht,hsum,hgeneric,htb,hwithin⟩
  have htp : Radix16TablePoint.point input.table = topPoint i := by
    rw [htable]
    exact tableOf_decode _
  rw [htp,target_at_case input.scalarBits hb i hc] at hsum
  exact add_right_cancel _ _ _ hp (prior_curve i) (top_curve i) (hsum.trans (target_add i).symm)

theorem routed_assumptions (input : Inputs K) (flags : fields 4 K) (ha : Assumptions input)
    (hf : Radix16RouteFlags.Spec input.scalarBits flags) :
    Radix16CRTChord.Assumptions (chordValue input flags) := by
  have hb := ha.1
  rcases hb with ⟨hbits,hs,hp,ht,hsum,hgeneric,htb,hwithin⟩
  cases Radix16RouteFlags.spec_cases input.scalarBits flags hf with
  | ordinary hg hflags =>
    rw [hflags]
    simp only [chordValue,routed_zero,Radix16CRTChord.Assumptions,Radix16CRTChord.stepInput,
      Radix16BinaryCond.Assumptions,Radix16BinaryCond.plain]
    exact ⟨⟨Or.inr rfl,fun _ => ⟨hs,htb,hp,ht.2,hgeneric hg⟩⟩,
      fun h => False.elim (h rfl),fun _ => ⟨htb,hwithin⟩⟩
  | exceptional i hc hflags =>
    have hc' : FinalAdd.EncodesValue input.scalarBits (Radix16RouteData.caseScalar i) := hc
    have hprior := prior_at_case input ha i hc'
    have htable := ha.2 i hc'
    rw [hflags]
    simp only [chordValue,htable,routed_hot,Radix16CRTChord.Assumptions,Radix16CRTChord.stepInput,
      Radix16BinaryCond.Assumptions,Radix16BinaryCond.plain]
    refine ⟨⟨Or.inr rfl,fun _ => ⟨hs,tableOf_bounds _,hp,?_,?_⟩⟩,
      fun h => False.elim (h rfl),fun _ => ⟨tableOf_bounds _,safe_within⟩⟩
    · change OnCurve curve (Radix16TablePoint.point (tableOf safePoint))
      rw [tableOf_decode]
      exact safe_curve
    · change (Radix16BinaryContext.point _ input.state).x ≠ (Radix16TablePoint.point safeTable).x
      rw [hprior,safeTable,tableOf_decode]
      exact safe_ne i

theorem coord_valid (p : Point Fp) : Fe.Valid (coordPoint p).x ∧ Fe.Valid (coordPoint p).y :=
  ⟨CompleteAdd.fe_valid_emuOfNat (ZMod.val_lt _),CompleteAdd.fe_valid_emuOfNat (ZMod.val_lt _)⟩

theorem coord_decode (p : Point Fp) :
    (⟨decodeFe (coordPoint p).x,decodeFe (coordPoint p).y⟩ : Point Fp) = p := by
  simp only [coordPoint,decodeFe,CompleteAdd.value_emuOfNat ((ZMod.val_lt _).trans CompleteAdd.P256_lt),ZMod.natCast_zmod_val]

theorem target_norm (i : Fin 4) : CompactAdd.NormPoint (targetOutput i).point := by
  have hv := coord_valid (targetPoint i)
  refine ⟨?_,hv.1.1,hv.2.1,?_,?_⟩
  · fin_cases i <;> decide +kernel
  · intro he
    change Specs.ShortWeierstrass.OnCurve curve
      ⟨decodeFe (coordPoint (targetPoint i)).x,decodeFe (coordPoint (targetPoint i)).y⟩
    rw [coord_decode]
    fin_cases i <;> first | contradiction | decide +kernel
  · intro he
    fin_cases i <;> first | decide +kernel | contradiction

theorem target_decode (i : Fin 4) : decodePoint (targetOutput i).point = targetGroup i := by
  have hp := coord_decode (targetPoint i)
  by_cases hi : i.val < 2
  · simp only [targetOutput,decodePoint,hi,if_true,targetGroup]
  · simp only [targetOutput,decodePoint,hi,if_false,zero_ne_one,hp,targetGroup]

theorem output_eq_of_point (p : Point Fp) (out : Radix16CRTOutput.Output K)
    (hx : Fe.Valid out.point.x) (hy : Fe.Valid out.point.y)
    (hbx : Canonicalize.Spec out.point.x out.bx) (hby : Canonicalize.Spec out.point.y out.byy)
    (hp : (⟨decodeFe out.point.x,decodeFe out.point.y⟩ : Point Fp) = p) :
    out = ⟨coordPoint p,bytesOfNat p.x.val,bytesOfNat p.y.val⟩ := by
  have hpx := congrArg Point.x (hp.trans (coord_decode p).symm)
  have hpy := congrArg Point.y (hp.trans (coord_decode p).symm)
  have hx' := valid_eq_of_decode hx (coord_valid p).1 hpx
  have hy' := valid_eq_of_decode hy (coord_valid p).2 hpy
  have hbx' := canonical_bytes_eq_of_decode hbx (canonical_bytesOfNat p.x.val (ZMod.val_lt _)) hpx
  have hby' := canonical_bytes_eq_of_decode hby (canonical_bytesOfNat p.y.val (ZMod.val_lt _)) hpy
  rcases out with ⟨⟨x,y⟩,bx,byy⟩
  change x = (coordPoint p).x at hx'
  change y = (coordPoint p).y at hy'
  change bx = bytesOfNat p.x.val at hbx'
  change byy = bytesOfNat p.y.val at hby'
  rw [hx',hy',hbx',hby']

theorem result_spec (input : Inputs K) (flags : fields 4 K) (out : Radix16CRTOutput.Output K)
    (ha : Assumptions input) (hf : Radix16RouteFlags.Spec input.scalarBits flags)
    (ho : Radix16RouteChord.Spec (chordValue input flags) out) :
    Spec input (correctedValue flags out) := by
  rcases ho.2 with ⟨hx,hy,hbx,hby,hsum,hfallback⟩
  have hout := hsum rfl
  cases Radix16RouteFlags.spec_cases input.scalarBits flags hf with
  | ordinary hg hflags =>
    rw [hflags,corrected_zero]
    simp only [chordValue,hflags,routed_zero] at hout
    refine ⟨⟨Or.inl rfl,hx.1,hy.1,fun _ => hout.1,?_⟩,?_,hbx,hby⟩
    · intro h
      exact False.elim (zero_ne_one h)
    · change decodePoint ⟨out.point.x,out.point.y,0⟩ = _
      simp only [decodePoint,zero_ne_one,if_false]
      exact hout.2.trans ha.1.2.2.2.2.1
  | exceptional i hc hflags =>
    have hc' : FinalAdd.EncodesValue input.scalarBits (Radix16RouteData.caseScalar i) := hc
    have ht := ha.2 i hc'
    have hp := prior_at_case input ha i hc'
    simp only [chordValue,hflags,ht,routed_hot] at hout
    have hsum' := hout.2
    rw [hp,safeTable,tableOf_decode,dummy_add] at hsum'
    have hpout := GroupPoint.affine.inj hsum'
    have ho' : out = dummyOutput i := output_eq_of_point _ out hx hy hbx hby hpout
    rw [hflags,ho',corrected_hot]
    exact ⟨target_norm i,(target_decode i).trans (target_at_case _ ha.1.1 i hc').symm,
      canonical_bytesOfNat _ (ZMod.val_lt _),canonical_bytesOfNat _ (ZMod.val_lt _)⟩

theorem routed_affine (flags : Var (fields 4) K) (t : Var Radix16TablePoint.Table K)
    (hf : AffineW flags) (hx : AffineW t.x) (hy : AffineW t.y) :
    AffineW (routedExpr flags t).x ∧ AffineW (routedExpr flags t).y := by
  exact ⟨correct_affine flags t.x (fun _ => safeTable.x) (fun i => (topTable i).x) hf hx,
    correct_affine flags t.y (fun _ => safeTable.y) (fun i => (topTable i).y) hf hy⟩

theorem corrected_affine (flags : Var (fields 4) K) (out : Var Radix16CRTOutput.Output K)
    (hf : AffineW flags) (hx : AffineW out.point.x) (hy : AffineW out.point.y)
    (hbx : AffineW out.bx) (hby : AffineW out.byy) :
    AffineW (correctedExpr flags out).point.x ∧ AffineW (correctedExpr flags out).point.y ∧
    AffineW (correctedExpr flags out).bx ∧ AffineW (correctedExpr flags out).byy ∧
    Affine (correctedExpr flags out).point.isInf := by
  exact ⟨correct_affine flags out.point.x (fun i => (targetOutput i).point.x) (fun i => (dummyOutput i).point.x) hf hx,
    correct_affine flags out.point.y (fun i => (targetOutput i).point.y) (fun i => (dummyOutput i).point.y) hf hy,
    correct_affine flags out.bx (fun i => (targetOutput i).bx) (fun i => (dummyOutput i).bx) hf hbx,
    correct_affine flags out.byy (fun i => (targetOutput i).byy) (fun i => (dummyOutput i).byy) hf hby,
    Affine.add (hf 0 (by decide)) (hf 1 (by decide))⟩




end Solution.Secp256k1ScalarMulFixedBase.Radix16RouteFinal

end

section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 32768
namespace Solution.Secp256k1ScalarMulFixedBase.Radix16RouteFinal
open Challenge.CostR1CS Cost Radix16RouteData

def main (input : Var Inputs K) : Circuit K (Var Output K) := do
  let flags ← subcircuit Radix16RouteFlags.circuit input.scalarBits
  let out ← subcircuitWithAssertion Radix16RouteChord.circuit (chordInput input flags)
  return correctedExpr flags out

instance elaborated : ElaboratedCircuit K Inputs Output main := by elaborate_circuit

theorem soundness : Soundness K main Assumptions Spec := by
  circuit_proof_start_core
  subst input
  rcases input_var with ⟨⟨sx,sl,sc⟩,⟨tx,ty⟩,bits⟩
  let input_var : Var Inputs K := ⟨⟨sx,sl,sc⟩,⟨tx,ty⟩,bits⟩
  simp only [circuit_norm] at h_assumptions
  rw [← ElaboratedCircuit.output_eq]
  simp only [main,input_var,circuit_norm] at h_holds ⊢
  obtain ⟨hf,hc⟩ := h_holds
  have hf := hf h_assumptions.1.1
  have ha := routed_assumptions _ _ h_assumptions hf
  have hac := Radix16RouteChord.assumptions_weaken _ env.data ⟨rfl,ha⟩
  have hv := chord_eval env input_var (Radix16RouteFlags.circuit.output bits i₀)
  simp only [input_var,circuit_norm] at hv
  rw [hv] at hc ⊢
  refine ⟨?_,Or.inr h_assumptions.1.1,Or.inr hac⟩
  have hout := result_spec _ _ _ h_assumptions hf (hc hac)
  have he := corrected_eval env (Radix16RouteFlags.circuit.output bits i₀)
    (Radix16RouteChord.circuit.output (chordInput input_var (Radix16RouteFlags.circuit.output bits i₀)) (i₀+Radix16RouteFlags.circuit.localLength bits))
  simp only [input_var,circuit_norm] at hout he
  rw [he]
  exact hout

theorem completeness : Completeness K main Assumptions := by
  circuit_proof_start_core
  subst input
  rcases input_var with ⟨⟨sx,sl,sc⟩,⟨tx,ty⟩,bits⟩
  let input_var : Var Inputs K := ⟨⟨sx,sl,sc⟩,⟨tx,ty⟩,bits⟩
  simp only [circuit_norm] at h_assumptions
  simp only [main,input_var,circuit_norm] at h_env ⊢
  obtain ⟨hf,hc⟩ := h_env
  have hf := hf h_assumptions.1.1
  have hv := chord_eval env.toEnvironment input_var (Radix16RouteFlags.circuit.output bits i₀)
  simp only [input_var,circuit_norm] at hv
  rw [hv]
  exact ⟨h_assumptions.1.1,rfl,routed_assumptions _ _ h_assumptions hf⟩

def circuit : FormalCircuit K Inputs Output where
  main := main
  elaborated := elaborated
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness
  completeness := completeness
  exposedChannels_eq := by intro _ _ exposed h; simp at h

attribute [local irreducible] Radix16RouteFlags.main Radix16RouteChord.main

theorem main_cost (input : Var Inputs K) : CostIs (main input) ⟨1019,1023⟩ := by
  rw [show (⟨1019,1023⟩ : Count) = ⟨6,6⟩+(⟨1013,1017⟩+Count.zero) from by decide]
  unfold main
  refine CostIs.bind (CostIs.subcircuit (fun n => Radix16RouteFlags.main_cost _ n)) fun flags => ?_
  refine CostIs.bind (CostIs.subcircuitWithAssertion (fun n => Radix16RouteChord.main_cost _ n)) fun out => ?_
  exact CostIs.pure _

attribute [local irreducible] isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS

theorem main_r1cs (input : Var Inputs K)
    (hx : AffineW input.state.x) (hl : AffineW input.state.lam)
    (hb : AffineW input.state.intercept) (htx : AffineW input.table.x)
    (hty : AffineW input.table.y) (hbits : AffineW input.scalarBits) : IsR1CSCirc (main input) := by
  unfold main
  refine IsR1CSCirc.bind_out (IsR1CSCirc.subcircuit (fun n => Radix16RouteFlags.main_r1cs _ hbits n)) fun nf => ?_
  have hf := Radix16RouteFlags.affine_output input.scalarBits nf
  rw [ElaboratedCircuit.output_eq (main := Radix16RouteFlags.main)] at hf
  have ht := routed_affine _ input.table hf htx hty
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuitWithAssertion (fun n => Radix16RouteChord.main_r1cs _
    (Affine.const 1) hx hl hb ht.1 ht.2
    (fun i hi => by rw [chordInput,Vector.getElem_ofFn]; exact Affine.const 0)
    (fun i hi => by rw [chordInput,Vector.getElem_ofFn]; exact Affine.const 0) n)) fun out => ?_
  exact IsR1CSCirc.pure _

theorem main_output (input : Var Inputs K) (offset : ℕ) :
    (main input).output offset = correctedExpr (Radix16RouteFlags.circuit.output input.scalarBits offset)
      (Radix16RouteChord.circuit.output
        (chordInput input (Radix16RouteFlags.circuit.output input.scalarBits offset)) (offset+6)) := rfl

theorem affine_output (input : Var Inputs K) (offset : ℕ) :
    AffineW ((main input).output offset).point.x ∧ AffineW ((main input).output offset).point.y ∧
    AffineW ((main input).output offset).bx ∧ AffineW ((main input).output offset).byy ∧
    Affine ((main input).output offset).point.isInf := by
  rw [main_output]
  have hf := Radix16RouteFlags.affine_output input.scalarBits offset
  have ho := Radix16RouteChord.affine_output
    (chordInput input (Radix16RouteFlags.circuit.output input.scalarBits offset)) (offset+6)
  rw [ElaboratedCircuit.output_eq (main := Radix16RouteFlags.main)] at hf
  rw [ElaboratedCircuit.output_eq (main := Radix16RouteChord.main)] at ho
  exact corrected_affine _ _ hf ho.1 ho.2.1 ho.2.2.1 ho.2.2.2

open Challenge.WitgenIR
attribute [local irreducible] operationsUseIR flatOperationsUseIR IsIR

theorem main_usesIR (input : Var Inputs K) : UsesIRCirc (main input) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16RouteFlags.main_usesIR _)) fun flags => ?_
  exact UsesIRCirc.bind (UsesIRCirc.subcircuitWithAssertion (Radix16RouteChord.main_usesIR _)) fun out => UsesIRCirc.pure _

open Challenge.Utils.ComputableWitnessLemmas

theorem computableWitnesses : circuit.ComputableWitnesses := by
  intro offset input env env'
  change Operations.forAllFlat offset
    (FormalCircuitBase.computableWitnessCondition input env env') ((main input).operations offset)
  apply FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
  simp only [main, Circuit.bind_structuralComputableWitnesses_iff,
    Circuit.pure_structuralComputableWitnesses_iff, and_true,
    FormalCircuit.subcircuit_structuralComputableWitnesses_iff,
    LazyFull32.sub_length, LazyFull32.sub_output, Nat.add_assoc]
  refine ⟨?_,?_⟩
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition Radix16RouteFlags.circuit
    · intro k e e' hk hag hi
      rcases input with ⟨⟨sx,sl,sc⟩,⟨tx,ty⟩,bits⟩
      simpa only [circuit_norm] using congrArg Radix16FinalXRankTwoFinal.Inputs.scalarBits hi
    · exact Radix16RouteFlags.computableWitnesses
  · simp only [subcircuitWithAssertion,Circuit.operations,
      FormalCircuitBase.Operations.StructuralComputableWitnesses,and_true]
    apply GeneralFormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition Radix16RouteChord.circuit
    · intro k e e' hk hag hi
      have hf := Radix16RouteFlags.output_stable input.scalarBits offset k e e' hk hag
      rw [ElaboratedCircuit.output_eq (main := Radix16RouteFlags.main)] at hf
      change eval e (Radix16RouteFlags.circuit.output input.scalarBits offset) =
        eval e' (Radix16RouteFlags.circuit.output input.scalarBits offset) at hf
      have h := congrArg₂ chordValue hi hf
      have h1 := chord_eval e.toEnvironment input (Radix16RouteFlags.circuit.output input.scalarBits offset)
      have h2 := chord_eval e'.toEnvironment input (Radix16RouteFlags.circuit.output input.scalarBits offset)
      rcases input with ⟨⟨sx,sl,sc⟩,⟨tx,ty⟩,bits⟩
      simp only [circuit_norm] at h h1 h2 ⊢
      exact h1.trans (h.trans h2.symm)
    · exact Radix16RouteChord.computableWitnesses

end Solution.Secp256k1ScalarMulFixedBase.Radix16RouteFinal

end

section

section

section

section

section

/-! Full scalar circuit with the last addition and byte conversion sharing lazy certificates. -/
namespace Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredFused
open Challenge.Instances.Secp256k1ScalarMulFixedBase
open Challenge.CostR1CS Specs.ShortWeierstrass Specs.Secp256k1 GroupLaw
open Radix16OddState
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
attribute [local irreducible] Radix16FactoredRaw.main Radix16RouteFinal.main CoupledChain.main

attribute [local irreducible] NativeTable.circuit BooleanBasis.circuit
attribute [local explicit_circuit_no_unfold] RadixTop95Select.circuit
attribute [local circuit_norm] RadixTop95Select.localLength

abbrev Spec := LazyFull32.Spec

def main (bits : Var (fields 256) (F circomPrime)) :
    Circuit (F circomPrime) (Var Interface.Output (F circomPrime)) := do
  let db ← subcircuit LazyAdapters32.recode bits
  let s ← subcircuit Radix16FactoredRaw.circuit db
  let t ← subcircuit Radix16AffineTopSelect.circuit (Radix16Top11Recode.topInput db bits[255])
  let result ← subcircuit Radix16RouteFinal.circuit ⟨s, t, bits⟩
  return LazyFull32.output result.bx result.byy result.point.isInf

instance elaborated : ElaboratedCircuit (F circomPrime) (fields 256) Interface.Output main := by
  elaborate_circuit

theorem finalOutput_eval (env : Environment (F circomPrime))
    (out : Var Radix16RouteFinal.Output (F circomPrime)) :
    ProvableStruct.eval env out =
      ⟨⟨out.point.x.map (Expression.eval env), out.point.y.map (Expression.eval env),
        Expression.eval env out.point.isInf⟩,
        out.bx.map (Expression.eval env), out.byy.map (Expression.eval env)⟩ := by
  rcases out with ⟨⟨x,y,inf⟩,bx,byy⟩
  simp only [circuit_norm]

theorem wireOutput_eval (env : Environment (F circomPrime))
    (x y : Var (fields 32) (F circomPrime)) (flag : Expression (F circomPrime)) :
    ProvableStruct.eval env (LazyFull32.output x y flag) =
      LazyFull32.output (x.map (Expression.eval env)) (y.map (Expression.eval env))
        (Expression.eval env flag) := by
  simp only [LazyFull32.output, circuit_norm, LazyFull32.map_ofFn, Vector.getElem_map]

theorem result_spec (bits : fields 256 (F circomPrime))
    (s : State (F circomPrime)) (t : Radix16TablePoint.Table (F circomPrime))
    (out : Radix16RouteFinal.Output (F circomPrime)) (hb : Recode.Assumptions bits)
    (hf : Radix16RouteFinal.Spec ⟨s,t,bits⟩ out) :
    Spec bits (LazyFull32.output out.bx out.byy out.point.isInf) :=
  LazyFull32.output_spec bits out.point out.bx out.byy hb hf.1 hf.2.1 hf.2.2.1 hf.2.2.2

theorem soundness : Soundness (F circomPrime) main Recode.Assumptions Spec := by
  circuit_proof_start_core
  rw [← ElaboratedCircuit.output_eq]
  simp only [circuit_norm] at h_input
  have htopInput := Radix16CRTFusedBridge.top_eval env input_var
  rw [h_input] at htopInput
  simp only [circuit_norm] at htopInput
  simp only [main, circuit_norm, h_input, LazyFull32.recode_output, LazyTop32.digits_eval, htopInput] at h_holds ⊢
  obtain ⟨hr, hc, ht, hf⟩ := h_holds
  have hrec := hr h_assumptions
  have hcore := hc hrec.1
  have htb := Radix16CRTFusedBridge.top_bool input h_assumptions hrec
  have htop := ht htb
  have hfa : Radix16RouteFinal.Assumptions ⟨_, _, input⟩ :=
    ⟨Radix16CRTFusedBridge.final_assumptions input _ _ h_assumptions hrec hcore htop,
      fun i hc => Radix16RouteData.selected_case input _ i hc htop⟩
  have hfin := hf hfa
  simp only [finalOutput_eval] at hfin
  refine ⟨?_, Or.inr h_assumptions, Or.inr hrec.1, Or.inr htb, Or.inr hfa⟩
  have hout := result_spec input _ _ _ h_assumptions hfin
  rw [wireOutput_eval]
  exact hout

theorem completeness : Completeness (F circomPrime) main Recode.Assumptions := by
  circuit_proof_start_core
  simp only [circuit_norm] at h_input
  have htopInput := Radix16CRTFusedBridge.top_eval env.toEnvironment input_var
  rw [h_input] at htopInput
  simp only [circuit_norm] at htopInput
  simp only [main, circuit_norm, h_input, LazyFull32.recode_output, LazyTop32.digits_eval, htopInput] at h_env ⊢
  obtain ⟨hr, hc, ht, _⟩ := h_env
  have hrec := hr h_assumptions
  have hcore := hc hrec.1
  have htb := Radix16CRTFusedBridge.top_bool input h_assumptions hrec
  have htop := ht htb
  exact ⟨h_assumptions, hrec.1, htb,
    Radix16CRTFusedBridge.final_assumptions input _ _ h_assumptions hrec hcore htop,
    fun i hc => Radix16RouteData.selected_case input _ i hc htop⟩

attribute [local irreducible] main

def circuit : FormalCircuit (F circomPrime) (fields 256) Interface.Output where
  main := main
  elaborated := elaborated
  requirementsChannelsLawful := by
    intro input offset
    have hrecode : LazyAdapters32.recode.channelsWithRequirements = [] := rfl
    have hr : Radix16FactoredRaw.circuit.channelsWithRequirements = [] := rfl
    have ht : Radix16AffineTopSelect.circuit.channelsWithRequirements = [] := rfl
    have hf : Radix16RouteFinal.circuit.channelsWithRequirements = [] := rfl
    simp only [main, elaborated, circuit_norm, hrecode, hr, ht, hf, List.nil_append, List.nil_subset]
  Assumptions := Recode.Assumptions
  Spec := Spec
  soundness := soundness
  completeness := completeness
  exposedChannels_eq := by intro _ _ exposed h; simp at h

end Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredFused
end


set_option backward.isDefEq.respectTransparency false





namespace Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredFused
open Challenge.Instances.Secp256k1ScalarMulFixedBase
open Challenge.CostR1CS Cost
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
attribute [local irreducible] main Radix16FactoredRaw.main Radix16RouteFinal.main CoupledChain.main
  isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS
attribute [local irreducible] NativeTable.circuit BooleanBasis.circuit Radix16AffineUnsigned.main

theorem affineOutput_bind {A : Type} {Output : TypeMap} [ProvableType Output]
    (f : Circuit (F circomPrime) A)
    (g : A → Circuit (F circomPrime) (Var Output (F circomPrime)))
    (h : ∀ a, AffineOutput (g a)) : AffineOutput (f >>= g) := by
  intro n
  rw [Circuit.bind_output_eq]
  exact h _ _

theorem affineOutput_bind_inv {A : Type} {Output : TypeMap} [ProvableType Output]
    (P : A → Prop) (f : Circuit (F circomPrime) A)
    (g : A → Circuit (F circomPrime) (Var Output (F circomPrime)))
    (hf : ∀ n, P (f.output n))
    (h : ∀ a, P a → AffineOutput (g a)) : AffineOutput (f >>= g) := by
  intro n
  rw [Circuit.bind_output_eq]
  exact h _ (hf _) _

theorem main_cost (bits : Var (fields 256) (F circomPrime)) : CostIs (main bits) ⟨12296, 12332⟩ := by
  rw [show (⟨12296, 12332⟩ : Count) = ⟨0, 0⟩ + (⟨11099, 11131⟩ + (⟨178, 178⟩ +
    (⟨1019, 1023⟩ + Count.zero))) from by decide]
  unfold main
  refine CostIs.bind (CostIs.subcircuit (fun n => Recode.costIs_main bits n)) fun db => ?_
  refine CostIs.bind (CostIs.subcircuit (fun n => Radix16FactoredRaw.main_cost db n)) fun s => ?_
  refine CostIs.bind (CostIs.subcircuit (fun n => Radix16AffineTopSelect.main_cost _ n)) fun t => ?_
  refine CostIs.bind (CostIs.subcircuit (fun n => Radix16RouteFinal.main_cost _ n)) fun result => ?_
  exact CostIs.pure _

theorem core_output (db : Var (fields 256) (F circomPrime)) (n : ℕ) :
    (subcircuit Radix16FactoredRaw.circuit db).output n = (Radix16FactoredRaw.main db).output n :=
  (ElaboratedCircuit.output_eq (main := Radix16FactoredRaw.main) db n).symm

theorem final_output (input : Var Radix16RouteFinal.Inputs (F circomPrime)) (n : ℕ) :
    (subcircuit Radix16RouteFinal.circuit input).output n = (Radix16RouteFinal.main input).output n :=
  (ElaboratedCircuit.output_eq (main := Radix16RouteFinal.main) input n).symm

theorem unsigned_output_general (i : ℕ) (xt yt : ℕ → ℕ)
    (input : Var (NativeTable.Inputs i 4) (F circomPrime)) (n : ℕ) :
    (subcircuit (Radix16AffineUnsigned.circuit i xt yt) input).output n =
      (@Radix16AffineUnsigned.main i xt yt input).output n := by
  rfl

theorem top_output (input : Var (NativeTable.Inputs 7 4) (F circomPrime)) (n : ℕ) :
    (subcircuit Radix16AffineTopSelect.circuit input).output n =
      (RadixTop95Select.main input).output n :=
  (ElaboratedCircuit.output_eq (main := RadixTop95Select.main) input n).symm

theorem main_r1cs (bits : Var (fields 256) (F circomPrime)) (hb : AffineW bits) :
    IsR1CSCirc (main bits) := by
  unfold main
  refine IsR1CSCirc.bind_out_inv (fun db => AffineW db)
    (IsR1CSCirc.subcircuit (fun n => Recode.isR1CS_main bits hb n))
    (fun n => Recode.affineW_output bits n hb) fun db hdb => ?_
  refine IsR1CSCirc.bind_out_inv
    (fun s : Var Radix16OddState.State (F circomPrime) => AffineW s.x ∧ AffineW s.lam ∧ AffineW s.intercept)
    (IsR1CSCirc.subcircuit (fun n => Radix16FactoredRaw.main_r1cs db hdb n))
    (fun n => by rw [core_output]; exact Radix16FactoredRaw.affine_output db n) fun s hs => ?_
  have ht := Radix16Top11Recode.top_input_affine db bits[255] hdb (hb 255 (by decide))
  refine IsR1CSCirc.bind_out_inv (fun t : Var Radix16TablePoint.Table (F circomPrime) => AffineW t.x ∧ AffineW t.y)
    (IsR1CSCirc.subcircuit (fun n => Radix16AffineTopSelect.main_r1cs _ ht.1 ht.2 n))
    (fun n => by rw [top_output]; exact RadixTop95Select.affine_output _ _ ht.1 ht.2) fun t ht => ?_
  refine IsR1CSCirc.bind (IsR1CSCirc.subcircuit (fun n =>
    Radix16RouteFinal.main_r1cs _ hs.1 hs.2.1 hs.2.2 ht.1 ht.2 hb n)) fun result => ?_
  exact IsR1CSCirc.pure _

theorem affine_output (bits : Var (fields 256) (F circomPrime)) : AffineOutput (main bits) := by
  unfold main
  refine affineOutput_bind _ _ fun db => ?_
  refine affineOutput_bind _ _ fun s => ?_
  refine affineOutput_bind _ _ fun t => ?_
  refine affineOutput_bind_inv (fun r : Var Radix16RouteFinal.Output (F circomPrime) =>
    AffineW r.bx ∧ AffineW r.byy ∧ Affine r.point.isInf) _ _
    (fun n => by
      rw [final_output]
      exact (Radix16RouteFinal.affine_output _ _).2.2) fun result hr => ?_
  intro n
  rw [Circuit.pure_output_eq]
  apply affineProvable_interfaceOutput
  · intro j hj
    rw [LazyFull32.output, Vector.getElem_ofFn]
    exact hr.1 _ (by change _ < 32; omega)
  · intro j hj
    rw [LazyFull32.output, Vector.getElem_ofFn]
    exact hr.2.1 _ (by change _ < 32; omega)
  · exact hr.2.2

end Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredFused
end


set_option backward.isDefEq.respectTransparency false





namespace Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredFused
open Challenge.Utils.ComputableWitnessLemmas
open LazyFull32 (sub_length sub_output recode_output)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
attribute [local irreducible] main Radix16FactoredRaw.main Radix16RouteFinal.main CoupledChain.main

theorem recode_length (bits : Var (fields 256) (F circomPrime)) :
    LazyAdapters32.recode.localLength bits = 0 := rfl

theorem derived_stable (input : Var (fields 256) (F circomPrime))
    (e e' : ProverEnvironment (F circomPrime)) (hi : eval e input = eval e' input) :
    eval e (Recode.derivedDigits input) = eval e' (Recode.derivedDigits input) := by
  simp only [circuit_norm] at hi ⊢
  rw [LazyTop32.digits_eval, LazyTop32.digits_eval, hi]

theorem core_length (db : Var (fields 256) (F circomPrime)) :
    Radix16FactoredRaw.circuit.localLength db = 11099 := by
  rfl

theorem top_length (input : Var (NativeTable.Inputs 7 4) (F circomPrime)) :
    Radix16AffineTopSelect.circuit.localLength input = 178 := RadixTop95Select.localLength input

theorem top_input_stable (input : Var (fields 256) (F circomPrime))
    (e e' : ProverEnvironment (F circomPrime)) (hi : eval e input = eval e' input) :
    eval e (Radix16Top11Recode.topInput (Recode.derivedDigits input) input[255]) =
      eval e' (Radix16Top11Recode.topInput (Recode.derivedDigits input) input[255]) := by
  have h1 := Radix16CRTFusedBridge.top_eval e.toEnvironment input
  have h2 := Radix16CRTFusedBridge.top_eval e'.toEnvironment input
  simp only [circuit_norm] at hi h1 h2 ⊢
  rw [h1, h2, hi]

theorem computableWitnesses : circuit.ComputableWitnesses := by
  intro offset input env env'
  change Operations.forAllFlat offset
    (FormalCircuitBase.computableWitnessCondition input env env') ((main input).operations offset)
  apply FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
  simp only [main, Circuit.bind_structuralComputableWitnesses_iff,
    Circuit.pure_structuralComputableWitnesses_iff, and_true,
    FormalCircuit.subcircuit_structuralComputableWitnesses_iff,
    sub_length, sub_output, recode_output, recode_length, core_length,
    top_length, Nat.add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition LazyAdapters32.recode
    · intro k e e' hk hag hi
      exact hi
    · exact LazyAdapters32.recode_computableWitnesses
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition Radix16FactoredRaw.circuit
    · intro k e e' hk hag hi
      exact derived_stable input e e' hi
    · exact Radix16FactoredRaw.computableWitnesses
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition Radix16AffineTopSelect.circuit
    · intro k e e' hk hag hi
      exact top_input_stable input e e' hi
    · exact Radix16AffineTopSelect.computableWitnesses
  · apply FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition Radix16RouteFinal.circuit
    · intro k e e' hk hag hi
      have hs := Radix16FactoredRaw.output_stable (Recode.derivedDigits input) offset k e e' (by omega) hag
      rw [ElaboratedCircuit.output_eq (main := Radix16FactoredRaw.main)] at hs
      have ht := RadixTop95Select.output_stable
        (Radix16Top11Recode.topInput (Recode.derivedDigits input) input[255])
        (offset+11099) k e e' (by change offset+11099+178 ≤ k; omega) hag (top_input_stable input e e' hi)
      rw [ElaboratedCircuit.output_eq (main := RadixTop95Select.main)] at ht
      change eval e (Radix16FactoredRaw.circuit.output (Recode.derivedDigits input) offset) =
        eval e' (Radix16FactoredRaw.circuit.output (Recode.derivedDigits input) offset) at hs
      change eval e (Radix16AffineTopSelect.circuit.output
        (Radix16Top11Recode.topInput (Recode.derivedDigits input) input[255]) (offset+11099)) =
        eval e' (Radix16AffineTopSelect.circuit.output
        (Radix16Top11Recode.topInput (Recode.derivedDigits input) input[255]) (offset+11099)) at ht
      simpa only [circuit_norm] using
        congrArg₂ (fun (s : Radix16OddState.State (F circomPrime))
          (p : Radix16TablePoint.Table (F circomPrime) × fields 256 (F circomPrime)) =>
          Radix16FinalXRankTwoFinal.Inputs.mk s p.1 p.2) hs (congrArg₂ Prod.mk ht hi)
    · exact Radix16RouteFinal.computableWitnesses

end Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredFused
end


set_option backward.isDefEq.respectTransparency false





namespace Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredMain

open Challenge.Instances.Secp256k1ScalarMulFixedBase
open Challenge.CostR1CS

set_option maxHeartbeats 1000000
set_option maxRecDepth 16384

attribute [local irreducible] Radix16FactoredFused.main

def main (input : Var Interface.Input (F circomPrime)) :
    Circuit (F circomPrime) (Var Interface.Output (F circomPrime)) :=
  subcircuit Radix16FactoredFused.circuit input.bits

instance elaborated : ElaboratedCircuit (F circomPrime) Interface.Input Interface.Output main := by
  elaborate_circuit

theorem soundness : GeneralFormalCircuit.Soundness (F circomPrime) main
    Interface.Assumptions Interface.Spec := by
  circuit_proof_start_core
  rw [← ElaboratedCircuit.output_eq]
  have hi : eval env input_var.bits = input.bits := by
    rcases input_var with ⟨bits⟩
    have h := congrArg Interface.Input.bits h_input
    simpa only [circuit_norm] using h
  have hb : Recode.Assumptions input.bits :=
    fun i => MainTheorems.isBool_of_val_lt_two (h_assumptions i)
  have hb_var : Recode.Assumptions (eval env input_var.bits) := by rw [hi]; exact hb
  simp only [circuit_norm] at hb_var
  simp only [main, circuit_norm] at h_holds ⊢
  have h := h_holds hb_var
  refine ⟨?_, Or.inr ?_⟩
  · simpa only [Radix16FactoredFused.circuit, Radix16FactoredFused.Spec, LazyFull32.Spec, Interface.Spec,
      ← CircuitType.eval_var_fields, hi] using h
  · exact hb_var

theorem completeness : GeneralFormalCircuit.Completeness (F circomPrime) main
    Interface.ProverAssumptions Interface.ProverSpec := by
  circuit_proof_start_core
  have hi : eval env.toEnvironment input_var.bits = input.bits := by
    rcases input_var with ⟨bits⟩
    have h := congrArg Interface.Input.bits h_input
    simpa only [circuit_norm] using h
  have hb : Recode.Assumptions input.bits :=
    fun i => MainTheorems.isBool_of_val_lt_two (h_assumptions i)
  simp only [main, circuit_norm, Interface.ProverSpec, and_true]
  have hb_var : Recode.Assumptions (eval env.toEnvironment input_var.bits) := by rw [hi]; exact hb
  simpa only [Radix16FactoredFused.circuit,circuit_norm] using hb_var

theorem main_cost (input : Var Interface.Input (F circomPrime)) : CostIs (main input) ⟨12296, 12332⟩ :=
  CostIs.subcircuit (fun n => Radix16FactoredFused.main_cost input.bits n)

theorem main_r1cs (input : Var Interface.Input (F circomPrime)) (hi : AffineW input.bits) :
    IsR1CSCirc (main input) :=
  IsR1CSCirc.subcircuit (fun n => Radix16FactoredFused.main_r1cs input.bits hi n)

theorem affine_output (input : Var Interface.Input (F circomPrime)) : AffineOutput (main input) := by
  intro n
  change Challenge.CostR1CS.AffineProvable (Radix16FactoredFused.circuit.output input.bits n)
  have h := Radix16FactoredFused.affine_output input.bits n
  rw [ElaboratedCircuit.output_eq (main := Radix16FactoredFused.main)] at h
  exact h

open Challenge.Utils.ComputableWitnessLemmas in
theorem computableWitness : ∀ n input,
    ProverEnvironment.OnlyAccessedBelow n
      (fun env : ProverEnvironment (F circomPrime) => eval env input) →
    Circuit.ComputableWitnesses (main input) n := by
  intro n input hi
  rcases input with ⟨bits⟩
  apply Circuit.subcircuit_computableWitnesses
  refine ⟨?_, Radix16FactoredFused.computableWitnesses⟩
  intro e e' hag
  simpa only [circuit_norm] using congrArg Interface.Input.bits (hi e e' hag)


end Solution.Secp256k1ScalarMulFixedBase.Radix16FactoredMain
end


set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace Solution.Secp256k1ScalarMulFixedBase
open Challenge.WitgenIR
attribute [local irreducible] operationsUseIR flatOperationsUseIR IsIR

namespace Radix16FactoredSelect
open Radix16Select
theorem main_usesIR {i r : ℕ} (f : Radix16FactoredNativeTable.Formula i r) (xt yt : ℕ → ℕ)
    (hc : Radix16FactoredNativeTable.Correct f (tableCoeffs i 3 xt yt))
    (bits : Var (fields (i+(3+1)+1)) (F circomPrime)) : UsesIRCirc (main f xt yt hc bits) := by
  unfold main
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16FactoredSignedTable.main_usesIR _ _ _ _ _))
    fun _ => UsesIRCirc.pure _
end Radix16FactoredSelect

namespace Radix16AffineSelect
theorem main_usesIR {i : ℕ} (xt yt : ℕ → ℕ)
    (bits : Var (fields (i+(3+1)+1)) (F circomPrime)) : UsesIRCirc (main xt yt bits) := by
  unfold main
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16AffineSignedTable.main_usesIR _ _ _))
    fun _ => UsesIRCirc.pure _
end Radix16AffineSelect

namespace Radix16AffineUnsigned
theorem main_usesIR {i : ℕ} (xt yt : ℕ → ℕ)
    (input : Var (NativeTable.Inputs i 4) (F circomPrime)) : UsesIRCirc (main xt yt input) := by
  unfold main
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16AffineNativeTable.main_usesIR _ _))
    fun _ => UsesIRCirc.pure _
end Radix16AffineUnsigned

namespace Radix16FactoredSelectAll
theorem main_usesIR (bits : Var (fields 256) (F circomPrime)) : UsesIRCirc (main bits) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.mapFinRange ?_) fun _ => ?_
  · intro i
    exact UsesIRCirc.subcircuit (Radix32FactoredSelect.main_usesIR _ _ _ _ _)
  refine UsesIRCirc.bind (UsesIRCirc.mapFinRange ?_) fun _ => UsesIRCirc.pure _
  intro i
  exact UsesIRCirc.subcircuit (Radix32FactoredSelect.main_usesIR _ _ _ _ _)
end Radix16FactoredSelectAll

namespace Radix16FactoredRaw
theorem main_usesIR (bits : Var (fields 256) (F circomPrime)) : UsesIRCirc (main bits) := by
  unfold main
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16FactoredSelectAll.main_usesIR _)) fun _ =>
    UsesIRCirc.subcircuit (CoupledChain.main_usesIR _)
end Radix16FactoredRaw

namespace Radix16FactoredFused
theorem main_usesIR (bits : Var (fields 256) (F circomPrime)) : UsesIRCirc (main bits) := by
  unfold main
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (UsesIRCirc.pure _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16FactoredRaw.main_usesIR _)) fun _ => ?_
  refine UsesIRCirc.bind (UsesIRCirc.subcircuit (RadixTop95Select.main_usesIR _)) fun _ => ?_
  exact UsesIRCirc.bind (UsesIRCirc.subcircuit (Radix16RouteFinal.main_usesIR _)) fun _ => UsesIRCirc.pure _
end Radix16FactoredFused

namespace Radix16FactoredMain
open Challenge.Instances.Secp256k1ScalarMulFixedBase
theorem main_usesIR (input : Var Interface.Input (F circomPrime)) : UsesIRCirc (main input) := by
  unfold main
  exact UsesIRCirc.subcircuit (Radix16FactoredFused.main_usesIR _)
end Radix16FactoredMain
end Solution.Secp256k1ScalarMulFixedBase
end


set_option backward.isDefEq.respectTransparency false

namespace Solution.Secp256k1ScalarMulFixedBase

open Challenge.Instances.Secp256k1ScalarMulFixedBase

@[reducible] def main : Var Interface.Input (F Interface.circomPrime) →
    Circuit (F Interface.circomPrime) (Var Interface.Output (F Interface.circomPrime)) :=
  Radix16FactoredMain.main

instance elaborated :
    ElaboratedCircuit (F Interface.circomPrime) Interface.Input Interface.Output main :=
  Radix16FactoredMain.elaborated

@[reducible] def allocations : Nat := 12296
@[reducible] def constraints : Nat := 12332

theorem soundness :
    GeneralFormalCircuit.Soundness (F Interface.circomPrime) main
      Interface.Assumptions Interface.Spec :=
  Radix16FactoredMain.soundness

theorem completeness :
    GeneralFormalCircuit.Completeness (F Interface.circomPrime) main
      Interface.ProverAssumptions Interface.ProverSpec :=
  Radix16FactoredMain.completeness

section Cost

open Challenge.CostR1CS
open Solution.Secp256k1ScalarMulFixedBase.Cost

attribute [local irreducible] isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS

theorem mainCost : Challenge.CostR1CS.circuitCost main ⟨allocations, constraints⟩ :=
  fun input => Radix16FactoredMain.main_cost input

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem isR1CS : Challenge.CostR1CS.isR1CS main :=
  isR1CS_of_IsR1CSCirc
    (fun input hinput => Radix16FactoredMain.main_r1cs input (affineInput_components input hinput))
    (fun input _ => Radix16FactoredMain.affine_output input)

end Cost

theorem computableWitness : ∀ n input,
    ProverEnvironment.OnlyAccessedBelow n
      (fun env : ProverEnvironment (F Interface.circomPrime) => eval env input) →
    Circuit.ComputableWitnesses (main input) n :=
  Radix16FactoredMain.computableWitness

theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main :=
  Radix16FactoredMain.main_usesIR

theorem requirementsChannelsLawful : ∀ input offset,
    ((main input).operations offset).RequirementsChannelsLawful
      elaborated.channelsWithGuarantees [] := by
  intro input offset
  simp only [main, Radix16FactoredMain.main, elaborated,
    Radix16FactoredMain.elaborated, circuit_norm]
  simp only [Radix16FactoredFused.circuit, List.nil_subset]

end Solution.Secp256k1ScalarMulFixedBase