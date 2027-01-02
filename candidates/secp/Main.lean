import Solution.Secp256k1ScalarMul.ScalarMul
import Solution.Secp256k1ScalarMul.MainTheorems
import Solution.Secp256k1ScalarMul.ComplementIntegrationIR
import Challenge.Instances.Secp256k1ScalarMul.Interface
import Challenge.Utils.ComputableWitnessLemmas
namespace Solution.Secp256k1ScalarMul

set_option maxRecDepth 16000

open Challenge.Instances.Secp256k1ScalarMul

-- The comparator requires the exact public field-instance constant in root types.
attribute [local instance 3000] Interface.instFactPrimeCircomPrime

def packCoord (v : Vector (Expression (F Interface.circomPrime)) Interface.coordBytes) :
    Var Emu (F Interface.circomPrime) :=
  Vector.ofFn fun k : Fin numLimbs =>
    Fin.foldl bytesPerLimb (fun acc t =>
      acc + v[Interface.coordBytes - 1 - (bytesPerLimb * k.val + t.val)]'(by
          have hk := k.isLt; have ht := t.isLt
          simp only [numLimbs, bytesPerLimb, Interface.coordBytes] at hk ht ⊢
          omega)
        * (((2 ^ (8 * t.val) : ℕ) : F Interface.circomPrime) : Expression (F Interface.circomPrime)))
      0

private theorem lazy_assumptions : Radix16LazyScalarMul.circuit.Assumptions = ScalarMul.Assumptions := rfl
private theorem lazy_spec : Radix16LazyScalarMul.circuit.Spec = ScalarMul.Spec := rfl
private theorem lazy_channels : Radix16LazyScalarMul.circuit.channelsWithRequirements = [] := rfl
private theorem lazy_usesIR (i : Var ScalarMul.Inputs (F Interface.circomPrime)) :
    Challenge.WitgenIR.UsesIRCirc (subcircuit Radix16LazyScalarMul.circuit i) :=
  Challenge.WitgenIR.UsesIRCirc.subcircuit (Radix16LazyScalarMul.usesIR i)
attribute [local irreducible] Radix16LazyScalarMul.circuit

noncomputable def wrapMain (c : FormalCircuit (F Interface.circomPrime) ScalarMul.Inputs ScalarMul.Outputs)
    (input : Var Interface.Input (F Interface.circomPrime)) :
    Circuit (F Interface.circomPrime) (Var Interface.Output (F Interface.circomPrime)) := do
  let out ← subcircuit c
    { bits := input.bits, px := packCoord input.px, py := packCoord input.py }
  return { x := out.x, y := out.y, isInf := out.isInf }

private noncomputable def wrapElaborated
    (c : FormalCircuit (F Interface.circomPrime) ScalarMul.Inputs ScalarMul.Outputs) :
    ElaboratedCircuit (F Interface.circomPrime) Interface.Input Interface.Output (wrapMain c) := by
  elaborate_circuit_naive

noncomputable def main : Var Interface.Input (F Interface.circomPrime) →
    Circuit (F Interface.circomPrime) (Var Interface.Output (F Interface.circomPrime)) :=
  wrapMain Radix16LazyScalarMul.circuit
noncomputable instance elaborated :
    ElaboratedCircuit (F Interface.circomPrime) Interface.Input Interface.Output main :=
  wrapElaborated Radix16LazyScalarMul.circuit

private theorem interfaceSpec_of_scalarSpec
    {input : Interface.Input (F Interface.circomPrime)}
    {x y : Vector (F Interface.circomPrime) Interface.coordBytes}
    {isInf : F Interface.circomPrime}
    (hvalid : ScalarMul.Outputs.Valid { x := x, y := y, isInf := isInf })
    (hspec : Specs.Secp256k1ScalarMul.Spec (input.bits.map ZMod.val)
      { x := Interface.decodeCoord input.px, y := Interface.decodeCoord input.py }
      (ScalarMul.decodeOutput { x := x, y := y, isInf := isInf }))
    {data : ProverData (F Interface.circomPrime)} :
    Interface.Spec input { x := x, y := y, isInf := isInf } data := by
  unfold Interface.Spec
  refine ⟨MainTheorems.outputValid_of_valid hvalid, ?_⟩
  rw [show Interface.decodeOutput { x := x, y := y, isInf := isInf } =
      ScalarMul.decodeOutput { x := x, y := y, isInf := isInf } from by
    simpa only using MainTheorems.decodeOutput_eq
      ({ x := x, y := y, isInf := isInf } :
        ScalarMul.Outputs (F Interface.circomPrime))]
  exact hspec

private theorem main_output_eq
    (input : Var Interface.Input (F Interface.circomPrime)) (n : ℕ) :
    elaborated.output input n =
      ({
        x := (Radix16LazyScalarMul.circuit.output
          { bits := input.bits, px := MainTheorems.packCoordE input.px,
            py := MainTheorems.packCoordE input.py } n).x
        y := (Radix16LazyScalarMul.circuit.output
          { bits := input.bits, px := MainTheorems.packCoordE input.px,
            py := MainTheorems.packCoordE input.py } n).y
        isInf := (Radix16LazyScalarMul.circuit.output
          { bits := input.bits, px := MainTheorems.packCoordE input.px,
            py := MainTheorems.packCoordE input.py } n).isInf
      } : Var Interface.Output (F Interface.circomPrime)) := by
  rw [← elaborated.output_eq]
  unfold main wrapMain
  rw [Circuit.bind_output_eq, Circuit.pure_output_eq]
  rfl

private lemma eval_rewrap (env : Environment (F Interface.circomPrime))
    (out : Var ScalarMul.Outputs (F Interface.circomPrime)) :
    ProvableStruct.eval env ({ x := out.x, y := out.y, isInf := out.isInf } :
      Var Interface.Output (F Interface.circomPrime)) =
      { x := (ProvableStruct.eval env out).x, y := (ProvableStruct.eval env out).y,
        isInf := (ProvableStruct.eval env out).isInf } := by
  cases out
  simp only [circuit_norm]

set_option maxHeartbeats 200000 in
theorem soundness :
    GeneralFormalCircuit.Soundness (F Interface.circomPrime) main
      Interface.Assumptions Interface.Spec := by
  circuit_proof_start
  obtain ⟨h_bits_eq, h_px_eq, h_py_eq⟩ := h_input
  obtain ⟨h_bits, h_px_bytes, h_py_bytes, h_px_lt, h_py_lt, h_curve⟩ := h_assumptions
  simp only [wrapMain, circuit_norm] at h_holds ⊢
  rw [lazy_assumptions,
    lazy_spec,
    show packCoord = MainTheorems.packCoordE from rfl,
    MainTheorems.eval_packCoordE, MainTheorems.eval_packCoordE,
    h_bits_eq, h_px_eq, h_py_eq] at h_holds
  simp only [ScalarMul.Assumptions, ScalarMul.Spec] at h_holds
  obtain ⟨h_valid, h_spec⟩ := h_holds
    ⟨fun i => MainTheorems.isBool_of_val_lt_two (h_bits i),
     MainTheorems.pack_valid input_px h_px_bytes h_px_lt,
     MainTheorems.pack_valid input_py h_py_bytes h_py_lt,
     by rw [MainTheorems.decodeFe_pack input_px h_px_bytes,
            MainTheorems.decodeFe_pack input_py h_py_bytes]
        exact h_curve⟩
  refine ⟨?_, ?_⟩
  · rw [MainTheorems.decodeFe_pack input_px h_px_bytes,
        MainTheorems.decodeFe_pack input_py h_py_bytes] at h_spec
    change Interface.Spec _ (ProvableStruct.eval env (elaborated.output
      { bits := input_var_bits, px := input_var_px, py := input_var_py } i₀)) _
    rw [main_output_eq,eval_rewrap]
    exact interfaceSpec_of_scalarSpec
      (input := { bits := input_bits, px := input_px, py := input_py }) h_valid h_spec
  · exact Or.inl lazy_channels

set_option maxHeartbeats 4000000 in
theorem completeness :
    GeneralFormalCircuit.Completeness (F Interface.circomPrime) main
      Interface.ProverAssumptions Interface.ProverSpec := by
  circuit_proof_start
  obtain ⟨h_bits_eq, h_px_eq, h_py_eq⟩ := h_input
  obtain ⟨h_bits, h_px_bytes, h_py_bytes, h_px_lt, h_py_lt, h_curve⟩ := h_assumptions
  simp only [wrapMain, circuit_norm]
  refine ⟨?_, trivial⟩
  rw [lazy_assumptions,
    show packCoord = MainTheorems.packCoordE from rfl,
    MainTheorems.eval_packCoordE, MainTheorems.eval_packCoordE,
    h_bits_eq, h_px_eq, h_py_eq]
  refine ⟨fun i => MainTheorems.isBool_of_val_lt_two (h_bits i),
    MainTheorems.pack_valid input_px h_px_bytes h_px_lt,
    MainTheorems.pack_valid input_py h_py_bytes h_py_lt, ?_⟩
  rw [MainTheorems.decodeFe_pack input_px h_px_bytes,
      MainTheorems.decodeFe_pack input_py h_py_bytes]
  exact h_curve


section Cost

open Challenge.CostR1CS
open Solution.Secp256k1ScalarMul.Cost

attribute [local irreducible] isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS

private theorem input_elements (v : Var Interface.Input (F Interface.circomPrime)) :
    toElements (M := Interface.Input) v = v.bits ++ (v.px ++ v.py) := by
  cases v
  apply Vector.toList_inj.1
  simp only [explicit_provable_type,toElements,ProvableStruct.componentsToElements,
    toComponents,components,Vector.toList_cast,Vector.toList_append,
    Vector.toList_empty,List.append_nil,List.append_assoc]

private theorem output_elements (v : Var Interface.Output (F Interface.circomPrime)) :
    toElements (M := Interface.Output) v = v.x ++ (v.y ++ #v[v.isInf]) := by
  cases v
  apply Vector.toList_inj.1
  simp only [explicit_provable_type,toElements,ProvableStruct.componentsToElements,
    toComponents,components,Vector.toList_cast,Vector.toList_append,
    Vector.toList_empty,List.append_nil,List.append_assoc]

private theorem affineInput_components (input : Var Interface.Input (F Interface.circomPrime))
    (hinput : AffineProvable input) :
    AffineW input.bits ∧ AffineW input.px ∧ AffineW input.py := by
  change AffineW (toElements (M := Interface.Input) input) at hinput
  rw [input_elements] at hinput
  exact ⟨AffineW.left_of_append hinput,AffineW.left_of_append (AffineW.right_of_append hinput),
    AffineW.right_of_append (AffineW.right_of_append hinput)⟩

private theorem affine_append {m n : ℕ}
    {a : Vector (Expression (F Interface.circomPrime)) m}
    {b : Vector (Expression (F Interface.circomPrime)) n}
    (ha : AffineW a) (hb : AffineW b) : AffineW (a ++ b) := by
  intro i hi
  rw [Vector.getElem_append]
  split
  · exact ha _ _
  · exact hb _ _

private theorem affineProvable_interfaceOutput {v : Var Interface.Output (F Interface.circomPrime)}
    (hx : AffineW v.x) (hy : AffineW v.y) (hi : Affine v.isInf) :
    AffineProvable v := by
  change AffineW (toElements (M := Interface.Output) v)
  rw [output_elements]
  apply affine_append hx (affine_append hy ?_)
  intro i h
  have : i = 0 := by omega
  subst i
  change Affine v.isInf
  exact hi

private theorem affineW_packCoord (v : Vector (Expression (F Interface.circomPrime)) Interface.coordBytes)
    (hv : AffineW v) : AffineW (packCoord v) := by
  intro k hk
  unfold packCoord
  rw [Vector.getElem_ofFn]
  refine affine_finFoldl' _ _ Affine.zero fun acc t hacc => ?_
  exact Affine.add hacc (Affine.mul_deg0 (hv _ (by
    simp only [bytesPerLimb, Interface.coordBytes]
    omega)) (degree_const _))

private theorem costIs_main_given (cost : Count)
    (hc : ∀ i : Var ScalarMul.Inputs (F Interface.circomPrime), CostIs (subcircuit Radix16LazyScalarMul.circuit i) cost)
    (input : Var Interface.Input (F Interface.circomPrime)) : CostIs (main input) cost := by
  have h := CostIs.bind (hc {bits:=input.bits,px:=packCoord input.px,py:=packCoord input.py})
    (fun out => CostIs.pure ({x:=out.x,y:=out.y,isInf:=out.isInf} : Var Interface.Output (F Interface.circomPrime)))
  simpa only [Count.add_zero,main,wrapMain] using h

theorem mainCost_given (cost : Count)
    (hc : ∀ i : Var ScalarMul.Inputs (F Interface.circomPrime), CostIs (subcircuit Radix16LazyScalarMul.circuit i) cost) :
    Challenge.CostR1CS.circuitCost main cost := costIs_main_given cost hc

private theorem isR1CS_main_param_given
    (hs : ∀ i : Var ScalarMul.Inputs (F Interface.circomPrime),
      AffineW i.bits → AffineW i.px → AffineW i.py → IsR1CSCirc (subcircuit Radix16LazyScalarMul.circuit i))
    (input : Var Interface.Input (F Interface.circomPrime))
    (hbits : AffineW input.bits) (hpx : AffineW input.px) (hpy : AffineW input.py) :
    IsR1CSCirc (main input) := by
  unfold main wrapMain
  refine IsR1CSCirc.bind_out (hs _ hbits (affineW_packCoord _ hpx) (affineW_packCoord _ hpy)) fun _ => ?_
  exact IsR1CSCirc.pure _

private theorem affineOutput_rewrap
    (c : Circuit (F Interface.circomPrime)
      (Var ScalarMul.Outputs (F Interface.circomPrime)))
    (h : ∀ n,
      AffineW (c.output n).x ∧
      AffineW (c.output n).y ∧
      Affine (c.output n).isInf) :
    AffineOutput (do
      let out ← c
      return ({ x := out.x, y := out.y, isInf := out.isInf } :
        Var Interface.Output (F Interface.circomPrime))) := by
  intro n
  rw [Circuit.bind_output_eq, Circuit.pure_output_eq]
  have hn := h n
  exact affineProvable_interfaceOutput hn.1 hn.2.1 hn.2.2

private theorem affineOutput_main_given
    (ho : ∀ (i : Var ScalarMul.Inputs (F Interface.circomPrime)) n,
      AffineW ((subcircuit Radix16LazyScalarMul.circuit i).output n).x ∧
      AffineW ((subcircuit Radix16LazyScalarMul.circuit i).output n).y ∧
      Affine ((subcircuit Radix16LazyScalarMul.circuit i).output n).isInf)
    (input : Var Interface.Input (F Interface.circomPrime)) : AffineOutput (main input) := by
  unfold main wrapMain
  apply affineOutput_rewrap
  exact ho _

theorem isR1CS_given
    (hs : ∀ i : Var ScalarMul.Inputs (F Interface.circomPrime),
      AffineW i.bits → AffineW i.px → AffineW i.py → IsR1CSCirc (subcircuit Radix16LazyScalarMul.circuit i))
    (ho : ∀ (i : Var ScalarMul.Inputs (F Interface.circomPrime)) n,
      AffineW ((subcircuit Radix16LazyScalarMul.circuit i).output n).x ∧
      AffineW ((subcircuit Radix16LazyScalarMul.circuit i).output n).y ∧
      Affine ((subcircuit Radix16LazyScalarMul.circuit i).output n).isInf) :
    Challenge.CostR1CS.isR1CS main :=
  isR1CS_of_IsR1CSCirc
    (fun input hinput => isR1CS_main_param_given hs input (affineInput_components input hinput).1
      (affineInput_components input hinput).2.1 (affineInput_components input hinput).2.2)
    (fun input _ => affineOutput_main_given ho input)

end Cost

section ComputableWitness

open Challenge.Utils.ComputableWitnessLemmas

attribute [local irreducible] main Radix16LazyScalarMul.main

private lemma eval_packCoord_congr
    {e1 e2 : ProverEnvironment (F Interface.circomPrime)}
    (v : Vector (Expression (F Interface.circomPrime)) Interface.coordBytes)
    (h : Vector.map (Expression.eval e1.toEnvironment) v
        = Vector.map (Expression.eval e2.toEnvironment) v) :
    Vector.map (Expression.eval e1.toEnvironment) (packCoord v)
      = Vector.map (Expression.eval e2.toEnvironment) (packCoord v) := by
  rw [show packCoord = MainTheorems.packCoordE from rfl,
    MainTheorems.eval_packCoordE, MainTheorems.eval_packCoordE, h]

theorem computableWitness_given (hcw : Radix16LazyScalarMul.circuit.base.ComputableWitnesses) : ∀ n input,
  ProverEnvironment.OnlyAccessedBelow n
    (fun env : ProverEnvironment (F Interface.circomPrime) => eval env input) →
  Circuit.ComputableWitnesses (main input) n := by
  intro n input hinput env env'
  change (main input).operations n |>.forAllFlat n
    { witness := fun k _ compute => env.AgreesBelow k env' → compute.eval env = compute.eval env' }
  have hstruct :
      Challenge.Utils.ComputableWitnessLemmas.FormalCircuitBase.Operations.StructuralComputableWitnesses
        input env env' n ((main input).operations n) := by
    unfold main wrapMain
    simp only [
      Challenge.Utils.ComputableWitnessLemmas.Circuit.bind_structuralComputableWitnesses_iff,
      Challenge.Utils.ComputableWitnessLemmas.FormalCircuit.subcircuit_structuralComputableWitnesses_iff,
      Challenge.Utils.ComputableWitnessLemmas.Circuit.pure_structuralComputableWitnesses_iff, and_true]
    refine Challenge.Utils.ComputableWitnessLemmas.FormalCircuit.subcircuit_flatStructuralComputableWitnesses
      Radix16LazyScalarMul.circuit input
      { bits := input.bits, px := packCoord input.px, py := packCoord input.py } n ?_
      hcw env env'
    intro e1 e2 h_input_eq
    rcases input with ⟨bits,px,py⟩
    simp only [circuit_norm,Interface.Input.mk.injEq] at h_input_eq
    simp only [circuit_norm,ScalarMul.Inputs.mk.injEq]
    exact ⟨h_input_eq.1,eval_packCoord_congr px h_input_eq.2.1,
      eval_packCoord_congr py h_input_eq.2.2⟩
  have hflat :=
    Challenge.Utils.ComputableWitnessLemmas.FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
      input env env' hstruct
  unfold Challenge.Utils.ComputableWitnessLemmas.FormalCircuitBase.computableWitnessCondition at hflat
  rw [← Operations.forAll_toFlat_iff] at hflat ⊢
  let targetCondition : Condition (F Interface.circomPrime) :=
    { witness := fun k _ compute => env.AgreesBelow k env' → compute.eval env = compute.eval env' }
  apply FlatOperation.forAll_implies (F := F Interface.circomPrime) n ?_ hflat
  have himplies : ∀ (ops : List (FlatOperation (F Interface.circomPrime))) (off : ℕ),
      n ≤ off →
      FlatOperation.forAll off
        (Condition.implies
          (Challenge.Utils.ComputableWitnessLemmas.FormalCircuitBase.computableWitnessCondition
            input env env')
          targetCondition).ignoreSubcircuit
        ops := by
    intro ops off hoff
    induction ops generalizing off with
    | nil => simp [FlatOperation.forAll]
    | cons op ops ih =>
      cases op with
      | witness m compute =>
          simp only [FlatOperation.forAll, Condition.implies, Condition.ignoreSubcircuit]
          constructor
          · intro hparent hagree
            exact hparent hagree
              (hinput env env' (ProverEnvironment.agreesBelow_of_le hagree hoff))
          · exact ih (m + off) (by omega)
      | assert e =>
          simp only [FlatOperation.forAll, Condition.implies, Condition.ignoreSubcircuit]
          exact ⟨by intro _; trivial, ih off hoff⟩
      | lookup l =>
          simp only [FlatOperation.forAll, Condition.implies, Condition.ignoreSubcircuit]
          exact ⟨by intro _; trivial, ih off hoff⟩
      | interact i =>
          simp only [FlatOperation.forAll, Condition.implies, Condition.ignoreSubcircuit]
          exact ⟨by intro _; trivial, ih off hoff⟩
  exact himplies ((main input).operations n).toFlat n (le_refl n)

end ComputableWitness

@[reducible] def allocations : Nat := 78398
@[reducible] def constraints : Nat := 84832

theorem mainCost : Challenge.CostR1CS.circuitCost main ⟨allocations,constraints⟩ :=
  mainCost_given Radix16LazyScalarMul.cost Radix16LazyScalarMul.costIs_sub

theorem isR1CS : Challenge.CostR1CS.isR1CS main :=
  isR1CS_given (fun i hb hx hy => Radix16LazyScalarMul.shape_sub i ⟨hb,hx,hy⟩)
    Radix16LazyScalarMul.affineOut_sub

theorem computableWitness : ∀ n input,
    ProverEnvironment.OnlyAccessedBelow n
      (fun env : ProverEnvironment (F Interface.circomPrime) => eval env input) →
    Circuit.ComputableWitnesses (main input) n :=
  computableWitness_given Radix16LazyScalarMul.computableWitnesses


theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main := by
  intro input
  unfold main wrapMain
  exact Challenge.WitgenIR.UsesIRCirc.bind
    (lazy_usesIR _)
    (fun _ => Challenge.WitgenIR.UsesIRCirc.pure _)

theorem requirementsChannelsLawful : ∀ input offset,
    ((main input).operations offset).RequirementsChannelsLawful
      elaborated.channelsWithGuarantees [] := by
  intro input offset
  simp only [main,wrapMain,circuit_norm,lazy_channels]

end Solution.Secp256k1ScalarMul
