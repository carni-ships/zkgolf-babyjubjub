import Solution.Secp256k1ScalarMul.FastPointTraits
import Solution.Secp256k1ScalarMul.ComplementScalar
import Solution.Secp256k1ScalarMul.ComplementGroupProofs
import Solution.Secp256k1ScalarMul.PointValidCost

/- Source: Solution.Secp256k1ScalarMul.Radix16LazyScalarMulCost -/
section CoalescedSource3


namespace Solution.Secp256k1ScalarMul.Radix16LazyScalarMul
open LazyScalarMul
open Cost Challenge.CostR1CS
open Challenge.Utils.ComputableWitnessLemmas
set_option maxHeartbeats 150000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
attribute [local irreducible] GroupCheck.circuit ScalarCheck.circuit FastPoint.circuit
attribute [local irreducible] CostIs IsR1CSCirc Affine main isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS

def cost : Count := ⟨78390,84824⟩

private theorem costWith (g : FormalAssertion CF GroupCheck.Inputs)
    (hg : ∀ i, CostIs (assertion g i) GroupCheck.cost)
    (i : Var ScalarMul.Inputs CF) : CostIs (mainWith g i) cost := by
  rw [show cost = (⟨9,0⟩ + (FastPoint.pointValidCount + (⟨260,0⟩ +
    (⟨1,0⟩ + (ScalarCheck.cost + (GroupCheck.cost + Count.zero)))))) from rfl]
  unfold mainWith
  refine CostIs.bind (ResultWitnessIR.costIs _) fun Q => ?_
  refine CostIs.bind (FastPoint.costIs_assertion _) fun pv => ?_
  refine CostIs.bind (CoeffWitnessIR.costIs _) fun c => ?_
  refine CostIs.bind (ActiveWitnessIR.costIs _) fun a => ?_
  refine CostIs.bind (CostIs.assertion (by
    simpa only [ScalarCheck.circuit,CostIs] using ScalarCheck.costIs_main ⟨i.bits,c⟩)) fun _ => ?_
  exact CostIs.bind (hg (groupInput i Q c a)) fun _ => CostIs.pure _

theorem costIs_main (i : Var ScalarMul.Inputs CF) : CostIs (main i) cost := by
  unfold main
  exact costWith GroupCheck.circuit (fun i => CostIs.assertion (by
    simpa only [GroupCheck.circuit,CostIs] using GroupCheck.costIs_main i)) i

theorem costIs_sub (i : Var ScalarMul.Inputs CF) : CostIs (subcircuit circuit i) cost :=
  CostIs.subcircuit (by simpa only [circuit,CostIs] using costIs_main i)

structure AffineInput (i : Var ScalarMul.Inputs CF) : Prop where
  bits : AffineW i.bits
  px : AffineW i.px
  py : AffineW i.py

private theorem affine_result (i : Var ScalarMul.Inputs CF) (n : ℕ) :
    AffineFP ((ResultWitnessIR.main i).output n) := by
  simp only [ResultWitnessIR.main,circuit_norm,AffineFP]
  exact ⟨affineW_mapRange_var _,affineW_mapRange_var _,Affine.var _⟩

private theorem affine_coefficients (i : Var (fields 256) CF) (n : ℕ) :
    let c := (CoeffWitnessIR.main i).output n
    (Affine c.u1.sign ∧ AffineW c.u1.bits) ∧
    (Affine c.u2.sign ∧ AffineW c.u2.bits) ∧
    (Affine c.v1.sign ∧ AffineW c.v1.bits) ∧
    (Affine c.v2.sign ∧ AffineW c.v2.bits) := by
  simp only [CoeffWitnessIR.main,circuit_norm]
  exact ⟨⟨Affine.var _,affineW_mapRange_var _⟩,⟨Affine.var _,affineW_mapRange_var _⟩,
    ⟨Affine.var _,affineW_mapRange_var _⟩,⟨Affine.var _,affineW_mapRange_var _⟩⟩

private theorem shapeWith (g : FormalAssertion CF GroupCheck.Inputs)
    (hg : ∀ i, GroupCheck.AffineInput i → IsR1CSCirc (assertion g i))
    (i : Var ScalarMul.Inputs CF) (hi : AffineInput i) : IsR1CSCirc (mainWith g i) := by
  unfold mainWith
  refine IsR1CSCirc.bind_out (ResultWitnessIR.shape _) fun nq => ?_
  have hQ := affine_result i nq
  refine IsR1CSCirc.bind_out (FastPoint.isR1CS_assertion _ hQ.1 hQ.2.1 hQ.2.2) fun np => ?_
  refine IsR1CSCirc.bind_out (CoeffWitnessIR.shape _) fun nc => ?_
  have hc := affine_coefficients i.bits nc
  refine IsR1CSCirc.bind_out (ActiveWitnessIR.shape _) fun na => ?_
  have ha : Affine ((ActiveWitnessIR.main ((CoeffWitnessIR.main i.bits).output nc)).output na) := Affine.var _
  refine IsR1CSCirc.bind (IsR1CSCirc.assertion (by
    simpa only [ScalarCheck.circuit,IsR1CSCirc] using ScalarCheck.shape
      ⟨i.bits,(CoeffWitnessIR.main i.bits).output nc⟩
      ⟨hi.bits,hc.1.1,hc.1.2,hc.2.1.1,hc.2.1.2,hc.2.2.1.1,hc.2.2.1.2,hc.2.2.2.1,hc.2.2.2.2⟩)) fun _ => ?_
  refine IsR1CSCirc.bind (hg _ ?_) fun _ => IsR1CSCirc.pure _
  exact ⟨⟨hi.px,hi.py,Affine.const 0⟩,hQ,ha,hc.1.1,hc.2.1.1,hc.2.2.1.1,hc.2.2.2.1,
    hc.1.2,hc.2.1.2,hc.2.2.1.2,hc.2.2.2.2⟩

theorem shape (i : Var ScalarMul.Inputs CF) (hi : AffineInput i) : IsR1CSCirc (main i) := by
  unfold main
  exact shapeWith GroupCheck.circuit (fun i hi => IsR1CSCirc.assertion (by
    simpa only [GroupCheck.circuit,IsR1CSCirc] using GroupCheck.shape i hi)) i hi

theorem shape_sub (i : Var ScalarMul.Inputs CF) (hi : AffineInput i) :
    IsR1CSCirc (subcircuit circuit i) :=
  IsR1CSCirc.subcircuit (by simpa only [circuit,IsR1CSCirc] using shape i hi)


private theorem affineW_reverse {m : ℕ}
    (v : Var (fields m) CF) (h : AffineW v) : AffineW v.reverse := by
  intro i hi
  rw [Vector.getElem_reverse hi]
  exact h _ (by omega)

theorem affine_output (i : Var ScalarMul.Inputs CF) (n : ℕ) :
    AffineW (circuit.output i n).x ∧ AffineW (circuit.output i n).y ∧
      Affine (circuit.output i n).isInf := by
  change AffineW (elaborated.output i n).x ∧ AffineW (elaborated.output i n).y ∧
    Affine (elaborated.output i n).isInf
  rw [main_output_eq]
  have hQ : AffineFP (qVar i n) := affine_result i n
  have hpv := FastPoint.affineOut_circuit (qVar i n) hQ.1 hQ.2.1
    (n + (ResultWitnessIR.main i).localLength n)
  simpa only [pvVar] using
    And.intro (affineW_reverse _ hpv.1) (And.intro (affineW_reverse _ hpv.2) hQ.2.2)

theorem affineOut_sub (i : Var ScalarMul.Inputs CF) (n : ℕ) :
    AffineW ((subcircuit circuit i).output n).x ∧ AffineW ((subcircuit circuit i).output n).y ∧
      Affine ((subcircuit circuit i).output n).isInf := affine_output i n

lemma eval_varFromOffset_of_agreesBelow
    {A : TypeMap} [ProvableType A] {off k : ℕ}
    {env env' : ProverEnvironment (CF)}
    (h_agree : env.AgreesBelow k env') (hk : off + size A ≤ k) :
    eval env (varFromOffset A off : Var A (CF)) =
      eval env' (varFromOffset A off : Var A (CF)) := by
  rw [CircuitType.eval_expression_prover_to_verifier (M := A),
    CircuitType.eval_expression_prover_to_verifier (M := A), ProvableType.ext_iff]
  intro i hi
  rw [← ProvableType.getElem_eval_toElements
      (varFromOffset A off : Var A (CF)) i hi,
    ← ProvableType.getElem_eval_toElements
      (varFromOffset A off : Var A (CF)) i hi]
  simp only [varFromOffset, ProvableType.toElements_fromElements,
    Vector.getElem_mapRange, Expression.eval]
  exact h_agree (off + i) (by omega)

lemma eval_witnessIR_output_of_agreesBelow
    {A : TypeMap} [ProvableType A]
    (compute : Witgen.WitgenIR CF (size A))
    {off k : ℕ} {env env' : ProverEnvironment CF}
    (h_agree : env.AgreesBelow k env') (hk : off + size A ≤ k) :
    eval env ((_root_.witnessIR A compute).output off) =
      eval env' ((_root_.witnessIR A compute).output off) :=
  eval_varFromOffset_of_agreesBelow h_agree hk

theorem generalSubcircuit_structuralComputableWitnesses_iff
    {Parent Input Output : TypeMap}
    [CircuitType Parent] [ProvableType Input] [ProvableType Output]
    (c : GeneralFormalCircuit CF Input Output)
    (parentInput : Var Parent CF)
    (input : Var Input CF) (n : ℕ)
    (env env' : ProverEnvironment CF) :
    FormalCircuitBase.Operations.StructuralComputableWitnesses
        parentInput env env' n ((subcircuitWithAssertion c input).operations n) ↔
      FormalCircuitBase.FlatOperation.StructuralComputableWitnesses
        parentInput env env' n ((c.toSubcircuit n input).ops.toFlat) := by
  unfold subcircuitWithAssertion
  simp [FormalCircuitBase.Operations.StructuralComputableWitnesses]


private lemma witness_length {A : TypeMap} [ProvableType A]
    (f : Witgen.WitgenIR CF (size A)) (n : ℕ) :
    (_root_.witnessIR A f).localLength n = size A := rfl

private lemma pv_call_length (i : Var FlaggedPoint CF) (n : ℕ) :
    (subcircuitWithAssertion FastPoint.circuit i).localLength n = 679 := by
  simp only [circuit_norm,FormalCircuitBase.localLength,pv_length]
private lemma scalar_call_length (i : Var ScalarCheck.Inputs CF) (n : ℕ) :
    (assertion ScalarCheck.circuit i).localLength n = 163 := by
  simp only [circuit_norm,FormalCircuitBase.localLength,scalar_length]
private lemma field_witness_length (f : Witgen.FExpr CF) (n : ℕ) :
    (witnessField f).localLength n = 1 := rfl
private lemma eval_scalar_input (e : Environment CF)
    (bits : Var (fields Specs.Secp256k1.scalarBits) CF) (c : Var GLV.Coefficients CF) :
    eval e (ScalarCheck.Inputs.mk bits c)=ScalarCheck.Inputs.mk (eval e bits) (eval e c) := by
  simp only [circuit_norm]

theorem computableWitnesses : circuit.ComputableWitnesses := by
  intro n i env env'
  change Operations.forAllFlat n (Challenge.Utils.ComputableWitnessLemmas.FormalCircuitBase.computableWitnessCondition i env env') ((main i).operations n)
  apply FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
  simp only [main,mainWith,ResultWitnessIR.main,CoeffWitnessIR.main,ActiveWitnessIR.main,
    Circuit.bind_structuralComputableWitnesses_iff,
    Circuit.witnessIR_structuralComputableWitnesses_iff,
    Circuit.witnessField_structuralComputableWitnesses_iff,
    FormalAssertion.assertion_structuralComputableWitnesses_iff,
    generalSubcircuit_structuralComputableWitnesses_iff,
    Circuit.pure_structuralComputableWitnesses_iff,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro _ hi
    exact ResultWitnessIR.ir_congr i hi
  · refine GeneralFormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := ScalarMul.Inputs) FastPoint.circuit i _ _ ?_ FastPoint.computableWitnesses env env'
    intro k e e' hk hag _
    exact eval_witnessIR_output_of_agreesBelow _ hag (by simpa only [witness_length] using hk)
  · intro _ hi
    apply CoeffWitnessIR.program_congr
    simpa only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,eval_bits] using congrArg ScalarMul.Inputs.bits hi
  · intro hag _
    apply ActiveWitnessIR.flag_congr
    have hc := eval_witnessIR_output_of_agreesBelow (CoeffWitnessIR.program i.bits)
      (off := n+9+679) hag (by
        simp only [witness_length,pv_call_length,
          show size FlaggedPoint=9 from rfl,show size GLV.Coefficients=260 from rfl]
        omega)
    simpa only [witness_length,pv_call_length,show size FlaggedPoint=9 from rfl] using hc
  · refine FormalAssertion.assertion_flatStructuralComputableWitnesses_of_condition
      (Parent := ScalarMul.Inputs) ScalarCheck.circuit i _ _ ?_ ScalarCheck.computableWitnesses env env'
    intro k e e' hk hag hi
    have hc := eval_witnessIR_output_of_agreesBelow (CoeffWitnessIR.program i.bits)
      (off := n+9+679) hag (by
        simp only [witness_length,pv_call_length,field_witness_length,
          show size FlaggedPoint=9 from rfl,show size GLV.Coefficients=260 from rfl] at hk
        change n+9+679+260≤k
        omega)
    have hb := congrArg (fun x : ScalarMul.Inputs CF => x.bits) hi
    have hb' : eval e.toEnvironment i.bits=eval e'.toEnvironment i.bits := by simpa only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,eval_bits,ProvableType.eval_fields] using hb
    simp only [witness_length,pv_call_length,show size FlaggedPoint=9 from rfl]
    rw [CircuitType.eval_expression_prover_to_verifier,
      CircuitType.eval_expression_prover_to_verifier,eval_scalar_input,eval_scalar_input]
    simpa only [CircuitType.eval_expression_prover_to_verifier] using
      congrArg₂ ScalarCheck.Inputs.mk hb' hc
  · refine FormalAssertion.assertion_flatStructuralComputableWitnesses_of_condition
      (Parent := ScalarMul.Inputs) GroupCheck.circuit i _ _ ?_ GroupCheck.computableWitnesses env env'
    intro k e e' hk hag hi
    have hk' : n+9+679+260+1+163≤k := by
      simpa only [witness_length,pv_call_length,scalar_call_length,field_witness_length,
        show size FlaggedPoint=9 from rfl,show size GLV.Coefficients=260 from rfl] using hk
    have hQ := eval_witnessIR_output_of_agreesBelow (ResultWitnessIR.ir i)
      (off := n) hag (by change n+9≤k; omega)
    have hc := eval_witnessIR_output_of_agreesBelow (CoeffWitnessIR.program i.bits)
      (off := n+9+679) hag (by change n+9+679+260≤k; omega)
    have ha : Expression.eval e.toEnvironment ((ActiveWitnessIR.main (varFromOffset GLV.Coefficients (n+9+679))).output (n+9+679+260)) =
        Expression.eval e'.toEnvironment ((ActiveWitnessIR.main (varFromOffset GLV.Coefficients (n+9+679))).output (n+9+679+260)) := by
      simp only [ActiveWitnessIR.main,circuit_norm,Expression.eval]
      exact hag _ (by omega)
    simp only [witness_length,pv_call_length,show size FlaggedPoint=9 from rfl,
      show size GLV.Coefficients=260 from rfl]
    simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval,eval_groupInput]
    simp only [CircuitType.eval_expression_prover_to_verifier,ProvableStruct.eval_eq_eval] at hi hQ hc
    rw [hi,hQ,hc]
    congr 1
    simpa only [ActiveWitnessIR.main,circuit_norm] using ha

end Solution.Secp256k1ScalarMul.Radix16LazyScalarMul

end CoalescedSource3
