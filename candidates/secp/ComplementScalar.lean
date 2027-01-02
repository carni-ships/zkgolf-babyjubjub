import Solution.Secp256k1ScalarMul.FastPointTraits
import Solution.Secp256k1ScalarMul.ComplementGroup
import Solution.Secp256k1ScalarMul.ScalarWitnessCompat

/- Source: Solution.Secp256k1ScalarMul.Radix16LazyScalarMul -/
section CoalescedSource1


namespace Solution.Secp256k1ScalarMul.Radix16LazyScalarMul
open LazyScalarMul
set_option maxHeartbeats 150000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false


/-- Discharges the sole new INTERNAL premise without strengthening public inputs. -/
lemma fast_group_assumptions {i : ScalarMul.Inputs CF} {Q : FlaggedPoint CF}
    {c : GLV.Coefficients CF} {a : CF}
    (hi : ScalarMul.Assumptions i) (hQ : PointValid.Spec Q)
    (hc : ScalarCheck.Spec ⟨i.bits,c⟩) : GroupCheck.FastAssumptions (groupInput i Q c a) :=
  ⟨group_assumptions hi hQ hc,rfl⟩

lemma scalar_assumptions : ScalarCheck.circuit.Assumptions = ScalarCheck.Assumptions := rfl
lemma scalar_spec : ScalarCheck.circuit.Spec = ScalarCheck.Spec := rfl
lemma group_assumption_eq : GroupCheck.circuit.Assumptions = GroupCheck.FastAssumptions := rfl
lemma group_spec : GroupCheck.circuit.Spec = GroupCheck.Spec := rfl
lemma pv_assumption_eq : FastPoint.circuit.Assumptions = PointValid.Assumptions := rfl
lemma pv_spec : FastPoint.circuit.Spec = PointValid.OutputSpec := rfl
lemma pv_proverAssumptions : FastPoint.circuit.ProverAssumptions = PointValid.ProverAssumptions := rfl
lemma pv_proverSpec : FastPoint.circuit.ProverSpec = PointValid.ProverSpec := rfl
lemma pv_length (i : Var FlaggedPoint CF) : FastPoint.circuit.elaborated.localLength i=679 := rfl
lemma scalar_length (i : Var ScalarCheck.Inputs CF) : ScalarCheck.circuit.elaborated.localLength i=163 := rfl
lemma group_length (i : Var GroupCheck.Inputs CF) : GroupCheck.circuit.elaborated.localLength i=77278 := rfl
attribute [local irreducible] GroupCheck.circuit ScalarCheck.circuit FastPoint.circuit ActiveWitnessIR.flag
attribute [local circuit_norm ↓ high] ActiveWitnessIR.flag_eval

noncomputable def mainWith (g : FormalAssertion CF GroupCheck.Inputs) (i : Var ScalarMul.Inputs CF) : Circuit CF (Var ScalarMul.Outputs CF) := do
  let Q ← ResultWitnessIR.main i
  let pv ← FastPoint.circuit Q
  let c ← CoeffWitnessIR.main i.bits
  let a ← ActiveWitnessIR.main c
  assertion ScalarCheck.circuit ⟨i.bits,c⟩
  assertion g (groupInput i Q c a)
  return ⟨pv.x.reverse,pv.y.reverse,Q.isInf⟩

private noncomputable def elaboratedWith (g : FormalAssertion CF GroupCheck.Inputs)
    (hg : ∀ i, g.elaborated.localLength i=77278) :
    ElaboratedCircuit CF ScalarMul.Inputs ScalarMul.Outputs (mainWith g) := by
  refine ExplicitCircuits.toElaborated _ ?explicit ?elaborated
  · unfold mainWith ResultWitnessIR.main CoeffWitnessIR.main ActiveWitnessIR.main
    infer_explicit_circuits
  · constructor
    · dsimp only [autoParam]
      intro i n m
      change size FlaggedPoint + (FastPoint.circuit.elaborated.localLength _ +
        (size GLV.Coefficients + (1 + (ScalarCheck.circuit.elaborated.localLength _ +
          (g.elaborated.localLength _ + 0))))) =
        size FlaggedPoint + (FastPoint.circuit.elaborated.localLength _ +
        (size GLV.Coefficients + (1 + (ScalarCheck.circuit.elaborated.localLength _ +
          (g.elaborated.localLength _ + 0)))))
      simp only [pv_length,scalar_length,hg]
    · dsimp only [autoParam]; intros; rfl

noncomputable def main := mainWith GroupCheck.circuit
noncomputable instance elaborated : ElaboratedCircuit CF ScalarMul.Inputs ScalarMul.Outputs main :=
  elaboratedWith GroupCheck.circuit group_length

def qVar (i : Var ScalarMul.Inputs CF) (n : ℕ) :=
  (ResultWitnessIR.main i).output n

def pvVar (i : Var ScalarMul.Inputs CF) (n : ℕ) :=
  FastPoint.circuit.output (qVar i n)
    (n + (ResultWitnessIR.main i).localLength n)

lemma main_output_eq (i : Var ScalarMul.Inputs CF) (n : ℕ) :
    elaborated.output i n = ⟨(pvVar i n).x.reverse,(pvVar i n).y.reverse,(qVar i n).isInf⟩ := by
  rw [←elaborated.output_eq]
  simp only [main,mainWith,Circuit.bind_output_eq,Circuit.pure_output_eq,
    qVar,pvVar,ResultWitnessIR.main,CoeffWitnessIR.main,ActiveWitnessIR.main,circuit_norm]

abbrev Assumptions := ScalarMul.Assumptions
abbrev Spec := ScalarMul.Spec

lemma eval_bits (env : Environment CF) (i : Var ScalarMul.Inputs CF) :
    (ProvableStruct.eval env i).bits = i.bits.map (Expression.eval env) := by
  cases i
  simp only [circuit_norm]

lemma eval_groupInput (e : Environment CF) (i : Var ScalarMul.Inputs CF)
    (Q : Var FlaggedPoint CF) (c : Var GLV.Coefficients CF) (a : Expression CF) :
    ProvableStruct.eval e (groupInput i Q c a)=groupInput (eval e i) (eval e Q) (eval e c) (eval e a) := by
  cases i; cases Q
  rcases c with ⟨⟨s1,b1⟩,⟨s2,b2⟩,⟨s3,b3⟩,⟨s4,b4⟩⟩
  simp only [groupInput,circuit_norm]

private lemma eval_pv_x (e : Environment CF) (v : Var PointValid.Outputs CF) :
    (ProvableStruct.eval e v).x = v.x.map (Expression.eval e) := by
  cases v
  simp only [circuit_norm]
private lemma eval_pv_y (e : Environment CF) (v : Var PointValid.Outputs CF) :
    (ProvableStruct.eval e v).y = v.y.map (Expression.eval e) := by
  cases v
  simp only [circuit_norm]

attribute [local irreducible] Vector.mapRange
theorem soundness : Soundness CF main Assumptions Spec := by
  circuit_proof_start_core
  subst h_input
  rcases input_var with ⟨bits,px,py⟩
  let input_var : Var ScalarMul.Inputs CF := ⟨bits,px,py⟩
  rw [main_output_eq]
  simp only [circuit_norm] at h_assumptions
  simp only [main,mainWith,ResultWitnessIR.main,CoeffWitnessIR.main,ActiveWitnessIR.main,groupInput,circuit_norm,scalar_assumptions,scalar_spec,group_assumption_eq,group_spec,
    pv_assumption_eq,pv_spec,PointValid.Assumptions] at h_holds
  obtain ⟨hpv,hc,hg⟩ := h_holds
  have hc' := hc h_assumptions.1
  have hgAss (a : CF) := fast_group_assumptions (a := a) h_assumptions hpv.1 hc'
  have hg' := hg (by simpa only [eval_groupInput,groupInput,circuit_norm] using hgAss _)
  constructor
  · have he := point_of_checks h_assumptions hpv.1 hc'
      (by simpa only [eval_groupInput,groupInput,circuit_norm] using hg')
    have ho := canonical_output hpv he
    simpa only [qVar,pvVar,ResultWitnessIR.main,circuit_norm,Vector.map_reverse,eval_pv_x,eval_pv_y] using ho
  · simp only [main,mainWith,ResultWitnessIR.main,CoeffWitnessIR.main,ActiveWitnessIR.main,
      circuit_norm,scalar_assumptions,group_assumption_eq,pv_assumption_eq,PointValid.Assumptions]
    exact ⟨Or.inr h_assumptions.1,Or.inr (by
      simpa only [eval_groupInput,groupInput,circuit_norm] using hgAss _)⟩

lemma honest_checks (i : ScalarMul.Inputs CF) (hi : Assumptions i) :
    PointValid.Spec (GLVScalarMul.encodePoint (GLVScalarMul.trueResult i)) ∧
    (ScalarCheck.Assumptions ⟨i.bits,coefficientValue i⟩ ∧
      ScalarCheck.Spec ⟨i.bits,coefficientValue i⟩) ∧
    GroupCheck.FastAssumptions (groupInput i (GLVScalarMul.encodePoint (GLVScalarMul.trueResult i))
      (coefficientValue i) (activeValue i)) ∧
    GroupCheck.Spec (groupInput i (GLVScalarMul.encodePoint (GLVScalarMul.trueResult i))
      (coefficientValue i) (activeValue i)) :=
  ⟨honest_point i hi,⟨hi.1,ScalarCheck.selected_spec i⟩,
    fast_group_assumptions hi (honest_point i hi) (ScalarCheck.selected_spec i),selected_group i hi⟩

theorem completeness : Completeness CF main Assumptions := by
  circuit_proof_start_core
  subst h_input
  rcases input_var with ⟨bits,px,py⟩
  let input_var : Var ScalarMul.Inputs CF := ⟨bits,px,py⟩
  simp only [circuit_norm] at h_assumptions
  have hresult := ResultJacobian.value_correct h_assumptions
  have hcoeff := ScalarWitnessCompat.coefficient_value input_var env (by
    simpa only [input_var,circuit_norm] using h_assumptions)
  simp only [main,mainWith,ResultWitnessIR.main,CoeffWitnessIR.main,ActiveWitnessIR.main,
    groupInput,circuit_norm,scalar_assumptions,scalar_spec,group_assumption_eq,group_spec,
    pv_assumption_eq,pv_spec,pv_proverAssumptions,pv_proverSpec,
    PointValid.Assumptions,PointValid.ProverAssumptions,PointValid.ProverSpec] at h_env ⊢
  obtain ⟨hQ,_,hc,ha⟩ := h_env
  simp only [circuit_norm] at hcoeff
  rw [hresult] at hQ
  rw [hcoeff] at hc
  rw [hc,ScalarWitnessCompat.active_value] at ha
  rw [hQ,hc,ha]
  simpa only [input_var,groupInput,circuit_norm] using honest_checks (eval env input_var) (by
    simpa only [input_var,circuit_norm] using h_assumptions)

noncomputable def circuit : FormalCircuit CF ScalarMul.Inputs ScalarMul.Outputs where
  main; elaborated; Assumptions; Spec; soundness; completeness

end Solution.Secp256k1ScalarMul.Radix16LazyScalarMul

end CoalescedSource1

