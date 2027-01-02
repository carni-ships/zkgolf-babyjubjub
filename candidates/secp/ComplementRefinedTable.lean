import Solution.Secp256k1ScalarMul.TableFreeTable
import Solution.Secp256k1ScalarMul.ComplementPackBridges

section
namespace Solution.Secp256k1ScalarMul.Lazy.TableFreeTable
open GLVBuildTable Cost Challenge.CostR1CS Challenge.WitgenIR
open Challenge.Utils.ComputableWitnessLemmas
set_option autoImplicit false
set_option maxRecDepth 20000

lemma prepare_call_length (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) :
    (subcircuit preparedCircuit i).localLength n=830 := prepare_length i
lemma prepare_cost (i : Var GLVBuildTable.Inputs (F circomPrime)) :
    CostIs (subcircuit preparedCircuit i) ⟨830,838⟩ := FastOddTable.Prepare.costIs_sub i
lemma prepare_shape (i : Var GLVBuildTable.Inputs (F circomPrime)) (hi : OddTable.AffineInput i) :
    IsR1CSCirc (subcircuit preparedCircuit i) := FastOddTable.Prepare.shape_call i hi
lemma prepare_affine (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) (hi : OddTable.AffineInput i) :
    OddTable.AffineBases ((subcircuit preparedCircuit i).output n) := FastOddTable.Prepare.affine_call_output i n hi
lemma prepare_ir (i : Var GLVBuildTable.Inputs (F circomPrime)) :
    UsesIRCirc (subcircuit preparedCircuit i) := UsesIRCirc.subcircuit (FastOddTable.Prepare.usesIR i)
lemma prepare_computable : preparedCircuit.base.ComputableWitnesses := FastOddTable.Prepare.computableWitnesses
lemma prepare_stable (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) {k : ℕ}
    {e e' : ProverEnvironment (F circomPrime)} (hi : eval e i=eval e' i)
    (hag : e.AgreesBelow k e') (hk : n+830≤k) :
    eval e ((subcircuit preparedCircuit i).output n)=eval e' ((subcircuit preparedCircuit i).output n) :=
  FastOddTable.Prepare.output_stable i n hi hag hk

private lemma prep_call_length (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) :
    (subcircuit PrepNeg.circuit i).localLength n=830 := rfl
private lemma prep_out (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) : (subcircuit PrepNeg.circuit i).output n = ⟨basesAt i n, negPyAt i n, negQyAt i n⟩ := rfl
private lemma prep_ir (i : Var GLVBuildTable.Inputs (F circomPrime)) :
    UsesIRCirc (subcircuit PrepNeg.circuit i) := UsesIRCirc.subcircuit (PrepNeg.usesIR i)
private lemma negP_affine (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) (hi : OddTable.AffineInput i) :
    AffineW (negPyAt i n) := NegYAffine.CostCert.affineW_sub i.P (n+682) hi.P
private lemma negQ_affine (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) (hi : OddTable.AffineInput i) :
    AffineW (negQyAt i n) := NegYAffine.CostCert.affineW_sub i.Q (n+750) hi.Q
private lemma qNegY_affine (qy negQy r2y : Var Emu (F circomPrime))
    (hq : AffineW qy) (hn : AffineW negQy) (hr : AffineW r2y) :
    AffineW (qNegYExpr qy negQy r2y) := by
  intro j hj
  change Affine ((Vector.ofFn (fun k : Fin numLimbs => qy[k.val]'k.isLt + negQy[k.val]'k.isLt - r2y[k.val]'k.isLt))[j]'hj)
  rw [Vector.getElem_ofFn]
  exact ((hq j hj).add (hn j hj)).sub (hr j hj)
private lemma qNegY_stable (qy negQy r2y : Var Emu (F circomPrime)) {e e' : ProverEnvironment (F circomPrime)}
    (hq : eval e qy=eval e' qy) (hn : eval e negQy=eval e' negQy) (hr : eval e r2y=eval e' r2y) :
    eval e (qNegYExpr qy negQy r2y)=eval e' (qNegYExpr qy negQy r2y) := by
  apply Vector.ext; intro j hj
  have h1 := congrArg (fun v : Emu (F circomPrime) => v[j]'hj) hq
  have h2 := congrArg (fun v : Emu (F circomPrime) => v[j]'hj) hn
  have h3 := congrArg (fun v : Emu (F circomPrime) => v[j]'hj) hr
  simp only [qNegYExpr, circuit_norm, Vector.getElem_map, Vector.getElem_ofFn] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

private lemma pattern_main (i : Var TableFreePattern.Inp (F circomPrime)) :
    TableFreePattern.circuit.main i = TableFreePattern.main i := rfl

private lemma formal_output {I O : TypeMap} [ProvableType I] [ProvableType O]
    (c : FormalCircuit (F circomPrime) I O) (i : Var I (F circomPrime)) (n : ℕ) :
    c.output i n = (c.main i).output n := (c.elaborated.output_eq i n).symm

attribute [local irreducible] PrepNeg.circuit preparedCircuit TableFreePattern.circuit
  isR1CSRow r1csProducts operationsIsR1CS flatOperationsIsR1CS

def cost : Count := ⟨11165,11247⟩
theorem costIs_main (i : Var GLVBuildTable.Inputs (F circomPrime)) : CostIs (main i) cost := by
  rw [show cost=⟨830,838⟩+(⟨10335,10409⟩+Count.zero) by decide]
  unfold main
  exact CostIs.bind (PrepNeg.costIs_sub _) fun _ =>
    CostIs.bind (TableFreePattern.cost_call _) fun _ => CostIs.pure _
theorem costIs_sub (i : Var GLVBuildTable.Inputs (F circomPrime)) :
    CostIs (subcircuit circuit i) cost := CostIs.subcircuit (costIs_main i)

theorem shape (i : Var GLVBuildTable.Inputs (F circomPrime)) (hi : OddTable.AffineInput i) :
    IsR1CSCirc (main i) := by
  unfold main
  refine IsR1CSCirc.bind_out (PrepNeg.shape_call _ hi) fun nb => ?_
  have hb : OddTable.AffineBases (basesAt i nb) := prepare_affine i nb hi
  have hpy : AffineW (negPyAt i nb) := negP_affine i nb hi
  have hqy : AffineW (qNegYExpr i.Q.y (negQyAt i nb) (basesAt i nb).r2.y) :=
    qNegY_affine _ _ _ hi.Q.2.1 (negQ_affine i nb hi) hb.r2.2.1
  rw [prep_out]
  refine IsR1CSCirc.bind (TableFreePattern.shape_call _ ⟨hi, hb⟩ hpy hqy) fun _ => ?_
  exact IsR1CSCirc.pure _
lemma shape_call (i : Var GLVBuildTable.Inputs (F circomPrime)) (hi : OddTable.AffineInput i) :
    IsR1CSCirc (subcircuit circuit i) := IsR1CSCirc.subcircuit (shape i hi)

theorem usesIR (i : Var GLVBuildTable.Inputs (F circomPrime)) : UsesIRCirc (main i) := by
  unfold main
  refine UsesIRCirc.bind (prep_ir _) fun _ => ?_
  exact UsesIRCirc.bind (TableFreePattern.usesIR_call _) fun _ => UsesIRCirc.pure _

lemma pattern_input_stable (i : Var GLVBuildTable.Inputs (F circomPrime)) (b : Var Bases (F circomPrime))
    (py qy : Var Emu (F circomPrime))
    {e e' : ProverEnvironment (F circomPrime)} (hi : eval e i=eval e' i) (hb : eval e b=eval e' b)
    (hpy : eval e py=eval e' py) (hqy : eval e qy=eval e' qy) :
    eval e (TableFreePattern.Inp.mk ⟨i,b⟩ py qy)=eval e' (TableFreePattern.Inp.mk ⟨i,b⟩ py qy) := by
  cases i; cases b
  simpa only [circuit_norm,TableFreePattern.Inp.mk.injEq,EndoPattern.Inputs.mk.injEq] using
    And.intro (And.intro hi hb) (And.intro hpy hqy)

theorem computableWitnesses : circuit.base.ComputableWitnesses := by
  intro n input env env'
  change Operations.forAllFlat n (FormalCircuitBase.computableWitnessCondition input env env') ((main input).operations n)
  apply FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
  simp only [main,Circuit.bind_structuralComputableWitnesses_iff,
    FormalCircuit.subcircuit_structuralComputableWitnesses_iff,
    Circuit.pure_structuralComputableWitnesses_iff,prep_call_length,and_true]
  constructor
  · exact FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := GLVBuildTable.Inputs) PrepNeg.circuit input input n
      (fun _ _ _ _ _ hi => hi) PrepNeg.computableWitnesses env env'
  · refine FormalCircuit.subcircuit_flatStructuralComputableWitnesses_of_condition
      (Parent := GLVBuildTable.Inputs) TableFreePattern.circuit input _ _ ?_
      TableFreePattern.computableWitnesses env env'
    intro k e e' hk hag hi
    have hb : eval e (basesAt input n) = eval e' (basesAt input n) := prepare_stable input n hi hag hk
    have hP : eval e input.P = eval e' input.P := by
      rcases input with ⟨p,_,_,_,_,_⟩; simpa only [circuit_norm] using congrArg GLVBuildTable.Inputs.P hi
    have hQ : eval e input.Q = eval e' input.Q := by
      rcases input with ⟨_,q,_,_,_,_⟩; simpa only [circuit_norm] using congrArg GLVBuildTable.Inputs.Q hi
    have hpy : eval e (negPyAt input n) = eval e' (negPyAt input n) :=
      PatTable.Assemble.neg_stable input.P (n+682) hP hag (by omega)
    have hnq : eval e (negQyAt input n) = eval e' (negQyAt input n) :=
      PatTable.Assemble.neg_stable input.Q (n+750) hQ hag (by omega)
    have hqy0 : eval e input.Q.y = eval e' input.Q.y := by
      rcases input with ⟨_,⟨qx,qy,qf⟩,_,_,_,_⟩
      simpa only [circuit_norm] using congrArg (fun p : FlaggedPoint (F circomPrime) => p.y) hQ
    have hr2y : eval e (basesAt input n).r2.y = eval e' (basesAt input n).r2.y := by
      have h0 := congrArg (fun p : FlaggedPoint (F circomPrime) => p.y) (congrArg Bases.r2 hb)
      have he1 : ∀ (env : Environment (F circomPrime)) (b : Var Bases (F circomPrime)),
          (ProvableStruct.eval env b).r2.y = b.r2.y.map (Expression.eval env) := by
        intro env b; rcases b with ⟨_,_,⟨_,_,_⟩,_⟩; simp only [circuit_norm]
      simpa only [he1, circuit_norm] using h0
    rw [prep_out]
    exact pattern_input_stable input _ _ _ hi hb hpy (qNegY_stable _ _ _ hqy0 hnq hr2y)

lemma localLength (i : Var GLVBuildTable.Inputs (F circomPrime)) : circuit.localLength i=11165 := rfl
lemma output_raw (i : Var GLVBuildTable.Inputs (F circomPrime)) (n : ℕ) :
    circuit.output i n=⟨Pack.pack ((TableFreePattern.main ⟨⟨i,basesAt i n⟩, negPyAt i n, qNegYExpr i.Q.y (negQyAt i n) (basesAt i n).r2.y⟩).output (n+830)).raw,
      ⟨((TableFreePattern.main ⟨⟨i,basesAt i n⟩, negPyAt i n, qNegYExpr i.Q.y (negQyAt i n) (basesAt i n).r2.y⟩).output (n+830)).lows⟩⟩ := by
  change (⟨Pack.pack (TableFreePattern.circuit.output ⟨⟨i,basesAt i n⟩, negPyAt i n, qNegYExpr i.Q.y (negQyAt i n) (basesAt i n).r2.y⟩ (n+830)).raw,
    ⟨(TableFreePattern.circuit.output ⟨⟨i,basesAt i n⟩, negPyAt i n, qNegYExpr i.Q.y (negQyAt i n) (basesAt i n).r2.y⟩ (n+830)).lows⟩⟩ : Var Out (F circomPrime)) = _
  rw [formal_output, pattern_main]

end Solution.Secp256k1ScalarMul.Lazy.TableFreeTable
end

section
namespace Solution.Secp256k1ScalarMul.Lazy.RefinedOddTable
open GLVBuildTable Cost Challenge.CostR1CS
set_option autoImplicit false
set_option maxRecDepth 20000

abbrev Assumptions := TableFreeTable.Assumptions
abbrev Spec := TableFreeTable.Spec
noncomputable def circuit := TableFreeTable.circuit
lemma output_identity : circuit.output=TableFreeTable.circuit.output := rfl
lemma localLength (i : Var GLVBuildTable.Inputs (F circomPrime)) : circuit.localLength i=11165 :=
  TableFreeTable.localLength i

theorem costIs_sub (i : Var GLVBuildTable.Inputs (F circomPrime)) :
    CostIs (subcircuit circuit i) TableFreeTable.cost := TableFreeTable.costIs_sub i
lemma shape_call (i : Var GLVBuildTable.Inputs (F circomPrime)) (hi : OddTable.AffineInput i) :
    IsR1CSCirc (subcircuit circuit i) := TableFreeTable.shape_call i hi
theorem computableWitnesses : circuit.base.ComputableWitnesses := TableFreeTable.computableWitnesses

end Solution.Secp256k1ScalarMul.Lazy.RefinedOddTable
end
