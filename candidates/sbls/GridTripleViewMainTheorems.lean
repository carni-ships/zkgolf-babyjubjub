import Challenge.Instances.BabyJubJubScalarMulBLS12381.Interface
import Solution.BabyJubJubScalarMulBLS12381.GridTripleViewStageCost
import Solution.BabyJubJubScalarMulBLS12381.GridTripleViewStageCircuitShape
/-! Variable-base BabyJubJub scalar multiplication using a signed
    126-bit relation, a 13-column radix-four loop, and cofactor clearing. -/

namespace Solution.BabyJubJubScalarMulBLS12381.GridTripleViewGridAll

open Solution.BabyJubJubScalarMulBLS12381.Baseline
open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.Instances.BabyJubJubScalarMulBLS12381.Interface
open Challenge.CostR1CS
open Solution.BabyJubJubScalarMulBLS12381.Short.GaussianV (gridTripleViewStage_directOutputScalarMul gridTripleViewStage_directOutputScalarMul_checked gridTripleViewStage_directOutputScalarMul_safe gridTripleViewStage_directOutputScalarMul_sound gridTripleViewStage_directOutputScalarMul_complete)

def main (input : Var Input Host) : Circuit Host (Var Output Host) := do
  let R ← gridTripleViewStage_directOutputScalarMul input.k input.x input.y
  return { x := R.1, y := R.2 }

private theorem eval_output (env : Environment Host) (R : Wire × Wire) :
    eval env ({ x := R.1, y := R.2 } : Var Output Host) = { x := R.1.eval env, y := R.2.eval env } := by
  simp only [circuit_norm, explicit_provable_type]

theorem mainCost : circuitCost main ⟨91421, 91614⟩ := by
  intro input
  unfold main
  exact (inferInstance : Cost.HasCost _ ⟨91421, 91614⟩).count

open Shape in
private theorem main_checked {aff : Prop} (input : Var Input Host)
    (h : aff → Affine input.k ∧ Affine input.x ∧ Affine input.y) :
    Checked aff (main input) (fun out => Affine out.x ∧ Affine out.y) := by
  unfold main
  apply Checked.bind (gridTripleViewStage_directOutputScalarMul_checked input.k input.x input.y
    (fun ha => (h ha).1) (fun ha => (h ha).2.1) (fun ha => (h ha).2.2))
  intro R hR
  exact Checked.pure _ hR

theorem mainIR : Challenge.WitgenIR.witgenIsIR main :=
  fun input => (main_checked (aff := False) input False.elim).ir

private theorem checked_r1cs (c : Circuit Host (Var Output Host))
    (h : Shape.Checked True c (fun out => Affine out.x ∧ Affine out.y)) :
    IsR1CSCirc c ∧ AffineOutput c := by
  refine ⟨h.rank trivial, ?_⟩
  intro n i hi
  have hi' : i < 2 := hi
  have ho := h.output n trivial
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ho.1
  · exact ho.2

theorem mainR1CS : isR1CS main := by
  intro input hv
  have hk : Affine input.k := hv 0 (by decide)
  have hx : Affine input.x := hv 1 (by decide)
  have hy : Affine input.y := hv 2 (by decide)
  have h := main_checked (aff := True) input fun _ => ⟨hk, hx, hy⟩
  exact checked_r1cs _ h

theorem mainSafe (n : Nat) (input : Var Input Host)
    (hi : ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment Host => eval env input)) :
    Circuit.ComputableWitnesses (main input) n := by
  have part (f : Input Host → Host) (x : Wire)
      (hf : ∀ env : ProverEnvironment Host, f (eval env input) = x.eval env.toEnvironment) :
      Access.Reads n x := fun env env' he => by
    show x.eval env.toEnvironment = x.eval env'.toEnvironment
    rw [← hf, ← hf]
    exact congrArg f (hi env env' he)
  have hk := part (·.k) input.k fun env => by simp only [circuit_norm]
  have hx := part (·.x) input.x fun env => by simp only [circuit_norm]
  have hy := part (·.y) input.y fun env => by simp only [circuit_norm]
  have hs : Access.Safe n (main input) (fun _ _ => True) := by
    unfold main
    apply Access.Safe.bind (gridTripleViewStage_directOutputScalarMul_safe hk hx hy)
    intro _ _ _ _
    exact Access.Safe.pure _ fun _ _ => trivial
  exact (hs n le_rfl).1

private instance mainMeta (input : Var Input Host) : Metadata.Facts (main input) := by
  unfold main
  infer_instance

noncomputable instance elaborated : ElaboratedCircuit Host Input Output main where
  localLength _ := 91421
  localLength_eq input n := by
    show ((main input).operations n).localLength = _
    rw [← Metadata.count_length, mainCost input n]
  subcircuitsConsistent input n := (mainMeta input).consistent n
  channelsLawful input n := (mainMeta input).lawful n

theorem requirementsChannelsLawful (input : Var Input Host) (n : Nat) :
    ((main input).operations n).RequirementsChannelsLawful elaborated.channelsWithGuarantees [] :=
  (mainMeta input).requirements n

theorem soundness : GeneralFormalCircuit.Soundness Host main Assumptions Spec := by
  rintro n env input_var input h_input ha holds
  obtain ⟨hk, hx, hy, hOn⟩ := ha
  have hk' : input_var.k.eval env = input.k := by rw [← h_input]; simp only [circuit_norm]
  have hx' : input_var.x.eval env = input.x := by rw [← h_input]; simp only [circuit_norm]
  have hy' : input_var.y.eval env = input.y := by rw [← h_input]; simp only [circuit_norm]
  have hP : Specs.BabyJubJub.OnCurve ⟨(input_var.x.eval env).val, (input_var.y.eval env).val⟩ := by
    rw [hx', hy']; exact hOn
  have hj : soundJudge env (main input_var) (fun out => Spec input (eval env out) env.data) := by
    unfold main
    apply soundJudge.bind (gridTripleViewStage_directOutputScalarMul_sound env input_var.k input_var.x input_var.y
      (hk' ▸ hk) (hx' ▸ hx) (hy' ▸ hy) hP)
    intro R hR
    apply soundJudge.pure
    rw [eval_output]
    show (Expression.eval env R.1).val =
        (Specs.BabyJubJub.mul input.k.val (point input.x input.y)).x.val ∧
      (Expression.eval env R.2).val =
        (Specs.BabyJubJub.mul input.k.val (point input.x input.y)).y.val
    rw [← hk', ← hx', ← hy']
    exact hR
  exact hj n holds

theorem completeness :
    GeneralFormalCircuit.Completeness Host main ProverAssumptions ProverSpec := by
  rintro n env input_var hw input h_input ha
  obtain ⟨hk, hx, hy, hOn⟩ := ha
  have hk' : input_var.k.eval env.toEnvironment = input.k := by
    rw [← h_input]; simp only [circuit_norm]
  have hx' : input_var.x.eval env.toEnvironment = input.x := by
    rw [← h_input]; simp only [circuit_norm]
  have hy' : input_var.y.eval env.toEnvironment = input.y := by
    rw [← h_input]; simp only [circuit_norm]
  have hP : Specs.BabyJubJub.OnCurve
      ⟨(input_var.x.eval env.toEnvironment).val, (input_var.y.eval env.toEnvironment).val⟩ := by
    rw [hx', hy']; exact hOn
  have hj : completeJudge env (main input_var) (fun _ => True) := by
    unfold main
    apply completeJudge.bind (gridTripleViewStage_directOutputScalarMul_complete env input_var.k input_var.x input_var.y
      (hk' ▸ hk) (hx' ▸ hx) (hy' ▸ hy) hP)
    intro R _
    exact completeJudge.pure _ trivial
  exact ⟨(hj n hw).2, trivial⟩

end Solution.BabyJubJubScalarMulBLS12381.GridTripleViewGridAll
