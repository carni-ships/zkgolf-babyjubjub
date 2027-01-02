import Solution.Secp256k1ScalarMulFixedBase.FinalHost
import Solution.Secp256k1ScalarMulFixedBase.HostShift

set_option backward.isDefEq.respectTransparency false
/- Shared certificate of the final route: chord residual (pins 0,1, shifted), x-link (pins 2,3)
   and rotated y-link (pins 4,5) share one carry. -/
namespace Solution.Secp256k1ScalarMulFixedBase.FinalShift
open Challenge.CostR1CS Cost
open CoupledMod (K qvalue)
open FinalHost (c3value Ranges3)
open HostShift (qE qE_eval)
set_option maxHeartbeats 500000
set_option maxRecDepth 16384

def s0 (shift : Vector K 2) (x : Var (fields 6) K) : Expression K := x[0] + ((shift[0] : K) : Expression K)
def s1 (shift : Vector K 2) (x : Var (fields 6) K) : Expression K := x[1] + ((shift[1] : K) : Expression K)
def cE (shift : Vector K 2) (x : Var (fields 6) K) : Expression K :=
  ((2^176:K)⁻¹ : K)*(s1 shift x+((2^32+977:K):K)*qE (s0 shift x)
    +((2^80:K):K)*(x[5]+qE x[4])
    +((2^144:K):K)*(x[3]+((2^32+977:K):K)*qE x[2]))

theorem s0_eval (shift : Vector K 2) (x : Var (fields 6) K) (e : Environment K) :
    (s0 shift x).eval e = x[0].eval e + shift[0] := rfl
theorem s1_eval (shift : Vector K 2) (x : Var (fields 6) K) (e : Environment K) :
    (s1 shift x).eval e = x[1].eval e + shift[1] := rfl

@[circuit_norm] theorem cE_eval (shift : Vector K 2) (x : Var (fields 6) K) (e : Environment K) :
    (cE shift x).eval e = c3value (x[0].eval e + shift[0]) (x[1].eval e + shift[1]) (x[2].eval e) (x[3].eval e)
      (x[4].eval e) (x[5].eval e) := by
  simp only [cE, Expression.eval, qE_eval, s0_eval, s1_eval, c3value]
  ring

def main (shift : Vector K 2) (x : Var (fields 6) K) : Circuit K Unit := do
  RangeCheck.circuit 56 (by decide) (by decide) (qE (s0 shift x))
  RangeCheck.circuit 24 (by decide) (by decide) (qE x[2])
  RangeCheck.circuit 51 (by decide) (by decide) (qE x[4])
  RangeCheck.circuit 59 (by decide) (by decide) (cE shift x)

instance elaborated (shift : Vector K 2) : ElaboratedCircuit K (fields 6) unit (main shift) := by
  elaborate_circuit

def Spec (shift : Vector K 2) (x : fields 6 K) : Prop :=
  Ranges3 (x[0] + shift[0]) (x[1] + shift[1]) x[2] x[3] x[4] x[5]
def Assumptions (_ : fields 6 K) : Prop := True

theorem soundness (shift : Vector K 2) :
    FormalAssertion.Soundness K (main shift) Assumptions (Spec shift) := by
  circuit_proof_start [RangeCheck.circuit,RangeCheck.elaborated,RangeCheck.Assumptions,RangeCheck.Spec,Spec,Ranges3]
  subst input
  simpa only [qE_eval,cE_eval,s0_eval,Vector.getElem_map] using h_holds

theorem completeness (shift : Vector K 2) :
    FormalAssertion.Completeness K (main shift) Assumptions (Spec shift) := by
  circuit_proof_start [RangeCheck.circuit,RangeCheck.elaborated,RangeCheck.Assumptions,RangeCheck.Spec,Spec,Ranges3]
  subst input
  simpa only [qE_eval,cE_eval,s0_eval,Vector.getElem_map] using h_spec

def circuit (shift : Vector K 2) : FormalAssertion K (fields 6) where
  main := main shift
  elaborated := elaborated shift
  Assumptions := Assumptions
  Spec := Spec shift
  soundness := soundness shift
  completeness := completeness shift

theorem cost (shift : Vector K 2) (x : Var (fields 6) K) :
    CostIs (main shift x) ⟨186, 190⟩ := by
  change CostIs _ ((⟨55,56⟩:Count)+(⟨23,24⟩+(⟨50,51⟩+⟨58,59⟩)))
  unfold main
  refine CostIs.bind (costIs_assertion_implicitRangeCheck _ _ _ _) fun _ => ?_
  refine CostIs.bind (costIs_assertion_implicitRangeCheck _ _ _ _) fun _ => ?_
  refine CostIs.bind (costIs_assertion_implicitRangeCheck _ _ _ _) fun _ => ?_
  exact costIs_assertion_implicitRangeCheck _ _ _ _

theorem rows (shift : Vector K 2) (x : Var (fields 6) K) (hx : AffineW x) :
    IsR1CSCirc (main shift x) := by
  have a0 : Affine (s0 shift x) := Affine.add (hx 0 (by decide)) (Affine.const _)
  have a1 : Affine (s1 shift x) := Affine.add (hx 1 (by decide)) (Affine.const _)
  have q0 : Affine (qE (s0 shift x)) := Affine.fconst_mul _ a0
  have q2 : Affine (qE x[2]) := Affine.fconst_mul _ (hx 2 (by decide))
  have q4 : Affine (qE x[4]) := Affine.fconst_mul _ (hx 4 (by decide))
  have ac : Affine (cE shift x) := Affine.fconst_mul _ (Affine.add (Affine.add
    (Affine.add a1 (Affine.fconst_mul _ q0))
    (Affine.fconst_mul _ (Affine.add (hx 5 (by decide)) q4)))
    (Affine.fconst_mul _ (Affine.add (hx 3 (by decide)) (Affine.fconst_mul _ q2))))
  unfold main
  refine IsR1CSCirc.bind (isR1CS_assertion_implicitRangeCheck _ _ _ _ q0) fun _ => ?_
  refine IsR1CSCirc.bind (isR1CS_assertion_implicitRangeCheck _ _ _ _ q2) fun _ => ?_
  refine IsR1CSCirc.bind (isR1CS_assertion_implicitRangeCheck _ _ _ _ q4) fun _ => ?_
  exact isR1CS_assertion_implicitRangeCheck _ _ _ _ ac

open Challenge.Utils.ComputableWitnessLemmas in
theorem cw (shift : Vector K 2) : (circuit shift).ComputableWitnesses := by
  intro offset x env env'
  change Operations.forAllFlat offset (FormalCircuitBase.computableWitnessCondition x env env') ((main shift x).operations offset)
  apply FormalCircuitBase.Operations.forAllFlat_of_structuralComputableWitnesses
  simp only [main, Circuit.bind_structuralComputableWitnesses_iff,
    FormalAssertion.assertion_structuralComputableWitnesses_iff]
  refine ⟨?_,?_,?_,?_⟩ <;> apply FormalAssertion.assertion_flatStructuralComputableWitnesses
  all_goals first | exact RangeCheck.computableWitnesses _ _ _ | skip
  all_goals
    intro e e' hh'
    have hh : x.map (Expression.eval e.toEnvironment) = x.map (Expression.eval e'.toEnvironment) := by simpa only [circuit_norm] using hh'
    have hm (i:Fin 6) : (x[i.val]).eval e.toEnvironment = (x[i.val]).eval e'.toEnvironment :=
      by simpa only [Vector.getElem_map] using congrArg (fun v : fields 6 K => v[i.val]) hh
    refine (CircuitType.eval_expr_prover e _).trans (Eq.trans ?_ (CircuitType.eval_expr_prover e' _).symm)
    have h0 : (x[0]).eval e.toEnvironment = (x[0]).eval e'.toEnvironment := hm 0
    have h1 : (x[1]).eval e.toEnvironment = (x[1]).eval e'.toEnvironment := hm 1
    have h2 : (x[2]).eval e.toEnvironment = (x[2]).eval e'.toEnvironment := hm 2
    have h3 : (x[3]).eval e.toEnvironment = (x[3]).eval e'.toEnvironment := hm 3
    have h4 : (x[4]).eval e.toEnvironment = (x[4]).eval e'.toEnvironment := hm 4
    have h5 : (x[5]).eval e.toEnvironment = (x[5]).eval e'.toEnvironment := hm 5
    simp only [qE_eval,cE_eval,s0_eval,h0,h1,h2,h3,h4,h5]

end Solution.Secp256k1ScalarMulFixedBase.FinalShift
