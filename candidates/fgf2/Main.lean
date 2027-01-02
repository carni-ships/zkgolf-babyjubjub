import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18OptRns

namespace Solution.BabyJubJubScalarMulFixedBaseGF2

open Challenge.F2Bits Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18OptRns

attribute [local irreducible] fixedBaseCircuitRnsF

/-- Fixed-base BabyJubJub over GF(2). Fold the top seven scalar bits modulo
the base point order. A 16-bit high window bounded to nine rows and fourteen signed windows
cover the 250-bit magnitude using computed tables and paired selectors.
Negate the Edwards x-coordinate when the signed odd representative is negative.
The 28-modulus RNS engine uses fused chord checks adapted
from carni-ships' zkGolf submission f5c0e56f-a5eb-460a-8004-4627d2cf4210. -/
@[noinline] def main : Var Input (F p2) → Circuit (F p2) (Var Output (F p2)) :=
  fixedBaseCircuitRnsF

@[reducible] def allocations : Nat := 969433
@[reducible] def constraints : Nat := 970377

private theorem totalAllocs_eq : totalAllocsRnsF = allocations := by rfl

private theorem totalElab_eq : totalElabRnsF = allocations := by rfl

private theorem totalConstraints_eq : totalConstraintsRnsF = constraints := by rfl

noncomputable instance elaborated : ElaboratedCircuit (F p2) Input Output main where
  localLength _ := allocations
  localLength_eq input n := by
    rw [← totalElab_eq]
    exact (fixedBaseCircuitRnsF_elab input).length_eq n
  subcircuitsConsistent input n :=
    plainOps_subcircuitsConsistent ((fixedBaseCircuitRnsF_elab input).plain n) n
  channelsLawful input n :=
    plainOps_channelsLawful ((fixedBaseCircuitRnsF_elab input).plain n)

private theorem toElements_input_eq {α : Type} (x : Input α) :
    toElements (M := Input) x = x.k := rfl

private theorem toElements_output_eq {α : Type} (x : Output α) :
    toElements (M := Output) x = x.x ++ x.y := rfl

private theorem eval_input_k (env : Environment (F p2)) (input_var : Var Input (F p2))
    (input : Input (F p2)) (h_input : eval env input_var = input) :
    wordVal env input_var.k = toNat input.k := by
  have hk := congrArg (toElements (M := Input)) h_input
  rw [ProvableType.toElements_eval] at hk
  change input_var.k.map (Expression.eval env) = input.k at hk
  unfold wordVal
  rw [hk]

private theorem eval_output_xy (env : Environment (F p2)) (out : Var Output (F p2)) :
    toNat (eval env out).x = wordVal env out.x ∧ toNat (eval env out).y = wordVal env out.y := by
  have h := ProvableType.toElements_eval env out
  change (eval env out).x ++ (eval env out).y = (out.x ++ out.y).map (Expression.eval env) at h
  have hx : (eval env out).x = out.x.map (Expression.eval env) := by
    ext i hi
    have hi254 : i < 254 := hi
    have hi' : i < 254 + 254 := by omega
    have := congrArg (fun v : Vector (F p2) (254 + 254) => v[i]'hi') h
    simp only [Vector.getElem_append_left hi254, Vector.getElem_map] at this
    simpa only [Vector.getElem_map] using this
  have hy : (eval env out).y = out.y.map (Expression.eval env) := by
    ext i hi
    have hi254 : i < 254 := hi
    have hi' : 254 + i < 254 + 254 := by omega
    have := congrArg (fun v : Vector (F p2) (254 + 254) => v[254 + i]'hi') h
    simp only [Vector.getElem_append_right hi' (by omega), Vector.getElem_map,
      Nat.add_sub_cancel_left] at this
    simpa only [Vector.getElem_map] using this
  exact ⟨by rw [hx]; rfl, by rw [hy]; rfl⟩

theorem requirementsChannelsLawful (input : Var Input (F p2)) (n : Nat) :
    ((main input).operations n).RequirementsChannelsLawful elaborated.channelsWithGuarantees [] :=
  plainOps_reqChannelsLawful ((fixedBaseCircuitRnsF_elab input).plain n)

theorem soundness : GeneralFormalCircuit.Soundness (F p2) main Assumptions Spec := by
  rintro n env input_var input h_input _ holds
  have hres := fixedBaseCircuitRnsF_sound env input_var n holds
  refine ⟨?_, hres.2⟩
  have hk := eval_input_k env input_var input h_input
  have ⟨hx, hy⟩ := eval_output_xy env ((main input_var).output n)
  show toNat (eval env ((main input_var).output n)).x =
        (Specs.BabyJubJub.mul (toNat input.k) Specs.BabyJubJub.base8).x.val ∧
      toNat (eval env ((main input_var).output n)).y =
        (Specs.BabyJubJub.mul (toNat input.k) Specs.BabyJubJub.base8).y.val
  rw [hx, hy, ← hk]
  exact hres.1

theorem completeness :
    GeneralFormalCircuit.Completeness (F p2) main ProverAssumptions ProverSpec := by
  rintro n env input_var hw _ _ _
  exact ⟨(fixedBaseCircuitRnsF_complete env input_var n hw).2, trivial⟩

theorem mainCost : circuitCost main ⟨allocations, constraints⟩ := by
  intro input
  rw [← totalAllocs_eq, ← totalConstraints_eq]
  exact fixedBaseCircuitRnsF_cost input

theorem isR1CS : Challenge.CostR1CS.isR1CS main := by
  intro input hv
  have hk : GF2Core.AffineW input.k := fun i hi => by
    have h := hv i hi
    rw [toElements_input_eq] at h
    exact h
  have h := fixedBaseCircuitRnsF_checked (aff := True) input fun _ => hk
  refine ⟨h.rank trivial, ?_⟩
  intro n i hi
  have ho := h.output n trivial
  rw [toElements_output_eq]
  have hi508 : i < 254 + 254 := hi
  by_cases hlt : i < 254
  · rw [Vector.getElem_append_left hlt]
    exact ho.1 i hlt
  · rw [Vector.getElem_append_right hi508 (by omega)]
    exact ho.2 (i - 254) (by change i - 254 < 254; omega)

theorem witgenIsIR : Challenge.WitgenIR.witgenIsIR main :=
  fun input => (fixedBaseCircuitRnsF_checked (aff := False) input False.elim).ir

theorem computableWitness (n : Nat) (input : Var Input (F p2))
    (h : ProverEnvironment.OnlyAccessedBelow n
      (fun env : ProverEnvironment (F p2) => eval env input)) :
    (main input).ComputableWitnesses n := by
  have hk : ReadsW n input.k := fun i hi env env' he => by
    have h1 := congrArg (fun x : Input (F p2) => (toElements (M := Input) x)[i]'hi) (h env env' he)
    dsimp only at h1
    rw [CircuitType.eval_var_prover_to_verifier, CircuitType.eval_var_prover_to_verifier,
        ProvableType.toElements_eval, ProvableType.toElements_eval] at h1
    simpa only [toElements_input_eq, Vector.getElem_map] using h1
  exact (fixedBaseCircuitRnsF_safe input hk n le_rfl).1

end Solution.BabyJubJubScalarMulFixedBaseGF2
