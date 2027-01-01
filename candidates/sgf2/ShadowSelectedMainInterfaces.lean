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
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedMainMetadata

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Solution.BabyJubJubScalarMulGF2 GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] lastRequestSelectedMainDiscard

noncomputable instance lastRequestSelectedDiscardElaborated : ElaboratedCircuit K Input Output lastRequestSelectedMainDiscard where
  localLength _ := 11647349
  localLength_eq input n := (lastRequestSelectedMainDiscard_elab input).length_eq n
  subcircuitsConsistent input n := plainOps_subcircuitsConsistent ((lastRequestSelectedMainDiscard_elab input).plain n) n
  channelsLawful input n := plainOps_channelsLawful ((lastRequestSelectedMainDiscard_elab input).plain n)

theorem lastRequestSelectedDiscard_channels (input : Var Input K) (n : ℕ) :
    ((lastRequestSelectedMainDiscard input).operations n).RequirementsChannelsLawful lastRequestSelectedDiscardElaborated.channelsWithGuarantees [] :=
  plainOps_reqChannelsLawful ((lastRequestSelectedMainDiscard_elab input).plain n)



private theorem toElements_input_toArray {α : Type} (x : Input α) :
    (toElements (M := Input) x).toArray = x.k.toArray ++ (x.x.toArray ++ x.y.toArray) := rfl

private theorem toElements_input_k {α : Type} (x : Input α) (i : Nat) (hi : i < 254) :
    (toElements (M := Input) x)[i]'(by show i < 762; omega) = x.k[i]'(by show i < 254; omega) := by
  have h : (toElements (M := Input) x).toArray[i]'(by simp [toElements_input_toArray, Specs.BabyJubJub.scalarBits]; omega) =
      x.k.toArray[i]'(by simp [Specs.BabyJubJub.scalarBits]; omega) := by
    simp [toElements_input_toArray, Array.getElem_append, Specs.BabyJubJub.scalarBits, hi]
  simpa using h

private theorem toElements_input_x {α : Type} (x : Input α) (i : Nat) (hi : i < 254) :
    (toElements (M := Input) x)[254 + i]'(by show 254 + i < 762; omega) = x.x[i]'(by show i < 254; omega) := by
  have h : (toElements (M := Input) x).toArray[254 + i]'(by simp [toElements_input_toArray, Specs.BabyJubJub.scalarBits]; omega) =
      x.x.toArray[i]'(by simp [Specs.BabyJubJub.scalarBits]; omega) := by
    simp [toElements_input_toArray, Array.getElem_append, Specs.BabyJubJub.scalarBits, hi]
  simpa using h

private theorem toElements_input_y {α : Type} (x : Input α) (i : Nat) (hi : i < 254) :
    (toElements (M := Input) x)[508 + i]'(by show 508 + i < 762; omega) = x.y[i]'(by show i < 254; omega) := by
  have h : (toElements (M := Input) x).toArray[508 + i]'(by simp [toElements_input_toArray, Specs.BabyJubJub.scalarBits]; omega) =
      x.y.toArray[i]'(by simp [Specs.BabyJubJub.scalarBits]; omega) := by
    simp [toElements_input_toArray, Array.getElem_append, Specs.BabyJubJub.scalarBits, hi,
      show ¬(508 + i < 254) by omega, show ¬(508 + i - 254 < 254) by omega,
      show 508 + i - 254 - 254 = i by omega]
  simpa using h

private theorem toElements_output_eq {α : Type} (x : Output α) :
    toElements (M := Output) x = x.x ++ x.y := rfl

theorem lastRequestSelectedDiscard_isR1CS_of_checked
    (hc : ∀ (aff : Prop) (input : Var Input (F p2)),
      (aff → GF2Core.AffineW input.k) → (aff → GF2Core.AffineW input.x) → (aff → GF2Core.AffineW input.y) →
      Checked aff (lastRequestSelectedMainDiscard input) (fun out => GF2Core.AffineW out.x ∧ GF2Core.AffineW out.y)) :
    Challenge.CostR1CS.isR1CS lastRequestSelectedMainDiscard := by
  intro input hv
  have hk : GF2Core.AffineW input.k := fun i hi => by
    have hi254 : i < 254 := hi
    have h := hv i (by show i < 762; omega)
    rw [toElements_input_k input i hi254] at h
    exact h
  have hx : GF2Core.AffineW input.x := fun i hi => by
    have hi254 : i < 254 := hi
    have h := hv (254 + i) (by show 254 + i < 762; omega)
    rw [toElements_input_x input i hi254] at h
    exact h
  have hy : GF2Core.AffineW input.y := fun i hi => by
    have hi254 : i < 254 := hi
    have h := hv (508 + i) (by show 508 + i < 762; omega)
    rw [toElements_input_y input i hi254] at h
    exact h
  have h := hc True input (fun _ => hk) (fun _ => hx) (fun _ => hy)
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

theorem lastRequestSelectedDiscard_witgenIsIR_of_checked
    (hc : ∀ (aff : Prop) (input : Var Input (F p2)),
      (aff → GF2Core.AffineW input.k) → (aff → GF2Core.AffineW input.x) → (aff → GF2Core.AffineW input.y) →
      Checked aff (lastRequestSelectedMainDiscard input) (fun out => GF2Core.AffineW out.x ∧ GF2Core.AffineW out.y)) :
    Challenge.WitgenIR.witgenIsIR lastRequestSelectedMainDiscard :=
  fun input => (hc False input False.elim False.elim False.elim).ir

theorem lastRequestSelectedDiscard_computableWitness_of_safe
    (hsafe : ∀ {n : ℕ} (input : Var Input (F p2)),
      ReadsW n input.k → ReadsW n input.x → ReadsW n input.y →
      Safe n (lastRequestSelectedMainDiscard input) (fun _ _ => True)) (n : Nat) (input : Var Input (F p2))
    (h : ProverEnvironment.OnlyAccessedBelow n
      (fun env : ProverEnvironment (F p2) => eval env input)) :
    (lastRequestSelectedMainDiscard input).ComputableWitnesses n := by
  have hget : ∀ (j : Nat) (hj : j < size Input),
      Reads n ((toElements (M := Input) input)[j]'hj) := fun j hj env env' he => by
    have h1 := congrArg (fun x : Input (F p2) => (toElements (M := Input) x)[j]'hj) (h env env' he)
    dsimp only at h1
    rw [CircuitType.eval_var_prover_to_verifier, CircuitType.eval_var_prover_to_verifier,
        ProvableType.toElements_eval, ProvableType.toElements_eval] at h1
    simpa only [Vector.getElem_map] using h1
  have hk : ReadsW n input.k := fun i hi => by
    have hi254 : i < 254 := hi
    have h1 := hget i (by show i < 762; omega)
    rw [toElements_input_k input i hi254] at h1
    exact h1
  have hx : ReadsW n input.x := fun i hi => by
    have hi254 : i < 254 := hi
    have h1 := hget (254 + i) (by show 254 + i < 762; omega)
    rw [toElements_input_x input i hi254] at h1
    exact h1
  have hy : ReadsW n input.y := fun i hi => by
    have hi254 : i < 254 := hi
    have h1 := hget (508 + i) (by show 508 + i < 762; omega)
    rw [toElements_input_y input i hi254] at h1
    exact h1
  exact (hsafe input hk hx hy n le_rfl).1

theorem lastRequestSelectedDiscard_isR1CS : Challenge.CostR1CS.isR1CS lastRequestSelectedMainDiscard :=
  lastRequestSelectedDiscard_isR1CS_of_checked (fun _ input hk hx hy => lastRequestSelectedMainDiscard_checked input hk hx hy)

theorem lastRequestSelectedDiscard_witgenIsIR : Challenge.WitgenIR.witgenIsIR lastRequestSelectedMainDiscard :=
  lastRequestSelectedDiscard_witgenIsIR_of_checked (fun _ input hk hx hy => lastRequestSelectedMainDiscard_checked input hk hx hy)

theorem lastRequestSelectedDiscard_computableWitness (n : Nat) (input : Var Input (F p2))
    (h : ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment (F p2) => eval env input)) :
    (lastRequestSelectedMainDiscard input).ComputableWitnesses n := by
  apply lastRequestSelectedDiscard_computableWitness_of_safe _ n input h
  intro m input hk hx hy k hmk
  exact ⟨(lastRequestSelectedMainDiscard_safe input hk hx hy k hmk).1, trivial⟩







end GF2OddAxisIntegrate
