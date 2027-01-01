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
import Solution.BabyJubJubScalarMulGF2.OddHighWrapper
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedMainCorrect
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedMainInterfaces

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2 Solution.BabyJubJubScalarMulGF2.GF2Core
open GF2BatchTileTree
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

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

private theorem eval_input_kxy (env : Environment (F p2)) (input_var : Var Input (F p2))
    (input : Input (F p2)) (h_input : eval env input_var = input) :
    wordVal env input_var.k = toNat input.k ∧
    wordVal env input_var.x = toNat input.x ∧
    wordVal env input_var.y = toNat input.y := by
  have h := congrArg (toElements (M := Input)) h_input
  rw [ProvableType.toElements_eval] at h
  have hk : input_var.k.map (Expression.eval env) = input.k := by
    ext i hi
    have hi254 : i < 254 := hi
    have h1 := congrArg (fun v : Vector (F p2) (size Input) => v[i]'(by show i < 762; omega)) h
    simp only [Vector.getElem_map] at h1 ⊢
    rw [toElements_input_k input_var i hi254, toElements_input_k input i hi254] at h1
    exact h1
  have hx : input_var.x.map (Expression.eval env) = input.x := by
    ext i hi
    have hi254 : i < 254 := hi
    have h1 := congrArg (fun v : Vector (F p2) (size Input) => v[254 + i]'(by show 254 + i < 762; omega)) h
    simp only [Vector.getElem_map] at h1 ⊢
    rw [toElements_input_x input_var i hi254, toElements_input_x input i hi254] at h1
    exact h1
  have hy : input_var.y.map (Expression.eval env) = input.y := by
    ext i hi
    have hi254 : i < 254 := hi
    have h1 := congrArg (fun v : Vector (F p2) (size Input) => v[508 + i]'(by show 508 + i < 762; omega)) h
    simp only [Vector.getElem_map] at h1 ⊢
    rw [toElements_input_y input_var i hi254, toElements_input_y input i hi254] at h1
    exact h1
  exact ⟨by unfold wordVal; rw [hk], by unfold wordVal; rw [hx], by unfold wordVal; rw [hy]⟩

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


theorem lastRequestSelectedDiscard_soundness [ElaboratedCircuit K Input Output lastRequestSelectedMainDiscard] :
    GeneralFormalCircuit.Soundness K lastRequestSelectedMainDiscard Assumptions Spec := by
  rintro n env input_var input h_input ⟨hx_lt, hy_lt, hon⟩ holds
  rw [← ElaboratedCircuit.output_eq]
  have ⟨hk, hx, hy⟩ := eval_input_kxy env input_var input h_input
  have hres := lastRequestSelectedMainDiscard_sound env input_var (point input.x input.y)
    (by rw [hx]; exact hx_lt) (by rw [hy]; exact hy_lt)
    (by rw [hx]; rfl) (by rw [hy]; rfl) hon n holds
  refine ⟨?_, hres.2⟩
  have ⟨hox, hoy⟩ := eval_output_xy env ((lastRequestSelectedMainDiscard input_var).output n)
  show toNat (eval env ((lastRequestSelectedMainDiscard input_var).output n)).x =
        (Specs.BabyJubJub.mul (toNat input.k) (point input.x input.y)).x.val ∧
      toNat (eval env ((lastRequestSelectedMainDiscard input_var).output n)).y =
        (Specs.BabyJubJub.mul (toNat input.k) (point input.x input.y)).y.val
  rw [hox, hoy, ← hk]
  exact hres.1

theorem lastRequestSelectedDiscard_soundness_concrete :
    letI : ElaboratedCircuit K Input Output lastRequestSelectedMainDiscard := lastRequestSelectedDiscardElaborated
    GeneralFormalCircuit.Soundness K lastRequestSelectedMainDiscard Assumptions Spec := by
  letI : ElaboratedCircuit K Input Output lastRequestSelectedMainDiscard := lastRequestSelectedDiscardElaborated
  exact lastRequestSelectedDiscard_soundness



end GF2OddAxisIntegrate
