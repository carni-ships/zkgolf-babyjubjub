import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.SelectedCore

namespace Solution.BabyJubJubScalarMulGF2.DeferredResidual
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec

def residual (lam x x₂ y : RnsVal) : Circuit K RnsVal := do
  let dx ← rnsSub x x₂
  rnsMulSub lam dx y

theorem residual_cost (lam x x₂ y : RnsVal) :
    CostIs (residual lam x x₂ y) (rnsSubCost + rnsMulSubCost) :=
  CostIs.bind (rnsSub_cost x x₂) fun dx => rnsMulSub_cost lam dx y

theorem residual_elab (lam x x₂ y : RnsVal) :
    ElabSpec (residual lam x x₂ y) (rnsSubElab + rnsMulSubElab) :=
  ElabSpec.bind (rnsSub_elab x x₂) fun dx => rnsMulSub_elab lam dx y

theorem residual_checked {aff : Prop} {lam x x₂ y : RnsVal}
    (hl : aff → RnsAffine lam) (hx : aff → RnsAffine x)
    (hx₂ : aff → RnsAffine x₂) (hy : aff → RnsAffine y) :
    Checked aff (residual lam x x₂ y) RnsAffine :=
  Checked.bind (rnsSub_checked hx hx₂) fun _ hdx => rnsMulSub_checked hl hdx hy

theorem residual_safe {n : ℕ} {lam x x₂ y : RnsVal}
    (hl : RnsReads n lam) (hx : RnsReads n x)
    (hx₂ : RnsReads n x₂) (hy : RnsReads n y) :
    Safe n (residual lam x x₂ y) (fun m v => RnsReads m v) :=
  Safe.bind (rnsSub_safe hx hx₂) fun _ hm _ hdx =>
    rnsMulSub_safe (rnsReads_mono hm hl) hdx (rnsReads_mono hm hy)

theorem residual_sound (env : Environment K) {lam x x₂ y : RnsVal} {l xv x₂v yv : ℤ}
    (hl : RnsRepresents env lam l) (hx : RnsRepresents env x xv)
    (hx₂ : RnsRepresents env x₂ x₂v) (hy : RnsRepresents env y yv) :
    soundJudge env (residual lam x x₂ y) (fun r => RnsRepresents env r (l * (xv - x₂v) - yv)) :=
  soundJudge.bind (rnsSub_sound env hx hx₂) fun _ hdx => rnsMulSub_sound env hl hdx hy

theorem residual_complete (env : ProverEnvironment K) {lam x x₂ y : RnsVal} {l xv x₂v yv : ℤ}
    (hl : RnsRepresents env.toEnvironment lam l) (hx : RnsRepresents env.toEnvironment x xv)
    (hx₂ : RnsRepresents env.toEnvironment x₂ x₂v) (hy : RnsRepresents env.toEnvironment y yv) :
    completeJudge env (residual lam x x₂ y) (fun r => RnsRepresents env.toEnvironment r (l * (xv - x₂v) - yv)) :=
  completeJudge.bind (rnsSub_complete env hx hx₂) fun _ hdx => rnsMulSub_complete env hl hdx hy
end Solution.BabyJubJubScalarMulGF2.DeferredResidual
