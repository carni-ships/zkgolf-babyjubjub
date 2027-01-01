import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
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
namespace Solution.BabyJubJubScalarMulGF2.DeferredJudge
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen GF2Core

private theorem plain_complete_sound (env : ProverEnvironment K) (ops : Operations K)
    (hp : PlainOps ops) (hc : ConstraintsHold.Completeness env ops) :
    ConstraintsHold.Soundness env.toEnvironment ops := by
  induction ops with
  | nil => trivial
  | cons op ops ih =>
    cases op <;> simp_all [PlainOps, ConstraintsHold.Completeness,
      ConstraintsHold.Soundness, Operations.forAllNoOffset]

theorem complete_sound {α : Type} {env : ProverEnvironment K} {c : Circuit K α}
    {p q : α → Prop} {len : ℕ} (he : ElabSpec c len)
    (hc : completeJudge env c p) (hs : soundJudge env.toEnvironment c q) :
    completeJudge env c (fun a => p a ∧ q a) := by
  intro n hw
  obtain ⟨hp, hconstraints⟩ := hc n hw
  exact ⟨⟨hp, (hs n (plain_complete_sound env _ (he.plain n) hconstraints)).1⟩, hconstraints⟩
end Solution.BabyJubJubScalarMulGF2.DeferredJudge
