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
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Shadow
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddShadowChoice_invariant509 {n : ℕ} (flags xs : Word 16)
    (hf : ReadsW n flags) (hx : ReadsW n xs)
    (env env' : ProverEnvironment K) (h : ProverEnvironment.AgreesBelow n env env') :
    FExpr.eval {env := env} (chooseBit flags xs) =
    FExpr.eval {env := env'} (chooseBit flags xs) := by
  have flagEq : ∀ i : ℕ, i < 16 → Expression.eval env.toEnvironment flags[i]! = Expression.eval env'.toEnvironment flags[i]! := by
    intro i hi
    rw [getElem!_pos flags i hi]
    exact hf i hi env env' h
  have xEq : ∀ i : ℕ, i < 16 → Expression.eval env.toEnvironment xs[i]! = Expression.eval env'.toEnvironment xs[i]! := by
    intro i hi
    rw [getElem!_pos xs i hi]
    exact hx i hi env env' h
  have step : ∀ l : List ℕ, (∀ i ∈ l, i < 16) →
      FExpr.eval {env := env} (l.foldr (fun i acc => .ite (.feq (.expr flags[i]!) (.const 1)) (.expr xs[i]!) acc) (.const 0)) =
      FExpr.eval {env := env'} (l.foldr (fun i acc => .ite (.feq (.expr flags[i]!) (.const 1)) (.expr xs[i]!) acc) (.const 0)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hl
      have ha : a < 16 := hl a (by simp)
      have ht := ih (by intro i hi; exact hl i (by simp [hi]))
      simp only [List.foldr_cons, FExpr.eval, BExpr.eval, flagEq a ha, xEq a ha, ht]
      by_cases he : Expression.eval env'.toEnvironment flags[a]! = 1 <;> simp [he]
  exact step (List.range 16) (by simp) 
end GF2BatchTileTree
