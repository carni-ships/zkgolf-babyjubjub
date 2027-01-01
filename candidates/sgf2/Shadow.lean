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
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false
namespace Solution.BabyJubJubScalarMulGF2.ResidueShadow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open GF2Core GF2Witgen WeierTable17 WeierTable17.PairTree Short GF2Batch

/-- The generator reads the already constrained one-hot flags and the raw table.
The resulting word is an unconstrained witness used solely by honest witness programs. -/
def chooseBit (flags : Word 16) (xs : Word 16) : FExpr K :=
  (List.range 16).foldr (fun i acc =>
    .ite (.feq (.expr flags[i]!) (.const 1)) (.expr xs[i]!) acc) (.const 0)

theorem shadowIR._proof_1 : ∀ (j : Fin 16), ¬(j : Nat) < 16 → False := fun j h => h j.isLt








theorem chooseBit_eval (flags xs : Word 16) (ctx : Witgen.Ctx K) (d : Fin 16)
    (hf : ∀ i : ℕ, i < 16 → Expression.eval ctx.env.toEnvironment flags[i]! = if i = d.val then 1 else 0) :
    Witgen.FExpr.eval ctx (chooseBit flags xs) = Expression.eval ctx.env.toEnvironment xs[d] := by
  have hr : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide
  have h0 := hf 0 (by decide)
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide)
  have h5 := hf 5 (by decide)
  have h6 := hf 6 (by decide)
  have h7 := hf 7 (by decide)
  have h8 := hf 8 (by decide)
  have h9 := hf 9 (by decide)
  have h10 := hf 10 (by decide)
  have h11 := hf 11 (by decide)
  have h12 := hf 12 (by decide)
  have h13 := hf 13 (by decide)
  have h14 := hf 14 (by decide)
  have h15 := hf 15 (by decide)
  fin_cases d <;> simp_all [chooseBit, hr, Witgen.FExpr.eval, Witgen.BExpr.eval, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem chooseBit_congr (flags xs : Word 16) (e e' : ProverEnvironment K)
    (hf : ∀ i : ℕ, i < 16 → Expression.eval e.toEnvironment flags[i]! = Expression.eval e'.toEnvironment flags[i]!)
    (hx : ∀ i : ℕ, i < 16 → Expression.eval e.toEnvironment xs[i]! = Expression.eval e'.toEnvironment xs[i]!) :
    Witgen.FExpr.eval {env := e} (chooseBit flags xs) = Witgen.FExpr.eval {env := e'} (chooseBit flags xs) := by
  have hr : List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide
  have hf0 := hf 0 (by decide)
  have hf1 := hf 1 (by decide)
  have hf2 := hf 2 (by decide)
  have hf3 := hf 3 (by decide)
  have hf4 := hf 4 (by decide)
  have hf5 := hf 5 (by decide)
  have hf6 := hf 6 (by decide)
  have hf7 := hf 7 (by decide)
  have hf8 := hf 8 (by decide)
  have hf9 := hf 9 (by decide)
  have hf10 := hf 10 (by decide)
  have hf11 := hf 11 (by decide)
  have hf12 := hf 12 (by decide)
  have hf13 := hf 13 (by decide)
  have hf14 := hf 14 (by decide)
  have hf15 := hf 15 (by decide)
  have hx0 := hx 0 (by decide)
  have hx1 := hx 1 (by decide)
  have hx2 := hx 2 (by decide)
  have hx3 := hx 3 (by decide)
  have hx4 := hx 4 (by decide)
  have hx5 := hx 5 (by decide)
  have hx6 := hx 6 (by decide)
  have hx7 := hx 7 (by decide)
  have hx8 := hx 8 (by decide)
  have hx9 := hx 9 (by decide)
  have hx10 := hx 10 (by decide)
  have hx11 := hx 11 (by decide)
  have hx12 := hx 12 (by decide)
  have hx13 := hx 13 (by decide)
  have hx14 := hx 14 (by decide)
  have hx15 := hx 15 (by decide)
  simp only [getElem!_pos flags 0 (by decide)] at hf0
  simp only [getElem!_pos flags 1 (by decide)] at hf1
  simp only [getElem!_pos flags 2 (by decide)] at hf2
  simp only [getElem!_pos flags 3 (by decide)] at hf3
  simp only [getElem!_pos flags 4 (by decide)] at hf4
  simp only [getElem!_pos flags 5 (by decide)] at hf5
  simp only [getElem!_pos flags 6 (by decide)] at hf6
  simp only [getElem!_pos flags 7 (by decide)] at hf7
  simp only [getElem!_pos flags 8 (by decide)] at hf8
  simp only [getElem!_pos flags 9 (by decide)] at hf9
  simp only [getElem!_pos flags 10 (by decide)] at hf10
  simp only [getElem!_pos flags 11 (by decide)] at hf11
  simp only [getElem!_pos flags 12 (by decide)] at hf12
  simp only [getElem!_pos flags 13 (by decide)] at hf13
  simp only [getElem!_pos flags 14 (by decide)] at hf14
  simp only [getElem!_pos flags 15 (by decide)] at hf15
  simp only [getElem!_pos xs 0 (by decide)] at hx0
  simp only [getElem!_pos xs 1 (by decide)] at hx1
  simp only [getElem!_pos xs 2 (by decide)] at hx2
  simp only [getElem!_pos xs 3 (by decide)] at hx3
  simp only [getElem!_pos xs 4 (by decide)] at hx4
  simp only [getElem!_pos xs 5 (by decide)] at hx5
  simp only [getElem!_pos xs 6 (by decide)] at hx6
  simp only [getElem!_pos xs 7 (by decide)] at hx7
  simp only [getElem!_pos xs 8 (by decide)] at hx8
  simp only [getElem!_pos xs 9 (by decide)] at hx9
  simp only [getElem!_pos xs 10 (by decide)] at hx10
  simp only [getElem!_pos xs 11 (by decide)] at hx11
  simp only [getElem!_pos xs 12 (by decide)] at hx12
  simp only [getElem!_pos xs 13 (by decide)] at hx13
  simp only [getElem!_pos xs 14 (by decide)] at hx14
  simp only [getElem!_pos xs 15 (by decide)] at hx15
  simp only [chooseBit, hr, List.foldr, Witgen.FExpr.eval, Witgen.BExpr.eval]
  simp only [getElem!_pos flags 0 (by decide)]
  simp only [getElem!_pos flags 1 (by decide)]
  simp only [getElem!_pos flags 2 (by decide)]
  simp only [getElem!_pos flags 3 (by decide)]
  simp only [getElem!_pos flags 4 (by decide)]
  simp only [getElem!_pos flags 5 (by decide)]
  simp only [getElem!_pos flags 6 (by decide)]
  simp only [getElem!_pos flags 7 (by decide)]
  simp only [getElem!_pos flags 8 (by decide)]
  simp only [getElem!_pos flags 9 (by decide)]
  simp only [getElem!_pos flags 10 (by decide)]
  simp only [getElem!_pos flags 11 (by decide)]
  simp only [getElem!_pos flags 12 (by decide)]
  simp only [getElem!_pos flags 13 (by decide)]
  simp only [getElem!_pos flags 14 (by decide)]
  simp only [getElem!_pos flags 15 (by decide)]
  simp only [getElem!_pos xs 0 (by decide)]
  simp only [getElem!_pos xs 1 (by decide)]
  simp only [getElem!_pos xs 2 (by decide)]
  simp only [getElem!_pos xs 3 (by decide)]
  simp only [getElem!_pos xs 4 (by decide)]
  simp only [getElem!_pos xs 5 (by decide)]
  simp only [getElem!_pos xs 6 (by decide)]
  simp only [getElem!_pos xs 7 (by decide)]
  simp only [getElem!_pos xs 8 (by decide)]
  simp only [getElem!_pos xs 9 (by decide)]
  simp only [getElem!_pos xs 10 (by decide)]
  simp only [getElem!_pos xs 11 (by decide)]
  simp only [getElem!_pos xs 12 (by decide)]
  simp only [getElem!_pos xs 13 (by decide)]
  simp only [getElem!_pos xs 14 (by decide)]
  simp only [getElem!_pos xs 15 (by decide)]
  simp only [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf11, hf12, hf13, hf14, hf15, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15]












end Solution.BabyJubJubScalarMulGF2.ResidueShadow
