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
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.OddGF2CheapShadow
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Shadow


section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddShadowExpr_eval (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (i : Fin 508) (env : ProverEnvironment K)
    (d : Fin 8) (neg : Bool)
    (hf : ∀ j : ℕ, j < 8 → Expression.eval env.toEnvironment flags[j]! = if j = d.val then 1 else 0)
    (hs : Expression.eval env.toEnvironment sign = if neg then 1 else 0) :
    FExpr.eval {env := env} (oddShadowExpr flags sign rows i) =
      Expression.eval env.toEnvironment (oddShadowColumns (if neg then rows[d].2 else rows[d].1))[i] := by
  have hp : ∀ j : ℕ, j < 16 → Expression.eval env.toEnvironment (oddShadowFlags16 flags)[j]! = if j = d.val then 1 else 0 := by
    intro j hj
    rw [getElem!_pos (oddShadowFlags16 flags) j hj]
    by_cases h : j < 8
    · simpa only [oddShadowFlags16, Vector.getElem_ofFn, dif_pos h, getElem!_pos flags j h] using hf j h
    · have hn : j ≠ d.val := by omega
      simp only [oddShadowFlags16, Vector.getElem_ofFn, dif_neg h, if_neg hn]
      rfl
  let pos : Word 16 := Vector.ofFn fun j => if h : j.val < 8 then (oddShadowColumns (rows[j.val]).1)[i] else 0
  let minus : Word 16 := Vector.ofFn fun j => if h : j.val < 8 then (oddShadowColumns (rows[j.val]).2)[i] else 0
  have p := chooseBit_eval (oddShadowFlags16 flags) pos {env := env} ⟨d.val, by omega⟩ hp
  have m := chooseBit_eval (oddShadowFlags16 flags) minus {env := env} ⟨d.val, by omega⟩ hp
  cases neg <;> simp_all [oddShadowExpr, FExpr.eval, BExpr.eval, pos, minus, Vector.getElem_ofFn, d.isLt]

end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384





end GF2BatchTileTree

end
