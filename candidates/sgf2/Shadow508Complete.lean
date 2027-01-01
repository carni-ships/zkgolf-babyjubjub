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
import Solution.BabyJubJubScalarMulGF2.HighWindowBothLoop
import Solution.BabyJubJubScalarMulGF2.OddGF2CheapShadow
import Solution.BabyJubJubScalarMulGF2.OddGF2CheapShadowEval
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Shadow508

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000


theorem shadow508IR_eval (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (env : ProverEnvironment K)
    (d : Fin 8) (neg : Bool)
    (hf : ∀ j : ℕ, j < 8 → Expression.eval env.toEnvironment flags[j]! = if j = d.val then 1 else 0)
    (hs : Expression.eval env.toEnvironment sign = if neg then 1 else 0) :
    ∀ i : Fin 508, ((shadow508IR flags sign rows).eval env)[i.val] =
      Expression.eval env.toEnvironment (oddShadowColumns (if neg then rows[d].2 else rows[d].1))[i] := by
  intro i
  unfold shadow508IR
  rw [Witgen.WitgenIR.getElem_eval_ofFExprs]
  simp only [Vector.getElem_ofFn]
  exact oddShadowExpr_eval flags sign rows i env d neg hf hs







end GF2BatchTileTree
