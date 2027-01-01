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
import Solution.BabyJubJubScalarMulGF2.OddGF2SeedSelect

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2Batch WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The three mux controls decode exactly the unique one-hot row. -/
theorem oddSeedFlagBits_onehot (e : Environment K) (f : Word 8) (d : Fin 8)
    (h : ∀ i (hi : i < 8), f[i].eval e = if i = d.val then 1 else 0) :
    ((oddSeedFlagBits f).1.eval e).val +
      2 * ((oddSeedFlagBits f).2.1.eval e).val +
      4 * ((oddSeedFlagBits f).2.2.eval e).val = d.val := by
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  have h5 := h 5 (by omega)
  have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
  fin_cases d <;> simp_all [oddSeedFlagBits, Expression.eval] <;> decide
end GF2BatchTileTree
