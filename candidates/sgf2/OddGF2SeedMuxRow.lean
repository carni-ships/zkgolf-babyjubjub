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
import Solution.BabyJubJubScalarMulGF2.OddGF2SeedSelectProof
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2Batch WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem oddSeedMuxPoint_row (e : Environment K) (f : Word 8) (d : Fin 8)
    (p : Fin 8 → Point)
    (h : ∀ i (hi : i < 8), f[i].eval e = if i = d.val then 1 else 0) :
    oddSeedMuxPoint e (oddSeedFlagBits f) p = p d := by
  have hone : (1 : K).val = 1 := by decide
  have hi := oddSeedFlagBits_onehot e f d h
  rcases f2_cases ((oddSeedFlagBits f).1.eval e) with h0 | h0 <;>
  rcases f2_cases ((oddSeedFlagBits f).2.1.eval e) with h1 | h1 <;>
  rcases f2_cases ((oddSeedFlagBits f).2.2.eval e) with h2 | h2 <;>
    fin_cases d <;> simp_all [oddSeedMuxPoint, hone] <;> omega
end GF2BatchTileTree
