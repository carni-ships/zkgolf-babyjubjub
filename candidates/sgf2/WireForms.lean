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
namespace Solution.BabyJubJubScalarMulGF2.GF2Batch
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open GF2Core WeierTable17
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure WireLaw (Q : Wire → Prop) : Prop where
  const : ∀ c : K, Q (.const c)
  add : ∀ {x y}, Q x → Q y → Q (x+y)
  sub : ∀ {x y}, Q x → Q y → Q (x-y)

def WordQ (Q : Wire → Prop) {n : ℕ} (w : Word n) : Prop := ∀ i (hi : i < n), Q w[i]
def MatrixQ (Q : Wire → Prop) {n m : ℕ} (v : Vector (Word m) n) : Prop := ∀ i (hi : i < n), WordQ Q v[i]

theorem affineLaw : WireLaw Affine := ⟨affine_const, affine_add, fun hx hy => affine_add hx hy.neg⟩
theorem readsLaw (n : ℕ) : WireLaw (Reads n) := ⟨Reads.const n, Reads.add, fun hx hy => Reads.add hx (Reads.mul (Reads.const n _) hy)⟩










end Solution.BabyJubJubScalarMulGF2.GF2Batch
