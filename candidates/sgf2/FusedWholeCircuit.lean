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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.FastRns
import Solution.BabyJubJubScalarMulGF2.FusedWhole
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section




namespace Solution.BabyJubJubScalarMulGF2.FusedWholeCircuit
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open Challenge.CostR1CS
open GF2Core GF2Witgen GF2WitgenRns WeierWitgen WitgenNat WitgenBigNat MontIR
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep GF2RnsExtra
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def ir (m xp xd yp : Word 254) : Witgen.WitgenIR K 510 := sealIR (FusedWhole.program m xp xd yp)
theorem isIR_ir (m xp xd yp : Word 254) : Challenge.WitgenIR.IsIR (ir m xp xd yp) := isIR_sealIR _
theorem eval_ir (m xp xd yp : Word 254) (env : ProverEnvironment K) :
    (ir m xp xd yp).eval env = FusedWhole.value m xp xd yp env := by
  rw [ir, sealIR_eq]
  exact (FusedWhole.computes_program #[] m xp xd yp).toIR env





private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl


end Solution.BabyJubJubScalarMulGF2.FusedWholeCircuit

end

section

namespace Solution.BabyJubJubScalarMulGF2.FusedDigits
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Witgen GF2WitgenRns WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] WitgenNat.divmod

theorem ofNat_lval_take (xs : List ℕ) (hb : Bounded xs) : ∀ k, k ≤ xs.length →
    ofNat (lval xs) k = xs.take k := by
  intro k
  induction k generalizing xs with
  | zero => simp [ofNat]
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons d ds =>
      intro hlen
      have hd : d < base := hb d List.mem_cons_self
      have hs : Bounded ds := fun x hx => hb x (List.mem_cons_of_mem _ hx)
      have hlen' : k ≤ ds.length := by simp at hlen; omega
      simp only [ofNat, lval_cons]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hd, Nat.mul_mod_right, Nat.add_zero, Nat.mod_eq_of_lt hd]
      rw [Nat.add_comm d, Nat.mul_add_div, Nat.div_eq_of_lt hd, Nat.add_zero, ih ds hs hlen']
      simp
      exact WitgenNat.base_pos

theorem y3_digits (m xp xd yp : Word 254) (env : ProverEnvironment K) :
    ((FusedPrefix.y3Value m xp xd yp env).2.take 8) =
    ofNat (montY3SubRaw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
      (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).1 8 := by
  have h := (FusedPrefix.computes_y3 #[] m xp xd yp).2.2.bounded env
  have hlen : 8 ≤ (FusedPrefix.y3Value m xp xd yp env).2.length := by
    have h' := FusedBindClosed.y3_rem_length m xp xd yp env
    rw [List.length_take] at h'
    omega
  change (FusedPrefix.y3Value m xp xd yp env).2.take 8 =
    ofNat (lval (FusedPrefix.y3Value m xp xd yp env).2) 8
  exact (ofNat_lval_take _ h 8 hlen).symm
end Solution.BabyJubJubScalarMulGF2.FusedDigits

end
