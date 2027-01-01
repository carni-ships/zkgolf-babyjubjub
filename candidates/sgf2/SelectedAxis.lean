import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwapSound
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem swap_selected_axis (e : Environment K) (s : Wire) (p q : MontWire) (r : MontWire × MontWire)
    (hr : OddSwapPointValues e s p q r) :
      wordVal e (if s.eval e = 1 then r.2 else r.1).1 = wordVal e q.1 ∧
      wordVal e (if s.eval e = 1 then r.2 else r.1).2.1 = wordVal e q.2.1 ∧
      (if s.eval e = 1 then r.2 else r.1).2.2.eval e = q.2.2.eval e := by
  unfold OddSwapPointValues at hr
  by_cases h : s.eval e = 1
  · simp only [h, if_true] at hr ⊢
    exact ⟨hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  · simp only [h, if_false] at hr ⊢
    exact ⟨hr.1, hr.2.1, hr.2.2.1⟩

theorem selected_axis_identity {α : Type} (s : Wire) (e : Environment K) (P Q : α) :
    (if s.eval e = 1 then (if s.eval e = 1 then Q else P)
      else (if s.eval e = 1 then P else Q)) = Q := by
  split <;> simp_all only [if_true, if_false]



end GF2OddAxisIntegrate
