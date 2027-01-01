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
import Solution.BabyJubJubScalarMulGF2.OddGF2ShadowChoiceInvariant
import Solution.BabyJubJubScalarMulGF2.OddGF2ShadowInputReads
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Shadow


section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def oddShadowChoiceWord509 (rows : Vector (MontWire × MontWire) 8) (i : Fin 508) (neg : Bool) : Word 16 :=
  Vector.ofFn fun j => if h : j.val < 8 then (oddShadowColumns (if neg then rows[j.val].2 else rows[j.val].1))[i.val] else 0

theorem oddShadowChoiceWord509_reads {n : ℕ} (rows : Vector (MontWire × MontWire) 8) (i : Fin 508) (neg : Bool)
    (hr : ∀ j (hj : j < 8), ReadsM n rows[j].1 ∧ ReadsM n rows[j].2) :
    ReadsW n (oddShadowChoiceWord509 rows i neg) := by
  intro j hj
  by_cases h : j < 8
  · simp only [oddShadowChoiceWord509, Vector.getElem_ofFn, dif_pos h]
    apply oddShadowColumns_reads
    cases neg with
    | false => exact (hr j h).1
    | true => exact (hr j h).2
  · simpa [oddShadowChoiceWord509, Vector.getElem_ofFn, h] using (show Reads n (0 : Wire) from fun _ _ _ => rfl)

end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddShadowExpr_invariant509 {n : ℕ} (flags : Word 8) (sign : Wire)
    (rows : Vector (MontWire × MontWire) 8) (i : Fin 508)
    (hf : ReadsW n flags) (hs : Reads n sign)
    (hr : ∀ j (hj : j < 8), ReadsM n rows[j].1 ∧ ReadsM n rows[j].2)
    (env env' : ProverEnvironment K) (h : ProverEnvironment.AgreesBelow n env env') :
    FExpr.eval {env := env} (oddShadowExpr flags sign rows i) =
      FExpr.eval {env := env'} (oddShadowExpr flags sign rows i) := by
  have hflags := oddShadowFlags16_reads flags hf
  have hp := oddShadowChoice_invariant509 (oddShadowFlags16 flags) (oddShadowChoiceWord509 rows i false)
    hflags (oddShadowChoiceWord509_reads rows i false hr) env env' h
  have hn := oddShadowChoice_invariant509 (oddShadowFlags16 flags) (oddShadowChoiceWord509 rows i true)
    hflags (oddShadowChoiceWord509_reads rows i true hr) env env' h
  have he := hs env env' h
  simp only [oddShadowExpr, FExpr.eval, BExpr.eval, he]
  simp only [oddShadowChoiceWord509, if_true] at hp hn
  simp only [if_true]
  rw [hn, hp]
  by_cases hx : Expression.eval env'.toEnvironment sign = 1 <;> simp [hx]
end GF2BatchTileTree

end
