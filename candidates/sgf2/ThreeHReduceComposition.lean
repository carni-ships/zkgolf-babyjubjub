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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OddGF2ThreeHStep
import Solution.BabyJubJubScalarMulGF2.OddGF2ThreeHTail


section


namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
attribute [local irreducible] finalRegsThreeH tailP bitsVec quotient reduceValue threeH
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem computesReduceProgramThreeH_of_final (k : Word 254)
    (x : ProverEnvironment K → Pair)
    (hp : Computes EvalsRegs #[] (finalRegsThreeH k) x)
    (hv : ∀ e, ValidThreeH (reduceValue k e) (x e))
    (hs : ∀ e, (x e).v < threeH) :
    ComputesV #[] (reduceProgramThreeH k)
      (fun e => bitsVec (x e) (quotient (reduceValue k e) (x e))) := by
  change ComputesV #[] (do let r ← finalRegsThreeH k; tailP k r) _
  exact computesThreeHCompose k (finalRegsThreeH k) x hp hv hs
theorem evalSealedReduceProgramThreeH_of_computes (k : Word 254)
    (x : ProverEnvironment K → Vector K 380)
    (h : ComputesV #[] (reduceProgramThreeH k) x) (e : ProverEnvironment K) :
    (sealIR (reduceProgramThreeH k)).eval e = x e := by
  rw [sealIR_eq]
  exact h.toIR e
end Solution.BabyJubJubScalarMulGF2.Short

end

section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
attribute [local irreducible] reduceProgramThreeH reduceBitsThreeH reduceValue
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem computesReduceProgramThreeH_of_identified (k : Word 254)
    (x : ProverEnvironment K → Pair)
    (hp : Computes EvalsRegs #[] (finalRegsThreeH k) x)
    (hv : ∀ e, ValidThreeH (reduceValue k e) (x e))
    (hs : ∀ e, (x e).v < threeH)
    (hid : ∀ e, bitsVec (x e) (quotient (reduceValue k e) (x e)) =
      reduceBitsThreeH (reduceValue k e)) :
    ComputesV #[] (reduceProgramThreeH k) (fun e => reduceBitsThreeH (reduceValue k e)) := by
  have h := computesReduceProgramThreeH_of_final k x hp hv hs
  rw [show (fun e => bitsVec (x e) (quotient (reduceValue k e) (x e))) =
    (fun e => reduceBitsThreeH (reduceValue k e)) from funext hid] at h
  exact h

theorem evalSealedReduceProgramThreeH_of_result (k : Word 254)
    (h : ComputesV #[] (reduceProgramThreeH k) (fun e => reduceBitsThreeH (reduceValue k e)))
    (e : ProverEnvironment K) :
    (sealIR (reduceProgramThreeH k)).eval e = reduceBitsThreeH (reduceValue k e) := by
  exact evalSealedReduceProgramThreeH_of_computes k _ h e
end Solution.BabyJubJubScalarMulGF2.Short

end
