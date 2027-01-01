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


section

namespace Solution.BabyJubJubScalarMulGF2.Short
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (order)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
open Solution.BabyJubJubScalarMulGF2.GF2Witgen

attribute [local irreducible] finalRegs bitsOut reduceBitsThreeH divmod ofNat lval WitgenNat.mul selectP mulP divmodP wordDigits
set_option maxHeartbeats 300000 in
theorem computesThreeHTail (k : Word 254) {S1 : Array (Step K)} {r : Registers}
    {x : ProverEnvironment K → Pair}
    (h : EvalsRegs S1 r x) (hvalid : ∀ e, ValidThreeH (reduceValue k e) (x e))
    (hsmall : ∀ e, (x e).v < threeH) :
    ComputesV S1 (tailP k r) (fun e => bitsVec (x e) (quotient (reduceValue k e) (x e))) := by
  unfold tailP
  refine Computes.bind (computesBig_selectP _ _ _ h.v (evalsBig_constDigits 0 8) h.neg
    (by rw [h.v.length_ofNat,(evalsBig_constDigits (K := K) (S := S1) 0 8).length_ofNat]))
    fun S2 plus h2 hp => ?_
  have hw : EvalsBig S2 (wordDigits k) (fun e => ofNat (reduceValue k e) 8) :=
    (evalsBig_wordDigits k).congr (fun _ => rfl)
  refine Computes.bind (computesBig_mulP _ _ hw (h.b.mono h2))
    fun S3 product h3 hm => ?_
  refine Computes.bind (computesBig_addP _ _ _ hm (hp.mono h3)
    (EvalsU.uc 0 (by decide)) (fun _ => GF2Witgen.base_pos)) fun S4 num h4 hn => ?_
  refine Computes.bind (computesPair_divmodP _ _ 16 9 512
    (evalsBig_constDigits order 8) hn) fun S5 dm h5 hd => ?_
  have ext := ((h2.trans h3).trans h4).trans h5
  refine Computes.pure (evalsThreeHBits (k := reduceValue k)
    ⟨h.u.mono ext,h.v.mono ext,h.a.mono ext,h.b.mono ext,h.neg.mono ext⟩ hvalid hd.1 ?_)
  intro e
  exact quotientThreeHDigits (reduceValue k e) (x e) (wordVal_lt e.toEnvironment k) (hvalid e) (hsmall e)


end Solution.BabyJubJubScalarMulGF2.Short

end

section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WitgenNat
open Solution.BabyJubJubScalarMulGF2.WitgenBigNat
attribute [local irreducible] tailP bitsVec quotient
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000 in
theorem computesThreeHCompose (k : Word 254) (p : M K Registers)
    (x : ProverEnvironment K → Pair)
    (hp : Computes EvalsRegs #[] p x)
    (hv : ∀ e, ValidThreeH (reduceValue k e) (x e))
    (hs : ∀ e, (x e).v < threeH) :
    ComputesV #[] (do let r ← p; tailP k r)
      (fun e => bitsVec (x e) (quotient (reduceValue k e) (x e))) := by
  exact Computes.bind hp (fun _ _ _ hr => computesThreeHTail k hr hv hs)
end Solution.BabyJubJubScalarMulGF2.Short

end
