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
import Solution.BabyJubJubScalarMulGF2.DiscardWeierToEd
import Solution.BabyJubJubScalarMulGF2.OddQDoubleSelect
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagFinishAffine
import Solution.BabyJubJubScalarMulGF2.TagGridFastMux
import Solution.BabyJubJubScalarMulGF2.TagTailPointHigh

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Solution.BabyJubJubScalarMulGF2 GF2Core Short GF2Witgen GF2Arith GF2MontHelpers GF2MontRnsStep WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer WeierWindow5Signed GF2Signed5Witgen
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
attribute [local irreducible] weierToEdCircuitDiscard

def integratedRemainderTailDiscard (overflow s : Wire) (p : MontRnsWire) (p2 q2 finish : MontRnsWire) (k : Word 254) : Circuit K (Var Output K) := do
  assertEqWire overflow 0
  let d ← oddQDoubleSelect s p2 q2
  OptTagFinish.tagFinishAffine finish
  let r ← OptOther10.tagTailPointHighRns p d k
  let xy ← weierToEdCircuitDiscard r
  pure ⟨xy.1, xy.2⟩

theorem integratedRemainderTailDiscard_safe {n : ℕ} (overflow s : Wire) (p : MontRnsWire)
    (p2 q2 finish : MontRnsWire) (k : Word 254)
    (hs : Reads n s) (hp : ReadsMR n p) (hp2 : ReadsMR n p2) (hq2 : ReadsMR n q2)
    (hf : ReadsMR n finish) (hk : ReadsW n k) :
    Safe n (integratedRemainderTailDiscard overflow s p p2 q2 finish k)
      (fun j xy => ReadsW j xy.x ∧ ReadsW j xy.y) := by
  unfold integratedRemainderTailDiscard
  refine Safe.bind (assertEqWire_safe n overflow 0) fun j hj _ _ => ?_
  refine Safe.bind (show Safe j (oddQDoubleSelect s p2 q2) ReadsMR from
    fastMux_safe s q2 p2 (hs.mono hj) (readsMR_mono hq2 hj) (readsMR_mono hp2 hj)) fun l hl d hd => ?_
  refine Safe.bind (OptTagFinish.safe finish) fun m hm _ _ => ?_
  refine Safe.bind (OptOther10.tagTailPointHighRns_safe p d k (readsMR_mono hp (hj.trans (hl.trans hm)))
    (readsMR_mono hd hm) (hk.mono (hj.trans (hl.trans hm)))) fun t ht r hr => ?_
  refine Safe.bind (weierToEdCircuitDiscard_safe r hr) fun u hu xy hxy => ?_
  exact Safe.pure _ fun v hv => ⟨hxy.1.mono hv, hxy.2.mono hv⟩


end GF2OddAxisIntegrate
