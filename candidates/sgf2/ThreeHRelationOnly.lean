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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OddGF2ThreeHUnpack
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ThreeHIRMetadata

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open GroupLaw MontCurve MontComplete GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] reduceProgramThreeH reduceBitsThreeH

def reduceWitnessThreeH (k : Word 254) : Circuit K (Word 126 × Word 126 × Word 127 × Wire) := do
  let raw ← allocWord 380 (sealIR (reduceProgramThreeH k))
  pure (unpack raw)

-- This is only the relation-checking prefix, not the bounded odd-axis component.






theorem reduceWitnessThreeH_checked {aff : Prop} (k : Word 254) :
    Checked aff (reduceWitnessThreeH k) (fun r =>
      GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2.1 ∧ GF2Core.AffineW r.2.2.1 ∧ Affine r.2.2.2) :=
  Checked.bind (allocReduceProgramThreeH_checked k) fun w hw =>
    Checked.pure (unpack w) fun h => by
      refine ⟨?_, ?_, ?_, hw h 379 (by decide)⟩ <;> intro i hi <;>
        simp only [unpack, Vector.getElem_ofFn] <;> exact hw h _ _

theorem reduceWitnessThreeH_safe {m : ℕ} (k : Word 254) (hk : ReadsW m k) :
    Safe m (reduceWitnessThreeH k) (fun j r =>
      ReadsW j r.1 ∧ ReadsW j r.2.1 ∧ ReadsW j r.2.2.1 ∧ Reads j r.2.2.2) := by
  refine Safe.bind (allocReduceProgramThreeH_safe k hk) fun j _ w hw =>
    Safe.pure (unpack w) fun l hl => ?_
  have h := hw.mono hl
  refine ⟨?_, ?_, ?_, h 379 (by decide)⟩ <;> intro i hi <;>
    simp only [unpack, Vector.getElem_ofFn] <;> exact h _ _





theorem reduceWitnessThreeH_sound (e : Environment K) (k : Word 254) :
    soundJudge e (reduceWitnessThreeH k) (fun _ => True) :=
  soundJudge.bind (allocWord_sound e 380 _) fun raw _ => soundJudge.pure (unpack raw) trivial














end Solution.BabyJubJubScalarMulGF2.Short
