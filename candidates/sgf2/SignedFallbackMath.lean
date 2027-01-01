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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagGridFastBranch
import Solution.BabyJubJubScalarMulGF2.TagGridFastMath

namespace Solution.BabyJubJubScalarMulGF2.Short
open Specs.BabyJubJub (Point OnCurve add zero order)
open GroupLaw MontCurve MontComplete
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open GF2Core GF2Arith GF2MontHelpers GF2MontComplete GF2RnsVec GF2MontHelpersRns
open GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
set_option maxRecDepth 8192

/-- Replace a point with trivial double by twice the fixed eight-torsion tag. -/
noncomputable def signedFallback (P : Point) : Point :=
  if smul 2 P = zero then smul 2 tagT else P

theorem signedFallback_on {P : Point} (hP : OnCurve P) : OnCurve (signedFallback P) := by
  unfold signedFallback
  split
  · exact smul_onCurve tagT_on 2
  · exact hP

theorem signedFallback_double {P : Point} (hP : OnCurve P) :
    smul 2 (signedFallback P) = if smul 2 P = zero then order2 else smul 2 P := by
  unfold signedFallback
  split
  · rw [← smul_mul tagT_on, show 2*2=4 by decide, tagT_four]
  · rfl

theorem signedFallback_double_ne_zero {P : Point} (hP : OnCurve P) :
    smul 2 (signedFallback P) ≠ zero := by
  rw [signedFallback_double hP]
  split
  · exact order2_ne_zero
  · assumption

private theorem signedZero (n : ℕ) : smul n zero = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smul, ih, GroupLaw.zero_add]

theorem signedFallback_eight {P : Point} (hP : OnCurve P) :
    smul 8 (signedFallback P) = smul 8 P := by
  unfold signedFallback
  split
  · rename_i h
    rw [← smul_mul tagT_on, show 8*2=4*4 by decide, smul_mul tagT_on,
      tagT_four, tag_four order2 order2_onCurve, add_order2_self, GroupLaw.zero_add]
    rw [show 8 = 4*2 by decide, smul_mul hP, h, signedZero]
  · rfl

theorem signedFallback_wire (e : Environment K)
    (P : Point) (p : MontRnsWire) (hP : OnCurve P)
    (hp : WeierRnsWireValid e (smul 2 P) p) :
    soundJudge e (fastGridFallback p)
      (WeierRnsWireValid e (smul 2 (signedFallback P))) := by
  apply soundJudge.weaken (fastGridFallback_sound e (smul 2 P) p hp)
  intro r hr
  have hi := fastGrid_inf_iff e (smul 2 P) p hp
  rw [signedFallback_double hP]
  simpa only [← hi] using hr

theorem signedFallback_wire_complete (e : ProverEnvironment K)
    (P : Point) (p : MontRnsWire) (hP : OnCurve P)
    (hp : WeierRnsWireValid e.toEnvironment (smul 2 P) p) :
    completeJudge e (fastGridFallback p)
      (WeierRnsWireValid e.toEnvironment (smul 2 (signedFallback P))) := by
  apply completeJudge.weaken (fastGridFallback_complete e (smul 2 P) p hp)
  intro r hr
  have hi := fastGrid_inf_iff e.toEnvironment (smul 2 P) p hp
  rw [signedFallback_double hP]
  simpa only [← hi] using hr





theorem tagAt_up {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (i j : ℕ) :
    add (tagAt P Q i (j+1)) (edNeg (smul 2 Q)) = tagAt P Q i j := by
  rw [← tagAt_down hP hQ i j,
      GroupLaw.add_assoc (tagAt_on hP hQ i j) (smul_onCurve hQ 2)
        (edNeg_onCurve (smul_onCurve hQ 2)),
      add_edNeg (smul_onCurve hQ 2), GroupLaw.add_zero]

theorem signedNeg_double_ne_zero {P : Point} (hP : OnCurve P)
    (hn : smul 2 P ≠ zero) : smul 2 (edNeg P) ≠ zero := by
  rw [smul_edNeg hP]
  intro hz
  apply hn
  simp only [edNeg, zero, Point.mk.injEq, neg_eq_zero] at hz
  cases hp : smul 2 P with
  | mk x y => simp_all [zero]





end Solution.BabyJubJubScalarMulGF2.Short
