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
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortTable
import Solution.BabyJubJubScalarMulGF2.ShortTorsionMath
import Solution.BabyJubJubScalarMulGF2.WeierWitgen

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Witgen GF2WitgenRns GF2RnsExtra WeierWitgen

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- A fixed generator of the eight-torsion used to shift all table entries. -/
def tagT : Point :=
  ⟨17545522957889784193459637215142187266023652151580582754000402781682644312291,
   17061719626832259898845741003733890968968767993363194771977168648564009544074⟩

theorem tagT_on : OnCurve tagT := by unfold OnCurve tagT; decide

theorem tagT_double : add tagT tagT = P4 := by
  rw [add_eq_iff tagT_on tagT_on]
  unfold tagT P4 x4 x4Nat
  decide

theorem tag_two (P : Point) : smul 2 P = add P P := by
  simp only [smul, GroupLaw.zero_add]

theorem tag_four (P : Point) (hP : OnCurve P) :
    smul 4 P = add (add P P) (add P P) := by
  rw [show 4 = 2*2 by decide, smul_mul hP, tag_two, tag_two]

theorem tagT_four : smul 4 tagT = order2 := by
  rw [tag_four tagT tagT_on, tagT_double]
  exact add_P4_P4

private theorem tagZero (n : ℕ) : smul n zero = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smul, ih, GroupLaw.zero_add]

private theorem tagOrder2 : smul order order2 = order2 := by
  have hn : order = order/2 * 2 + 1 := by decide
  conv_lhs => rw [hn]
  rw [smul_add order2_onCurve, smul_mul order2_onCurve, tag_two, add_order2_self, tagZero,
      smul_one, GroupLaw.zero_add]

def tagAt (P Q : Point) (i j : ℕ) : Point := add tagT (smul 2 (joint P Q i j))

theorem tagAt_on {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (i j : ℕ) :
    OnCurve (tagAt P Q i j) := add_onCurve tagT_on (smul_onCurve (joint_on hP hQ i j) 2)

/-- Keeping four times the geometric accumulator avoids tracking which of
    the two offsets occurs at the first digit. -/
structure Tagged (Z A : Point) : Prop where
  on : OnCurve A
  quad : smul 4 A = add order2 (smul 8 Z)

theorem tagAt_ok {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (i j : ℕ) :
    Tagged (joint P Q i j) (tagAt P Q i j) := by
  refine ⟨tagAt_on hP hQ i j, ?_⟩
  have h := joint_on hP hQ i j
  unfold tagAt
  rw [smul_add_point tagT_on (smul_onCurve h 2), tagT_four, ← smul_mul h]

theorem tagAt_zero (P Q : Point) : tagAt P Q 0 0 = tagT := by
  simp only [tagAt, joint, smul, GroupLaw.add_zero]

theorem tagAt_right {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (i j : ℕ) :
    add (tagAt P Q i j) (smul 2 P) = tagAt P Q (i+1) j := by
  unfold tagAt
  have h := joint_on hP hQ i j
  rw [GroupLaw.add_assoc tagT_on (smul_onCurve h 2) (smul_onCurve hP 2),
      ← smul_add_point h hP]
  have h1 : joint P Q 1 0 = P := by simp only [joint, smul, GroupLaw.zero_add, GroupLaw.add_zero]
  rw [← show add (joint P Q i j) P = joint P Q (i+1) j by
    simpa only [h1, Nat.add_zero] using joint_add hP hQ i j 1 0]

theorem tagAt_down {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) (i j : ℕ) :
    add (tagAt P Q i j) (smul 2 Q) = tagAt P Q i (j+1) := by
  unfold tagAt
  have h := joint_on hP hQ i j
  rw [GroupLaw.add_assoc tagT_on (smul_onCurve h 2) (smul_onCurve hQ 2),
      ← smul_add_point h hQ]
  have h1 : joint P Q 0 1 = Q := by simp only [joint, smul, GroupLaw.zero_add]
  rw [← show add (joint P Q i j) Q = joint P Q i (j+1) by
    simpa only [h1, Nat.add_zero] using joint_add hP hQ i j 0 1]

theorem Tagged.advance {P Q A : Point} {i j : ℕ} (hP : OnCurve P) (hQ : OnCurve Q)
    (ha : Tagged (joint P Q i j) A) (a b : ℕ) :
    Tagged (joint P Q (4*i+a) (4*j+b))
      (add (add (add A A) (add A A)) (tagAt P Q a b)) := by
  rw [← tag_four A ha.on]
  have hc := tagAt_ok hP hQ a b
  have hZ := joint_on hP hQ i j
  have hD := joint_on hP hQ a b
  have hE : smul 4 order2 = zero := by
    rw [tag_four order2 order2_onCurve, add_order2_self, GroupLaw.zero_add]
  have h4 : smul 4 (joint P Q i j) = joint P Q (4*i) (4*j) := by
    rw [tag_four _ hZ, joint_double hP hQ, joint_double hP hQ,
        show 2*(2*i) = 4*i by omega, show 2*(2*j) = 4*j by omega]
  refine ⟨add_onCurve (smul_onCurve ha.on 4) hc.on, ?_⟩
  rw [smul_add_point (smul_onCurve ha.on 4) hc.on, ha.quad, hc.quad,
      smul_add_point order2_onCurve (smul_onCurve hZ 8), hE, GroupLaw.zero_add,
      ← smul_mul hZ, show 4*8 = 8*4 by decide, smul_mul hZ, h4,
      ← joint_add hP hQ (4*i) (4*j) a b,
      smul_add_point (joint_on hP hQ _ _) hD]
  have hX := smul_onCurve (joint_on hP hQ (4*i) (4*j)) 8
  rw [← GroupLaw.add_assoc hX order2_onCurve (smul_onCurve hD 8),
      GroupLaw.add_comm _ order2, GroupLaw.add_assoc order2_onCurve hX (smul_onCurve hD 8)]

theorem Tagged.finish {Z A : Point} (hZ : OnCurve Z) (ha : Tagged Z A) :
    smul 4 A = order2 ↔ smul 8 Z = zero := by
  rw [ha.quad]
  constructor
  · intro h
    have hh := congrArg (add order2) h
    rwa [← GroupLaw.add_assoc order2_onCurve order2_onCurve (smul_onCurve hZ 8),
         add_order2_self, GroupLaw.zero_add] at hh
  · intro h
    rw [h, GroupLaw.add_zero]

abbrev TagAnn := ∀ {X : Point}, OnCurve X → smul (8*order) X = zero

theorem Tagged.mark {Z A : Point} (hZ : OnCurve Z) (ha : Tagged Z A) (ann : TagAnn) :
    smul order (smul 4 A) = order2 := by
  rw [ha.quad, smul_add_point order2_onCurve (smul_onCurve hZ 8), tagOrder2,
      ← smul_mul hZ, Nat.mul_comm order 8, ann hZ, GroupLaw.add_zero]

theorem Tagged.nonzero {Z A : Point} (hZ : OnCurve Z) (ha : Tagged Z A) (ann : TagAnn) :
    add (add A A) (add A A) ≠ zero := by
  rw [← tag_four A ha.on]
  intro hz
  have h := ha.mark hZ ann
  rw [hz, tagZero] at h
  exact order2_ne_zero h.symm

theorem tag_regular {A : Point} {m : MontRep} (ha : OnCurve A) (hm : WeierRepValid A m)
    (h : add A A ≠ zero) : m.isInf = false ∧ m.v ≠ 0 := by
  have hw : MontRepValid A ⟨m.u - A3, m.v, m.isInf⟩ := hm
  have hi : m.isInf = false := by
    apply Bool.eq_false_iff.mpr
    intro hi
    have he := (montRepValid_isInf_iff hw).mp hi
    exact h (by rw [he, GroupLaw.zero_add])
  refine ⟨hi, fun hv => h ?_⟩
  rw [(montRepValid_v_eq_zero_iff ha hw hi).mp hv, add_order2_self]

theorem Tagged.nonzero2 {Z A : Point} (hZ : OnCurve Z) (ha : Tagged Z A) (ann : TagAnn) :
    add A A ≠ zero := by
  intro hz
  exact ha.nonzero hZ ann (by rw [hz, GroupLaw.zero_add])

end Solution.BabyJubJubScalarMulGF2.Short

