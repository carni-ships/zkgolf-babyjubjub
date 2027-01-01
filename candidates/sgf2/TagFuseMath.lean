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
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Solution.BabyJubJubScalarMulGF2.MontComplete
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.WeierCurve

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree
open GF2Witgen GF2WitgenRns GF2RnsExtra WeierWitgen

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem fuseDistinctCore {X B : Point} {m t : MontRep}
    (hX : OnCurve X) (hB : OnCurve B) (hx : X ≠ zero) (hbb : add B B ≠ zero)
    (hx4 : smul (4*order) X = zero) (hb4 : smul (4*order) B = order2)
    (hm : WeierRepValid X m) (ht : WeierRepValid B t) :
    m.isInf = false ∧ t.isInf = false ∧ m.u ≠ t.u := by
  have hm' : MontRepValid X ⟨m.u - A3, m.v, m.isInf⟩ := hm
  have ht' : MontRepValid B ⟨t.u - A3, t.v, t.isInf⟩ := ht
  have hi : m.isInf = false :=
    Bool.eq_false_iff.mpr fun he => hx ((montRepValid_isInf_iff hm').mp he)
  have hj := (tag_regular hB ht hbb).1
  refine ⟨hi, hj, fun he => ?_⟩
  have hb : B ≠ zero := fun h => hbb (by rw [h, GroupLaw.zero_add])
  have hb2 : B ≠ order2 := fun h => hbb (by rw [h, add_order2_self])
  have hx2 : X ≠ order2 := by
    intro h
    apply hb2
    apply (montRepValid_u_eq_zero_iff hB ht' hj).mp
    change t.u - A3 = 0
    rw [← he]
    exact (montRepValid_u_eq_zero_iff hX hm' hi).mpr h
  simp only [MontRepValid, hx, hx2, if_false] at hm'
  simp only [MontRepValid, hb, hb2, if_false] at ht'
  have hu : (edToMont X).u = (edToMont B).u := by rw [← hm'.2.1, ← ht'.2.1, he]
  rcases eq_or_edNeg_of_same_u hX hB
      (fun h => hx (onCurve_y_eq_one hX h))
      (fun h => hx2 ((onCurve_x_eq_zero hX h).resolve_left hx))
      (fun h => hb (onCurve_y_eq_one hB h))
      (fun h => hb2 ((onCurve_x_eq_zero hB h).resolve_left hb)) hu with h | h
  · rw [← h, hx4] at hb4
    exact order2_ne_zero hb4.symm
  · rw [h, smul_edNeg hX, hx4, edNeg_zero] at hb4
    exact order2_ne_zero hb4.symm

theorem tagFuse_intermediate {P B : Point} {wp wb : MontRep} {m xD : Fq}
    (hP : OnCurve P) (hB : OnCurve B)
    (hp : WeierRepValid P wp) (hb : WeierRepValid B wb)
    (hi : wp.isInf = false) (hj : wb.isInf = false) (hne : wp.u ≠ wb.u)
    (hm : m * (wb.u - wp.u) = wb.v - wp.v)
    (hd : xD = m ^ 2 - wp.u - wb.u) :
    WeierRepValid (add P B) ⟨xD, m * (wp.u - xD) - wp.v, false⟩ := by
  have hm' : (wb.u - wp.u) * m = wb.v - wp.v := by rw [mul_comm]; exact hm
  have h := weierAddComplete_spec hP hB hp hb (lam := m)
    (by simp [hi, hj, hne, hm']) hd rfl
  simpa [hi, hj, hne] using h

theorem tagFuse_field {P B : Point} {wp wb : MontRep} {m n xD xE yE : Fq}
    (hP : OnCurve P) (hB : OnCurve B)
    (hp : WeierRepValid P wp) (hb : WeierRepValid B wb)
    (hi : wp.isInf = false) (hj : wb.isInf = false)
    (hne : wp.u ≠ wb.u) (hneD : wp.u ≠ xD)
    (hm : m * (wb.u - wp.u) = wb.v - wp.v)
    (hd : xD = m ^ 2 - wp.u - wb.u)
    (hn : (m + n) * (wp.u - xD) = 2 * wp.v)
    (he : xE = n ^ 2 - wp.u - xD)
    (hy : yE = n * (wp.u - xE) - wp.v) :
    WeierRepValid (add P (add P B)) ⟨xE, yE, false⟩ := by
  let yD := m * (wp.u - xD) - wp.v
  have hD : WeierRepValid (add P B) ⟨xD, yD, false⟩ := by
    exact tagFuse_intermediate hP hB hp hb hi hj hne hm hd
  have hn' : (xD - wp.u) * n = yD - wp.v := by dsimp [yD]; linear_combination -hn
  have h := weierAddComplete_spec hP (add_onCurve hP hB) hp hD (lam := n)
    (by simp [hi, hneD, hn']) he hy
  simpa [hi, hneD] using h

private theorem fuse_zero_smul (n : ℕ) : smul n zero = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [smul, ih, GroupLaw.zero_add]

theorem tagFuse_first {Z A D B : Point} {wp wb : MontRep}
    (hZ : OnCurve Z) (hD : OnCurve D) (ha : Tagged Z A) (hb : Tagged D B)
    (ann : TagAnn) (hp : WeierRepValid (add A A) wp) (hbw : WeierRepValid B wb) :
    wp.isInf = false ∧ wb.isInf = false ∧ wp.u ≠ wb.u := by
  have hP : OnCurve (add A A) := add_onCurve ha.on ha.on
  have hP4 : smul (4 * order) (add A A) = zero := by
    rw [← tag_two, ← smul_mul ha.on]
    have hnum : 4 * order * 2 = 8 * order := by omega
    rw [hnum, ann ha.on]
  have hB4 : smul (4 * order) B = order2 := by
    rw [Nat.mul_comm 4 order, smul_mul hb.on, hb.mark hD ann]
  exact fuseDistinctCore hP hb.on (ha.nonzero2 hZ ann) (hb.nonzero2 hD ann)
    hP4 hB4 hp hbw

theorem tagFuse_den {Z A D B : Point} {wp wd : MontRep}
    (hZ : OnCurve Z) (hD : OnCurve D) (ha : Tagged Z A) (hb : Tagged D B)
    (ann : TagAnn) (hp : WeierRepValid (add A A) wp)
    (hd : WeierRepValid (add (add A A) B) wd) :
    wp.isInf = false ∧ wd.isInf = false ∧ wp.u ≠ wd.u := by
  let P := add A A
  let C := add P B
  have hP : OnCurve P := add_onCurve ha.on ha.on
  have hC : OnCurve C := add_onCurve hP hb.on
  have hP0 : P ≠ zero := ha.nonzero2 hZ ann
  have hP4 : smul (4 * order) P = zero := by
    change smul (4 * order) (add A A) = zero
    rw [← tag_two, ← smul_mul ha.on]
    have hnum : 4 * order * 2 = 8 * order := by omega
    rw [hnum, ann ha.on]
  have hB4 : smul (4 * order) B = order2 := by
    rw [Nat.mul_comm 4 order, smul_mul hb.on, hb.mark hD ann]
  have hC4 : smul (4 * order) C = order2 := by
    dsimp [C]
    rw [smul_add_point hP hb.on, hP4, hB4, GroupLaw.zero_add]
  have hC2 : add C C ≠ zero := by
    intro hz
    have he := hC4
    have hnum : 4 * order = (2 * order) * 2 := by omega
    rw [hnum, smul_mul hC, tag_two, hz, fuse_zero_smul] at he
    exact order2_ne_zero he.symm
  exact fuseDistinctCore hP hC hP0 hC2 hP4 hC4 hp hd

end Solution.BabyJubJubScalarMulGF2.Short
