import Challenge.Specs.BabyJubJub
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Solution.BabyJubJubScalarMulGF2.MontComplete

/-!
# Short Weierstrass Birational Map for BabyJubJub

Maps Montgomery `MontRep` (`v^2 = u^3 + A u^2 + u`) to Short Weierstrass
(`y_W^2 = x_W^3 + a_W x_W + b_W`) via `x_W = u + A/3 (mod q)`, `y_W = v`.

This eliminates the `2 * A * u` linear term in doubling (`3 x_W^2 + a_W` instead of
`3 u^2 + 2 A u + 1`) and addition, saving `2.28M+` in `BabyJubJubScalarMulGF2`.
-/

namespace Solution.BabyJubJubScalarMulGF2.WeierCurve

open Specs.BabyJubJub
open Solution.BabyJubJubScalarMulGF2.GroupLaw
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete

def A3_nat : ℕ :=
  7296080957279758407415468581752425029516121466805344781232734728858602888105

def aW_nat : ℕ :=
  7296080957279758407415468581752425029516121466805344781232734728849116493472

def A3 : Fq := (A3_nat : Fq)
def aW : Fq := (aW_nat : Fq)

theorem A3_nat_lt_q : A3_nat < q := by decide
theorem aW_nat_lt_q : aW_nat < q := by decide

theorem three_A3 : (3 : Fq) * A3 = A_mont := by decide
theorem aW_eq : aW = 1 - A_mont * A3 := by decide

/-- Validity relation between an Edwards point `P` and its Short Weierstrass `MontRep`. -/
def WeierRepValid (P : Point) (w : MontRep) : Prop :=
  MontRepValid P ⟨w.u - A3, w.v, w.isInf⟩

theorem weierRepValid_iff {P : Point} {w : MontRep} :
    WeierRepValid P w ↔ MontRepValid P ⟨w.u - A3, w.v, w.isInf⟩ := Iff.rfl

theorem weierRepValid_zero (u v : Fq) : WeierRepValid zero ⟨u, v, true⟩ :=
  montRepValid_zero (u - A3) v

private theorem edNeg_eq_zero_iff {P : Point} : edNeg P = zero ↔ P = zero := by
  cases P with | mk px py =>
  simp only [edNeg, zero, Point.mk.injEq, neg_eq_zero]

private theorem edNeg_eq_order2_iff {P : Point} : edNeg P = order2 ↔ P = order2 := by
  cases P with | mk px py =>
  simp only [edNeg, order2, Point.mk.injEq, neg_eq_zero]

theorem weierRepValid_neg {P : Point} {w : MontRep} (h : WeierRepValid P w) :
    WeierRepValid (edNeg P) ⟨w.u, -w.v, w.isInf⟩ := by
  unfold WeierRepValid MontRepValid at *
  simp only [edNeg_eq_zero_iff, edNeg_eq_order2_iff]
  split_ifs at h ⊢ with hz ho
  · exact h
  · rcases h with ⟨hinf, hu, hv⟩
    dsimp only at hv
    exact ⟨hinf, hu, by simp [hv]⟩
  · rcases h with ⟨hinf, hu, hv⟩
    dsimp only at hu hv
    refine ⟨hinf, ?_, ?_⟩
    · simpa [edToMont_edNeg, montNeg] using hu
    · simpa [edToMont_edNeg, montNeg] using hv

theorem weierDblComplete_spec {P : Point} {w : MontRep} (hP : OnCurve P)
    (hw : WeierRepValid P w) {lam x3 y3 : Fq}
    (hlam : (if w.isInf = true ∨ w.v = 0 then (1 : Fq) else 2 * w.v) * lam =
      3 * w.u ^ 2 + aW)
    (hx3 : x3 = lam ^ 2 - 2 * w.u)
    (hy3 : y3 = lam * (w.u - x3) - w.v) :
    WeierRepValid (add P P) ⟨x3, y3, decide (w.isInf = true ∨ w.v = 0)⟩ := by
  have hlam' : (if w.isInf = true ∨ w.v = 0 then (1 : Fq) else 2 * w.v) * lam =
      3 * (w.u - A3) ^ 2 + 2 * A_mont * (w.u - A3) + 1 := by
    rw [hlam, aW_eq]
    have h3 : A_mont = 3 * A3 := three_A3.symm
    rw [h3]
    ring
  have hx3' : x3 - A3 = lam ^ 2 - A_mont - 2 * (w.u - A3) := by
    rw [hx3]
    have h3 : A_mont = 3 * A3 := three_A3.symm
    rw [h3]
    ring
  have hy3' : y3 = lam * ((w.u - A3) - (x3 - A3)) - w.v := by
    rw [hy3]
    ring
  exact montDblComplete_spec hP hw hlam' hx3' hy3'

theorem weierAddComplete_spec {P Q : Point} {wp wq : MontRep}
    (hP : OnCurve P) (hQ : OnCurve Q)
    (hwp : WeierRepValid P wp) (hwq : WeierRepValid Q wq)
    {lam x3 y3 : Fq}
    (hlam :
      let isNeg := !wp.isInf && !wq.isInf && decide (wp.u = wq.u) && (decide (wp.v ≠ wq.v) || decide (wp.v = 0))
      let isDbl := !wp.isInf && !wq.isInf && decide (wp.u = wq.u) && decide (wp.v = wq.v) && decide (wp.v ≠ 0)
      let num := if isDbl then 3 * wp.u ^ 2 + aW else wq.v - wp.v
      let den := if isDbl then 2 * wp.v else wq.u - wp.u
      let denSafe := if wp.isInf || wq.isInf || isNeg then (1 : Fq) else den
      denSafe * lam = num)
    (hx3 : x3 = lam ^ 2 - wp.u - wq.u)
    (hy3 : y3 = lam * (wp.u - x3) - wp.v) :
    let isNeg := !wp.isInf && !wq.isInf && decide (wp.u = wq.u) && (decide (wp.v ≠ wq.v) || decide (wp.v = 0))
    let outInf := (wp.isInf && wq.isInf) || isNeg
    let outU := if wp.isInf then wq.u else if wq.isInf then wp.u else x3
    let outV := if wp.isInf then wq.v else if wq.isInf then wp.v else y3
    WeierRepValid (add P Q) ⟨outU, outV, outInf⟩ := by
  have huEq : (wp.u - A3 = wq.u - A3) ↔ (wp.u = wq.u) :=
    ⟨fun h => sub_left_inj.mp h, fun h => by rw [h]⟩
  have hdecEq : decide (wp.u - A3 = wq.u - A3) = decide (wp.u = wq.u) := by
    simp only [huEq]
  have hlam' :
      let isNeg := !wp.isInf && !wq.isInf && decide (wp.u - A3 = wq.u - A3) && (decide (wp.v ≠ wq.v) || decide (wp.v = 0))
      let isDbl := !wp.isInf && !wq.isInf && decide (wp.u - A3 = wq.u - A3) && decide (wp.v = wq.v) && decide (wp.v ≠ 0)
      let num := if isDbl then 3 * (wp.u - A3) ^ 2 + 2 * A_mont * (wp.u - A3) + 1 else wq.v - wp.v
      let den := if isDbl then 2 * wp.v else (wq.u - A3) - (wp.u - A3)
      let denSafe := if wp.isInf || wq.isInf || isNeg then (1 : Fq) else den
      denSafe * lam = num := by
    dsimp only
    rw [hdecEq]
    have hnum : (if (!wp.isInf && !wq.isInf && decide (wp.u = wq.u) && decide (wp.v = wq.v) && decide (wp.v ≠ 0)) = true
        then 3 * (wp.u - A3) ^ 2 + 2 * A_mont * (wp.u - A3) + 1 else wq.v - wp.v) =
        (if (!wp.isInf && !wq.isInf && decide (wp.u = wq.u) && decide (wp.v = wq.v) && decide (wp.v ≠ 0)) = true
        then 3 * wp.u ^ 2 + aW else wq.v - wp.v) := by
      split_ifs
      · rw [aW_eq]
        have h3 : A_mont = 3 * A3 := three_A3.symm
        rw [h3]; ring
      · rfl
    have hden : (wq.u - A3) - (wp.u - A3) = wq.u - wp.u := by ring
    rw [hnum, hden]
    exact hlam
  have hx3' : x3 - A3 = lam ^ 2 - A_mont - (wp.u - A3) - (wq.u - A3) := by
    rw [hx3]
    have h3 : A_mont = 3 * A3 := three_A3.symm
    rw [h3]; ring
  have hy3' : y3 = lam * ((wp.u - A3) - (x3 - A3)) - wp.v := by
    rw [hy3]; ring
  have hspec := montAddComplete_spec hP hQ hwp hwq hlam' hx3' hy3'
  dsimp only at hspec ⊢
  rw [hdecEq] at hspec
  unfold WeierRepValid
  have huOut : (if wp.isInf = true then wq.u else if wq.isInf = true then wp.u else x3) - A3 =
      if wp.isInf = true then wq.u - A3 else if wq.isInf = true then wp.u - A3 else x3 - A3 := by
    split_ifs <;> rfl
  rw [huOut]
  exact hspec

end Solution.BabyJubJubScalarMulGF2.WeierCurve
