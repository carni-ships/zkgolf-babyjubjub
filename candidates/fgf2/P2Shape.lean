import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer

/- Prospective import; source-only, unelaborated and unchecked proof drafts.
   No semantic contract for subtractLow30 is asserted here. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.P2Shape

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer

/-- All 31 wires, including the final constant padding wire. -/
theorem assemble_affine (a : Word 31) (r : Word 28 × Wire)
    (ha : GF2Core.AffineW a) (hr : GF2Core.AffineW r.1)
    (hc : Affine r.2) : GF2Core.AffineW (assemble a r) := by
  intro i hi
  unfold assemble
  by_cases h30 : i < 30
  · rw [Vector.getElem_push_lt h30]
    by_cases h29 : i < 29
    · rw [Vector.getElem_push_lt h29]
      by_cases h0 : i < 1
      · have hz : i = 0 := by omega
        subst i
        rw [Vector.getElem_append_left (by omega)]
        simpa using ha 0 (by decide)
      · rw [Vector.getElem_append_right (by omega) (by omega)]
        exact hr (i - 1) (by omega)
    · have heq : i = 29 := by omega
      subst i
      rw [Vector.getElem_push_eq]
      exact highBit_affine a r.2 ha hc
  · have heq : i = 30 := by omega
    subst i
    rw [Vector.getElem_push_eq]
    exact affine_const 0

/-- The same full word reads only below the given bound. -/
theorem assemble_reads {k : ℕ} (a : Word 31) (r : Word 28 × Wire)
    (ha : ReadsW k a) (hr : ReadsW k r.1) (hc : Reads k r.2) :
    ReadsW k (assemble a r) := by
  intro i hi
  unfold assemble
  by_cases h30 : i < 30
  · rw [Vector.getElem_push_lt h30]
    by_cases h29 : i < 29
    · rw [Vector.getElem_push_lt h29]
      by_cases h0 : i < 1
      · have hz : i = 0 := by omega
        subst i
        rw [Vector.getElem_append_left (by omega)]
        simpa using ha 0 (by decide)
      · rw [Vector.getElem_append_right (by omega) (by omega)]
        exact hr (i - 1) (by omega)
    · have heq : i = 29 := by omega
      subst i
      rw [Vector.getElem_push_eq]
      exact highBit_reads a r.2 ha hc
  · have heq : i = 30 := by omega
    subst i
    rw [Vector.getElem_push_eq]
    exact Reads.const k 0

theorem subtractLow30_checked {aff : Prop} (a : Word 31)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (subtractLow30 a) (fun out => GF2Core.AffineW out) := by
  unfold subtractLow30
  refine Checked.bind (subConstRight_checked (middle a) middleConstant
    (fun h => middle_affine a (ha h))) fun r hr => ?_
  exact Checked.pure (assemble a r) fun h =>
    assemble_affine a r (ha h) (hr h).1 (hr h).2

theorem subtractLow30_safe {k : ℕ} (a : Word 31) (ha : ReadsW k a) :
    Safe k (subtractLow30 a) (fun m out => ReadsW m out) := by
  unfold subtractLow30
  refine Safe.bind (subConstRight_safe (middle a) middleConstant
    (middle_reads a ha)) fun m hkm r hr => ?_
  refine Safe.pure (assemble a r) fun n hmn => ?_
  exact assemble_reads a r (ha.mono (hkm.trans hmn))
    (hr.1.mono hmn) (hr.2.mono hmn)

end Solution.BabyJubJubScalarMulFixedBaseGF2.P2Shape
