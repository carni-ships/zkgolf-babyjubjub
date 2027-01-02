import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer

/- Source-only proof attempts: UNELABORATED and UNCHECKED. The P2Producer
   import and its release dependencies need a suitable prospective module path.
   These declarations are not checked producer correctness results. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.P2Projections

open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer

/-- Reconstruct all 31 input wires, including the discarded top wire. -/
theorem input_projection (a : Word 31) :
    a = (((#v[a[0]] ++ middle a).push a[29]).push a[30]) := by
  ext i hi
  by_cases h30 : i < 30
  · rw [Vector.getElem_push_lt h30]
    by_cases h29 : i < 29
    · rw [Vector.getElem_push_lt h29]
      by_cases h0 : i < 1
      · have hz : i = 0 := by omega
        subst i
        rw [Vector.getElem_append_left (by omega)]
        simp
      · rw [Vector.getElem_append_right (by omega) (by omega)]
        have hmid : 1 + (i - 1) < 31 := by omega
        have heq : 1 + (i - 1) = i := by omega
        simp [middle, sliceWord, hmid, heq, hi]
    · have heq : i = 29 := by omega
      subst i
      rw [Vector.getElem_push_eq]
  · have heq : i = 30 := by omega
    subst i
    rw [Vector.getElem_push_eq]

/-- The zero-offset 30-bit slice drops precisely the final padding push. -/
theorem assembled_low_projection (a : Word 31) (r : Word 28 × Wire) :
    sliceWord 0 30 (assemble a r) =
      ((#v[a[0]] ++ r.1).push (highBit a r.2)) := by
  ext i hi
  have h30 : i < 30 := by omega
  simp only [sliceWord, Vector.getElem_ofFn, Nat.zero_add]
  have hi31 : i < 31 := by omega
  rw [dif_pos hi31]
  unfold assemble
  rw [Vector.getElem_push_lt h30]

/-- The remaining wire is padding, not a 31st result bit. -/
theorem assembled_padding (a : Word 31) (r : Word 28 × Wire) :
    (assemble a r)[30] = 0 := by
  unfold assemble
  rw [Vector.getElem_push_eq]

end Solution.BabyJubJubScalarMulFixedBaseGF2.P2Projections
