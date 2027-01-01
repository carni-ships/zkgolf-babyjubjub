import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.DeferredWindow
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.TangentHighBounds
import Solution.BabyJubJubScalarMulGF2.TangentRowExpansion

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem wordBuckets_shift_one (xs : List Wire) (width : ℕ) :
    wordBuckets xs 1 width = shiftedBuckets (wordBuckets xs 0 width) 1 width := by
  unfold wordBuckets shiftedBuckets wordColumn
  apply List.ext_getElem?
  intro i
  by_cases hw : i < width
  · simp [hw]
    by_cases hi : i = 0
    · subst i; simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      simp [Nat.succ_eq_add_one]
  · simp [hw]

theorem bucketValue_shiftedBuckets_one (env : Environment K) (cols : List (List Wire))
    (width : ℕ) (hwidth : 1 ≤ width) (hlen : cols.length = width)
    (hlast : cols.getD (width-1) [] = []) :
    bucketValue env (shiftedBuckets cols 1 width) = 2 * bucketValue env cols := by
  have htake : shiftedBuckets cols 1 width = [] :: cols.take (width - 1) := by
    unfold shiftedBuckets
    cases width with
    | zero => omega
    | succ w => simp
  have hlen_take : (cols.take (width-1)).length = width-1 := by
    simp [List.length_take, hlen]
  have htd := bucketValue_take_drop env cols (width-1)
  rw [hlen_take] at htd
  have hlt : width - 1 < cols.length := by omega
  have hdrop : cols.drop (width-1) = cols.getD (width-1) [] :: cols.drop width := by
    rw [List.drop_eq_getElem_cons hlt]
    congr 1
    · simp [List.getD, List.getElem?_eq_getElem hlt]
    · congr 1; omega
  have hdrop0 : cols.drop width = [] := List.drop_eq_nil_of_le (by omega)
  have hdropval : bucketValue env (cols.drop (width-1)) = 0 := by
    rw [hdrop, hlast, hdrop0]
    simp [bucketValue, wireSum]
  rw [htake]
  simp only [bucketValue, wireSum, List.map_nil, List.sum_nil, zero_add, List.length_cons]
  rw [htd, hdropval, mul_zero, add_zero]

theorem triangleColumn_high_empty (x : List Wire) (hx : x.length ≤ 34)
    (k : ℕ) (hk : 66 < 34 + k) :
    triangleColumn x 34 k = [] := by
  unfold triangleColumn
  rw [List.flatMap_eq_nil_iff]
  intro i hi
  rw [List.filterMap_eq_nil_iff]
  intro j hj
  have hi' : i < x.length := List.mem_range.mp hi
  have hj' : j < x.length := List.mem_range.mp hj
  have hsum : i + j ≤ 66 := by omega
  have hnot : ¬ (i < j ∧ i + j = 34 + k) := by omega
  simp [hnot]

theorem wordBuckets_getD_high (xs : List Wire) (hx : xs.length ≤ 34) :
    (wordBuckets xs 0 42).getD 41 [] = [] := by
  simp only [List.getD]
  have hlt : 41 < (wordBuckets xs 0 42).length := by simp [wordBuckets]
  rw [List.getElem?_eq_getElem hlt]
  simp [wordBuckets, wordColumn, hx]; omega

theorem triangleBuckets_getD_high (x : List Wire) (hx : x.length ≤ 34) :
    (triangleBuckets x 34 42).getD 41 [] = [] := by
  simp only [List.getD]
  have hlt : 41 < (triangleBuckets x 34 42).length := by simp [triangleBuckets]
  rw [List.getElem?_eq_getElem hlt]
  simp [triangleBuckets, triangleColumn_high_empty x hx 41 (by omega)]

def tangentApprox (env : Environment K) (a b x k : List Wire) : ℤ :=
  (bucketValue env (tangentPositive a b x k 34 42) : ℤ) -
    bucketValue env (tangentNegative a b x k 34 42)

theorem tangentApprox_eq (env : Environment K) (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) :
    tangentApprox env a b x k =
      highValue env a 34 + highValue env b 34 +
        3 * (bucketValue env (triangleBuckets x 34 42) : ℤ) -
        3 * highValue env x 34 -
        bucketValue env (rectangleBuckets a b 34 0 42) -
        ((bucketValue env (quotientBuckets k 34 1 42 true) : ℤ) -
          bucketValue env (quotientBuckets k 34 1 42 false)) := by
  have hexp := tangent_rows_expand env a b x k [] 34 42
  have hbias : bucketValue env (wordBuckets ([] : List Wire) 0 42) = 0 := by
    rw [wordBuckets_value]
    simp [wordColumn, wireSum]
  have hwa := wordBuckets_highValue env a 42 (by omega)
  rw [ha] at hwa
  have hwb := wordBuckets_highValue env b 42 (by omega)
  rw [hb] at hwb
  have hwx := wordBuckets_highValue env x 42 (by omega)
  rw [hx] at hwx
  have hwxs : (bucketValue env (wordBuckets x 1 42) : ℤ) = 2 * highValue env x 34 := by
    rw [wordBuckets_shift_one x 42,
      bucketValue_shiftedBuckets_one env (wordBuckets x 0 42) 42 (by decide)
        (wordBuckets_length x 0 42) (wordBuckets_getD_high x (by omega))]
    have hwxI : (bucketValue env (wordBuckets x 0 42) : ℤ) = highValue env x 34 := by
      exact_mod_cast hwx
    push_cast
    rw [hwxI]
  have htri : bucketValue env (shiftedBuckets (triangleBuckets x 34 42) 1 42) =
      2 * bucketValue env (triangleBuckets x 34 42) := by
    exact bucketValue_shiftedBuckets_one env (triangleBuckets x 34 42) 42 (by decide)
      (triangleBuckets_length x 34 42) (triangleBuckets_getD_high x (by omega))
  have hwa' : (bucketValue env (wordBuckets a 0 42) : ℤ) = highValue env a 34 := by
    exact_mod_cast hwa
  have hwb' : (bucketValue env (wordBuckets b 0 42) : ℤ) = highValue env b 34 := by
    exact_mod_cast hwb
  have hwx' : (bucketValue env (wordBuckets x 0 42) : ℤ) = highValue env x 34 := by
    exact_mod_cast hwx
  have hwxs' : (bucketValue env (wordBuckets x 1 42) : ℤ) = 2 * highValue env x 34 := hwxs
  have htri' : (bucketValue env (shiftedBuckets (triangleBuckets x 34 42) 1 42) : ℤ) =
      2 * (bucketValue env (triangleBuckets x 34 42) : ℤ) := by exact_mod_cast htri
  have hbias' : (bucketValue env (wordBuckets ([] : List Wire) 0 42) : ℤ) = 0 := by
    exact_mod_cast hbias
  unfold tangentApprox
  linarith

end GF2BatchTileTree.HighWindow
