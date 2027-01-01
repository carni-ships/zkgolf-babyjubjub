import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.LastRequestTileSchedule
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

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem innerFull_req_prod (env : Environment K) (A B : Word 16) (r : Word 39)
    (k : Fin 39)
    (hk : r[k.val].eval env = (innerKeep (r47Left A))[k.val].eval env * (innerKeep (r47Left B))[k.val].eval env) :
    (innerFull r)[(innerIndices[k.val]).val].eval env =
      (r47Left A)[(innerIndices[k.val]).val].eval env *
      (r47Left B)[(innerIndices[k.val]).val].eval env := by
  rw [innerFull_index, hk, innerKeep_index, innerKeep_index]

theorem innerFull_tab_prod (env : Environment K) (X Y : Word 16) (s : Word 39)
    (k : Fin 39)
    (hk : s[k.val].eval env = (innerKeep (r47Right X))[k.val].eval env * (innerKeep (r47Right Y))[k.val].eval env) :
    (innerFull s)[(innerIndices[k.val]).val].eval env =
      (r47Right X)[(innerIndices[k.val]).val].eval env *
      (r47Right Y)[(innerIndices[k.val]).val].eval env := by
  rw [innerFull_index, hk, innerKeep_index, innerKeep_index]

theorem q_eq_r_from_parts (env : Environment K) (A B X Y : Word 16) (r : Word 39)
    (j : Nat) (hj : j < 47)
    (hfull : (innerFull r)[j].eval env =
      (r47Left A)[j].eval env * (r47Left B)[j].eval env)
    (hl : (sparseLeft A Y)[j] = (r47Left A)[j] + (r47Right Y)[j])
    (hr' : (sparseRight B X)[j] = (r47Left B)[j] + (r47Right X)[j])
    (hy : (r47Right Y)[j].eval env = 0) (hx : (r47Right X)[j].eval env = 0) :
    (sparseLeft A Y)[j].eval env * (sparseRight B X)[j].eval env =
      (innerFull r)[j].eval env := by
  rw [hl, hr', hfull]
  simp only [Expression.eval, hy, hx, zero_add, add_zero]

theorem table137_q_eq_r (env : Environment K) (A B X Y : Word 16) (r : Word 39)
    (hx : ∀ i (hi : i < 16), i % 4 = 1 → X[i].eval env = 0)
    (hy : ∀ i (hi : i < 16), i % 4 = 1 → Y[i].eval env = 0)
    (hr24 : r[24].eval env = (innerKeep (r47Left A))[24].eval env * (innerKeep (r47Left B))[24].eval env)
    (hr38 : r[38].eval env = (innerKeep (r47Left A))[38].eval env * (innerKeep (r47Left B))[38].eval env) :
    (sparseLeft A Y)[28].eval env * (sparseRight B X)[28].eval env = (innerFull r)[28].eval env ∧
    (sparseLeft A Y)[46].eval env * (sparseRight B X)[46].eval env = (innerFull r)[46].eval env := by
  have hX5 := hx 5 (by decide) (by decide)
  have hY5 := hy 5 (by decide) (by decide)
  have hX1 := hx 1 (by decide) (by decide)
  have hY1 := hy 1 (by decide) (by decide)
  constructor
  · refine q_eq_r_from_parts env A B X Y r 28 (by decide) ?_ ?_ ?_ ?_ ?_
    · exact innerFull_req_prod env A B r (24 : Fin 39) hr24
    · simp [sparseLeft, r47MixedLeft, isOmitted]
    · simp [sparseRight, r47MixedRight, isOmitted]
    · simp [r47Right, hY5]
    · simp [r47Right, hX5]
  · refine q_eq_r_from_parts env A B X Y r 46 (by decide) ?_ ?_ ?_ ?_ ?_
    · exact innerFull_req_prod env A B r (38 : Fin 39) hr38
    · simp [sparseLeft, r47MixedLeft, isOmitted]
    · simp [sparseRight, r47MixedRight, isOmitted]
    · simp [r47Right, hY1]
    · simp [r47Right, hX1]

theorem table274_q_eq_r (env : Environment K) (A B X Y : Word 16) (r : Word 39)
    (hx : ∀ i (hi : i < 16), i % 4 = 3 → X[i].eval env = 0)
    (hy : ∀ i (hi : i < 16), i % 4 = 3 → Y[i].eval env = 0)
    (hr28 : r[28].eval env = (innerKeep (r47Left A))[28].eval env * (innerKeep (r47Left B))[28].eval env)
    (hr34 : r[34].eval env = (innerKeep (r47Left A))[34].eval env * (innerKeep (r47Left B))[34].eval env) :
    (sparseLeft A Y)[35].eval env * (sparseRight B X)[35].eval env = (innerFull r)[35].eval env ∧
    (sparseLeft A Y)[42].eval env * (sparseRight B X)[42].eval env = (innerFull r)[42].eval env := by
  have hX11 := hx 11 (by decide) (by decide)
  have hY11 := hy 11 (by decide) (by decide)
  have hX3 := hx 3 (by decide) (by decide)
  have hY3 := hy 3 (by decide) (by decide)
  constructor
  · refine q_eq_r_from_parts env A B X Y r 35 (by decide) ?_ ?_ ?_ ?_ ?_
    · exact innerFull_req_prod env A B r (28 : Fin 39) hr28
    · simp [sparseLeft, r47MixedLeft, isOmitted]
    · simp [sparseRight, r47MixedRight, isOmitted]
    · simp [r47Right, hY11]
    · simp [r47Right, hX11]
  · refine q_eq_r_from_parts env A B X Y r 42 (by decide) ?_ ?_ ?_ ?_ ?_
    · exact innerFull_req_prod env A B r (34 : Fin 39) hr34
    · simp [sparseLeft, r47MixedLeft, isOmitted]
    · simp [sparseRight, r47MixedRight, isOmitted]
    · simp [r47Right, hY3]
    · simp [r47Right, hX3]

theorem table283_q_eq_r (env : Environment K) (A B X Y : Word 16) (r : Word 39)
    (hx : ∀ i (hi : i < 16), (i % 4 = 2 ∨ i % 4 = 3) → X[i].eval env = 0)
    (hy : ∀ i (hi : i < 16), (i % 4 = 2 ∨ i % 4 = 3) → Y[i].eval env = 0)
    (hr20 : r[20].eval env = (innerKeep (r47Left A))[20].eval env * (innerKeep (r47Left B))[20].eval env)
    (hr27 : r[27].eval env = (innerKeep (r47Left A))[27].eval env * (innerKeep (r47Left B))[27].eval env)
    (hr28 : r[28].eval env = (innerKeep (r47Left A))[28].eval env * (innerKeep (r47Left B))[28].eval env)
    (hr34 : r[34].eval env = (innerKeep (r47Left A))[34].eval env * (innerKeep (r47Left B))[34].eval env) :
    (sparseLeft A Y)[23].eval env * (sparseRight B X)[23].eval env = (innerFull r)[23].eval env ∧
    (sparseLeft A Y)[33].eval env * (sparseRight B X)[33].eval env = (innerFull r)[33].eval env ∧
    (sparseLeft A Y)[35].eval env * (sparseRight B X)[35].eval env = (innerFull r)[35].eval env ∧
    (sparseLeft A Y)[42].eval env * (sparseRight B X)[42].eval env = (innerFull r)[42].eval env := by
  have hX10 := hx 10 (by decide) (by decide)
  have hY10 := hy 10 (by decide) (by decide)
  have hX6 := hx 6 (by decide) (by decide)
  have hY6 := hy 6 (by decide) (by decide)
  have hX11 := hx 11 (by decide) (by decide)
  have hY11 := hy 11 (by decide) (by decide)
  have hX3 := hx 3 (by decide) (by decide)
  have hY3 := hy 3 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine q_eq_r_from_parts env A B X Y r 23 (by decide) ?_ ?_ ?_ ?_ ?_
    · exact innerFull_req_prod env A B r (20 : Fin 39) hr20
    · simp [sparseLeft, r47MixedLeft, isOmitted]
    · simp [sparseRight, r47MixedRight, isOmitted]
    · simp [r47Right, hY10]
    · simp [r47Right, hX10]
  · refine q_eq_r_from_parts env A B X Y r 33 (by decide) ?_ ?_ ?_ ?_ ?_
    · exact innerFull_req_prod env A B r (27 : Fin 39) hr27
    · simp [sparseLeft, r47MixedLeft, isOmitted]
    · simp [sparseRight, r47MixedRight, isOmitted]
    · simp [r47Right, hY6]
    · simp [r47Right, hX6]
  · refine q_eq_r_from_parts env A B X Y r 35 (by decide) ?_ ?_ ?_ ?_ ?_
    · exact innerFull_req_prod env A B r (28 : Fin 39) hr28
    · simp [sparseLeft, r47MixedLeft, isOmitted]
    · simp [sparseRight, r47MixedRight, isOmitted]
    · simp [r47Right, hY11]
    · simp [r47Right, hX11]
  · refine q_eq_r_from_parts env A B X Y r 42 (by decide) ?_ ?_ ?_ ?_ ?_
    · exact innerFull_req_prod env A B r (34 : Fin 39) hr34
    · simp [sparseLeft, r47MixedLeft, isOmitted]
    · simp [sparseRight, r47MixedRight, isOmitted]
    · simp [r47Right, hY3]
    · simp [r47Right, hX3]

theorem q14_eq_q30 (env : Environment K) (A B X Y : Word 16)
    (hA12 : A[12].eval env = 0) (hA15 : A[15].eval env = 0)
    (hB3 : B[3].eval env = 0) (hB12 : B[12].eval env = 0) (hB15 : B[15].eval env = 0)
    (hX1 : X[1].eval env = 0) (hX13 : X[13].eval env = 0)
    (hY1 : Y[1].eval env = 0) (hY12 : Y[12].eval env = 0) (hY13 : Y[13].eval env = 0) :
    (sparseLeft A Y)[14].eval env * (sparseRight B X)[14].eval env =
      (sparseLeft A Y)[30].eval env * (sparseRight B X)[30].eval env := by
  have hl14 : (sparseLeft A Y)[14] = (r47Left A)[14] + (r47Right Y)[14] := by
    simp [sparseLeft, r47MixedLeft, isOmitted]
  have hr14 : (sparseRight B X)[14] = (r47Left B)[14] + (r47Right X)[14] := by
    simp [sparseRight, r47MixedRight, isOmitted]
  have hl30 : (sparseLeft A Y)[30] = (r47Left A)[30] := by
    simp [sparseLeft, isOmitted]
  have hr30 : (sparseRight B X)[30] = (r47Right X)[30] := by
    simp [sparseRight, isOmitted]
  rw [hl14, hr14, hl30, hr30]
  simp [r47Left, r47Right, Expression.eval, hA12, hA15, hB3, hB12, hB15,
    hX1, hX13, hY1, hY12, hY13]

theorem q22_eq_q30 (env : Environment K) (A B X Y : Word 16)
    (hA14 : A[14].eval env = 0) (hA15 : A[15].eval env = 0)
    (hB3 : B[3].eval env = 0) (hB14 : B[14].eval env = 0) (hB15 : B[15].eval env = 0)
    (hX10 : X[10].eval env = 0) (hX14 : X[14].eval env = 0)
    (hY10 : Y[10].eval env = 0) (hY12 : Y[12].eval env = 0) (hY14 : Y[14].eval env = 0) :
    (sparseLeft A Y)[22].eval env * (sparseRight B X)[22].eval env =
      (sparseLeft A Y)[30].eval env * (sparseRight B X)[30].eval env := by
  have hl22 : (sparseLeft A Y)[22] = (r47Left A)[22] + (r47Right Y)[22] := by
    simp [sparseLeft, r47MixedLeft, isOmitted]
  have hr22 : (sparseRight B X)[22] = (r47Left B)[22] + (r47Right X)[22] := by
    simp [sparseRight, r47MixedRight, isOmitted]
  have hl30 : (sparseLeft A Y)[30] = (r47Left A)[30] := by
    simp [sparseLeft, isOmitted]
  have hr30 : (sparseRight B X)[30] = (r47Right X)[30] := by
    simp [sparseRight, isOmitted]
  rw [hl22, hr22, hl30, hr30]
  simp [r47Left, r47Right, Expression.eval, hA14, hA15, hB3, hB14, hB15,
    hX10, hX14, hY10, hY12, hY14]

end GF2BatchTileTree
