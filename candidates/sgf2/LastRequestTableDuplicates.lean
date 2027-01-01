import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.LastRequestProducts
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

theorem table137_correction_duplicates (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 1 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 1 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    (r47Right X)[0].eval env * (r47Right Y)[0].eval env = (r47Right X)[6].eval env * (r47Right Y)[6].eval env ∧
    (r47Right X)[0].eval env * (r47Right Y)[0].eval env = (r47Right X)[9].eval env * (r47Right Y)[9].eval env ∧
    (r47Right X)[0].eval env * (r47Right Y)[0].eval env = (r47Right X)[12].eval env * (r47Right Y)[12].eval env ∧
    (r47Right X)[22].eval env * (r47Right Y)[22].eval env = (r47Right X)[40].eval env * (r47Right Y)[40].eval env ∧
    (r47Right X)[25].eval env * (r47Right Y)[25].eval env = (r47Right X)[31].eval env * (r47Right Y)[31].eval env := by
  have hx1 := hx 1 (by decide)
  change X[1].eval env = 0 at hx1
  have hy1 := hy 1 (by decide)
  change Y[1].eval env = 0 at hy1
  have hx5 := hx 5 (by decide)
  change X[5].eval env = 0 at hx5
  have hy5 := hy 5 (by decide)
  change Y[5].eval env = 0 at hy5
  have hx9 := hx 9 (by decide)
  change X[9].eval env = 0 at hx9
  have hy9 := hy 9 (by decide)
  change Y[9].eval env = 0 at hy9
  have hx13 := hx 13 (by decide)
  change X[13].eval env = 0 at hx13
  have hy13 := hy 13 (by decide)
  change Y[13].eval env = 0 at hy13
  have hy12 := hytail 12 (by decide)
  change Y[12].eval env = 0 at hy12
  have hy14 := hytail 14 (by decide)
  change Y[14].eval env = 0 at hy14
  have hy15 := hytail 15 (by decide)
  change Y[15].eval env = 0 at hy15
  simp (config := { decide := true }) only [r47Right, Vector.getElem_ofFn, ↓reduceIte, Expression.eval, hx1, hy1, hx5, hy5, hx9, hy9, hx13, hy13, hy12, hy14, hy15, zero_add, add_zero, zero_mul, mul_zero, true_and]

theorem table274_correction_duplicates (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 3 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 3 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    (r47Right X)[1].eval env * (r47Right Y)[1].eval env = (r47Right X)[7].eval env * (r47Right Y)[7].eval env ∧
    (r47Right X)[1].eval env * (r47Right Y)[1].eval env = (r47Right X)[16].eval env * (r47Right Y)[16].eval env ∧
    (r47Right X)[1].eval env * (r47Right Y)[1].eval env = (r47Right X)[38].eval env * (r47Right Y)[38].eval env ∧
    (r47Right X)[18].eval env * (r47Right Y)[18].eval env = (r47Right X)[44].eval env * (r47Right Y)[44].eval env ∧
    (r47Right X)[20].eval env * (r47Right Y)[20].eval env = (r47Right X)[21].eval env * (r47Right Y)[21].eval env := by
  have hx3 := hx 3 (by decide)
  change X[3].eval env = 0 at hx3
  have hy3 := hy 3 (by decide)
  change Y[3].eval env = 0 at hy3
  have hx7 := hx 7 (by decide)
  change X[7].eval env = 0 at hx7
  have hy7 := hy 7 (by decide)
  change Y[7].eval env = 0 at hy7
  have hx11 := hx 11 (by decide)
  change X[11].eval env = 0 at hx11
  have hy11 := hy 11 (by decide)
  change Y[11].eval env = 0 at hy11
  have hx15 := hx 15 (by decide)
  change X[15].eval env = 0 at hx15
  have hy15 := hy 15 (by decide)
  change Y[15].eval env = 0 at hy15
  have hy12 := hytail 12 (by decide)
  change Y[12].eval env = 0 at hy12
  have hy13 := hytail 13 (by decide)
  change Y[13].eval env = 0 at hy13
  have hy14 := hytail 14 (by decide)
  change Y[14].eval env = 0 at hy14
  simp (config := { decide := true }) only [r47Right, Vector.getElem_ofFn, ↓reduceIte, Expression.eval, hx3, hy3, hx7, hy7, hx11, hy11, hx15, hy15, hy12, hy13, hy14, zero_add, add_zero, zero_mul, mul_zero, true_and]

theorem table283_correction_duplicates (env : Environment K) (X Y : Word 16)
    (hx : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → X[i.val].eval env = 0)
    (hy : ∀ i : Fin 16, i.val % 4 = 2 ∨ i.val % 4 = 3 → Y[i.val].eval env = 0)
    (hytail : ∀ i : Fin 16, 12 ≤ i.val → Y[i.val].eval env = 0) :
    (r47Right X)[1].eval env * (r47Right Y)[1].eval env = (r47Right X)[7].eval env * (r47Right Y)[7].eval env ∧
    (r47Right X)[1].eval env * (r47Right Y)[1].eval env = (r47Right X)[16].eval env * (r47Right Y)[16].eval env ∧
    (r47Right X)[1].eval env * (r47Right Y)[1].eval env = (r47Right X)[38].eval env * (r47Right Y)[38].eval env ∧
    (r47Right X)[2].eval env * (r47Right Y)[2].eval env = (r47Right X)[4].eval env * (r47Right Y)[4].eval env ∧
    (r47Right X)[2].eval env * (r47Right Y)[2].eval env = (r47Right X)[8].eval env * (r47Right Y)[8].eval env ∧
    (r47Right X)[2].eval env * (r47Right Y)[2].eval env = (r47Right X)[11].eval env * (r47Right Y)[11].eval env ∧
    (r47Right X)[13].eval env * (r47Right Y)[13].eval env = (r47Right X)[14].eval env * (r47Right Y)[14].eval env ∧
    (r47Right X)[18].eval env * (r47Right Y)[18].eval env = (r47Right X)[44].eval env * (r47Right Y)[44].eval env ∧
    (r47Right X)[28].eval env * (r47Right Y)[28].eval env = (r47Right X)[37].eval env * (r47Right Y)[37].eval env ∧
    (r47Right X)[32].eval env * (r47Right Y)[32].eval env = (r47Right X)[46].eval env * (r47Right Y)[46].eval env := by
  have hx2 := hx 2 (by decide)
  change X[2].eval env = 0 at hx2
  have hy2 := hy 2 (by decide)
  change Y[2].eval env = 0 at hy2
  have hx3 := hx 3 (by decide)
  change X[3].eval env = 0 at hx3
  have hy3 := hy 3 (by decide)
  change Y[3].eval env = 0 at hy3
  have hx6 := hx 6 (by decide)
  change X[6].eval env = 0 at hx6
  have hy6 := hy 6 (by decide)
  change Y[6].eval env = 0 at hy6
  have hx7 := hx 7 (by decide)
  change X[7].eval env = 0 at hx7
  have hy7 := hy 7 (by decide)
  change Y[7].eval env = 0 at hy7
  have hx10 := hx 10 (by decide)
  change X[10].eval env = 0 at hx10
  have hy10 := hy 10 (by decide)
  change Y[10].eval env = 0 at hy10
  have hx11 := hx 11 (by decide)
  change X[11].eval env = 0 at hx11
  have hy11 := hy 11 (by decide)
  change Y[11].eval env = 0 at hy11
  have hx14 := hx 14 (by decide)
  change X[14].eval env = 0 at hx14
  have hy14 := hy 14 (by decide)
  change Y[14].eval env = 0 at hy14
  have hx15 := hx 15 (by decide)
  change X[15].eval env = 0 at hx15
  have hy15 := hy 15 (by decide)
  change Y[15].eval env = 0 at hy15
  have hy12 := hytail 12 (by decide)
  change Y[12].eval env = 0 at hy12
  have hy13 := hytail 13 (by decide)
  change Y[13].eval env = 0 at hy13
  simp (config := { decide := true }) only [r47Right, Vector.getElem_ofFn, ↓reduceIte, Expression.eval, hx2, hy2, hx3, hy3, hx6, hy6, hx7, hy7, hx10, hy10, hx11, hy11, hx14, hy14, hx15, hy15, hy12, hy13, zero_add, add_zero, zero_mul, mul_zero, true_and]

end GF2BatchTileTree
