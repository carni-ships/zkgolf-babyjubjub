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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.OuterIdentity
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Tile4Pilot


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def usedIndices : Nat → List Nat
  | 0 => [0, 4, 30, 38]
  | 1 => [0, 6, 9, 12, 14, 17, 18, 28, 30, 46]
  | 2 => [2, 4, 8, 11, 21, 22, 23, 29, 30, 33]
  | 3 => [1, 7, 16, 27, 30, 31, 35, 38, 39, 42]
  | 4 => [0, 1, 2, 3, 20, 21, 26, 27, 30, 41]
  | 5 => [15, 19, 22, 23, 24, 25, 29, 31, 34, 35, 36, 39, 40, 45]
  | 6 => [21, 22, 23, 26, 27, 29, 30, 41]
  | 7 => [20, 21, 26, 27, 30, 31, 35, 39]
  | 8 => [4, 5, 6, 16, 18, 19, 25, 30, 31, 44]
  | 9 => [14, 17, 18, 19, 25, 30, 31, 46]
  | 10 => [13, 14, 15, 17, 26, 27, 32, 34, 39, 41, 42, 43, 45, 46]
  | 11 => [18, 19, 27, 30, 31, 39, 42, 44]
  | 12 => [8, 9, 10, 13, 14, 15, 22, 30, 38, 40]
  | 13 => [14, 15, 17, 18, 22, 28, 30, 40]
  | 14 => [13, 14, 15, 21, 22, 29, 30, 33]
  | 15 => [17, 18, 19, 20, 21, 24, 26, 28, 29, 33, 34, 37, 43, 44]
  | _ => []

def tileRhsAt (env : Environment K) (A B X Y : Word 16) (i j : Fin 4) : K :=
  (A[tileIndex i 0].eval env * X[tileIndex 0 j].eval env + B[tileIndex i 0].eval env * Y[tileIndex 0 j].eval env) +
  (A[tileIndex i 1].eval env * X[tileIndex 1 j].eval env + B[tileIndex i 1].eval env * Y[tileIndex 1 j].eval env) +
  (A[tileIndex i 2].eval env * X[tileIndex 2 j].eval env + B[tileIndex i 2].eval env * Y[tileIndex 2 j].eval env) +
  (A[tileIndex i 3].eval env * X[tileIndex 3 j].eval env + B[tileIndex i 3].eval env * Y[tileIndex 3 j].eval env)

theorem tileResult_pointwise (env : Environment K) (A B X Y : Word 16) (out : Word 16) :
    tileResult env A B X Y out ↔ ∀ i j : Fin 4, out[tileIndex i j].eval env = tileRhsAt env A B X Y i j := by
  constructor
  · intro h i j; exact tileResult_at env A B X Y out h i j
  · intro h
    simp only [tileResult]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [tileIndex, tileRhsAt] using h 0 0
    · simpa [tileIndex, tileRhsAt] using h 0 1
    · simpa [tileIndex, tileRhsAt] using h 0 2
    · simpa [tileIndex, tileRhsAt] using h 0 3
    · simpa [tileIndex, tileRhsAt] using h 1 0
    · simpa [tileIndex, tileRhsAt] using h 1 1
    · simpa [tileIndex, tileRhsAt] using h 1 2
    · simpa [tileIndex, tileRhsAt] using h 1 3
    · simpa [tileIndex, tileRhsAt] using h 2 0
    · simpa [tileIndex, tileRhsAt] using h 2 1
    · simpa [tileIndex, tileRhsAt] using h 2 2
    · simpa [tileIndex, tileRhsAt] using h 2 3
    · simpa [tileIndex, tileRhsAt] using h 3 0
    · simpa [tileIndex, tileRhsAt] using h 3 1
    · simpa [tileIndex, tileRhsAt] using h 3 2
    · simpa [tileIndex, tileRhsAt] using h 3 3
end GF2BatchTileTree

end

section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem maskedBridge0 (env : Environment K) (A B X Y : Word 16) (q r s : Word 47)
    (hq : ∀ i (hi : i < 47), i ∈ usedIndices 0 → q[i].eval env + r[i].eval env + s[i].eval env =
      (r47Left A)[i].eval env * (r47Right X)[i].eval env +
      (r47Left B)[i].eval env * (r47Right Y)[i].eval env) :
    (r47Out q r s)[0].eval env = tileRhsAt env A B X Y ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  have h : (r47Out q r s)[0].eval env = (A[0].eval env * X[0].eval env + B[0].eval env * Y[0].eval env) + (A[1].eval env * X[4].eval env + B[1].eval env * Y[4].eval env) + (A[2].eval env * X[8].eval env + B[2].eval env * Y[8].eval env) + (A[3].eval env * X[12].eval env + B[3].eval env * Y[12].eval env) := by
    simp [r47Out, Expression.eval]
    simp only [hq 0 (by decide) (by decide), hq 4 (by decide) (by decide), hq 30 (by decide) (by decide), hq 38 (by decide) (by decide)]
    simp [r47Left, r47Right, Expression.eval]
    ring_nf
    all_goals simp only [show (2 : K) = 0 by decide,
      show (3 : K) = 1 by decide,
      show (4 : K) = 0 by decide,
      show (5 : K) = 1 by decide,
      show (6 : K) = 0 by decide,
      show (7 : K) = 1 by decide,
      show (8 : K) = 0 by decide,
      show (9 : K) = 1 by decide,
      show (10 : K) = 0 by decide,
      show (11 : K) = 1 by decide,
      show (12 : K) = 0 by decide,
      show (13 : K) = 1 by decide,
      show (14 : K) = 0 by decide,
      show (15 : K) = 1 by decide,
      show (16 : K) = 0 by decide,
      show (17 : K) = 1 by decide,
      show (18 : K) = 0 by decide,
      show (19 : K) = 1 by decide,
      show (20 : K) = 0 by decide,
      show (21 : K) = 1 by decide,
      show (22 : K) = 0 by decide,
      show (23 : K) = 1 by decide,
      show (24 : K) = 0 by decide,
      show (25 : K) = 1 by decide,
      show (26 : K) = 0 by decide,
      show (27 : K) = 1 by decide,
      show (28 : K) = 0 by decide,
      show (29 : K) = 1 by decide,
      show (30 : K) = 0 by decide,
      show (31 : K) = 1 by decide,
      show (32 : K) = 0 by decide,
      show (33 : K) = 1 by decide,
      show (34 : K) = 0 by decide,
      show (35 : K) = 1 by decide,
      show (36 : K) = 0 by decide,
      show (37 : K) = 1 by decide,
      show (38 : K) = 0 by decide,
      show (39 : K) = 1 by decide,
      show (40 : K) = 0 by decide,
      show (41 : K) = 1 by decide,
      show (42 : K) = 0 by decide,
      show (43 : K) = 1 by decide,
      show (44 : K) = 0 by decide,
      show (45 : K) = 1 by decide,
      show (46 : K) = 0 by decide,
      show (47 : K) = 1 by decide,
      show (48 : K) = 0 by decide,
      show (49 : K) = 1 by decide,
      show (50 : K) = 0 by decide,
      show (51 : K) = 1 by decide,
      show (52 : K) = 0 by decide,
      show (53 : K) = 1 by decide,
      show (54 : K) = 0 by decide,
      show (55 : K) = 1 by decide,
      show (56 : K) = 0 by decide,
      show (57 : K) = 1 by decide,
      show (58 : K) = 0 by decide,
      show (59 : K) = 1 by decide,
      show (60 : K) = 0 by decide,
      show (61 : K) = 1 by decide,
      show (62 : K) = 0 by decide,
      show (63 : K) = 1 by decide,
      show (64 : K) = 0 by decide, mul_zero, mul_one, zero_add, add_zero]
  simpa [tileRhsAt, tileIndex] using h
end GF2BatchTileTree

end
