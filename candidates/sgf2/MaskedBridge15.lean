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
import Solution.BabyJubJubScalarMulGF2.MaskedBridgeBase
import Solution.BabyJubJubScalarMulGF2.OuterIdentity
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Tile4Pilot
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem maskedBridge15 (env : Environment K) (A B X Y : Word 16) (q r s : Word 47)
    (hq : ∀ i (hi : i < 47), i ∈ usedIndices 15 → q[i].eval env + r[i].eval env + s[i].eval env =
      (r47Left A)[i].eval env * (r47Right X)[i].eval env +
      (r47Left B)[i].eval env * (r47Right Y)[i].eval env) :
    (r47Out q r s)[15].eval env = tileRhsAt env A B X Y ⟨3, by decide⟩ ⟨3, by decide⟩ := by
  have h : (r47Out q r s)[15].eval env = (A[12].eval env * X[3].eval env + B[12].eval env * Y[3].eval env) + (A[13].eval env * X[7].eval env + B[13].eval env * Y[7].eval env) + (A[14].eval env * X[11].eval env + B[14].eval env * Y[11].eval env) + (A[15].eval env * X[15].eval env + B[15].eval env * Y[15].eval env) := by
    simp [r47Out, Expression.eval]
    simp only [hq 17 (by decide) (by decide), hq 18 (by decide) (by decide), hq 19 (by decide) (by decide), hq 20 (by decide) (by decide), hq 21 (by decide) (by decide), hq 24 (by decide) (by decide), hq 26 (by decide) (by decide), hq 28 (by decide) (by decide), hq 29 (by decide) (by decide), hq 33 (by decide) (by decide), hq 34 (by decide) (by decide), hq 37 (by decide) (by decide), hq 43 (by decide) (by decide), hq 44 (by decide) (by decide)]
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
