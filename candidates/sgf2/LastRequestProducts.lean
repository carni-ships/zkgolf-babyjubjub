import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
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
import Solution.BabyJubJubScalarMulGF2.SparseProjectionKeep

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

lemma final_left13 (env : Environment K) (A : Word 16) (h : A[12].eval env = 0) :
    (r47Left A)[13].eval env = 0 := by
  simpa [r47Left] using h
lemma final_left40 (env : Environment K) (A : Word 16) (h : A[14].eval env = 0) :
    (r47Left A)[40].eval env = 0 := by
  simpa [r47Left] using h

lemma sparse_left_kept_index (A Y : Word 16) (j : Fin 39) :
    (sparseLeft A Y)[(innerIndices[j.val]).val] =
      (r47Left A)[(innerIndices[j.val]).val] + (r47Right Y)[(innerIndices[j.val]).val] := by
  have h := congrArg (fun w : Word 39 => w[j.val]) (sparse_kept_left A Y)
  rw [innerKeep_index, innerKeep_index, mixed_left_index] at h
  exact h
lemma sparse_right_kept_index (B X : Word 16) (j : Fin 39) :
    (sparseRight B X)[(innerIndices[j.val]).val] =
      (r47Left B)[(innerIndices[j.val]).val] + (r47Right X)[(innerIndices[j.val]).val] := by
  have h := congrArg (fun w : Word 39 => w[j.val]) (sparse_kept_right B X)
  rw [innerKeep_index, innerKeep_index, mixed_right_index] at h
  exact h

theorem lastRequest_products (env : Environment K) (A B X Y : Word 16) (s : Word 39)
    (hs13 : s[13].eval env = (innerKeep (r47Right X))[13].eval env * (innerKeep (r47Right Y))[13].eval env)
    (hs32 : s[32].eval env = (innerKeep (r47Right X))[32].eval env * (innerKeep (r47Right Y))[32].eval env)
    (hA12 : A[12].eval env = 0) (hB12 : B[12].eval env = 0)
    (hA14 : A[14].eval env = 0) (hB14 : B[14].eval env = 0) :
    (innerFull s)[13].eval env = (sparseLeft A Y)[13].eval env * (sparseRight B X)[13].eval env ∧
    (innerFull s)[40].eval env = (sparseLeft A Y)[40].eval env * (sparseRight B X)[40].eval env := by
  constructor
  · simp only [innerKeep, Vector.getElem_mk] at hs13
    have hl := sparse_left_kept_index A Y (13 : Fin 39)
    have hr := sparse_right_kept_index B X (13 : Fin 39)
    have hf := innerFull_index s (13 : Fin 39)
    simp [innerIndices] at hs13 hl hr hf
    rw [hf, hs13, hl, hr]
    simp [Expression.eval, final_left13 env A hA12, final_left13 env B hB12, mul_comm]
  · simp only [innerKeep, Vector.getElem_mk] at hs32
    have hl := sparse_left_kept_index A Y (32 : Fin 39)
    have hr := sparse_right_kept_index B X (32 : Fin 39)
    have hf := innerFull_index s (32 : Fin 39)
    simp [innerIndices] at hs32 hl hr hf
    rw [hf, hs32, hl, hr]
    simp [Expression.eval, final_left40 env A hA14, final_left40 env B hB14, mul_comm]
end GF2BatchTileTree
