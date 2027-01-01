import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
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
import Solution.BabyJubJubScalarMulGF2.Rank47Bridges
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge
import Solution.BabyJubJubScalarMulGF2.Tile4TreeWire
import Solution.BabyJubJubScalarMulGF2.WeierTable17
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
/-- Restricted 4×3×4 AlphaTensor tile; missing inner coordinate 3.
Derived from the rank-47 AlphaTensor factors by Alhussein Fawzi et al.,
“Discovering faster matrix multiplication algorithms with reinforcement learning”
(Nature 610, 47–53, 2022), https://doi.org/10.1038/s41586-022-05172-4.
Data: https://github.com/google-deepmind/alphatensor/blob/main/algorithms/factorizations_f2.npz
License: CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
The factors are transposed for row-major output; this adaptation restricts the
inner dimension to three and removes the eight zero-factor products. -/
def innerKeep (w : Word 47) : Word 39 := #v[w[0],w[1],w[2],w[3],w[4],w[5],w[6],w[7],w[8],w[9],w[10],w[11],w[12],w[13],w[14],w[16],w[18],w[20],w[21],w[22],w[23],w[24],w[25],w[27],w[28],w[31],w[32],w[33],w[35],w[36],w[37],w[38],w[40],w[41],w[42],w[43],w[44],w[45],w[46]]
def innerFull (w : Word 39) : Word 47 := #v[w[0],w[1],w[2],w[3],w[4],w[5],w[6],w[7],w[8],w[9],w[10],w[11],w[12],w[13],w[14],(0 : Wire),w[15],(0 : Wire),w[16],(0 : Wire),w[17],w[18],w[19],w[20],w[21],w[22],(0 : Wire),w[23],w[24],(0 : Wire),(0 : Wire),w[25],w[26],w[27],(0 : Wire),w[28],w[29],w[30],w[31],(0 : Wire),w[32],w[33],w[34],w[35],w[36],w[37],w[38]]
def innerTile (A B X Y : Word 16) (r s : Word 39) : Circuit K (Word 16) := do
  let q ← colAnd (innerKeep (r47MixedLeft A Y)) (innerKeep (r47MixedRight B X))
  pure (r47Out (innerFull q) (innerFull r) (innerFull s))

theorem innerTile_cost (A B X Y : Word 16) (r s : Word 39) : CostIs (innerTile A B X Y r s) ⟨39,39⟩ := by
  unfold innerTile
  exact costIs_eq (CostIs.bind (colAnd_cost _ _) fun _ => CostIs.pure _) rfl

def innerIndices : Vector (Fin 47) 39 := #v[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,18,20,21,22,23,24,25,27,28,31,32,33,35,36,37,38,40,41,42,43,44,45,46]
theorem innerKeep_index (w : Word 47) (j : Fin 39) :
    (innerKeep w)[j.val] = w[(innerIndices[j.val]).val] := by
  fin_cases j <;> rfl

theorem innerFull_index (w : Word 39) (j : Fin 39) :
    (innerFull w)[(innerIndices[j.val]).val] = w[j.val] := by
  fin_cases j <;> rfl

theorem innerIndices_cover (i : Fin 47) :
    i.val ≠ 15 → i.val ≠ 17 → i.val ≠ 19 → i.val ≠ 26 → i.val ≠ 29 → i.val ≠ 30 → i.val ≠ 34 → i.val ≠ 39 →
    ∃ j : Fin 39, (innerIndices[j.val]).val = i.val := by
  intro h15 h17 h19 h26 h29 h30 h34 h39
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨9, rfl⟩
  · exact ⟨10, rfl⟩
  · exact ⟨11, rfl⟩
  · exact ⟨12, rfl⟩
  · exact ⟨13, rfl⟩
  · exact ⟨14, rfl⟩
  · exact False.elim (h15 rfl)
  · exact ⟨15, rfl⟩
  · exact False.elim (h17 rfl)
  · exact ⟨16, rfl⟩
  · exact False.elim (h19 rfl)
  · exact ⟨17, rfl⟩
  · exact ⟨18, rfl⟩
  · exact ⟨19, rfl⟩
  · exact ⟨20, rfl⟩
  · exact ⟨21, rfl⟩
  · exact ⟨22, rfl⟩
  · exact False.elim (h26 rfl)
  · exact ⟨23, rfl⟩
  · exact ⟨24, rfl⟩
  · exact False.elim (h29 rfl)
  · exact False.elim (h30 rfl)
  · exact ⟨25, rfl⟩
  · exact ⟨26, rfl⟩
  · exact ⟨27, rfl⟩
  · exact False.elim (h34 rfl)
  · exact ⟨28, rfl⟩
  · exact ⟨29, rfl⟩
  · exact ⟨30, rfl⟩
  · exact ⟨31, rfl⟩
  · exact False.elim (h39 rfl)
  · exact ⟨32, rfl⟩
  · exact ⟨33, rfl⟩
  · exact ⟨34, rfl⟩
  · exact ⟨35, rfl⟩
  · exact ⟨36, rfl⟩
  · exact ⟨37, rfl⟩
  · exact ⟨38, rfl⟩

theorem innerProjection_15 (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    :
    (innerFull q)[15].eval env + (innerFull r)[15].eval env + (innerFull s)[15].eval env =
      (r47Left A)[15].eval env * (r47Right X)[15].eval env +
      (r47Left B)[15].eval env * (r47Right Y)[15].eval env := by
  simp [innerFull, r47Left, r47Right, Expression.eval, hA, hB, hX, hY]

theorem innerProjection_17 (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    :
    (innerFull q)[17].eval env + (innerFull r)[17].eval env + (innerFull s)[17].eval env =
      (r47Left A)[17].eval env * (r47Right X)[17].eval env +
      (r47Left B)[17].eval env * (r47Right Y)[17].eval env := by
  simp [innerFull, r47Left, r47Right, Expression.eval, hA, hB, hX, hY]

theorem innerProjection_19 (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    :
    (innerFull q)[19].eval env + (innerFull r)[19].eval env + (innerFull s)[19].eval env =
      (r47Left A)[19].eval env * (r47Right X)[19].eval env +
      (r47Left B)[19].eval env * (r47Right Y)[19].eval env := by
  simp [innerFull, r47Left, r47Right, Expression.eval, hA, hB, hX, hY]

theorem innerProjection_26 (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    :
    (innerFull q)[26].eval env + (innerFull r)[26].eval env + (innerFull s)[26].eval env =
      (r47Left A)[26].eval env * (r47Right X)[26].eval env +
      (r47Left B)[26].eval env * (r47Right Y)[26].eval env := by
  simp [innerFull, r47Left, r47Right, Expression.eval, hA, hB, hX, hY]

theorem innerProjection_29 (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    :
    (innerFull q)[29].eval env + (innerFull r)[29].eval env + (innerFull s)[29].eval env =
      (r47Left A)[29].eval env * (r47Right X)[29].eval env +
      (r47Left B)[29].eval env * (r47Right Y)[29].eval env := by
  simp [innerFull, r47Left, r47Right, Expression.eval, hA, hB, hX, hY]

theorem innerProjection_30 (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    :
    (innerFull q)[30].eval env + (innerFull r)[30].eval env + (innerFull s)[30].eval env =
      (r47Left A)[30].eval env * (r47Right X)[30].eval env +
      (r47Left B)[30].eval env * (r47Right Y)[30].eval env := by
  simp [innerFull, r47Left, r47Right, Expression.eval, hA, hB, hX, hY]

theorem innerProjection_34 (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    :
    (innerFull q)[34].eval env + (innerFull r)[34].eval env + (innerFull s)[34].eval env =
      (r47Left A)[34].eval env * (r47Right X)[34].eval env +
      (r47Left B)[34].eval env * (r47Right Y)[34].eval env := by
  simp [innerFull, r47Left, r47Right, Expression.eval, hA, hB, hX, hY]

theorem innerProjection_39 (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    :
    (innerFull q)[39].eval env + (innerFull r)[39].eval env + (innerFull s)[39].eval env =
      (r47Left A)[39].eval env * (r47Right X)[39].eval env +
      (r47Left B)[39].eval env * (r47Right Y)[39].eval env := by
  simp [innerFull, r47Left, r47Right, Expression.eval, hA, hB, hX, hY]

lemma mixed_left_index (A Y : Word 16) (i : Fin 47) :
    (r47MixedLeft A Y)[i.val] = (r47Left A)[i.val] + (r47Right Y)[i.val] := by
  simp only [r47MixedLeft, Vector.getElem_ofFn]
  rfl
lemma mixed_right_index (B X : Word 16) (i : Fin 47) :
    (r47MixedRight B X)[i.val] = (r47Left B)[i.val] + (r47Right X)[i.val] := by
  simp only [r47MixedRight, Vector.getElem_ofFn]
  rfl

theorem innerProjection_keep (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (j : Fin 39) :
    (innerFull q)[(innerIndices[j.val]).val].eval env + (innerFull r)[(innerIndices[j.val]).val].eval env + (innerFull s)[(innerIndices[j.val]).val].eval env =
      (r47Left A)[(innerIndices[j.val]).val].eval env * (r47Right X)[(innerIndices[j.val]).val].eval env +
      (r47Left B)[(innerIndices[j.val]).val].eval env * (r47Right Y)[(innerIndices[j.val]).val].eval env := by
  have qj := hq j.val j.isLt
  have rj := hr j.val j.isLt
  have sj := hs j.val j.isLt
  rw [innerKeep_index, innerKeep_index] at qj
  rw [innerKeep_index, innerKeep_index] at rj
  rw [innerKeep_index, innerKeep_index] at sj
  simp only [innerFull_index]
  rw [mixed_left_index A Y (innerIndices[j.val]), mixed_right_index B X (innerIndices[j.val])] at qj
  simp only [Expression.eval] at qj
  rw [qj, rj, sj]
  ring_nf
  simp only [show (2 : K) = 0 by decide, zero_mul, mul_zero, zero_add, add_zero]

theorem innerProjection (env : Environment K) (A B X Y : Word 16) (q r s : Word 39)
    (hq : ∀ i (hi : i < 39), q[i].eval env = (innerKeep (r47MixedLeft A Y))[i].eval env * (innerKeep (r47MixedRight B X))[i].eval env)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (i : ℕ) (hi : i < 47) :
    (innerFull q)[i].eval env + (innerFull r)[i].eval env + (innerFull s)[i].eval env =
      (r47Left A)[i].eval env * (r47Right X)[i].eval env +
      (r47Left B)[i].eval env * (r47Right Y)[i].eval env := by
  by_cases h15 : i = 15
  · subst i
    exact innerProjection_15 env A B X Y q r s hq hr hs hA hB hX hY
  by_cases h17 : i = 17
  · subst i
    exact innerProjection_17 env A B X Y q r s hq hr hs hA hB hX hY
  by_cases h19 : i = 19
  · subst i
    exact innerProjection_19 env A B X Y q r s hq hr hs hA hB hX hY
  by_cases h26 : i = 26
  · subst i
    exact innerProjection_26 env A B X Y q r s hq hr hs hA hB hX hY
  by_cases h29 : i = 29
  · subst i
    exact innerProjection_29 env A B X Y q r s hq hr hs hA hB hX hY
  by_cases h30 : i = 30
  · subst i
    exact innerProjection_30 env A B X Y q r s hq hr hs hA hB hX hY
  by_cases h34 : i = 34
  · subst i
    exact innerProjection_34 env A B X Y q r s hq hr hs hA hB hX hY
  by_cases h39 : i = 39
  · subst i
    exact innerProjection_39 env A B X Y q r s hq hr hs hA hB hX hY
  obtain ⟨j, hj⟩ := innerIndices_cover ⟨i, hi⟩ h15 h17 h19 h26 h29 h30 h34 h39
  change (innerIndices[j.val]).val = i at hj
  have h := innerProjection_keep env A B X Y q r s hq hr hs hA hB hX hY j
  simpa only [hj] using h

theorem innerTile_sound (env : Environment K) (A B X Y : Word 16) (r s : Word 39)
    (hr : ∀ i (hi : i < 39), r[i].eval env = (innerKeep (r47Left A))[i].eval env * (innerKeep (r47Left B))[i].eval env)
    (hs : ∀ i (hi : i < 39), s[i].eval env = (innerKeep (r47Right X))[i].eval env * (innerKeep (r47Right Y))[i].eval env)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0) :
    soundJudge env (innerTile A B X Y r s) (tileResult env A B X Y) := by
  unfold innerTile
  apply soundJudge.bind (colAnd_sound env _ _)
  intro q hq
  apply soundJudge.pure
  exact reference_cross_bridge env A B X Y (innerFull q) (innerFull r) (innerFull s)
    (innerProjection env A B X Y q r s hq hr hs hA hB hX hY)

theorem innerTile_complete (env : ProverEnvironment K) (A B X Y : Word 16) (r s : Word 39)
    (hr : ∀ i (hi : i < 39), r[i].eval env.toEnvironment = (innerKeep (r47Left A))[i].eval env.toEnvironment * (innerKeep (r47Left B))[i].eval env.toEnvironment)
    (hs : ∀ i (hi : i < 39), s[i].eval env.toEnvironment = (innerKeep (r47Right X))[i].eval env.toEnvironment * (innerKeep (r47Right Y))[i].eval env.toEnvironment)
    (hA : ∀ i (hi : i < 16), i % 4 = 3 → A[i].eval env.toEnvironment = 0)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env.toEnvironment = 0)
    (hX : ∀ i (hi : i < 16), 12 ≤ i → X[i].eval env.toEnvironment = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env.toEnvironment = 0) :
    completeJudge env (innerTile A B X Y r s) (tileResult env.toEnvironment A B X Y) := by
  unfold innerTile
  apply completeJudge.bind (colAnd_complete env _ _)
  intro q hq
  apply completeJudge.pure
  exact reference_cross_bridge env.toEnvironment A B X Y (innerFull q) (innerFull r) (innerFull s)
    (innerProjection env.toEnvironment A B X Y q r s hq hr hs hA hB hX hY)

theorem law_innerKeep {Q : Wire → Prop} (w : Word 47) (h : WordQ Q w) : WordQ Q (innerKeep w) := by
  intro i hi
  interval_cases i <;> simp only [innerKeep, Vector.getElem_mk] <;> exact h _ (by omega)

theorem law_innerFull {Q : Wire → Prop} (L : WireLaw Q) (w : Word 39)
    (h : WordQ Q w) : WordQ Q (innerFull w) := by
  intro i hi
  interval_cases i <;> simp only [innerFull, Vector.getElem_mk] <;>
    first | exact h _ (by omega) | exact L.const 0

theorem innerTile_checked {aff : Prop} (A B X Y : Word 16) (r s : Word 39)
    (hA : aff → WordQ Affine A) (hB : aff → WordQ Affine B)
    (hX : aff → WordQ Affine X) (hY : aff → WordQ Affine Y)
    (hr : aff → WordQ Affine r) (hs : aff → WordQ Affine s) :
    Checked aff (innerTile A B X Y r s) GF2Core.AffineW := by
  unfold innerTile
  apply Checked.bind (colAnd_checked _ _ (fun h => law_innerKeep _ (law_r47MixedLeft affineLaw A Y (hA h) (hY h)))
    (fun h => law_innerKeep _ (law_r47MixedRight affineLaw B X (hB h) (hX h))))
  intro q hq
  exact Checked.pure _ (fun h => law_output affineLaw _ _ _ (law_innerFull affineLaw q (hq h)) (law_innerFull affineLaw r (hr h)) (law_innerFull affineLaw s (hs h)))

theorem innerTile_safe {n : ℕ} (A B X Y : Word 16) (r s : Word 39)
    (hA : WordQ (Reads n) A) (hB : WordQ (Reads n) B)
    (hX : WordQ (Reads n) X) (hY : WordQ (Reads n) Y)
    (hr : WordQ (Reads n) r) (hs : WordQ (Reads n) s) :
    Safe n (innerTile A B X Y r s) (fun k w => ReadsW k w) := by
  unfold innerTile
  refine Safe.bind (colAnd_safe _ _ (law_innerKeep _ (law_r47MixedLeft (readsLaw n) A Y hA hY))
    (law_innerKeep _ (law_r47MixedRight (readsLaw n) B X hB hX))) fun k hk q hq => ?_
  refine Safe.pure _ fun m hm => ?_
  exact law_output (readsLaw m) _ _ _ (law_innerFull (readsLaw m) q (readsW_mono hq hm)) (law_innerFull (readsLaw m) r (readsW_mono hr (by omega))) (law_innerFull (readsLaw m) s (readsW_mono hs (by omega)))

theorem innerTile_elab (A B X Y : Word 16) (r s : Word 39) : ElabSpec (innerTile A B X Y r s) 39 := by
  unfold innerTile
  exact (ElabSpec.bind (colAnd_elab _ _) fun _ => ElabSpec.pure _).eq (by omega)

end GF2BatchTileTree
