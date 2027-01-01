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
import Solution.BabyJubJubScalarMulGF2.SparseCorrectionsMetadata
import Solution.BabyJubJubScalarMulGF2.SparseGrid
import Solution.BabyJubJubScalarMulGF2.SparseTileMetadata
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def SparseRowAffine {n : ℕ} (v : Vector (Word 16) n) : Prop :=
  ∀ i (hi : i < n), GF2Core.AffineW v[i]

def SparseRowReads {n : ℕ} (k : ℕ) (v : Vector (Word 16) n) : Prop :=
  ∀ i (hi : i < n), ReadsW k v[i]

theorem sparseRow_checked {aff : Prop} (u : SparsePair) (r : Word 39)
    (hu : aff → GF2Core.AffineW u.1 ∧ GF2Core.AffineW u.2) (hr : aff → GF2Core.AffineW r) :
    ∀ {n : ℕ} (xs : Vector SparsePair n) (ss : Vector (Word 39) n),
    (aff → SparsePairsAffine xs) → (aff → SparseWordsAffine ss) →
    Checked aff (sparseRow u r xs ss) SparseRowAffine
  | 0, _, _, _, _ => Checked.pure _ (by intro _ i hi; omega)
  | n+1, xs, ss, hx, hs => by
    have hxp : aff → SparsePairsAffine xs.pop := by
      intro h i hi; simpa only [Vector.getElem_pop] using hx h i (by omega)
    have hsp : aff → SparseWordsAffine ss.pop := by
      intro h i hi; simpa only [Vector.getElem_pop] using hs h i (by omega)
    refine Checked.bind (sparseRow_checked u r hu hr xs.pop ss.pop hxp hsp) fun lo hlo => ?_
    refine Checked.bind (sparsePairTile_checked _ _ _ _ _ _ (fun h => (hu h).1)
      (fun h => (hu h).2) (fun h => (hx h n (by omega)).1)
      (fun h => (hx h n (by omega)).2) hr (fun h => hs h n (by omega))) fun hi hhi => ?_
    apply Checked.pure
    intro h i hbound
    by_cases hlt : i < n
    · rw [Vector.getElem_push_lt hlt]; exact hlo h i hlt
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hhi h

theorem sparseRow_safe (u : SparsePair) (r : Word 39) :
    ∀ {n : ℕ} (xs : Vector SparsePair n) (ss : Vector (Word 39) n) {k : ℕ},
    ReadsW k u.1 → ReadsW k u.2 → ReadsW k r → SparsePairsReads k xs → SparseWordsReads k ss →
    Safe k (sparseRow u r xs ss) SparseRowReads
  | 0, _, _, _, _, _, _, _, _ => Safe.pure _ (by intro _ _ i hi; omega)
  | n+1, xs, ss, k, hu1, hu2, hr, hx, hs => by
    have hxp : SparsePairsReads k xs.pop := by
      intro i hi; simpa only [Vector.getElem_pop] using hx i (by omega)
    have hsp : SparseWordsReads k ss.pop := by
      intro i hi; simpa only [Vector.getElem_pop] using hs i (by omega)
    refine Safe.bind (sparseRow_safe u r xs.pop ss.pop hu1 hu2 hr hxp hsp) fun m hm lo hlo => ?_
    refine Safe.bind (sparsePairTile_safe _ _ _ _ _ _ (readsW_mono hu1 hm)
      (readsW_mono hu2 hm) (readsW_mono (hx n (by omega)).1 hm)
      (readsW_mono (hx n (by omega)).2 hm) (readsW_mono hr hm)
      (readsW_mono (hs n (by omega)) hm)) fun p hp hi hhi => ?_
    apply Safe.pure
    intro q hq i hbound
    by_cases hlt : i < n
    · rw [Vector.getElem_push_lt hlt]; exact readsW_mono (hlo i hlt) (by omega)
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using readsW_mono hhi hq
end GF2BatchTileTree
