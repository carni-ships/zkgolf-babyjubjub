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
import Solution.BabyJubJubScalarMulGF2.SparseGrid
import Solution.BabyJubJubScalarMulGF2.SparseRowMetadata
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def SparseGridAffine {n m : ℕ} (v : Vector (Vector (Word 16) n) m) : Prop :=
  ∀ i (hi : i < m), SparseRowAffine v[i]

def SparseGridReads {n m : ℕ} (k : ℕ) (v : Vector (Vector (Word 16) n) m) : Prop :=
  ∀ i (hi : i < m), SparseRowReads k v[i]

theorem sparseGrid_checked {aff : Prop} {n : ℕ} (xs : Vector SparsePair n) (ss : Vector (Word 39) n)
    (hx : aff → SparsePairsAffine xs) (hs : aff → SparseWordsAffine ss) :
    ∀ {m : ℕ} (us : Vector SparsePair m) (rs : Vector (Word 39) m),
    (aff → SparsePairsAffine us) → (aff → SparseWordsAffine rs) →
    Checked aff (sparseGrid xs ss us rs) SparseGridAffine
  | 0, _, _, _, _ => Checked.pure _ (by intro _ i hi; omega)
  | m+1, us, rs, hu, hr => by
    have hup : aff → SparsePairsAffine us.pop := by
      intro h i hi; simpa only [Vector.getElem_pop] using hu h i (by omega)
    have hrp : aff → SparseWordsAffine rs.pop := by
      intro h i hi; simpa only [Vector.getElem_pop] using hr h i (by omega)
    refine Checked.bind (sparseGrid_checked xs ss hx hs us.pop rs.pop hup hrp) fun lo hlo => ?_
    refine Checked.bind (sparseRow_checked us[m] rs[m] (fun h => hu h m (by omega))
      (fun h => hr h m (by omega)) xs ss hx hs) fun hi hhi => ?_
    apply Checked.pure
    intro h i hbound
    by_cases hlt : i < m
    · rw [Vector.getElem_push_lt hlt]; exact hlo h i hlt
    · have : i = m := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hhi h

theorem sparseGrid_safe {n : ℕ} (xs : Vector SparsePair n) (ss : Vector (Word 39) n) :
    ∀ {m : ℕ} (us : Vector SparsePair m) (rs : Vector (Word 39) m) {k : ℕ},
    SparsePairsReads k xs → SparseWordsReads k ss → SparsePairsReads k us → SparseWordsReads k rs →
    Safe k (sparseGrid xs ss us rs) SparseGridReads
  | 0, _, _, _, _, _, _, _ => Safe.pure _ (by intro _ _ i hi; omega)
  | m+1, us, rs, k, hx, hs, hu, hr => by
    have hup : SparsePairsReads k us.pop := by
      intro i hi; simpa only [Vector.getElem_pop] using hu i (by omega)
    have hrp : SparseWordsReads k rs.pop := by
      intro i hi; simpa only [Vector.getElem_pop] using hr i (by omega)
    refine Safe.bind (sparseGrid_safe xs ss us.pop rs.pop hx hs hup hrp) fun p hp lo hlo => ?_
    refine Safe.bind (sparseRow_safe us[m] rs[m] xs ss
      (readsW_mono (hu m (by omega)).1 hp) (readsW_mono (hu m (by omega)).2 hp)
      (readsW_mono (hr m (by omega)) hp)
      (fun i hi => ⟨readsW_mono (hx i hi).1 hp, readsW_mono (hx i hi).2 hp⟩)
      (fun i hi => readsW_mono (hs i hi) hp)) fun q hq hi hhi => ?_
    apply Safe.pure
    intro t ht i hbound j hj
    by_cases hlt : i < m
    · rw [Vector.getElem_push_lt hlt]; exact readsW_mono (hlo i hlt j hj) (by omega)
    · have : i = m := by omega
      subst i
      have hh := readsW_mono (hhi j hj) ht
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hh
end GF2BatchTileTree
