import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.Eight63InputMetadata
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
import Solution.BabyJubJubScalarMulGF2.NineRowCorrection
import Solution.BabyJubJubScalarMulGF2.SparseGrid
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def SparseWordsAffine {n : ℕ} (v : Vector (Word 39) n) : Prop :=
  ∀ i (hi : i < n), GF2Core.AffineW v[i]

def SparseWordsReads {n : ℕ} (k : ℕ) (v : Vector (Word 39) n) : Prop :=
  ∀ i (hi : i < n), ReadsW k v[i]

theorem sparseCorrections_checked {aff : Prop} (f : Word 16 → Word 16 → Circuit K (Word 39))
    (hf : ∀ x y, (aff → GF2Core.AffineW x) → (aff → GF2Core.AffineW y) → Checked aff (f x y) GF2Core.AffineW) :
    ∀ {n : ℕ} (xs : Vector SparsePair n), (aff → SparsePairsAffine xs) →
      Checked aff (sparseCorrections f xs) SparseWordsAffine
  | 0, _, _ => Checked.pure _ (by intro _ i hi; omega)
  | n+1, xs, hx => by
    have hpop : aff → SparsePairsAffine xs.pop := by
      intro h i hi
      simpa only [Vector.getElem_pop] using hx h i (by omega)
    refine Checked.bind (sparseCorrections_checked f hf xs.pop hpop) fun lo hlo => ?_
    refine Checked.bind (hf xs[n].1 xs[n].2 (fun h => (hx h n (by omega)).1)
      (fun h => (hx h n (by omega)).2)) fun hi hhi => ?_
    apply Checked.pure
    intro h i hbound
    by_cases hlt : i < n
    · rw [Vector.getElem_push_lt hlt]; exact hlo h i hlt
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hhi h

theorem sparseCorrections_safe (f : Word 16 → Word 16 → Circuit K (Word 39))
    (hf : ∀ k x y, ReadsW k x → ReadsW k y → Safe k (f x y) (fun m w => ReadsW m w)) :
    ∀ {n : ℕ} (xs : Vector SparsePair n) {k : ℕ}, SparsePairsReads k xs →
      Safe k (sparseCorrections f xs) SparseWordsReads
  | 0, _, _, _ => Safe.pure _ (by intro _ _ i hi; omega)
  | n+1, xs, k, hx => by
    have hpop : SparsePairsReads k xs.pop := by
      intro i hi
      simpa only [Vector.getElem_pop] using hx i (by omega)
    refine Safe.bind (sparseCorrections_safe f hf xs.pop hpop) fun m hm lo hlo => ?_
    refine Safe.bind (hf m xs[n].1 xs[n].2 (readsW_mono (hx n (by omega)).1 hm)
      (readsW_mono (hx n (by omega)).2 hm)) fun p hp hi hhi => ?_
    apply Safe.pure
    intro q hq i hbound
    by_cases hlt : i < n
    · rw [Vector.getElem_push_lt hlt]; exact readsW_mono (hlo i hlt) (by omega)
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using readsW_mono hhi hq

theorem sparseTableCorrections_checked {aff : Prop} {n : ℕ} (xs : Vector SparsePair n)
    (hx : aff → SparsePairsAffine xs) :
    Checked aff (sparseCorrections innerTableCorrection xs) SparseWordsAffine :=
  sparseCorrections_checked _ innerTableCorrection_checked xs hx

theorem sparseRequestCorrections_checked {aff : Prop} {n : ℕ} (xs : Vector SparsePair n)
    (hx : aff → SparsePairsAffine xs) :
    Checked aff (sparseCorrections innerRequestCorrection xs) SparseWordsAffine :=
  sparseCorrections_checked _ innerRequestCorrection_checked xs hx

theorem sparseTableCorrections_safe {n k : ℕ} (xs : Vector SparsePair n)
    (hx : SparsePairsReads k xs) :
    Safe k (sparseCorrections innerTableCorrection xs) SparseWordsReads :=
  sparseCorrections_safe _ (fun _ x y => innerTableCorrection_safe x y) xs hx

theorem sparseRequestCorrections_safe {n k : ℕ} (xs : Vector SparsePair n)
    (hx : SparsePairsReads k xs) :
    Safe k (sparseCorrections innerRequestCorrection xs) SparseWordsReads :=
  sparseCorrections_safe _ (fun _ x y => innerRequestCorrection_safe x y) xs hx
end GF2BatchTileTree
