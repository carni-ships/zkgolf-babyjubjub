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
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.SparseGrid

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def SparsePairsAffine {n : ℕ} (v : Vector SparsePair n) : Prop :=
  ∀ i (hi : i < n), GF2Core.AffineW v[i].1 ∧ GF2Core.AffineW v[i].2

def SparsePairsReads {n : ℕ} (k : ℕ) (v : Vector SparsePair n) : Prop :=
  ∀ i (hi : i < n), ReadsW k v[i].1 ∧ ReadsW k v[i].2

theorem eight63Reqs_affine (flags : Eight63Flags)
    (hf : ∀ i (hi : i < 63), GF2Core.AffineW flags[i]) : SparsePairsAffine (eight63Reqs flags) := by
  intro g hg
  constructor <;> intro i hi <;>
    simp only [eight63Reqs, Vector.getElem_ofFn] <;>
    split <;> rename_i h
  · exact hf _ (by omega) _ (by omega)
  · exact affine_const _
  · exact hf _ (by omega) _ (by omega)
  · exact affine_const _

theorem eight63Reqs_reads (k : ℕ) (flags : Eight63Flags)
    (hf : ∀ i (hi : i < 63), ReadsW k flags[i]) : SparsePairsReads k (eight63Reqs flags) := by
  intro g hg
  constructor <;> intro i hi <;>
    simp only [eight63Reqs, Vector.getElem_ofFn] <;>
    split <;> rename_i h
  · exact hf _ (by omega) _ (by omega)
  · exact Reads.const k _
  · exact hf _ (by omega) _ (by omega)
  · exact Reads.const k _

theorem eight63Tables_affine (T : Eight63Table)
    (ht : ∀ i (hi : i < 8), GF2Core.AffineW T[i]) : SparsePairsAffine (eight63Tables T) := by
  intro g hg
  constructor <;> intro i hi <;>
    simp only [eight63Tables, Vector.getElem_ofFn] <;>
    split <;> rename_i h
  · exact affine_add (ht _ (by omega) _ (by omega)) (ht 7 (by omega) _ (by omega))
  · exact affine_const _
  · exact affine_add (ht _ (by omega) _ (by omega)) (ht 7 (by omega) _ (by omega))
  · exact affine_const _

theorem eight63Tables_reads (k : ℕ) (T : Eight63Table)
    (ht : ∀ i (hi : i < 8), ReadsW k T[i]) : SparsePairsReads k (eight63Tables T) := by
  intro g hg
  constructor <;> intro i hi <;>
    simp only [eight63Tables, Vector.getElem_ofFn] <;>
    split <;> rename_i h
  · exact Reads.add (ht _ (by omega) _ (by omega)) (ht 7 (by omega) _ (by omega))
  · exact Reads.const k _
  · exact Reads.add (ht _ (by omega) _ (by omega)) (ht 7 (by omega) _ (by omega))
  · exact Reads.const k _
end GF2BatchTileTree
