import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.LastRequestFullGrid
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
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The selector only consumes packed x/y columns 0..1098, so table groups
275..283 (columns 1100..1135) are dropped from the lookup grid. -/
def eight63TablesPrefix (T : Eight63Table) : Vector SparsePair 275 :=
  Vector.ofFn fun g => (eight63Tables T)[g.val]'(by omega)

theorem eight63TablesPrefix_get (T : Eight63Table) (j : ℕ) (hj : j < 275) :
    (eight63TablesPrefix T)[j]'(by omega) = (eight63Tables T)[j]'(by omega) := by
  simp [eight63TablesPrefix]

theorem eight63TablesPrefix_affine (T : Eight63Table)
    (ht : ∀ i (hi : i < 8), GF2Core.AffineW T[i]) :
    SparsePairsAffine (eight63TablesPrefix T) := by
  intro g hg
  constructor <;> intro i hi <;>
    simp only [eight63TablesPrefix, eight63Tables, Vector.getElem_ofFn] <;>
    split <;> rename_i h
  · exact affine_add (ht _ (by omega) _ (by omega)) (ht 7 (by omega) _ (by omega))
  · exact affine_const _
  · exact affine_add (ht _ (by omega) _ (by omega)) (ht 7 (by omega) _ (by omega))
  · exact affine_const _

theorem eight63TablesPrefix_reads (k : ℕ) (T : Eight63Table)
    (ht : ∀ i (hi : i < 8), ReadsW k T[i]) :
    SparsePairsReads k (eight63TablesPrefix T) := by
  intro g hg
  constructor <;> intro i hi <;>
    simp only [eight63TablesPrefix, eight63Tables, Vector.getElem_ofFn] <;>
    split <;> rename_i h
  · exact Reads.add (ht _ (by omega) _ (by omega)) (ht 7 (by omega) _ (by omega))
  · exact Reads.const k _
  · exact Reads.add (ht _ (by omega) _ (by omega)) (ht 7 (by omega) _ (by omega))
  · exact Reads.const k _

def lastRequestLookup (T : Eight63Table) (flags : Eight63Flags) :=
  lastRequestFullGrid (eight63TablesPrefix T) (eight63Reqs flags)

theorem lastRequestLookup_cost (T : Eight63Table) (flags : Eight63Flags) :
    CostIs (lastRequestLookup T flags) ⟨216889,216889⟩ :=
  lastRequestFullGrid_275_cost _ _

theorem lastRequestLookup_zero (e : Environment K) (flags : Eight63Flags) (i : Fin 16)
    (hi : 12 ≤ i.val) :
    Expression.eval e ((eight63Reqs flags)[15].1[i.val]) = 0 ∧
    Expression.eval e ((eight63Reqs flags)[15].2[i.val]) = 0 := by
  simp [eight63Reqs, Expression.eval, show ¬ 4 * 15 + i.val / 4 < 63 by omega]

theorem lastRequestLookup_sound (e : Environment K) (T : Eight63Table) (flags : Eight63Flags)
    (h549 : ∀ d : Fin 8, T[d.val][549] = 0)
    (h1099 : ∀ d : Fin 8, T[d.val][1099] = 0) :
    soundJudge e (lastRequestLookup T flags) (sparseGridResult e (eight63TablesPrefix T) (eight63Reqs flags)) := by
  apply lastRequestFullGrid_sound e _ _
    (fun j hj => by
      have hget : (eight63TablesPrefix T)[j]'(by omega) = (eight63Tables T)[j]'(by omega) :=
        eight63TablesPrefix_get T j hj
      have h := eight63Tables_zero e T ⟨j, by omega⟩
      simpa only [hget] using h)
    (fun j hj => eight63Reqs_zero e flags ⟨j, hj⟩)
  · intro i hi h; exact (lastRequestLookup_zero e flags ⟨i,hi⟩ h).1
  · intro i hi h; exact (lastRequestLookup_zero e flags ⟨i,hi⟩ h).2
  · intro i hi h
    have hget : (eight63TablesPrefix T)[137]'(by omega) = (eight63Tables T)[137]'(by omega) :=
      eight63TablesPrefix_get T 137 (by omega)
    have hh := eight63Tables_pad549 e T h549 ⟨i, hi⟩ h
    simpa only [hget] using hh
  · intro i hi h
    have hget : (eight63TablesPrefix T)[274]'(by omega) = (eight63Tables T)[274]'(by omega) :=
      eight63TablesPrefix_get T 274 (by omega)
    have hh := eight63Tables_pad1099 e T h1099 ⟨i, hi⟩ h
    simpa only [hget] using hh

theorem lastRequestLookup_complete (e : ProverEnvironment K) (T : Eight63Table) (flags : Eight63Flags)
    (h549 : ∀ d : Fin 8, T[d.val][549] = 0)
    (h1099 : ∀ d : Fin 8, T[d.val][1099] = 0) :
    completeJudge e (lastRequestLookup T flags) (sparseGridResult e.toEnvironment (eight63TablesPrefix T) (eight63Reqs flags)) := by
  apply lastRequestFullGrid_complete e _ _
    (fun j hj => by
      have hget : (eight63TablesPrefix T)[j]'(by omega) = (eight63Tables T)[j]'(by omega) :=
        eight63TablesPrefix_get T j hj
      have h := eight63Tables_zero e.toEnvironment T ⟨j, by omega⟩
      simpa only [hget] using h)
    (fun j hj => eight63Reqs_zero e.toEnvironment flags ⟨j, hj⟩)
  · intro i hi h; exact (lastRequestLookup_zero e.toEnvironment flags ⟨i,hi⟩ h).1
  · intro i hi h; exact (lastRequestLookup_zero e.toEnvironment flags ⟨i,hi⟩ h).2
  · intro i hi h
    have hget : (eight63TablesPrefix T)[137]'(by omega) = (eight63Tables T)[137]'(by omega) :=
      eight63TablesPrefix_get T 137 (by omega)
    have hh := eight63Tables_pad549 e.toEnvironment T h549 ⟨i, hi⟩ h
    simpa only [hget] using hh
  · intro i hi h
    have hget : (eight63TablesPrefix T)[274]'(by omega) = (eight63Tables T)[274]'(by omega) :=
      eight63TablesPrefix_get T 274 (by omega)
    have hh := eight63Tables_pad1099 e.toEnvironment T h1099 ⟨i, hi⟩ h
    simpa only [hget] using hh

theorem lastRequestLookup_elab (T : Eight63Table) (flags : Eight63Flags) :
    ElabSpec (lastRequestLookup T flags) 216889 := by
  exact (lastRequestFullGrid_elab (eight63TablesPrefix T) (eight63Reqs flags)).eq (by decide)

def LastRequestLookupAffine (out : Vector (Vector (Word 16) 275) 16) : Prop :=
  ∀ i (hi : i < 16) j (hj : j < 275), GF2Core.AffineW out[i][j]

def LastRequestLookupReads (k : ℕ) (out : Vector (Vector (Word 16) 275) 16) : Prop :=
  ∀ i (hi : i < 16) j (hj : j < 275), ReadsW k out[i][j]

theorem lastRequestLookup_checked {aff : Prop} (T : Eight63Table) (flags : Eight63Flags)
    (ht : aff → ∀ i (hi : i < 8), GF2Core.AffineW T[i])
    (hf : aff → ∀ i (hi : i < 63), GF2Core.AffineW flags[i]) :
    Checked aff (lastRequestLookup T flags) LastRequestLookupAffine :=
  lastRequestFullGrid_checked (eight63TablesPrefix T) (eight63Reqs flags)
    (fun h => eight63TablesPrefix_affine T (ht h))
    (fun h => eight63Reqs_affine flags (hf h))

theorem lastRequestLookup_safe {k : ℕ} (T : Eight63Table) (flags : Eight63Flags)
    (ht : ∀ i (hi : i < 8), ReadsW k T[i])
    (hf : ∀ i (hi : i < 63), ReadsW k flags[i]) :
    Safe k (lastRequestLookup T flags) LastRequestLookupReads :=
  lastRequestFullGrid_safe (eight63TablesPrefix T) (eight63Reqs flags)
    (eight63TablesPrefix_reads k T ht) (eight63Reqs_reads k flags hf)
end GF2BatchTileTree
