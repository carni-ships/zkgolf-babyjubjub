import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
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
import Solution.BabyJubJubScalarMulGF2.OddGF2Grid
import Solution.BabyJubJubScalarMulGF2.OddGF2GridSetupMetadata
import Solution.BabyJubJubScalarMulGF2.OddGF2PackedPort
import Solution.BabyJubJubScalarMulGF2.OddGF2SetupMetadata
import Solution.BabyJubJubScalarMulGF2.RnsPackMetadata
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.WireForms
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core GF2RnsVec GF2RnsOps GF2MontRnsStep Short WeierRnsStep WeierRnsAdd
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem oddPack_wordQ {Q : Wire → Prop} (L : WireLaw Q) (p : RnsVal × RnsVal) (x : Word 254)
    (hp : WordQ Q (packRnsFields p.1)) (hq : WordQ Q (packRnsFields p.2))
    (hx : WordQ Q x) : WordQ Q (oddPack p x) := by
  intro i hi
  simp only [oddPack, Vector.getElem_ofFn]
  split
  next h =>
    simp only [oddPairPack, Vector.getElem_ofFn]
    split
    next h' =>
      simp only [oddRnsPack, Vector.getElem_ofFn]
      split
      next h'' => exact hp _ h''
      next => exact L.const 0
    next h' =>
      simp only [oddRnsPack, Vector.getElem_ofFn]
      split
      next h'' => exact hq _ h''
      next => exact L.const 0
  next h => exact hx _ (by omega)

theorem oddXs_affine (g : OddGridOutput) (h : OddSetupAffine g) (i : Fin 8) :
    GF2Core.AffineW (oddXs g)[i] := by
  fin_cases i <;> simp only [oddXs] <;> first | exact h.1.1 | exact h.2.1.1 | exact h.2.2.1.1 | exact h.2.2.2.1.1 | exact h.2.2.2.2.1.1 | exact h.2.2.2.2.2.1.1 | exact h.2.2.2.2.2.2.1.1 | exact h.2.2.2.2.2.2.2.1

theorem oddXs_reads {n : ℕ} (g : OddGridOutput) (h : OddSetupReads n g) (i : Fin 8) :
    ReadsW n (oddXs g)[i] := by
  fin_cases i <;> simp only [oddXs] <;> first | exact h.1.1 | exact h.2.1.1 | exact h.2.2.1.1 | exact h.2.2.2.1.1 | exact h.2.2.2.2.1.1 | exact h.2.2.2.2.2.1.1 | exact h.2.2.2.2.2.2.1.1 | exact h.2.2.2.2.2.2.2.1

theorem oddPackedTable_affine (s : OddGridOutput × Vector (RnsVal × RnsVal) 8)
    (h : OddGridSetupAffine s) : ∀ i (hi : i < 8), GF2Core.AffineW (oddPackedTable s.1 s.2)[i] := by
  intro i hi
  simpa [oddPackedTable, WordQ, GF2Core.AffineW, ReadsW] using oddPack_wordQ affineLaw s.2[i] (oddXs s.1)[i]
    (pack_affine _ (h.2.2.2 ⟨i, hi⟩).1) (pack_affine _ (h.2.2.2 ⟨i, hi⟩).2)
    (oddXs_affine s.1 h.1 ⟨i, hi⟩)

theorem oddPackedTable_reads {n : ℕ} (s : OddGridOutput × Vector (RnsVal × RnsVal) 8)
    (h : OddGridSetupReads n s) : ∀ i (hi : i < 8), ReadsW n (oddPackedTable s.1 s.2)[i] := by
  intro i hi
  simpa [oddPackedTable, WordQ, GF2Core.AffineW, ReadsW] using oddPack_wordQ (readsLaw n) s.2[i] (oddXs s.1)[i]
    (pack_reads _ (h.2.2.2 ⟨i, hi⟩).1) (pack_reads _ (h.2.2.2 ⟨i, hi⟩).2)
    (oddXs_reads s.1 h.1 ⟨i, hi⟩)
theorem oddPackedTable_high_affine (s : OddGridOutput × Vector (RnsVal × RnsVal) 8)
    (h : OddGridSetupAffine s) (i : ℕ) (hi : i < 8) :
    GF2Core.AffineW (sliceWord 1100 34 (oddPackedTable s.1 s.2)[i]) :=
  affine_sliceWord 1100 34 (oddPackedTable_affine s h i hi)

theorem oddPackedTable_high_reads {n : ℕ} (s : OddGridOutput × Vector (RnsVal × RnsVal) 8)
    (h : OddGridSetupReads n s) (i : ℕ) (hi : i < 8) :
    ReadsW n (sliceWord 1100 34 (oddPackedTable s.1 s.2)[i]) :=
  reads_sliceWord 1100 34 (oddPackedTable_reads s h i hi)




end GF2BatchTileTree
