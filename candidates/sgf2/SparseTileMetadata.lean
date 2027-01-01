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
import Solution.BabyJubJubScalarMulGF2.NineRowTile
import Solution.BabyJubJubScalarMulGF2.SparseTileHeader
import Solution.BabyJubJubScalarMulGF2.WeierTable17
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
attribute [local irreducible] r47Left r47Right r47MixedLeft r47MixedRight

theorem sparseLeft_law {Q : Wire → Prop} (L : WireLaw Q) (A Y : Word 16)
    (hA : WordQ Q A) (hY : WordQ Q Y) : WordQ Q (sparseLeft A Y) := by
  intro i hi
  simp only [sparseLeft, Vector.getElem_ofFn]
  split
  · exact law_r47Left L A hA i hi
  · exact law_r47MixedLeft L A Y hA hY i hi

theorem sparseRight_law {Q : Wire → Prop} (L : WireLaw Q) (B X : Word 16)
    (hB : WordQ Q B) (hX : WordQ Q X) : WordQ Q (sparseRight B X) := by
  intro i hi
  simp only [sparseRight, Vector.getElem_ofFn]
  split
  · exact law_r47Right L X hX i hi
  · exact law_r47MixedRight L B X hB hX i hi

theorem sparsePairTile_elab (A B X Y : Word 16) (r s : Word 39) :
    ElabSpec (sparsePairTile A B X Y r s) 47 := by
  unfold sparsePairTile
  exact (ElabSpec.bind (colAnd_elab _ _) fun _ => ElabSpec.pure _).eq (by omega)

theorem sparsePairTile_checked {aff : Prop} (A B X Y : Word 16) (r s : Word 39)
    (hA : aff → WordQ Affine A) (hB : aff → WordQ Affine B)
    (hX : aff → WordQ Affine X) (hY : aff → WordQ Affine Y)
    (hr : aff → WordQ Affine r) (hs : aff → WordQ Affine s) :
    Checked aff (sparsePairTile A B X Y r s) GF2Core.AffineW := by
  unfold sparsePairTile
  apply Checked.bind (colAnd_checked _ _ (fun h => sparseLeft_law affineLaw A Y (hA h) (hY h))
    (fun h => sparseRight_law affineLaw B X (hB h) (hX h)))
  intro q hq
  exact Checked.pure _ (fun h => law_output affineLaw q _ _ (hq h)
    (law_innerFull affineLaw r (hr h)) (law_innerFull affineLaw s (hs h)))

theorem sparsePairTile_safe {n : ℕ} (A B X Y : Word 16) (r s : Word 39)
    (hA : WordQ (Reads n) A) (hB : WordQ (Reads n) B)
    (hX : WordQ (Reads n) X) (hY : WordQ (Reads n) Y)
    (hr : WordQ (Reads n) r) (hs : WordQ (Reads n) s) :
    Safe n (sparsePairTile A B X Y r s) (fun k w => ReadsW k w) := by
  unfold sparsePairTile
  refine Safe.bind (colAnd_safe _ _ (sparseLeft_law (readsLaw n) A Y hA hY)
    (sparseRight_law (readsLaw n) B X hB hX)) fun k hk q hq => ?_
  refine Safe.pure _ fun m hm => ?_
  exact law_output (readsLaw m) q _ _ (readsW_mono hq hm)
    (law_innerFull (readsLaw m) r (readsW_mono hr (by omega)))
    (law_innerFull (readsLaw m) s (readsW_mono hs (by omega)))
end GF2BatchTileTree
