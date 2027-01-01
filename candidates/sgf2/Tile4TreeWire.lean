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
import Solution.BabyJubJubScalarMulGF2.Rank47Bridges
import Solution.BabyJubJubScalarMulGF2.Tile4Pilot
import Solution.BabyJubJubScalarMulGF2.WireForms
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem law_r47Left {Q : Wire → Prop} (L : WireLaw Q) (A : Word 16)
    (hA : WordQ Q A) : WordQ Q (r47Left A) := by
  intro i hi
  interval_cases i <;> simp only [r47Left, Vector.getElem_ofFn, Nat.reduceLT, ↓reduceIte] <;>
    repeat' first | apply L.add | exact hA _ (by omega)

theorem law_r47Right {Q : Wire → Prop} (L : WireLaw Q) (X : Word 16)
    (hX : WordQ Q X) : WordQ Q (r47Right X) := by
  intro i hi
  interval_cases i <;> simp only [r47Right, Vector.getElem_ofFn, Nat.reduceLT, ↓reduceIte] <;>
    repeat' first | apply L.add | exact hX _ (by omega)

theorem law_r47MixedLeft {Q : Wire → Prop} (L : WireLaw Q) (A Y : Word 16)
    (hA : WordQ Q A) (hY : WordQ Q Y) : WordQ Q (r47MixedLeft A Y) := by
  intro i hi
  simp only [r47MixedLeft, Vector.getElem_ofFn]
  exact L.add (law_r47Left L A hA i hi) (law_r47Right L Y hY i hi)

theorem law_r47MixedRight {Q : Wire → Prop} (L : WireLaw Q) (B X : Word 16)
    (hB : WordQ Q B) (hX : WordQ Q X) : WordQ Q (r47MixedRight B X) := by
  intro i hi
  simp only [r47MixedRight, Vector.getElem_ofFn]
  exact L.add (law_r47Left L B hB i hi) (law_r47Right L X hX i hi)

theorem law_output {Q : Wire → Prop} (L : WireLaw Q) (q r s : Word 47)
    (hq : WordQ Q q) (hr : WordQ Q r) (hs : WordQ Q s) : WordQ Q (r47Out q r s) := by
  intro i hi
  interval_cases i <;> simp [r47Out, Vector.getElem_ofFn] <;>
    repeat' first | apply L.add | exact hq _ (by omega) | exact hr _ (by omega) | exact hs _ (by omega)
end GF2BatchTileTree
