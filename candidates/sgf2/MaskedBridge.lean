import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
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
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.MaskedBridge1
import Solution.BabyJubJubScalarMulGF2.MaskedBridge10
import Solution.BabyJubJubScalarMulGF2.MaskedBridge11
import Solution.BabyJubJubScalarMulGF2.MaskedBridge12
import Solution.BabyJubJubScalarMulGF2.MaskedBridge13
import Solution.BabyJubJubScalarMulGF2.MaskedBridge14
import Solution.BabyJubJubScalarMulGF2.MaskedBridge15
import Solution.BabyJubJubScalarMulGF2.MaskedBridge2
import Solution.BabyJubJubScalarMulGF2.MaskedBridge3
import Solution.BabyJubJubScalarMulGF2.MaskedBridge4
import Solution.BabyJubJubScalarMulGF2.MaskedBridge5
import Solution.BabyJubJubScalarMulGF2.MaskedBridge6
import Solution.BabyJubJubScalarMulGF2.MaskedBridge7
import Solution.BabyJubJubScalarMulGF2.MaskedBridge8
import Solution.BabyJubJubScalarMulGF2.MaskedBridge9
import Solution.BabyJubJubScalarMulGF2.MaskedBridgeBase
import Solution.BabyJubJubScalarMulGF2.OuterIdentity
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Tile4Pilot
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem maskedBridge (env : Environment K) (A B X Y : Word 16) (q r s : Word 47)
    (k : Fin 16)
    (hq : ∀ i (hi : i < 47), i ∈ usedIndices k.val → q[i].eval env + r[i].eval env + s[i].eval env =
      (r47Left A)[i].eval env * (r47Right X)[i].eval env +
      (r47Left B)[i].eval env * (r47Right Y)[i].eval env) :
    (r47Out q r s)[k.val].eval env = tileRhsAt env A B X Y ⟨k.val / 4, by omega⟩ ⟨k.val % 4, by omega⟩ := by
  fin_cases k
  · simpa [tileIndex] using maskedBridge0 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge1 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge2 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge3 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge4 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge5 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge6 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge7 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge8 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge9 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge10 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge11 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge12 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge13 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge14 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
  · simpa [tileIndex] using maskedBridge15 env A B X Y q r s (fun i hi hm => hq i hi (by simpa [usedIndices] using hm))
end GF2BatchTileTree
