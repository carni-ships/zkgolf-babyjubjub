import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.Eight63InputMetadata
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
import Solution.BabyJubJubScalarMulGF2.Sparse63SelectedSlices


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000




end GF2BatchTileTree

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000




end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def Eight63LookupAffine (out : Vector (Vector (Word 16) 284) 16) : Prop :=
  ∀ i (hi : i < 16) j (hj : j < 284), GF2Core.AffineW out[i][j]

def Eight63WordsAffine (out : Vector (Word 1134) 63) : Prop :=
  ∀ r (hr : r < 63), GF2Core.AffineW out[r]


def Eight63LookupReads (k : ℕ) (out : Vector (Vector (Word 16) 284) 16) : Prop :=
  ∀ i (hi : i < 16) j (hj : j < 284), ReadsW k out[i][j]

def Eight63WordsReads (k : ℕ) (out : Vector (Word 1134) 63) : Prop :=
  ∀ r (hr : r < 63), ReadsW k out[r]


end GF2BatchTileTree

end
