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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Rank47Bridges
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge0
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge1
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge10
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge11
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge12
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge13
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge14
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge15
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge2
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge3
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge4
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge5
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge6
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge7
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge8
import Solution.BabyJubJubScalarMulGF2.ReferenceBridge9
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem reference_cross_bridge (env : Environment K) (A B X Y : Word 16) (q r s : Word 47)
    (hq : ∀ i (hi : i < 47), q[i].eval env + r[i].eval env + s[i].eval env =
      (r47Left A)[i].eval env * (r47Right X)[i].eval env +
      (r47Left B)[i].eval env * (r47Right Y)[i].eval env) :
    tileResult env A B X Y (r47Out q r s) := by
  unfold tileResult
  exact ⟨referenceBridge0 env A B X Y q r s hq, referenceBridge1 env A B X Y q r s hq, referenceBridge2 env A B X Y q r s hq, referenceBridge3 env A B X Y q r s hq, referenceBridge4 env A B X Y q r s hq, referenceBridge5 env A B X Y q r s hq, referenceBridge6 env A B X Y q r s hq, referenceBridge7 env A B X Y q r s hq, referenceBridge8 env A B X Y q r s hq, referenceBridge9 env A B X Y q r s hq, referenceBridge10 env A B X Y q r s hq, referenceBridge11 env A B X Y q r s hq, referenceBridge12 env A B X Y q r s hq, referenceBridge13 env A B X Y q r s hq, referenceBridge14 env A B X Y q r s hq, referenceBridge15 env A B X Y q r s hq⟩
end GF2BatchTileTree
