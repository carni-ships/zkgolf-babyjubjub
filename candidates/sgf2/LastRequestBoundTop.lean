import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FastBoundSelector
import Solution.BabyJubJubScalarMulGF2.LastRequestSelector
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
import Solution.BabyJubJubScalarMulGF2.OddGF2BoundTopSelector

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def lastRequestBoundTopSelector (T : Eight63Table) (a b : Word 126) := do
  let recoded ← recodeRunFast (scalarDigits a b) 0
  let top ← topRequestFast a[125] b[124] b[125] recoded.2
  let selected ← lastRequestSelector T (scalarFlags top.1 recoded.1) (scalarSigns top.1 recoded.1)
  pure (top, recoded, selected)

theorem lastRequestBoundTopSelector_cost (T : Eight63Table) (a b : Word 126) :
    CostIs (lastRequestBoundTopSelector T a b) ⟨217453,217453⟩ := by
  unfold lastRequestBoundTopSelector
  apply costIs_eq (CostIs.bind (recodeRunFast_cost (scalarDigits a b) 0) fun r =>
    CostIs.bind (topRequestFast_cost _ _ _ _) fun t =>
    CostIs.bind (lastRequestSelector_cost T (scalarFlags t.1 r.1) (scalarSigns t.1 r.1)) fun _ => CostIs.pure _)
  simp [scalarDigits, Count.zero]
  rfl

theorem lastRequestBoundTopSelector_sound (e : Environment K) (T : Eight63Table) (a b : Word 126)
    (h549 : ∀ d : Fin 8, T[d.val][549] = 0)
    (h1099 : ∀ d : Fin 8, T[d.val][1099] = 0) :
    soundJudge e (lastRequestBoundTopSelector T a b) (BoundTopSelectorFacts e T a b) := by
  unfold lastRequestBoundTopSelector
  apply soundJudge.bind (recodeRunFast_sound e (scalarDigits a b) 0); intro r hr
  apply soundJudge.bind (topRequestFast_sound e _ _ _ _); intro t ht
  apply soundJudge.bind (lastRequestSelector_sound e T _ _ h549 h1099); intro s hs
  exact soundJudge.pure _ ⟨ht, hr, hs⟩

theorem lastRequestBoundTopSelector_complete (e : ProverEnvironment K) (T : Eight63Table) (a b : Word 126)
    (h549 : ∀ d : Fin 8, T[d.val][549] = 0)
    (h1099 : ∀ d : Fin 8, T[d.val][1099] = 0) :
    completeJudge e (lastRequestBoundTopSelector T a b) (BoundTopSelectorFacts e.toEnvironment T a b) := by
  unfold lastRequestBoundTopSelector
  apply completeJudge.bind (recodeRunFast_complete e (scalarDigits a b) 0); intro r hr
  apply completeJudge.bind (topRequestFast_complete e _ _ _ _); intro t ht
  apply completeJudge.bind (lastRequestSelector_complete e T _ _ h549 h1099); intro s hs
  exact completeJudge.pure _ ⟨ht, hr, hs⟩

theorem lastRequestBoundTopSelector_elab (T : Eight63Table) (a b : Word 126) :
    ElabSpec (lastRequestBoundTopSelector T a b) 217453 := by
  unfold lastRequestBoundTopSelector
  exact (ElabSpec.bind (recodeRunFast_elab (scalarDigits a b) 0) fun r =>
    ElabSpec.bind (topRequestFast_elab _ _ _ _) fun t =>
    ElabSpec.bind (lastRequestSelector_elab T _ _) fun _ => ElabSpec.pure _).eq (by simp [scalarDigits])





end GF2OddTransfer
