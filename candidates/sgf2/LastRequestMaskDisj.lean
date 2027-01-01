import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.LastRequestTileSchedules
import Solution.BabyJubJubScalarMulGF2.MaskedBridgeBase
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

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem nf137_hdisj : ∀ k (hk : k < 16), nf137Mask[k] = false →
    ∀ t, t ∈ usedIndices k → t ∉ nf137Dropped := by
  intro k hk hm t ht
  interval_cases k <;> simp [nf137Mask, usedIndices, nf137Dropped] at hm ht ⊢ <;> omega

theorem nf274_hdisj : ∀ k (hk : k < 16), nf274Mask[k] = false →
    ∀ t, t ∈ usedIndices k → t ∉ nf274Dropped := by
  intro k hk hm t ht
  interval_cases k <;> simp [nf274Mask, usedIndices, nf274Dropped] at hm ht ⊢ <;> omega

theorem nf283_hdisj : ∀ k (hk : k < 16), nf283Mask[k] = false →
    ∀ t, t ∈ usedIndices k → t ∉ nf283Dropped := by
  intro k hk hm t ht
  interval_cases k <;> simp [nf283Mask, usedIndices, nf283Dropped] at hm ht ⊢ <;> omega

theorem f137_hdisj : ∀ k (hk : k < 16), f137Mask[k] = false →
    ∀ t, t ∈ usedIndices k → t ∉ f137Dropped := by
  intro k hk hm t ht
  interval_cases k <;> simp [f137Mask, usedIndices, f137Dropped] at hm ht ⊢ <;> omega

theorem f274_hdisj : ∀ k (hk : k < 16), f274Mask[k] = false →
    ∀ t, t ∈ usedIndices k → t ∉ f274Dropped := by
  intro k hk hm t ht
  interval_cases k <;> simp [f274Mask, usedIndices, f274Dropped] at hm ht ⊢ <;> omega

theorem f283_hdisj : ∀ k (hk : k < 16), f283Mask[k] = false →
    ∀ t, t ∈ usedIndices k → t ∉ f283Dropped := by
  intro k hk hm t ht
  interval_cases k <;> simp [f283Mask, usedIndices, f283Dropped] at hm ht ⊢ <;> omega

theorem ordFinal_hdisj : ∀ k (hk : k < 16), ordFinalMask[k] = false →
    ∀ t, t ∈ usedIndices k → t ∉ ordFinalDropped := by
  intro k hk hm t ht
  interval_cases k <;> simp [ordFinalMask, usedIndices, ordFinalDropped] at hm ht ⊢ <;> omega

end GF2BatchTileTree
