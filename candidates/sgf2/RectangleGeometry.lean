import Mathlib.Tactic

namespace GF2BatchTileTree.HighWindow

def highCoeffA (h m i : ℕ) : ℕ :=
  ((List.range m).map fun j => if h ≤ i+j then 2^(i+j-h) else 0).sum

def highCoeffB (h n j : ℕ) : ℕ :=
  ((List.range n).map fun i => if h ≤ i+j then 2^(i+j-h) else 0).sum

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Per-wire geometry for the 34 by 35 shared rectangle. -/
theorem highCoeffA34 : ∀ i ∈ Finset.range 34,
    highCoeffA 34 35 i + 1 = 2^(i+1) := by decide

theorem highCoeffB34 : ∀ j ∈ Finset.range 35,
    highCoeffB 34 34 j + 1 = 2^j := by decide

end GF2BatchTileTree.HighWindow

