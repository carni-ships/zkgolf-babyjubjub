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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.SignedFallbackMath


section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Specs.BabyJubJub (Point OnCurve add zero)
open WeierCurve WeierRnsAdd WeierTable17 MontCurve MontComplete GroupLaw
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A tagged radix-four step for arbitrary curve points; the selected cell
    may encode negative as well as positive coefficients. -/
theorem Tagged.advance_general {Z A D B : Point}
    (hZ : OnCurve Z) (hD : OnCurve D) (ha : Tagged Z A) (hb : Tagged D B) :
    Tagged (add (smul 4 Z) D) (add (smul 4 A) B) := by
  have hE : smul 4 order2 = zero := by
    rw [tag_four order2 order2_onCurve, add_order2_self, GroupLaw.zero_add]
  refine ⟨add_onCurve (smul_onCurve ha.on 4) hb.on, ?_⟩
  rw [smul_add_point (smul_onCurve ha.on 4) hb.on, ha.quad, hb.quad,
      smul_add_point order2_onCurve (smul_onCurve hZ 8), hE, GroupLaw.zero_add,
      ← smul_mul hZ, show 4*8 = 8*4 by decide, smul_mul hZ,
      smul_add_point (smul_onCurve hZ 4) hD]
  have hX := smul_onCurve (smul_onCurve hZ 4) 8
  rw [← GroupLaw.add_assoc hX order2_onCurve (smul_onCurve hD 8),
      GroupLaw.add_comm _ order2, GroupLaw.add_assoc order2_onCurve hX (smul_onCurve hD 8)]

end Solution.BabyJubJubScalarMulGF2.Short

end

section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Specs.BabyJubJub (Point OnCurve)
open WeierCurve WeierRnsAdd WeierTable17 MontCurve MontComplete GroupLaw
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Negating a tagged cell negates its represented point; the fixed
    two-torsion component is its own inverse. -/
theorem Tagged.neg_general {Z A : Point} (hZ : OnCurve Z) (ha : Tagged Z A) :
    Tagged (edNeg Z) (edNeg A) := by
  refine ⟨edNeg_onCurve ha.on, ?_⟩
  rw [smul_edNeg ha.on, ha.quad, edNeg_add order2_onCurve (smul_onCurve hZ 8),
      smul_edNeg hZ]
  have hneg : edNeg order2 = order2 := by simp [edNeg, order2]
  rw [hneg]

end Solution.BabyJubJubScalarMulGF2.Short

end
