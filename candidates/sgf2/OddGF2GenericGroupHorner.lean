import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GroupLaw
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
import Solution.BabyJubJubScalarMulGF2.OddGF2GroupHorner
import Solution.BabyJubJubScalarMulGF2.OddGF2ParityHorner


section



namespace GF2BatchTileTree
open Specs.BabyJubJub (Point add)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2Core GF2Arith GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Signed radix-four Horner evaluation in an arbitrary additive commutative group. -/
theorem signedGroupHorner {G : Type} [AddCommGroup G] {α : Type}
    (P Q : G) (a b : α → ℤ) (xs : List α) (sa sb : ℤ) :
    xs.foldl (fun acc r => (4 : ℤ) • acc + (a r • P + b r • Q)) (sa • P + sb • Q) =
      (xs.foldl (fun n r => 4 * n + a r) sa) • P +
      (xs.foldl (fun n r => 4 * n + b r) sb) • Q := by
  induction xs generalizing sa sb with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [show (4 : ℤ) • (sa • P + sb • Q) + (a r • P + b r • Q) =
        (4 * sa + a r) • P + (4 * sb + b r) • Q by
          simp only [zsmul_add, mul_zsmul, add_zsmul]
          ac_rfl]
    exact ih _ _


end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Specs.BabyJubJub (Point OnCurve add)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 Short

/-- The curve points form an additive commutative group under the verified Edwards law. -/
def curvePointGroup : AddCommGroup {P : Point // OnCurve P} where
  add P Q := ⟨add P.1 Q.1, add_onCurve P.2 Q.2⟩
  add_assoc P Q R := Subtype.ext (add_assoc P.2 Q.2 R.2)
  zero := ⟨Specs.BabyJubJub.zero, zero_onCurve⟩
  zero_add P := Subtype.ext (zero_add P.1)
  add_zero P := Subtype.ext (add_zero P.1)
  nsmul n P := ⟨smul n P.1, smul_onCurve P.2 n⟩
  neg P := ⟨edNeg P.1, edNeg_onCurve P.2⟩
  sub P Q := ⟨add P.1 (edNeg Q.1), add_onCurve P.2 (edNeg_onCurve Q.2)⟩
  zsmul n P := match n with
    | .ofNat n => ⟨smul n P.1, smul_onCurve P.2 n⟩
    | .negSucc n => ⟨edNeg (smul (n+1) P.1), edNeg_onCurve (smul_onCurve P.2 (n+1))⟩
  neg_add_cancel P := Subtype.ext (by change add (edNeg P.1) P.1 = _; rw [GroupLaw.add_comm]; exact add_edNeg P.2)
  add_comm P Q := Subtype.ext (add_comm P.1 Q.1)


end GF2BatchTileTree

end
