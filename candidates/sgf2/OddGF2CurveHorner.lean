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
import Solution.BabyJubJubScalarMulGF2.OddGF2GenericGroupHorner
import Solution.BabyJubJubScalarMulGF2.ShortMath
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve add)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2Core GF2Arith GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
local instance : AddCommGroup {P : Point // OnCurve P} := curvePointGroup

theorem curveGroup_joint (P Q : {P : Point // OnCurve P}) (a b : ℕ) :
    ((a : ℤ) • P + (b : ℤ) • Q).1 = joint P.1 Q.1 a b := rfl

theorem curveGroup_digit (e : Environment K) (P Q : {P : Point // OnCurve P})
    (r : Fin 8 × Wire) :
    ((selectedSign e r.2 * (1 + 2 * ((r.1.val % 2 : ℕ) : ℤ))) • P +
      (selectedSign e r.2 * ((r.1.val / 2 : ℕ) : ℤ)) • Q).1 =
      (if selectedSign e r.2 = -1 then
        edNeg (joint P.1 Q.1 (1 + 2 * (r.1.val % 2)) (r.1.val / 2))
       else joint P.1 Q.1 (1 + 2 * (r.1.val % 2)) (r.1.val / 2)) := by
  unfold selectedSign
  split <;> simp only [if_true, if_false, one_mul, neg_one_mul, neg_zsmul, ← neg_add]
  all_goals rfl

/-- The lifted group fold projects to the actual Edwards-point accumulator. -/
theorem curveGroup_fold_projection (e : Environment K) (P Q : {P : Point // OnCurve P})
    (rows : List (Fin 8 × Wire)) (initial : {P : Point // OnCurve P}) :
    (rows.foldl (fun acc r => (4 : ℤ) • acc +
      ((selectedSign e r.2 * (1 + 2 * ((r.1.val % 2 : ℕ) : ℤ))) • P +
       (selectedSign e r.2 * ((r.1.val / 2 : ℕ) : ℤ)) • Q)) initial).1 =
    rows.foldl (fun acc r => add (smul 4 acc)
      (if selectedSign e r.2 = -1 then
        edNeg (joint P.1 Q.1 (1 + 2 * (r.1.val % 2)) (r.1.val / 2))
       else joint P.1 Q.1 (1 + 2 * (r.1.val % 2)) (r.1.val / 2))) initial.1 := by
  induction rows generalizing initial with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    change add (smul 4 initial.1) _ = add (smul 4 initial.1) _
    rw [curveGroup_digit]



end GF2BatchTileTree
