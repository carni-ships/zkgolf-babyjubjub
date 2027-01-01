import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortBits
import Solution.BabyJubJubScalarMulGF2.ShortCurveDirect

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open GF2Witgen

def pointOf (e : Environment K) (x y : Word 254) : Point := ⟨wordVal e x, wordVal e y⟩



def getQA := 510 + (Direct.checkCurveElab + 0)
def getQC : Count := ⟨510,0⟩ + (Direct.checkCurveCost + Count.zero)











private theorem word_match (e : Environment K) (x y : Word 254) (R : Point)
    (ex : wordVal e x = R.x.val) (ey : wordVal e y = R.y.val) :
    pointOf e x y = R := by
  unfold pointOf
  rw [ex,ey,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

private theorem witness_spec (e : Environment K) (k : Word 254) (P : Point) (hp : OnCurve P) :
    Specs.BabyJubJub.mul (wordVal e (upper k)) P = smul (wordVal e k / 8) P :=
  (mul_eq_smul hp (wordVal_lt e (upper k))).trans (congrArg (fun a => smul a P) (upper_val e k))



end Solution.BabyJubJubScalarMulGF2.Short
