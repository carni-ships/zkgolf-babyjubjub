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
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Shadow

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
open Solution.BabyJubJubScalarMulGF2.ResidueShadow
set_option maxRecDepth 16384

def oddShadowFlags16 (flags : Word 8) : Word 16 :=
  Vector.ofFn fun i => if h : i.val < 8 then flags[i.val] else 0

def oddShadowColumns (p : MontWire) : Word 508 :=
  Vector.ofFn fun i => if h : i.val < 254 then p.1[i.val] else p.2.1[i.val - 254]'(by omega)

def oddShadowExpr (flags : Word 8) (sign : Expression K)
    (rows : Vector (MontWire × MontWire) 8) (i : Fin 508) : FExpr K :=
  let word (neg : Bool) : Word 16 := Vector.ofFn fun j =>
    if h : j.val < 8 then (oddShadowColumns (if neg then (rows[j.val]).2 else (rows[j.val]).1))[i.val] else 0
  .ite (.feq (.expr sign) (.const 1))
    (chooseBit (oddShadowFlags16 flags) (word true))
    (chooseBit (oddShadowFlags16 flags) (word false))



def oddShadowPrefix (w : Word 509) : Word 508 :=
  Vector.ofFn fun i => w[i.val]'(by omega)







end GF2BatchTileTree
