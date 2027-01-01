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


section


namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17





end GF2OddTransfer

end

section


namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def recodeRel (env : Environment K) (lo hi p q carry : Wire)
    (out : Word 8 × Wire × Wire) : Prop :=
  let l := lo.eval env
  let h := hi.eval env
  let a := p.eval env
  let b := q.eval env
  let c := carry.eval env
  let pc := a*c
  let qc := b*pc
  let x := a+c
  let j := b+pc+(1+h)*x
  let e := a+c+pc
  let nz := e+b+b*e
  (∀ i (hi : i < 8), out.1[i].eval env =
    if i = (1+l+h).val + 2*x.val + 4*j.val then 1 else 0) ∧
  out.2.1.eval env = 1+h ∧ out.2.2.eval env = nz+h*(qc+nz)





end GF2OddTransfer

end
