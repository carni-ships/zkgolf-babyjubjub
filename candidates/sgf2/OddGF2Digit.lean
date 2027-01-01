import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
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
import Solution.BabyJubJubScalarMulGF2.OddGF2Recoder

namespace GF2OddTransfer
open Solution.BabyJubJubScalarMulGF2 GF2Core
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen

/-! The field expressions used by the selector implement this ordinary integer
    radix-four transition. The sign wire is one for a negative digit. -/
theorem recode_integer (lo hi p q carry : K) :
    let mag : ℤ := 1 + 2 * (Int.ofNat (1+lo+hi).val)
    let s : ℤ := if hi = 1 then 1 else -1
    let x := p+carry
    let j := q+p*carry+(1+hi)*x
    let idx : ℤ := Int.ofNat x.val + 2 * Int.ofNat j.val
    let e := p+carry+p*carry
    let nz := e+q+q*e
    let next : ℤ := Int.ofNat (nz+hi*(q*p*carry+nz)).val
    s*mag = -3 + 2 * Int.ofNat lo.val + 4 * Int.ofNat hi.val ∧
    Int.ofNat p.val + 2 * Int.ofNat q.val + Int.ofNat carry.val =
      s*idx + 4*next ∧
    0 ≤ idx ∧ idx ≤ 3 ∧ (next = 0 ∨ next = 1) := by
  rcases f2_cases lo with rfl | rfl <;>
  rcases f2_cases hi with rfl | rfl <;>
  rcases f2_cases p with rfl | rfl <;>
  rcases f2_cases q with rfl | rfl <;>
  rcases f2_cases carry with rfl | rfl <;> decide

theorem recodeRel_integer (env : Environment K) (lo hi p q carry : Wire)
    (out : Word 8 × Wire × Wire) (h : recodeRel env lo hi p q carry out) :
    let l := lo.eval env
    let t := hi.eval env
    let a := p.eval env
    let b := q.eval env
    let c := carry.eval env
    let x := a+c
    let j := b+a*c+(1+t)*x
    let e := a+c+a*c
    let nz := e+b+b*e
    let idx := x.val + 2*j.val
    let key := (1+l+t).val + 2*idx
    let s : ℤ := if t = 1 then 1 else -1
    key < 8 ∧
    (∀ i (hi : i < 8), out.1[i].eval env = if i = key then 1 else 0) ∧
    out.2.1.eval env = 1+t ∧ out.2.2.eval env = nz+t*(b*a*c+nz) ∧
    s*(1+2*(Int.ofNat (1+l+t).val)) = -3+2*(Int.ofNat l.val)+4*(Int.ofNat t.val) ∧
    Int.ofNat a.val+2*(Int.ofNat b.val)+Int.ofNat c.val =
      s*(Int.ofNat idx)+4*(Int.ofNat (nz+t*(b*a*c+nz)).val) := by
  dsimp only
  have ht := recode_integer (lo.eval env) (hi.eval env) (p.eval env) (q.eval env) (carry.eval env)
  dsimp only at ht h
  have hmag : (1+lo.eval env+hi.eval env).val < 2 := ZMod.val_lt _
  have hx : (p.eval env+carry.eval env).val < 2 := ZMod.val_lt _
  have hj : (q.eval env+p.eval env*carry.eval env+(1+hi.eval env)*(p.eval env+carry.eval env)).val < 2 := ZMod.val_lt _
  refine ⟨?_, ?_, h.2.1, ?_, ht.1, ?_⟩
  · omega
  · intro i hi
    convert h.1 i hi using 1 <;> congr 2 <;> omega
  · simpa [mul_assoc] using h.2.2
  · simpa [mul_assoc] using ht.2.1

end GF2OddTransfer
