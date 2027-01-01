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
import Solution.BabyJubJubScalarMulGF2.OddGF2Digit
import Solution.BabyJubJubScalarMulGF2.OddGF2Run


section



namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def nextField (h p q c : K) : K :=
  let e := p+c+p*c
  let nz := e+q+q*e
  nz+h*(q*p*c+nz)

def digitIndex (h p q c : K) : Nat :=
  (p+c).val + 2*(q+p*c+(1+h)*(p+c)).val

def digitSign (h : K) : ℤ := if h = 1 then 1 else -1

def oddInput (env : Environment K) : List FourWire → ℤ
  | [] => 0
  | (lo,hi,_,_) :: xs => 2*(lo.eval env).val + 4*(hi.eval env).val + 4*oddInput env xs

def evenInput (env : Environment K) : List FourWire → ℤ
  | [] => 0
  | (_,_,p,q) :: xs => (p.eval env).val + 2*(q.eval env).val + 4*evenInput env xs

def oddOutput (env : Environment K) : List FourWire → ℤ
  | [] => 0
  | (lo,hi,_,_) :: xs => -3 + 2*(lo.eval env).val + 4*(hi.eval env).val + 4*oddOutput env xs

def evenOutput (env : Environment K) : List FourWire → K → ℤ
  | [], _ => 0
  | (_,hi,p,q) :: xs, c => digitSign (hi.eval env) * digitIndex (hi.eval env) (p.eval env) (q.eval env) c +
      4 * evenOutput env xs (nextField (hi.eval env) (p.eval env) (q.eval env) c)

def finalCarry (env : Environment K) : List FourWire → K → K
  | [], c => c
  | (_,hi,p,q) :: xs, c => finalCarry env xs (nextField (hi.eval env) (p.eval env) (q.eval env) c)

theorem odd_reconstruct (env : Environment K) (xs : List FourWire) :
    oddOutput env xs + 4 ^ xs.length = 1 + oddInput env xs := by
  induction xs with
  | nil => simp [oddOutput, oddInput]
  | cons x xs ih =>
    rcases x with ⟨lo,hi,p,q⟩
    simp only [oddOutput, oddInput, List.length_cons, pow_succ]
    nlinarith

theorem even_reconstruct (env : Environment K) (xs : List FourWire) (c : K) :
    evenInput env xs + (c.val : ℤ) = evenOutput env xs c +
      4 ^ xs.length * ((finalCarry env xs c).val : ℤ) := by
  induction xs generalizing c with
  | nil => simp [evenInput, evenOutput, finalCarry]
  | cons x xs ih =>
    rcases x with ⟨lo,hi,p,q⟩
    have h : ((p.eval env).val : ℤ) + 2 * (q.eval env).val + c.val =
        digitSign (hi.eval env) * (digitIndex (hi.eval env) (p.eval env) (q.eval env) c : ℤ) +
        4 * (nextField (hi.eval env) (p.eval env) (q.eval env) c).val := by
      simpa only [digitSign, digitIndex, nextField, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, mul_assoc] using
        (recode_integer (lo.eval env) (hi.eval env) (p.eval env) (q.eval env) c).2.1
    simp only [evenInput, evenOutput, finalCarry, List.length_cons, pow_succ]
    have ht := ih (nextField (hi.eval env) (p.eval env) (q.eval env) c)
    nlinarith

end GF2OddTransfer

end

section



namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def digitKey (lo hi p q c : K) : Nat :=
  (1+lo+hi).val + 2*digitIndex hi p q c

def DigitSequence (env : Environment K) : List FourWire → K → List DigitOut → K → Prop
  | [], c, ds, last => ds = [] ∧ last = c
  | (lo,hi,p,q) :: xs, c, ds, last =>
      ∃ key sign rest, ds = (key,sign) :: rest ∧
        digitKey (lo.eval env) (hi.eval env) (p.eval env) (q.eval env) c < 8 ∧
        (∀ i (h : i < 8), key[i].eval env =
          if i = digitKey (lo.eval env) (hi.eval env) (p.eval env) (q.eval env) c then 1 else 0) ∧
        sign.eval env = 1 + hi.eval env ∧
        DigitSequence env xs (nextField (hi.eval env) (p.eval env) (q.eval env) c) rest last

theorem recodeRun_meaning (env : Environment K) (xs : List FourWire)
    (c : Wire) (ds : List DigitOut) (last : Wire)
    (h : RecodeRunRel env xs c ds last) :
    DigitSequence env xs (c.eval env) ds (last.eval env) := by
  induction xs generalizing c ds with
  | nil => simpa [RecodeRunRel, DigitSequence] using h
  | cons x xs ih =>
    rcases x with ⟨lo,hi,p,q⟩
    rcases h with ⟨key,sign,carry,rest,rfl,hr,ht⟩
    have hh := recodeRel_integer env lo hi p q c (key,sign,carry) hr
    dsimp only at hh
    refine ⟨key,sign,rest,rfl,?_,?_,hh.2.2.1,?_⟩
    · simpa [digitKey, digitIndex] using hh.1
    · intro i hi
      convert hh.2.1 i hi using 1 <;> simp [digitKey, digitIndex]
      split <;> simp_all
    · have hc : carry.eval env = nextField (hi.eval env) (p.eval env) (q.eval env) (c.eval env) := by
        simpa [nextField, mul_assoc] using hh.2.2.2.1
      simpa only [hc] using ih carry rest ht

theorem digitSequence_final (env : Environment K) (xs : List FourWire)
    (c : K) (ds : List DigitOut) (last : K)
    (h : DigitSequence env xs c ds last) : last = finalCarry env xs c := by
  induction xs generalizing c ds with
  | nil => simpa [DigitSequence, finalCarry] using h.2
  | cons x xs ih =>
    rcases x with ⟨lo,hi,p,q⟩
    rcases h with ⟨key,sign,rest,rfl,_,_,_,ht⟩
    exact ih _ rest ht

end GF2OddTransfer

end
