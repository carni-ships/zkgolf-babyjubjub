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
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.Sparse63SelectedSlices
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Low-to-high radix-four digits, omitting the odd coefficient's low bit. -/
def scalarDigits (a b : Word 126) : List FourWire :=
  List.ofFn fun i : Fin 62 =>
    (a[2*i.val+1]'(by omega), a[2*i.val+2]'(by omega),
     b[2*i.val]'(by omega), b[2*i.val+1]'(by omega))

def scalarRequest (top : Word 8) (ds : List DigitOut) (r : Fin 63) : DigitOut :=
  if r.val = 0 then (top, 0) else (ds[62-r.val]?).getD (top, 0)

def scalarFlags (top : Word 8) (ds : List DigitOut) : Eight63Flags :=
  Vector.ofFn fun r => (scalarRequest top ds r).1

def scalarSigns (top : Word 8) (ds : List DigitOut) : Word 63 :=
  Vector.ofFn fun r => (scalarRequest top ds r).2



def ScalarSelectorFacts (e : Environment K) (T : Eight63Table) (a b : Word 126)
    (top : Word 8) (out : (List DigitOut × Wire) × Vector (Word 1134) 63) : Prop :=
  RecodeRunRel e (scalarDigits a b) 0 out.1.1 out.1.2 ∧
  Eight63PortFacts e T (scalarFlags top out.1.1) (scalarSigns top out.1.1) out.2






end GF2OddTransfer
