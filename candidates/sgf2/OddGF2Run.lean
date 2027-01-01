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
import Solution.BabyJubJubScalarMulGF2.OddGF2Recoder
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev FourWire := Wire × Wire × Wire × Wire
abbrev DigitOut := Word 8 × Wire





def RecodeRunRel (env : Environment K) : List FourWire → Wire → List DigitOut → Wire → Prop
  | [], c, ds, last => ds = [] ∧ last.eval env = c.eval env
  | (lo,hi,p,q) :: xs, c, ds, last =>
      ∃ key sign carry rest, ds = (key,sign) :: rest ∧
        recodeRel env lo hi p q c (key,sign,carry) ∧
        RecodeRunRel env xs carry rest last





end GF2OddTransfer
