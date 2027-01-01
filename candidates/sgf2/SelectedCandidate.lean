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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.OddQDoubleSelect
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TagGridFastMux


section






namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Challenge.Instances.BabyJubJubScalarMulGF2.Interface
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer WeierWindow5Signed GF2Signed5Witgen
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000



attribute [local irreducible] oddQDoubleSelect 










end GF2OddAxisIntegrate

end

section


namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2OddTransfer
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem selectedDouble_checked {aff : Prop} (s : Wire) (p2 q2 : MontRnsWire)
    (hs : aff → Affine s) (hp : aff → AffineMR p2) (hq : aff → AffineMR q2) :
    Checked aff (oddQDoubleSelect s p2 q2) AffineMR :=
  fastMux_checked s q2 p2 hs hq hp

theorem selectedDouble_safe {n : ℕ} (s : Wire) (p2 q2 : MontRnsWire)
    (hs : Reads n s) (hp : ReadsMR n p2) (hq : ReadsMR n q2) :
    Safe n (oddQDoubleSelect s p2 q2) ReadsMR :=
  fastMux_safe s q2 p2 hs hq hp



end GF2OddAxisIntegrate

end
