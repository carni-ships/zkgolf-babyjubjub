import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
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
import Solution.BabyJubJubScalarMulGF2.OddGF2ParitySwap
import Solution.BabyJubJubScalarMulGF2.SelectedCandidate
namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2MontRnsStep
open GF2BatchTileTree
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem selectedSwapWords_checked {aff : Prop} (v b : Word 126)
    (hv : aff → GF2Core.AffineW v) (hb : aff → GF2Core.AffineW b) :
    Checked aff (oddSwapWords v b) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  unfold oddSwapWords
  refine Checked.bind (muxWord_checked v[0] v b (fun h => hv h 0 (by decide)) hv hb) fun a ha => ?_
  exact Checked.pure _ fun h => ⟨ha h, affine_xorWord (affine_xorWord (hv h) (hb h)) (ha h)⟩

theorem selectedSwapPoints_checked {aff : Prop} (s : Wire) (p q : MontWire)
    (hs : aff → Affine s) (hp : aff → AffineM p) (hq : aff → AffineM q) :
    Checked aff (oddSwapPoints s p q) (fun r => AffineM r.1 ∧ AffineM r.2) := by
  unfold oddSwapPoints
  refine Checked.bind (muxMont_checked s p q hs hp hq) fun a ha => ?_
  exact Checked.pure _ fun h => ⟨ha h,
    affine_xorWord (affine_xorWord (hp h).1 (hq h).1) (ha h).1,
    affine_xorWord (affine_xorWord (hp h).2.1 (hq h).2.1) (ha h).2.1,
    affine_add (affine_add (hp h).2.2 (hq h).2.2) (ha h).2.2⟩


end GF2OddAxisIntegrate
