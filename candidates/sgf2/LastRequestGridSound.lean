import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FastOddGridHighJudge
import Solution.BabyJubJubScalarMulGF2.FastSeedSoundOnly
import Solution.BabyJubJubScalarMulGF2.LastRequestBothGrid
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

namespace GF2OddAxisIntegrate
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch GF2BatchTileTree WeierTable17 GF2MontHelpers GF2OddTransfer GF2WitgenRns GroupLaw MontCurve
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000





theorem lastRequestBothBoundTopRns_sound (e : Environment K) (P Q : Point) (p q : MontRnsWire)
    (a b : Word 126) (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (hp : WeierRnsWireValid e P p) (hq : WeierRnsWireValid e Q q) :
    soundJudge e (lastRequestBothBoundTopRns p q a b) (fun r =>
      OddGridBoundTopFacts e (signedFallback P) (signedFallback Q) Q a b r.1 ∧
      WeierRnsWireValid e (smul 2 P) r.2) := by
  unfold lastRequestBothBoundTopRns
  refine soundJudge.bind (OptOther10.oddGridBothHighRnsFast_sound e P Q p q hP hQ ann hp hq) fun g hg => ?_
  refine soundJudge.bind (oddSetupFast_sound e _ _ Q g.1 hg.1) fun t ht => ?_
  refine soundJudge.bind (lastRequestBoundTopSelector_sound e (oddPackedTable g.1 t) a b (oddPackedTable_pad549 g.1 t) (oddPackedTable_pad1099 g.1 t)) fun selected hselected => ?_
  exact soundJudge.pure _ ⟨⟨hg.1, ht, hselected⟩, hg.2⟩










end GF2OddAxisIntegrate
