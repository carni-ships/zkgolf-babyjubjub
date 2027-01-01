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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2LoopSelectedTagged
import Solution.BabyJubJubScalarMulGF2.OddGF2RealShadowOuterBoundBridge
import Solution.BabyJubJubScalarMulGF2.OddGF2Run
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.OddGF2SeedStartSound
import Solution.BabyJubJubScalarMulGF2.ShadowSelectedGridSound
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.TagLooseDouble

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2.GroupLaw Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer GF2WitgenRns GF2OddAxisIntegrate
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

theorem oddSelectedHighLoopOuterBoundSound (e : Environment K) (P Q : Point) (a b : Word 126)
    (hP : OnCurve P) (hQ : OnCurve Q) (ann : TagAnn)
    (out : OddGridBoundTopOutput) (rows : Vector (MontWire × MontWire) 8) (start : MontRnsWire)
    (h : OddGridBoundTopFacts e (signedFallback P) (signedFallback Q) Q a b out)
    (hr : ∀ d : Fin 8, OddRawCandidateFacts e (signedFallback P) (signedFallback Q) out.1.1 d rows[d])
    (hs : OddSelectedSeedStartFacts e (signedFallback P) (signedFallback Q) out start) :
    soundJudge e (GF2BatchTileTree.HighWindowLoopSelected.actualLoop out rows start)
      (OddRealShadowBoundResult e (signedFallback P) (signedFallback Q) out) := by
  obtain ⟨d, hd, hstart⟩ := hs
  obtain ⟨D, row, hrow, hDrow, hD, hloop⟩ := selectedGridLoop_rows_sound e _ _ Q a b out h
    (signedFallback_on hP) (signedFallback_on hQ) ann rows hr _
    (joint_on (signedFallback_on hP) (signedFallback_on hQ) _ _) start hstart
  exact soundJudge.weaken hloop (fun _ ha => ⟨d, hd, D, ⟨row, hrow, hDrow⟩, hD, ha⟩)


end GF2BatchTileTree
