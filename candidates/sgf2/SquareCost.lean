import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Solution.BabyJubJubScalarMulGF2.CheckedColumn
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.EmitColumn
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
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
import Solution.BabyJubJubScalarMulGF2.RetainedCRT
import Solution.BabyJubJubScalarMulGF2.RetainedPair
import Solution.BabyJubJubScalarMulGF2.RetainedSquareLow
import Solution.BabyJubJubScalarMulGF2.SignedBuckets
import Solution.BabyJubJubScalarMulGF2.SquareConcrete
import Solution.BabyJubJubScalarMulGF2.SquareWindow
import Solution.BabyJubJubScalarMulGF2.WindowCompress
import Solution.BabyJubJubScalarMulGF2.WordRows


section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
open Solution.BabyJubJubScalarMulGF2.GF2Core Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara Solution.BabyJubJubScalarMulGF2.GF2RnsVec
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def retainedSquareLowCost : Count := ⟨quadPow2AndsP2 31 .sqr, quadPow2AndsP2 31 .sqr⟩ +
  ⟨(quadPow2RowCountP2 31 .sqr + 2) * 31, (quadPow2RowCountP2 31 .sqr + 2) * 31 + 31⟩

theorem retainedSquareLow_cost (a d e f k : RnsVal) : CostIs (retainedSquareLow a d e f k) retainedSquareLowCost := by
  unfold retainedSquareLow retainedSquareLowCost
  refine costIs_bind_pred
    (quadPow2RowsP2_cost (pw := 31) (by simp [pow2W]) (.sqr a))
    (quadPow2RowsP2_output_len (pw := 31) (by simp [pow2W]) (.sqr a)) fun rows hr => ?_
  exact costIs_eq (assertLow_cost (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2), notWord (truncPow2 (by simp [pow2W]) f.p2)]) _ _) (by simp only [List.length_append, List.length_cons, List.length_nil, hr]; rfl)

def retainedSquareCost : Count := retainedSquareLowCost +
  (assertPairQuadLinZeroCost squarePairPrefix .sqr 0 3 q (4 * (q : ℤ)) + assertMersQuadLinZeroCost 31 .sqr 0 3 q (4 * (q : ℤ))) +
  assertFermVecQuadLinZeroCost fermWs .sqr 0 3 q (4 * (q : ℤ))

private theorem countAssoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

theorem retainedSquare_cost (a d e f k : RnsVal) : CostIs (retainedSquare a d e f k) retainedSquareCost := by
  unfold retainedSquare retainedSquareCost
  refine costIs_eq (CostIs.bind (retainedSquareLow_cost a d e f k) fun _ =>
    CostIs.bind (retainedSquarePair_cost squarePrefix_pos a.pairs d.pairs e.pairs f.pairs k.pairs q _) fun _ =>
    assertFermVecQuadLinZero_cost fermWs_pos _ _ _ _ q _) ?_
  simp only [countAssoc, FermQuad.kind, List.length_nil, List.length_cons]


end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core Solution.BabyJubJubScalarMulGF2.GF2RnsVec
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] retainedSquare squareWindow squareWindowNZ squarePublicBias

def squareWindowCost (x : Word 33) (k : Word 35) : Count :=
  let b := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
    (squareWindowNegative x.toList k.toList 33 42) (wordBuckets squarePublicBias.toList 0 42)
  emittedBucketCount ((b.take 5).map List.length) 0 +
    checkedBucketCount ((b.drop 5).map List.length) (emittedFinalCarry ((b.take 5).map List.length) 0)

def squareWindowNZCost (x : Word 33) (k : Word 35) : Count :=
  let b := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
    (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets
  emittedBucketCount ((b.take 5).map List.length) 0 +
    checkedBucketCount ((b.drop 5).map List.length) (emittedFinalCarry ((b.take 5).map List.length) 0)

private theorem seqCost {α : Type} (c : Circuit K Unit) (d : Circuit K α) (cc cd : Count)
    (hc : CostIs c cc) (hd : CostIs d cd) :
    CostIs (do c; let _ ← d; pure ()) (cc + cd) := by
  refine costIs_eq (CostIs.bind hc fun _ => CostIs.bind hd fun _ => CostIs.pure ()) ?_
  cases cc; cases cd; rfl



end GF2BatchTileTree.HighWindow

end
