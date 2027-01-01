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
import Solution.BabyJubJubScalarMulGF2.RetainedSquareLow
import Solution.BabyJubJubScalarMulGF2.RetainedSquareLowInterface
import Solution.BabyJubJubScalarMulGF2.RetainedSquarePairInterface
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulGF2.GF2Core Solution.BabyJubJubScalarMulGF2.GF2RnsVec
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def retainedSquareElab : ℕ := retainedSquareLowElab + (retainedSquarePairElab squarePairPrefix q (4 * (q : ℤ)) + assertFermVecQuadLinZeroElab fermWs .sqr 0 3 q (4 * (q : ℤ)))

theorem retainedSquare_elab (a d e f k : RnsVal) : ElabSpec (retainedSquare a d e f k) retainedSquareElab := by
  unfold retainedSquare retainedSquareElab
  exact ElabSpec.bind (retainedSquareLow_elab a d e f k) fun _ =>
    ElabSpec.bind (retainedSquarePair_elab squarePrefix_pos a.pairs d.pairs e.pairs f.pairs k.pairs q _) fun _ =>
    assertFermVecQuadLinZero_elab fermWs_pos _ _ _ _ q _

theorem retainedSquare_checked {aff : Prop} (a d e f k : RnsVal)
    (ha : aff → RnsAffine a) (hd : aff → RnsAffine d) (he : aff → RnsAffine e) (hf : aff → RnsAffine f) (hk : aff → RnsAffine k) :
    Checked aff (retainedSquare a d e f k) (fun _ => True) := by
  unfold retainedSquare
  refine Checked.bind (retainedSquareLow_checked a d e f k ha hd he hf hk) fun _ _ => ?_
  refine Checked.bind (retainedSquarePair_checked squarePrefix_pos a.pairs d.pairs e.pairs f.pairs k.pairs q _
    (fun h => (ha h).2.1) (fun h => (hd h).2.1) (fun h => (he h).2.1) (fun h => (hf h).2.1) (fun h => (hk h).2.1)) fun _ _ => ?_
  exact assertFermVecQuadLinZero_checked fermWs_pos _ _ _ _ q _
    (fun h => (ha h).2.2) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact (hd h).2.2 | exact (he h).2.2 | exact (hf h).2.2)
    (fun h => (hk h).2.2)

theorem retainedSquare_safe {n : ℕ} (a d e f k : RnsVal)
    (ha : RnsReads n a) (hd : RnsReads n d) (he : RnsReads n e) (hf : RnsReads n f) (hk : RnsReads n k) :
    Safe n (retainedSquare a d e f k) (fun _ _ => True) := by
  unfold retainedSquare
  refine Safe.bind (retainedSquareLow_safe a d e f k ha hd he hf hk) fun m hm _ _ => ?_
  refine Safe.bind (retainedSquarePair_safe squarePrefix_pos a.pairs d.pairs e.pairs f.pairs k.pairs q _
    (pairReads_mono hm ha.2.1) (pairReads_mono hm hd.2.1) (pairReads_mono hm he.2.1) (pairReads_mono hm hf.2.1) (pairReads_mono hm hk.2.1)) fun _ hm2 _ _ => ?_
  have hm12 := le_trans hm hm2
  exact assertFermVecQuadLinZero_safe fermWs_pos _ _ _ _ q _
    (fermReads_mono hm12 ha.2.2) (fun _ hx => by simp at hx)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact fermReads_mono hm12 hd.2.2 | exact fermReads_mono hm12 he.2.2 | exact fermReads_mono hm12 hf.2.2)
    (fermReads_mono hm12 hk.2.2)
end GF2BatchTileTree.HighWindow
