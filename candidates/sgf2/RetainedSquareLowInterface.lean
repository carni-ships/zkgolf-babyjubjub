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
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def retainedSquareLowElab : ℕ := quadPow2AndsP2 31 .sqr + (quadPow2RowCountP2 31 .sqr + 2) * 31

theorem retainedSquareLow_elab (a d e f k : RnsVal) : ElabSpec (retainedSquareLow a d e f k) retainedSquareLowElab := by
  unfold retainedSquareLow retainedSquareLowElab
  refine elabSpec_bind_pred (quadPow2RowsP2_elab (pw := 31) (by simp [pow2W]) (.sqr a))
    (quadPow2RowsP2_output_len (pw := 31) (by simp [pow2W]) (.sqr a)) ?_
  intro rows hr
  exact ElabSpec.eq (assertLow_elab (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2), notWord (truncPow2 (by simp [pow2W]) f.p2)]) _ _)
    (by simp only [List.length_append, List.length_cons, List.length_nil, hr]; rfl)

theorem retainedSquareLow_checked {aff : Prop} (a d e f k : RnsVal)
    (ha : aff → RnsAffine a) (hd : aff → RnsAffine d) (he : aff → RnsAffine e) (hf : aff → RnsAffine f) (hk : aff → RnsAffine k) :
    Checked aff (retainedSquareLow a d e f k) (fun _ => True) := by
  unfold retainedSquareLow
  refine Checked.bind (quadPow2RowsP2_checked (pw := 31) (by simp [pow2W]) (.sqr a) (fun h => ha h)) fun rows hr => ?_
  exact assertLow_checked (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2), notWord (truncPow2 (by simp [pow2W]) f.p2)]) _ _
    (fun h x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl
      · exact hr h x hx
      · exact affine_notWord (affine_truncPow2 (by simp [pow2W]) (he h).1)
      · exact affine_notWord (affine_truncPow2 (by simp [pow2W]) (hf h).1))
    (fun h => affine_truncPow2 (by simp [pow2W]) (hd h).1)
    (fun h => affine_truncPow2 (by simp [pow2W]) (hk h).1)

theorem retainedSquareLow_safe {n : ℕ} (a d e f k : RnsVal)
    (ha : RnsReads n a) (hd : RnsReads n d) (he : RnsReads n e) (hf : RnsReads n f) (hk : RnsReads n k) :
    Safe n (retainedSquareLow a d e f k) (fun _ _ => True) := by
  unfold retainedSquareLow
  refine Safe.bind (quadPow2RowsP2_safe (pw := 31) (by simp [pow2W]) (.sqr a) ha) fun m hm rows hr => ?_
  exact assertLow_safe (rows ++ [notWord (truncPow2 (by simp [pow2W]) e.p2), notWord (truncPow2 (by simp [pow2W]) f.p2)]) _ _
    (fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl
      · exact hr x hx
      · exact reads_notWord (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm he).1)
      · exact reads_notWord (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm hf).1))
    (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm hd).1)
    (reads_truncPow2 (by simp [pow2W]) (rnsReads_mono hm hk).1)
end GF2BatchTileTree.HighWindow
