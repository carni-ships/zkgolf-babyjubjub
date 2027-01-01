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
import Solution.BabyJubJubScalarMulGF2.RnsPackFields
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem pack_m13 (v : RnsVal) : sliceWord 89 13 (packRnsFields v) = (pairHeadM (pairTail (pairTail (pairTail v.pairs)))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 89 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (89 + i < 32) by omega)]
  rw [dif_neg (show ¬ (89 + i < 39) by omega)]
  rw [dif_neg (show ¬ (89 + i < 47) by omega)]
  rw [dif_neg (show ¬ (89 + i < 56) by omega)]
  rw [dif_neg (show ¬ (89 + i < 66) by omega)]
  rw [dif_neg (show ¬ (89 + i < 77) by omega)]
  rw [dif_neg (show ¬ (89 + i < 89) by omega)]
  rw [dif_pos (show 89 + i < 102 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f13 (v : RnsVal) : sliceWord 102 14 (packRnsFields v) = (pairHeadF (pairTail (pairTail (pairTail v.pairs)))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 102 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (102 + i < 32) by omega)]
  rw [dif_neg (show ¬ (102 + i < 39) by omega)]
  rw [dif_neg (show ¬ (102 + i < 47) by omega)]
  rw [dif_neg (show ¬ (102 + i < 56) by omega)]
  rw [dif_neg (show ¬ (102 + i < 66) by omega)]
  rw [dif_neg (show ¬ (102 + i < 77) by omega)]
  rw [dif_neg (show ¬ (102 + i < 89) by omega)]
  rw [dif_neg (show ¬ (102 + i < 102) by omega)]
  rw [dif_pos (show 102 + i < 116 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_m19 (v : RnsVal) : sliceWord 116 19 (packRnsFields v) = (pairHeadM (pairTail (pairTail (pairTail (pairTail v.pairs))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 116 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (116 + i < 32) by omega)]
  rw [dif_neg (show ¬ (116 + i < 39) by omega)]
  rw [dif_neg (show ¬ (116 + i < 47) by omega)]
  rw [dif_neg (show ¬ (116 + i < 56) by omega)]
  rw [dif_neg (show ¬ (116 + i < 66) by omega)]
  rw [dif_neg (show ¬ (116 + i < 77) by omega)]
  rw [dif_neg (show ¬ (116 + i < 89) by omega)]
  rw [dif_neg (show ¬ (116 + i < 102) by omega)]
  rw [dif_neg (show ¬ (116 + i < 116) by omega)]
  rw [dif_pos (show 116 + i < 135 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f19 (v : RnsVal) : sliceWord 135 20 (packRnsFields v) = (pairHeadF (pairTail (pairTail (pairTail (pairTail v.pairs))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 135 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (135 + i < 32) by omega)]
  rw [dif_neg (show ¬ (135 + i < 39) by omega)]
  rw [dif_neg (show ¬ (135 + i < 47) by omega)]
  rw [dif_neg (show ¬ (135 + i < 56) by omega)]
  rw [dif_neg (show ¬ (135 + i < 66) by omega)]
  rw [dif_neg (show ¬ (135 + i < 77) by omega)]
  rw [dif_neg (show ¬ (135 + i < 89) by omega)]
  rw [dif_neg (show ¬ (135 + i < 102) by omega)]
  rw [dif_neg (show ¬ (135 + i < 116) by omega)]
  rw [dif_neg (show ¬ (135 + i < 135) by omega)]
  rw [dif_pos (show 135 + i < 155 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_m23 (v : RnsVal) : sliceWord 155 23 (packRnsFields v) = (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 155 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (155 + i < 32) by omega)]
  rw [dif_neg (show ¬ (155 + i < 39) by omega)]
  rw [dif_neg (show ¬ (155 + i < 47) by omega)]
  rw [dif_neg (show ¬ (155 + i < 56) by omega)]
  rw [dif_neg (show ¬ (155 + i < 66) by omega)]
  rw [dif_neg (show ¬ (155 + i < 77) by omega)]
  rw [dif_neg (show ¬ (155 + i < 89) by omega)]
  rw [dif_neg (show ¬ (155 + i < 102) by omega)]
  rw [dif_neg (show ¬ (155 + i < 116) by omega)]
  rw [dif_neg (show ¬ (155 + i < 135) by omega)]
  rw [dif_neg (show ¬ (155 + i < 155) by omega)]
  rw [dif_pos (show 155 + i < 178 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f23 (v : RnsVal) : sliceWord 178 24 (packRnsFields v) = (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 178 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (178 + i < 32) by omega)]
  rw [dif_neg (show ¬ (178 + i < 39) by omega)]
  rw [dif_neg (show ¬ (178 + i < 47) by omega)]
  rw [dif_neg (show ¬ (178 + i < 56) by omega)]
  rw [dif_neg (show ¬ (178 + i < 66) by omega)]
  rw [dif_neg (show ¬ (178 + i < 77) by omega)]
  rw [dif_neg (show ¬ (178 + i < 89) by omega)]
  rw [dif_neg (show ¬ (178 + i < 102) by omega)]
  rw [dif_neg (show ¬ (178 + i < 116) by omega)]
  rw [dif_neg (show ¬ (178 + i < 135) by omega)]
  rw [dif_neg (show ¬ (178 + i < 155) by omega)]
  rw [dif_neg (show ¬ (178 + i < 178) by omega)]
  rw [dif_pos (show 178 + i < 202 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl
end GF2BatchTileTree
