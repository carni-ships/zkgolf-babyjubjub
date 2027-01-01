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

theorem pack_m17 (v : RnsVal) : sliceWord 202 17 (packRnsFields v) = (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 202 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (202 + i < 32) by omega)]
  rw [dif_neg (show ¬ (202 + i < 39) by omega)]
  rw [dif_neg (show ¬ (202 + i < 47) by omega)]
  rw [dif_neg (show ¬ (202 + i < 56) by omega)]
  rw [dif_neg (show ¬ (202 + i < 66) by omega)]
  rw [dif_neg (show ¬ (202 + i < 77) by omega)]
  rw [dif_neg (show ¬ (202 + i < 89) by omega)]
  rw [dif_neg (show ¬ (202 + i < 102) by omega)]
  rw [dif_neg (show ¬ (202 + i < 116) by omega)]
  rw [dif_neg (show ¬ (202 + i < 135) by omega)]
  rw [dif_neg (show ¬ (202 + i < 155) by omega)]
  rw [dif_neg (show ¬ (202 + i < 178) by omega)]
  rw [dif_neg (show ¬ (202 + i < 202) by omega)]
  rw [dif_pos (show 202 + i < 219 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f17 (v : RnsVal) : sliceWord 219 18 (packRnsFields v) = (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 219 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (219 + i < 32) by omega)]
  rw [dif_neg (show ¬ (219 + i < 39) by omega)]
  rw [dif_neg (show ¬ (219 + i < 47) by omega)]
  rw [dif_neg (show ¬ (219 + i < 56) by omega)]
  rw [dif_neg (show ¬ (219 + i < 66) by omega)]
  rw [dif_neg (show ¬ (219 + i < 77) by omega)]
  rw [dif_neg (show ¬ (219 + i < 89) by omega)]
  rw [dif_neg (show ¬ (219 + i < 102) by omega)]
  rw [dif_neg (show ¬ (219 + i < 116) by omega)]
  rw [dif_neg (show ¬ (219 + i < 135) by omega)]
  rw [dif_neg (show ¬ (219 + i < 155) by omega)]
  rw [dif_neg (show ¬ (219 + i < 178) by omega)]
  rw [dif_neg (show ¬ (219 + i < 202) by omega)]
  rw [dif_neg (show ¬ (219 + i < 219) by omega)]
  rw [dif_pos (show 219 + i < 237 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_m25 (v : RnsVal) : sliceWord 237 25 (packRnsFields v) = (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 237 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (237 + i < 32) by omega)]
  rw [dif_neg (show ¬ (237 + i < 39) by omega)]
  rw [dif_neg (show ¬ (237 + i < 47) by omega)]
  rw [dif_neg (show ¬ (237 + i < 56) by omega)]
  rw [dif_neg (show ¬ (237 + i < 66) by omega)]
  rw [dif_neg (show ¬ (237 + i < 77) by omega)]
  rw [dif_neg (show ¬ (237 + i < 89) by omega)]
  rw [dif_neg (show ¬ (237 + i < 102) by omega)]
  rw [dif_neg (show ¬ (237 + i < 116) by omega)]
  rw [dif_neg (show ¬ (237 + i < 135) by omega)]
  rw [dif_neg (show ¬ (237 + i < 155) by omega)]
  rw [dif_neg (show ¬ (237 + i < 178) by omega)]
  rw [dif_neg (show ¬ (237 + i < 202) by omega)]
  rw [dif_neg (show ¬ (237 + i < 219) by omega)]
  rw [dif_neg (show ¬ (237 + i < 237) by omega)]
  rw [dif_pos (show 237 + i < 262 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f25 (v : RnsVal) : sliceWord 262 26 (packRnsFields v) = (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 262 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (262 + i < 32) by omega)]
  rw [dif_neg (show ¬ (262 + i < 39) by omega)]
  rw [dif_neg (show ¬ (262 + i < 47) by omega)]
  rw [dif_neg (show ¬ (262 + i < 56) by omega)]
  rw [dif_neg (show ¬ (262 + i < 66) by omega)]
  rw [dif_neg (show ¬ (262 + i < 77) by omega)]
  rw [dif_neg (show ¬ (262 + i < 89) by omega)]
  rw [dif_neg (show ¬ (262 + i < 102) by omega)]
  rw [dif_neg (show ¬ (262 + i < 116) by omega)]
  rw [dif_neg (show ¬ (262 + i < 135) by omega)]
  rw [dif_neg (show ¬ (262 + i < 155) by omega)]
  rw [dif_neg (show ¬ (262 + i < 178) by omega)]
  rw [dif_neg (show ¬ (262 + i < 202) by omega)]
  rw [dif_neg (show ¬ (262 + i < 219) by omega)]
  rw [dif_neg (show ¬ (262 + i < 237) by omega)]
  rw [dif_neg (show ¬ (262 + i < 262) by omega)]
  rw [dif_pos (show 262 + i < 288 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_m29 (v : RnsVal) : sliceWord 288 29 (packRnsFields v) = (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 288 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (288 + i < 32) by omega)]
  rw [dif_neg (show ¬ (288 + i < 39) by omega)]
  rw [dif_neg (show ¬ (288 + i < 47) by omega)]
  rw [dif_neg (show ¬ (288 + i < 56) by omega)]
  rw [dif_neg (show ¬ (288 + i < 66) by omega)]
  rw [dif_neg (show ¬ (288 + i < 77) by omega)]
  rw [dif_neg (show ¬ (288 + i < 89) by omega)]
  rw [dif_neg (show ¬ (288 + i < 102) by omega)]
  rw [dif_neg (show ¬ (288 + i < 116) by omega)]
  rw [dif_neg (show ¬ (288 + i < 135) by omega)]
  rw [dif_neg (show ¬ (288 + i < 155) by omega)]
  rw [dif_neg (show ¬ (288 + i < 178) by omega)]
  rw [dif_neg (show ¬ (288 + i < 202) by omega)]
  rw [dif_neg (show ¬ (288 + i < 219) by omega)]
  rw [dif_neg (show ¬ (288 + i < 237) by omega)]
  rw [dif_neg (show ¬ (288 + i < 262) by omega)]
  rw [dif_neg (show ¬ (288 + i < 288) by omega)]
  rw [dif_pos (show 288 + i < 317 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f29 (v : RnsVal) : sliceWord 317 30 (packRnsFields v) = (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 317 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (317 + i < 32) by omega)]
  rw [dif_neg (show ¬ (317 + i < 39) by omega)]
  rw [dif_neg (show ¬ (317 + i < 47) by omega)]
  rw [dif_neg (show ¬ (317 + i < 56) by omega)]
  rw [dif_neg (show ¬ (317 + i < 66) by omega)]
  rw [dif_neg (show ¬ (317 + i < 77) by omega)]
  rw [dif_neg (show ¬ (317 + i < 89) by omega)]
  rw [dif_neg (show ¬ (317 + i < 102) by omega)]
  rw [dif_neg (show ¬ (317 + i < 116) by omega)]
  rw [dif_neg (show ¬ (317 + i < 135) by omega)]
  rw [dif_neg (show ¬ (317 + i < 155) by omega)]
  rw [dif_neg (show ¬ (317 + i < 178) by omega)]
  rw [dif_neg (show ¬ (317 + i < 202) by omega)]
  rw [dif_neg (show ¬ (317 + i < 219) by omega)]
  rw [dif_neg (show ¬ (317 + i < 237) by omega)]
  rw [dif_neg (show ¬ (317 + i < 262) by omega)]
  rw [dif_neg (show ¬ (317 + i < 288) by omega)]
  rw [dif_neg (show ¬ (317 + i < 317) by omega)]
  rw [dif_pos (show 317 + i < 347 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl
end GF2BatchTileTree
