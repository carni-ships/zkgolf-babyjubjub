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

theorem pack_m31 (v : RnsVal) : sliceWord 347 31 (packRnsFields v) = (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 347 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (347 + i < 32) by omega)]
  rw [dif_neg (show ¬ (347 + i < 39) by omega)]
  rw [dif_neg (show ¬ (347 + i < 47) by omega)]
  rw [dif_neg (show ¬ (347 + i < 56) by omega)]
  rw [dif_neg (show ¬ (347 + i < 66) by omega)]
  rw [dif_neg (show ¬ (347 + i < 77) by omega)]
  rw [dif_neg (show ¬ (347 + i < 89) by omega)]
  rw [dif_neg (show ¬ (347 + i < 102) by omega)]
  rw [dif_neg (show ¬ (347 + i < 116) by omega)]
  rw [dif_neg (show ¬ (347 + i < 135) by omega)]
  rw [dif_neg (show ¬ (347 + i < 155) by omega)]
  rw [dif_neg (show ¬ (347 + i < 178) by omega)]
  rw [dif_neg (show ¬ (347 + i < 202) by omega)]
  rw [dif_neg (show ¬ (347 + i < 219) by omega)]
  rw [dif_neg (show ¬ (347 + i < 237) by omega)]
  rw [dif_neg (show ¬ (347 + i < 262) by omega)]
  rw [dif_neg (show ¬ (347 + i < 288) by omega)]
  rw [dif_neg (show ¬ (347 + i < 317) by omega)]
  rw [dif_neg (show ¬ (347 + i < 347) by omega)]
  rw [dif_pos (show 347 + i < 378 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f31 (v : RnsVal) : sliceWord 378 32 (packRnsFields v) = (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 378 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (378 + i < 32) by omega)]
  rw [dif_neg (show ¬ (378 + i < 39) by omega)]
  rw [dif_neg (show ¬ (378 + i < 47) by omega)]
  rw [dif_neg (show ¬ (378 + i < 56) by omega)]
  rw [dif_neg (show ¬ (378 + i < 66) by omega)]
  rw [dif_neg (show ¬ (378 + i < 77) by omega)]
  rw [dif_neg (show ¬ (378 + i < 89) by omega)]
  rw [dif_neg (show ¬ (378 + i < 102) by omega)]
  rw [dif_neg (show ¬ (378 + i < 116) by omega)]
  rw [dif_neg (show ¬ (378 + i < 135) by omega)]
  rw [dif_neg (show ¬ (378 + i < 155) by omega)]
  rw [dif_neg (show ¬ (378 + i < 178) by omega)]
  rw [dif_neg (show ¬ (378 + i < 202) by omega)]
  rw [dif_neg (show ¬ (378 + i < 219) by omega)]
  rw [dif_neg (show ¬ (378 + i < 237) by omega)]
  rw [dif_neg (show ¬ (378 + i < 262) by omega)]
  rw [dif_neg (show ¬ (378 + i < 288) by omega)]
  rw [dif_neg (show ¬ (378 + i < 317) by omega)]
  rw [dif_neg (show ¬ (378 + i < 347) by omega)]
  rw [dif_neg (show ¬ (378 + i < 378) by omega)]
  rw [dif_pos (show 378 + i < 410 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_g14 (v : RnsVal) : sliceWord 410 15 (packRnsFields v) = (fermHead v.ferms) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 410 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (410 + i < 32) by omega)]
  rw [dif_neg (show ¬ (410 + i < 39) by omega)]
  rw [dif_neg (show ¬ (410 + i < 47) by omega)]
  rw [dif_neg (show ¬ (410 + i < 56) by omega)]
  rw [dif_neg (show ¬ (410 + i < 66) by omega)]
  rw [dif_neg (show ¬ (410 + i < 77) by omega)]
  rw [dif_neg (show ¬ (410 + i < 89) by omega)]
  rw [dif_neg (show ¬ (410 + i < 102) by omega)]
  rw [dif_neg (show ¬ (410 + i < 116) by omega)]
  rw [dif_neg (show ¬ (410 + i < 135) by omega)]
  rw [dif_neg (show ¬ (410 + i < 155) by omega)]
  rw [dif_neg (show ¬ (410 + i < 178) by omega)]
  rw [dif_neg (show ¬ (410 + i < 202) by omega)]
  rw [dif_neg (show ¬ (410 + i < 219) by omega)]
  rw [dif_neg (show ¬ (410 + i < 237) by omega)]
  rw [dif_neg (show ¬ (410 + i < 262) by omega)]
  rw [dif_neg (show ¬ (410 + i < 288) by omega)]
  rw [dif_neg (show ¬ (410 + i < 317) by omega)]
  rw [dif_neg (show ¬ (410 + i < 347) by omega)]
  rw [dif_neg (show ¬ (410 + i < 378) by omega)]
  rw [dif_neg (show ¬ (410 + i < 410) by omega)]
  rw [dif_pos (show 410 + i < 425 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_g18 (v : RnsVal) : sliceWord 425 19 (packRnsFields v) = (fermHead (fermTail v.ferms)) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 425 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (425 + i < 32) by omega)]
  rw [dif_neg (show ¬ (425 + i < 39) by omega)]
  rw [dif_neg (show ¬ (425 + i < 47) by omega)]
  rw [dif_neg (show ¬ (425 + i < 56) by omega)]
  rw [dif_neg (show ¬ (425 + i < 66) by omega)]
  rw [dif_neg (show ¬ (425 + i < 77) by omega)]
  rw [dif_neg (show ¬ (425 + i < 89) by omega)]
  rw [dif_neg (show ¬ (425 + i < 102) by omega)]
  rw [dif_neg (show ¬ (425 + i < 116) by omega)]
  rw [dif_neg (show ¬ (425 + i < 135) by omega)]
  rw [dif_neg (show ¬ (425 + i < 155) by omega)]
  rw [dif_neg (show ¬ (425 + i < 178) by omega)]
  rw [dif_neg (show ¬ (425 + i < 202) by omega)]
  rw [dif_neg (show ¬ (425 + i < 219) by omega)]
  rw [dif_neg (show ¬ (425 + i < 237) by omega)]
  rw [dif_neg (show ¬ (425 + i < 262) by omega)]
  rw [dif_neg (show ¬ (425 + i < 288) by omega)]
  rw [dif_neg (show ¬ (425 + i < 317) by omega)]
  rw [dif_neg (show ¬ (425 + i < 347) by omega)]
  rw [dif_neg (show ¬ (425 + i < 378) by omega)]
  rw [dif_neg (show ¬ (425 + i < 410) by omega)]
  rw [dif_neg (show ¬ (425 + i < 425) by omega)]
  rw [dif_pos (show 425 + i < 444 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_g22 (v : RnsVal) : sliceWord 444 23 (packRnsFields v) = (fermHead (fermTail (fermTail v.ferms))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 444 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (444 + i < 32) by omega)]
  rw [dif_neg (show ¬ (444 + i < 39) by omega)]
  rw [dif_neg (show ¬ (444 + i < 47) by omega)]
  rw [dif_neg (show ¬ (444 + i < 56) by omega)]
  rw [dif_neg (show ¬ (444 + i < 66) by omega)]
  rw [dif_neg (show ¬ (444 + i < 77) by omega)]
  rw [dif_neg (show ¬ (444 + i < 89) by omega)]
  rw [dif_neg (show ¬ (444 + i < 102) by omega)]
  rw [dif_neg (show ¬ (444 + i < 116) by omega)]
  rw [dif_neg (show ¬ (444 + i < 135) by omega)]
  rw [dif_neg (show ¬ (444 + i < 155) by omega)]
  rw [dif_neg (show ¬ (444 + i < 178) by omega)]
  rw [dif_neg (show ¬ (444 + i < 202) by omega)]
  rw [dif_neg (show ¬ (444 + i < 219) by omega)]
  rw [dif_neg (show ¬ (444 + i < 237) by omega)]
  rw [dif_neg (show ¬ (444 + i < 262) by omega)]
  rw [dif_neg (show ¬ (444 + i < 288) by omega)]
  rw [dif_neg (show ¬ (444 + i < 317) by omega)]
  rw [dif_neg (show ¬ (444 + i < 347) by omega)]
  rw [dif_neg (show ¬ (444 + i < 378) by omega)]
  rw [dif_neg (show ¬ (444 + i < 410) by omega)]
  rw [dif_neg (show ¬ (444 + i < 425) by omega)]
  rw [dif_neg (show ¬ (444 + i < 444) by omega)]
  rw [dif_pos (show 444 + i < 467 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_g26 (v : RnsVal) : sliceWord 467 27 (packRnsFields v) = (fermHead (fermTail (fermTail (fermTail v.ferms)))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 467 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (467 + i < 32) by omega)]
  rw [dif_neg (show ¬ (467 + i < 39) by omega)]
  rw [dif_neg (show ¬ (467 + i < 47) by omega)]
  rw [dif_neg (show ¬ (467 + i < 56) by omega)]
  rw [dif_neg (show ¬ (467 + i < 66) by omega)]
  rw [dif_neg (show ¬ (467 + i < 77) by omega)]
  rw [dif_neg (show ¬ (467 + i < 89) by omega)]
  rw [dif_neg (show ¬ (467 + i < 102) by omega)]
  rw [dif_neg (show ¬ (467 + i < 116) by omega)]
  rw [dif_neg (show ¬ (467 + i < 135) by omega)]
  rw [dif_neg (show ¬ (467 + i < 155) by omega)]
  rw [dif_neg (show ¬ (467 + i < 178) by omega)]
  rw [dif_neg (show ¬ (467 + i < 202) by omega)]
  rw [dif_neg (show ¬ (467 + i < 219) by omega)]
  rw [dif_neg (show ¬ (467 + i < 237) by omega)]
  rw [dif_neg (show ¬ (467 + i < 262) by omega)]
  rw [dif_neg (show ¬ (467 + i < 288) by omega)]
  rw [dif_neg (show ¬ (467 + i < 317) by omega)]
  rw [dif_neg (show ¬ (467 + i < 347) by omega)]
  rw [dif_neg (show ¬ (467 + i < 378) by omega)]
  rw [dif_neg (show ¬ (467 + i < 410) by omega)]
  rw [dif_neg (show ¬ (467 + i < 425) by omega)]
  rw [dif_neg (show ¬ (467 + i < 444) by omega)]
  rw [dif_neg (show ¬ (467 + i < 467) by omega)]
  rw [dif_pos (show 467 + i < 494 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl
end GF2BatchTileTree
