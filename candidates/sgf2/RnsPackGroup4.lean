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

theorem pack_g16 (v : RnsVal) : sliceWord 494 17 (packRnsFields v) = (fermHead (fermTail (fermTail (fermTail (fermTail v.ferms))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 494 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (494 + i < 32) by omega)]
  rw [dif_neg (show ¬ (494 + i < 39) by omega)]
  rw [dif_neg (show ¬ (494 + i < 47) by omega)]
  rw [dif_neg (show ¬ (494 + i < 56) by omega)]
  rw [dif_neg (show ¬ (494 + i < 66) by omega)]
  rw [dif_neg (show ¬ (494 + i < 77) by omega)]
  rw [dif_neg (show ¬ (494 + i < 89) by omega)]
  rw [dif_neg (show ¬ (494 + i < 102) by omega)]
  rw [dif_neg (show ¬ (494 + i < 116) by omega)]
  rw [dif_neg (show ¬ (494 + i < 135) by omega)]
  rw [dif_neg (show ¬ (494 + i < 155) by omega)]
  rw [dif_neg (show ¬ (494 + i < 178) by omega)]
  rw [dif_neg (show ¬ (494 + i < 202) by omega)]
  rw [dif_neg (show ¬ (494 + i < 219) by omega)]
  rw [dif_neg (show ¬ (494 + i < 237) by omega)]
  rw [dif_neg (show ¬ (494 + i < 262) by omega)]
  rw [dif_neg (show ¬ (494 + i < 288) by omega)]
  rw [dif_neg (show ¬ (494 + i < 317) by omega)]
  rw [dif_neg (show ¬ (494 + i < 347) by omega)]
  rw [dif_neg (show ¬ (494 + i < 378) by omega)]
  rw [dif_neg (show ¬ (494 + i < 410) by omega)]
  rw [dif_neg (show ¬ (494 + i < 425) by omega)]
  rw [dif_neg (show ¬ (494 + i < 444) by omega)]
  rw [dif_neg (show ¬ (494 + i < 467) by omega)]
  rw [dif_neg (show ¬ (494 + i < 494) by omega)]
  rw [dif_pos (show 494 + i < 511 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_g24 (v : RnsVal) : sliceWord 511 25 (packRnsFields v) = (fermHead (fermTail (fermTail (fermTail (fermTail (fermTail v.ferms)))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 511 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (511 + i < 32) by omega)]
  rw [dif_neg (show ¬ (511 + i < 39) by omega)]
  rw [dif_neg (show ¬ (511 + i < 47) by omega)]
  rw [dif_neg (show ¬ (511 + i < 56) by omega)]
  rw [dif_neg (show ¬ (511 + i < 66) by omega)]
  rw [dif_neg (show ¬ (511 + i < 77) by omega)]
  rw [dif_neg (show ¬ (511 + i < 89) by omega)]
  rw [dif_neg (show ¬ (511 + i < 102) by omega)]
  rw [dif_neg (show ¬ (511 + i < 116) by omega)]
  rw [dif_neg (show ¬ (511 + i < 135) by omega)]
  rw [dif_neg (show ¬ (511 + i < 155) by omega)]
  rw [dif_neg (show ¬ (511 + i < 178) by omega)]
  rw [dif_neg (show ¬ (511 + i < 202) by omega)]
  rw [dif_neg (show ¬ (511 + i < 219) by omega)]
  rw [dif_neg (show ¬ (511 + i < 237) by omega)]
  rw [dif_neg (show ¬ (511 + i < 262) by omega)]
  rw [dif_neg (show ¬ (511 + i < 288) by omega)]
  rw [dif_neg (show ¬ (511 + i < 317) by omega)]
  rw [dif_neg (show ¬ (511 + i < 347) by omega)]
  rw [dif_neg (show ¬ (511 + i < 378) by omega)]
  rw [dif_neg (show ¬ (511 + i < 410) by omega)]
  rw [dif_neg (show ¬ (511 + i < 425) by omega)]
  rw [dif_neg (show ¬ (511 + i < 444) by omega)]
  rw [dif_neg (show ¬ (511 + i < 467) by omega)]
  rw [dif_neg (show ¬ (511 + i < 494) by omega)]
  rw [dif_neg (show ¬ (511 + i < 511) by omega)]
  rw [dif_pos (show 511 + i < 536 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_g12 (v : RnsVal) : sliceWord 536 13 (packRnsFields v) = (fermHead (fermTail (fermTail (fermTail (fermTail (fermTail (fermTail v.ferms))))))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 536 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (536 + i < 32) by omega)]
  rw [dif_neg (show ¬ (536 + i < 39) by omega)]
  rw [dif_neg (show ¬ (536 + i < 47) by omega)]
  rw [dif_neg (show ¬ (536 + i < 56) by omega)]
  rw [dif_neg (show ¬ (536 + i < 66) by omega)]
  rw [dif_neg (show ¬ (536 + i < 77) by omega)]
  rw [dif_neg (show ¬ (536 + i < 89) by omega)]
  rw [dif_neg (show ¬ (536 + i < 102) by omega)]
  rw [dif_neg (show ¬ (536 + i < 116) by omega)]
  rw [dif_neg (show ¬ (536 + i < 135) by omega)]
  rw [dif_neg (show ¬ (536 + i < 155) by omega)]
  rw [dif_neg (show ¬ (536 + i < 178) by omega)]
  rw [dif_neg (show ¬ (536 + i < 202) by omega)]
  rw [dif_neg (show ¬ (536 + i < 219) by omega)]
  rw [dif_neg (show ¬ (536 + i < 237) by omega)]
  rw [dif_neg (show ¬ (536 + i < 262) by omega)]
  rw [dif_neg (show ¬ (536 + i < 288) by omega)]
  rw [dif_neg (show ¬ (536 + i < 317) by omega)]
  rw [dif_neg (show ¬ (536 + i < 347) by omega)]
  rw [dif_neg (show ¬ (536 + i < 378) by omega)]
  rw [dif_neg (show ¬ (536 + i < 410) by omega)]
  rw [dif_neg (show ¬ (536 + i < 425) by omega)]
  rw [dif_neg (show ¬ (536 + i < 444) by omega)]
  rw [dif_neg (show ¬ (536 + i < 467) by omega)]
  rw [dif_neg (show ¬ (536 + i < 494) by omega)]
  rw [dif_neg (show ¬ (536 + i < 511) by omega)]
  rw [dif_neg (show ¬ (536 + i < 536) by omega)]
  rw [dif_pos (show 536 + i < 549 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl
end GF2BatchTileTree
