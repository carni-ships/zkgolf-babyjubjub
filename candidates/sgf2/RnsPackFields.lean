import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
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


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def packRnsFields (v : RnsVal) : Word 549 :=
  Vector.ofFn fun i =>
    if h : i.val < 32 then v.p2[i.val - 0]'(by simp only [pow2W]; omega) else
    if h : i.val < 39 then (pairHeadM v.pairs)[i.val - 32]'(by omega) else
    if h : i.val < 47 then (pairHeadF v.pairs)[i.val - 39]'(by omega) else
    if h : i.val < 56 then (pairHeadM (pairTail v.pairs))[i.val - 47]'(by omega) else
    if h : i.val < 66 then (pairHeadF (pairTail v.pairs))[i.val - 56]'(by omega) else
    if h : i.val < 77 then (pairHeadM (pairTail (pairTail v.pairs)))[i.val - 66]'(by omega) else
    if h : i.val < 89 then (pairHeadF (pairTail (pairTail v.pairs)))[i.val - 77]'(by omega) else
    if h : i.val < 102 then (pairHeadM (pairTail (pairTail (pairTail v.pairs))))[i.val - 89]'(by omega) else
    if h : i.val < 116 then (pairHeadF (pairTail (pairTail (pairTail v.pairs))))[i.val - 102]'(by omega) else
    if h : i.val < 135 then (pairHeadM (pairTail (pairTail (pairTail (pairTail v.pairs)))))[i.val - 116]'(by omega) else
    if h : i.val < 155 then (pairHeadF (pairTail (pairTail (pairTail (pairTail v.pairs)))))[i.val - 135]'(by omega) else
    if h : i.val < 178 then (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))[i.val - 155]'(by omega) else
    if h : i.val < 202 then (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))[i.val - 178]'(by omega) else
    if h : i.val < 219 then (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))[i.val - 202]'(by omega) else
    if h : i.val < 237 then (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))[i.val - 219]'(by omega) else
    if h : i.val < 262 then (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))))[i.val - 237]'(by omega) else
    if h : i.val < 288 then (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))))[i.val - 262]'(by omega) else
    if h : i.val < 317 then (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))))[i.val - 288]'(by omega) else
    if h : i.val < 347 then (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))))[i.val - 317]'(by omega) else
    if h : i.val < 378 then (pairHeadM (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))))))[i.val - 347]'(by omega) else
    if h : i.val < 410 then (pairHeadF (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))))))[i.val - 378]'(by omega) else
    if h : i.val < 425 then (fermHead v.ferms)[i.val - 410]'(by omega) else
    if h : i.val < 444 then (fermHead (fermTail v.ferms))[i.val - 425]'(by omega) else
    if h : i.val < 467 then (fermHead (fermTail (fermTail v.ferms)))[i.val - 444]'(by omega) else
    if h : i.val < 494 then (fermHead (fermTail (fermTail (fermTail v.ferms))))[i.val - 467]'(by omega) else
    if h : i.val < 511 then (fermHead (fermTail (fermTail (fermTail (fermTail v.ferms)))))[i.val - 494]'(by omega) else
    if h : i.val < 536 then (fermHead (fermTail (fermTail (fermTail (fermTail (fermTail v.ferms))))))[i.val - 511]'(by omega) else
    if h : i.val < 549 then (fermHead (fermTail (fermTail (fermTail (fermTail (fermTail (fermTail v.ferms)))))))[i.val - 536]'(by omega) else
    0

def unpackRnsFields (a : Word 549) : RnsVal :=
  { p2 := sliceWord 0 32 a
    pairs :=
      .cons (sliceWord 32 7 a) (sliceWord 39 8 a) (.cons (sliceWord 47 9 a) (sliceWord 56 10 a) (.cons (sliceWord 66 11 a) (sliceWord 77 12 a) (.cons (sliceWord 89 13 a) (sliceWord 102 14 a) (.cons (sliceWord 116 19 a) (sliceWord 135 20 a) (.cons (sliceWord 155 23 a) (sliceWord 178 24 a) (.cons (sliceWord 202 17 a) (sliceWord 219 18 a) (.cons (sliceWord 237 25 a) (sliceWord 262 26 a) (.cons (sliceWord 288 29 a) (sliceWord 317 30 a) (.cons (sliceWord 347 31 a) (sliceWord 378 32 a) .nil)))))))))
    ferms :=
      .cons (sliceWord 410 15 a) (.cons (sliceWord 425 19 a) (.cons (sliceWord 444 23 a) (.cons (sliceWord 467 27 a) (.cons (sliceWord 494 17 a) (.cons (sliceWord 511 25 a) (.cons (sliceWord 536 13 a) .nil)))))) }

theorem pack_fields_p2 (v : RnsVal) : (unpackRnsFields (packRnsFields v)).p2 = v.p2 := by
  ext i
  rename_i hi
  have hi33 : i < 32 := by exact hi
  change (sliceWord 0 32 (packRnsFields v))[i] = v.p2[i]
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 0 + i < 549 by omega)]
  simp only [Nat.zero_add]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_pos hi33]
  simp only [Nat.sub_zero]
  rfl

end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem pack_m7 (v : RnsVal) : sliceWord 32 7 (packRnsFields v) = (pairHeadM v.pairs) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 32 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (32 + i < 32) by omega)]
  rw [dif_pos (show 32 + i < 39 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f7 (v : RnsVal) : sliceWord 39 8 (packRnsFields v) = (pairHeadF v.pairs) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 39 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (39 + i < 32) by omega)]
  rw [dif_neg (show ¬ (39 + i < 39) by omega)]
  rw [dif_pos (show 39 + i < 47 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_m9 (v : RnsVal) : sliceWord 47 9 (packRnsFields v) = (pairHeadM (pairTail v.pairs)) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 47 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (47 + i < 32) by omega)]
  rw [dif_neg (show ¬ (47 + i < 39) by omega)]
  rw [dif_neg (show ¬ (47 + i < 47) by omega)]
  rw [dif_pos (show 47 + i < 56 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f9 (v : RnsVal) : sliceWord 56 10 (packRnsFields v) = (pairHeadF (pairTail v.pairs)) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 56 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (56 + i < 32) by omega)]
  rw [dif_neg (show ¬ (56 + i < 39) by omega)]
  rw [dif_neg (show ¬ (56 + i < 47) by omega)]
  rw [dif_neg (show ¬ (56 + i < 56) by omega)]
  rw [dif_pos (show 56 + i < 66 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_m11 (v : RnsVal) : sliceWord 66 11 (packRnsFields v) = (pairHeadM (pairTail (pairTail v.pairs))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 66 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (66 + i < 32) by omega)]
  rw [dif_neg (show ¬ (66 + i < 39) by omega)]
  rw [dif_neg (show ¬ (66 + i < 47) by omega)]
  rw [dif_neg (show ¬ (66 + i < 56) by omega)]
  rw [dif_neg (show ¬ (66 + i < 66) by omega)]
  rw [dif_pos (show 66 + i < 77 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl

theorem pack_f11 (v : RnsVal) : sliceWord 77 12 (packRnsFields v) = (pairHeadF (pairTail (pairTail v.pairs))) := by
  ext i
  rename_i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  rw [dif_pos (show 77 + i < 549 by omega)]
  unfold packRnsFields
  rw [Vector.getElem_ofFn]
  rw [dif_neg (show ¬ (77 + i < 32) by omega)]
  rw [dif_neg (show ¬ (77 + i < 39) by omega)]
  rw [dif_neg (show ¬ (77 + i < 47) by omega)]
  rw [dif_neg (show ¬ (77 + i < 56) by omega)]
  rw [dif_neg (show ¬ (77 + i < 66) by omega)]
  rw [dif_neg (show ¬ (77 + i < 77) by omega)]
  rw [dif_pos (show 77 + i < 89 by omega)]
  simp only [Nat.add_sub_cancel_left]
  all_goals rfl
end GF2BatchTileTree

end
