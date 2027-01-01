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
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
import Solution.BabyJubJubScalarMulGF2.RnsPackFields
import Solution.BabyJubJubScalarMulGF2.RnsPackFieldsRoundtrip


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem nine_slice_not (a : Word 549) (off w : ℕ) (h : off + w ≤ 549) :
    sliceWord off w (notWord a) = notWord (sliceWord off w a) := by
  ext i
  rename_i hi
  simp only [sliceWord, notWord, Vector.getElem_ofFn, Vector.getElem_map]
  rw [dif_pos (show off + i < 549 by omega), dif_pos (show off + i < 549 by omega)]

theorem nine_complement_mod (e : Environment K) {w : ℕ} (v : Word w) (x m : ℤ)
    (hv : (wordVal e v : ℤ) ≡ x + (offset : ℤ) [ZMOD m])
    (hc : 2 * (offset : ℤ) + (Specs.BabyJubJub.q : ℤ) ≡ 2^w - 1 [ZMOD m]) :
    (wordVal e (notWord v) : ℤ) ≡ (Specs.BabyJubJub.q : ℤ) - x + (offset : ℤ) [ZMOD m] := by
  have heq : (wordVal e (notWord v) : ℤ) = 2^w - 1 - (wordVal e v : ℤ) := by
    have h := wordVal_notWord e v
    zify at h
    omega
  rw [heq]
  convert hc.symm.sub hv using 1 <;> ring

def ninePairNot : {ws : List ℕ} → PairVec ws → PairVec ws
  | [], .nil => .nil
  | _ :: _, .cons m f r => .cons (notWord m) (notWord f) (ninePairNot r)

def nineFermNot : {ws : List ℕ} → FermVec ws → FermVec ws
  | [], .nil => .nil
  | _ :: _, .cons f r => .cons (notWord f) (nineFermNot r)

def nineRnsNot (v : RnsVal) : RnsVal := ⟨notWord v.p2, ninePairNot v.pairs, nineFermNot v.ferms⟩

theorem nine_unpack_not (a : Word 549) : unpackRnsFields (notWord a) = nineRnsNot (unpackRnsFields a) := by
  simp only [unpackRnsFields, nineRnsNot, ninePairNot, nineFermNot]
  rw [nine_slice_not _ 0 32 (by omega)]
  rw [nine_slice_not _ 32 7 (by omega)]
  rw [nine_slice_not _ 39 8 (by omega)]
  rw [nine_slice_not _ 47 9 (by omega)]
  rw [nine_slice_not _ 56 10 (by omega)]
  rw [nine_slice_not _ 66 11 (by omega)]
  rw [nine_slice_not _ 77 12 (by omega)]
  rw [nine_slice_not _ 89 13 (by omega)]
  rw [nine_slice_not _ 102 14 (by omega)]
  rw [nine_slice_not _ 116 19 (by omega)]
  rw [nine_slice_not _ 135 20 (by omega)]
  rw [nine_slice_not _ 155 23 (by omega)]
  rw [nine_slice_not _ 178 24 (by omega)]
  rw [nine_slice_not _ 202 17 (by omega)]
  rw [nine_slice_not _ 219 18 (by omega)]
  rw [nine_slice_not _ 237 25 (by omega)]
  rw [nine_slice_not _ 262 26 (by omega)]
  rw [nine_slice_not _ 288 29 (by omega)]
  rw [nine_slice_not _ 317 30 (by omega)]
  rw [nine_slice_not _ 347 31 (by omega)]
  rw [nine_slice_not _ 378 32 (by omega)]
  rw [nine_slice_not _ 410 15 (by omega)]
  rw [nine_slice_not _ 425 19 (by omega)]
  rw [nine_slice_not _ 444 23 (by omega)]
  rw [nine_slice_not _ 467 27 (by omega)]
  rw [nine_slice_not _ 494 17 (by omega)]
  rw [nine_slice_not _ 511 25 (by omega)]
  rw [nine_slice_not _ 536 13 (by omega)]
  rfl

end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def ninePairConditions (ws : List ℕ) : Prop := ∀ w ∈ ws,
    (2 * (offset : ℤ) + (Specs.BabyJubJub.q : ℤ) ≡ 2^w - 1 [ZMOD (GF2RnsMod.modVal .mers w : ℤ)]) ∧
    (2 * (offset : ℤ) + (Specs.BabyJubJub.q : ℤ) ≡ 2^(w+1) - 1 [ZMOD (GF2RnsMod.modVal .ferm w : ℤ)])

def nineFermConditions (ws : List ℕ) : Prop := ∀ w ∈ ws,
    (2 * (offset : ℤ) + (Specs.BabyJubJub.q : ℤ) ≡ 2^(w+1) - 1 [ZMOD (GF2RnsMod.modVal .ferm w : ℤ)])

theorem nine_pair_not_rep (e : Environment K) {ws : List ℕ} (v : PairVec ws) (x : ℤ)
    (h : PairRepresents e v (x + (offset : ℤ))) (hc : ninePairConditions ws) :
    PairRepresents e (ninePairNot v) ((Specs.BabyJubJub.q : ℤ) - x + (offset : ℤ)) := by
  induction v with
  | nil => trivial
  | @cons w ws m f rest ih =>
    simp only [PairRepresents] at h
    simp only [ninePairNot, PairRepresents]
    exact ⟨nine_complement_mod e m x _ h.1 (hc w (by simp)).1,
      nine_complement_mod e f x _ h.2.1 (hc w (by simp)).2,
      ih h.2.2 (fun z hz => hc z (by simp [hz]))⟩

theorem nine_ferm_not_rep (e : Environment K) {ws : List ℕ} (v : FermVec ws) (x : ℤ)
    (h : FermRepresents e v (x + (offset : ℤ))) (hc : nineFermConditions ws) :
    FermRepresents e (nineFermNot v) ((Specs.BabyJubJub.q : ℤ) - x + (offset : ℤ)) := by
  induction v with
  | nil => trivial
  | @cons w ws f rest ih =>
    simp only [FermRepresents] at h
    simp only [nineFermNot, FermRepresents]
    exact ⟨nine_complement_mod e f x _ h.1 (hc w (by simp)),
      ih h.2 (fun z hz => hc z (by simp [hz]))⟩
end GF2BatchTileTree

end
