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
import Solution.BabyJubJubScalarMulGF2.RnsWordMetadata
import Solution.BabyJubJubScalarMulGF2.WireForms
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core GF2RnsVec GF2RnsOps
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def PairQ (Q : Wire → Prop) : {ws : List ℕ} → PairVec ws → Prop
 | [], .nil => True
 | _ :: _, .cons m f rest => WordQ Q m ∧ WordQ Q f ∧ PairQ Q rest

def FermQ (Q : Wire → Prop) : {ws : List ℕ} → FermVec ws → Prop
 | [], .nil => True
 | _ :: _, .cons f rest => WordQ Q f ∧ FermQ Q rest

theorem pairQ_head {Q : Wire → Prop} {w : ℕ} {ws : List ℕ} (v : PairVec (w :: ws)) (h : PairQ Q v) : WordQ Q (pairHeadM v) ∧ WordQ Q (pairHeadF v) ∧ PairQ Q (pairTail v) := by
  cases v with | cons m f r => exact h

theorem fermQ_head {Q : Wire → Prop} {w : ℕ} {ws : List ℕ} (v : FermVec (w :: ws)) (h : FermQ Q v) : WordQ Q (fermHead v) ∧ FermQ Q (fermTail v) := by
  cases v with | cons f r => exact h

theorem pairQ_affine {ws : List ℕ} (v : PairVec ws) (h : PairAffine v) : PairQ (Affine) v := by
  induction v with
  | nil => trivial
  | cons m f r ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem fermQ_affine {ws : List ℕ} (v : FermVec ws) (h : FermAffine v) : FermQ Affine v := by
  induction v with
  | nil => trivial
  | cons f r ih => exact ⟨h.1, ih h.2⟩

theorem pairQ_reads {n : ℕ} {ws : List ℕ} (v : PairVec ws) (h : PairReads n v) : PairQ (Reads n) v := by
  induction v with
  | nil => trivial
  | cons m f r ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem fermQ_reads {n : ℕ} {ws : List ℕ} (v : FermVec ws) (h : FermReads n v) : FermQ (Reads n) v := by
  induction v with
  | nil => trivial
  | cons f r ih => exact ⟨h.1, ih h.2⟩

theorem pack_wordQ {Q : Wire → Prop} (L : WireLaw Q) (v : RnsVal) (hpow : WordQ Q v.p2) (hp : PairQ Q v.pairs) (hf : FermQ Q v.ferms) : WordQ Q (packRnsFields v) := by
  obtain ⟨hm0, hn0, hp1⟩ := pairQ_head v.pairs hp
  obtain ⟨hm1, hn1, hp2⟩ := pairQ_head (pairTail v.pairs) hp1
  obtain ⟨hm2, hn2, hp3⟩ := pairQ_head (pairTail (pairTail v.pairs)) hp2
  obtain ⟨hm3, hn3, hp4⟩ := pairQ_head (pairTail (pairTail (pairTail v.pairs))) hp3
  obtain ⟨hm4, hn4, hp5⟩ := pairQ_head (pairTail (pairTail (pairTail (pairTail v.pairs)))) hp4
  obtain ⟨hm5, hn5, hp6⟩ := pairQ_head (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))) hp5
  obtain ⟨hm6, hn6, hp7⟩ := pairQ_head (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))) hp6
  obtain ⟨hm7, hn7, hp8⟩ := pairQ_head (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))) hp7
  obtain ⟨hm8, hn8, hp9⟩ := pairQ_head (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))) hp8
  obtain ⟨hm9, hn9, hp10⟩ := pairQ_head (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs))))))))) hp9
  obtain ⟨hf0, ht1⟩ := fermQ_head v.ferms hf
  obtain ⟨hf1, ht2⟩ := fermQ_head (fermTail v.ferms) ht1
  obtain ⟨hf2, ht3⟩ := fermQ_head (fermTail (fermTail v.ferms)) ht2
  obtain ⟨hf3, ht4⟩ := fermQ_head (fermTail (fermTail (fermTail v.ferms))) ht3
  obtain ⟨hf4, ht5⟩ := fermQ_head (fermTail (fermTail (fermTail (fermTail v.ferms)))) ht4
  obtain ⟨hf5, ht6⟩ := fermQ_head (fermTail (fermTail (fermTail (fermTail (fermTail v.ferms))))) ht5
  obtain ⟨hf6, ht7⟩ := fermQ_head (fermTail (fermTail (fermTail (fermTail (fermTail (fermTail v.ferms)))))) ht6
  intro i hi
  rw [packRnsFields, Vector.getElem_ofFn]
  by_cases h33 : i < 32
  · rw [dif_pos h33]; exact hpow _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h33]
  by_cases h40 : i < 39
  · rw [dif_pos h40]; exact hm0 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h40]
  by_cases h48 : i < 47
  · rw [dif_pos h48]; exact hn0 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h48]
  by_cases h57 : i < 56
  · rw [dif_pos h57]; exact hm1 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h57]
  by_cases h67 : i < 66
  · rw [dif_pos h67]; exact hn1 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h67]
  by_cases h78 : i < 77
  · rw [dif_pos h78]; exact hm2 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h78]
  by_cases h90 : i < 89
  · rw [dif_pos h90]; exact hn2 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h90]
  by_cases h103 : i < 102
  · rw [dif_pos h103]; exact hm3 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h103]
  by_cases h117 : i < 116
  · rw [dif_pos h117]; exact hn3 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h117]
  by_cases h136 : i < 135
  · rw [dif_pos h136]; exact hm4 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h136]
  by_cases h156 : i < 155
  · rw [dif_pos h156]; exact hn4 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h156]
  by_cases h179 : i < 178
  · rw [dif_pos h179]; exact hm5 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h179]
  by_cases h203 : i < 202
  · rw [dif_pos h203]; exact hn5 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h203]
  by_cases h220 : i < 219
  · rw [dif_pos h220]; exact hm6 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h220]
  by_cases h238 : i < 237
  · rw [dif_pos h238]; exact hn6 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h238]
  by_cases h263 : i < 262
  · rw [dif_pos h263]; exact hm7 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h263]
  by_cases h289 : i < 288
  · rw [dif_pos h289]; exact hn7 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h289]
  by_cases h318 : i < 317
  · rw [dif_pos h318]; exact hm8 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h318]
  by_cases h348 : i < 347
  · rw [dif_pos h348]; exact hn8 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h348]
  by_cases h379 : i < 378
  · rw [dif_pos h379]; exact hm9 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h379]
  by_cases h411 : i < 410
  · rw [dif_pos h411]; exact hn9 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h411]
  by_cases h426 : i < 425
  · rw [dif_pos h426]; exact hf0 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h426]
  by_cases h445 : i < 444
  · rw [dif_pos h445]; exact hf1 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h445]
  by_cases h468 : i < 467
  · rw [dif_pos h468]; exact hf2 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h468]
  by_cases h495 : i < 494
  · rw [dif_pos h495]; exact hf3 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h495]
  by_cases h512 : i < 511
  · rw [dif_pos h512]; exact hf4 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h512]
  by_cases h537 : i < 536
  · rw [dif_pos h537]; exact hf5 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h537]
  by_cases h550 : i < 549
  · rw [dif_pos h550]; exact hf6 _ (by simp only [Fin.val_mk, pow2W]; omega)
  rw [dif_neg h550]
  exact L.const 0

theorem pack_affine (v : RnsVal) (h : RnsAffine v) : GF2Core.AffineW (packRnsFields v) :=
  pack_wordQ affineLaw v h.1 (pairQ_affine v.pairs h.2.1) (fermQ_affine v.ferms h.2.2)

theorem pack_reads {n : ℕ} (v : RnsVal) (h : RnsReads n v) : ReadsW n (packRnsFields v) :=
  pack_wordQ (readsLaw n) v h.1 (pairQ_reads v.pairs h.2.1) (fermQ_reads v.ferms h.2.2)
end GF2BatchTileTree
