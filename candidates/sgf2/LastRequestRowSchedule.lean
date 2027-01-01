import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.LastRequestTableTiles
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
import Solution.BabyJubJubScalarMulGF2.SparseGrid
import Solution.BabyJubJubScalarMulGF2.SparseRowMetadata

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def indexedRow (tile : Nat → SparsePair → SparsePair → Word 39 → Word 39 → Circuit K (Word 16))
    (u : SparsePair) (r : Word 39) : {n : Nat} →
    Vector SparsePair n → Vector (Word 39) n → Circuit K (Vector (Word 16) n)
  | 0, _, _ => pure #v[]
  | n+1, xs, ss => do
    let lo ← indexedRow tile u r xs.pop ss.pop
    let hi ← tile n u xs[n] r ss[n]
    pure (lo.push hi)

theorem indexedRow_cost (tile : Nat → SparsePair → SparsePair → Word 39 → Word 39 → Circuit K (Word 16))
    (c : Nat → Count) (ht : ∀ i u x r s, CostIs (tile i u x r s) (c i)) :
    ∀ (u : SparsePair) (r : Word 39) {n : Nat} (xs : Vector SparsePair n) (ss : Vector (Word 39) n),
    CostIs (indexedRow tile u r xs ss) (sumCount c n)
  | _, _, 0, _, _ => CostIs.pure _
  | u, r, n+1, xs, ss => by
    unfold indexedRow
    exact costIs_eq (CostIs.bind (indexedRow_cost tile c ht u r xs.pop ss.pop) fun _ =>
      CostIs.bind (ht n u xs[n] r ss[n]) fun _ => CostIs.pure _) (by simp [sumCount, Count.add_zero])

theorem indexedRow_elab (tile : Nat → SparsePair → SparsePair → Word 39 → Word 39 → Circuit K (Word 16))
    (c : Nat → Nat) (ht : ∀ i u x r s, ElabSpec (tile i u x r s) (c i)) :
    ∀ (u : SparsePair) (r : Word 39) {n : Nat} (xs : Vector SparsePair n) (ss : Vector (Word 39) n),
    ElabSpec (indexedRow tile u r xs ss) (sumNat c n)
  | _, _, 0, _, _ => ElabSpec.pure _
  | u, r, n+1, xs, ss => by
    unfold indexedRow
    exact (ElabSpec.bind (indexedRow_elab tile c ht u r xs.pop ss.pop) fun _ =>
      ElabSpec.bind (ht n u xs[n] r ss[n]) fun _ => ElabSpec.pure _).eq (by simp [sumNat, Nat.add_assoc])

theorem indexedRow_sound (env : Environment K)
    (tile : Nat → SparsePair → SparsePair → Word 39 → Word 39 → Circuit K (Word 16))
    (u : SparsePair) (r : Word 39)
    (P : Nat → SparsePair → Word 16 → Prop) :
    ∀ {n : Nat} (xs : Vector SparsePair n) (ss : Vector (Word 39) n),
    (∀ i (hi : i < n), soundJudge env (tile i u xs[i] r ss[i]) (P i xs[i])) →
    soundJudge env (indexedRow tile u r xs ss) (fun out => ∀ i (hi : i < n), P i xs[i] out[i])
  | 0, _, _, _ => soundJudge.pure #v[] (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | n+1, xs, ss, ht => by
    have hpop : ∀ i (hi : i < n), soundJudge env (tile i u xs.pop[i] r ss.pop[i]) (P i xs.pop[i]) := by
      intro i hi
      have h := ht i (by omega)
      simpa only [Vector.getElem_pop] using h
    unfold indexedRow
    apply soundJudge.bind (indexedRow_sound env tile u r P xs.pop ss.pop hpop)
    intro lo hlo
    apply soundJudge.bind (ht n (Nat.lt_succ_self n))
    intro top htop
    apply soundJudge.pure
    intro i hi
    by_cases h : i < n
    · rw [Vector.getElem_push_lt h]
      simpa only [Vector.getElem_pop] using hlo i h
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop

theorem indexedRow_complete (env : ProverEnvironment K)
    (tile : Nat → SparsePair → SparsePair → Word 39 → Word 39 → Circuit K (Word 16))
    (u : SparsePair) (r : Word 39)
    (P : Nat → SparsePair → Word 16 → Prop) :
    ∀ {n : Nat} (xs : Vector SparsePair n) (ss : Vector (Word 39) n),
    (∀ i (hi : i < n), completeJudge env (tile i u xs[i] r ss[i]) (P i xs[i])) →
    completeJudge env (indexedRow tile u r xs ss) (fun out => ∀ i (hi : i < n), P i xs[i] out[i])
  | 0, _, _, _ => completeJudge.pure #v[] (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | n+1, xs, ss, ht => by
    have hpop : ∀ i (hi : i < n), completeJudge env (tile i u xs.pop[i] r ss.pop[i]) (P i xs.pop[i]) := by
      intro i hi
      have h := ht i (by omega)
      simpa only [Vector.getElem_pop] using h
    unfold indexedRow
    apply completeJudge.bind (indexedRow_complete env tile u r P xs.pop ss.pop hpop)
    intro lo hlo
    apply completeJudge.bind (ht n (Nat.lt_succ_self n))
    intro top htop
    apply completeJudge.pure
    intro i hi
    by_cases h : i < n
    · rw [Vector.getElem_push_lt h]
      simpa only [Vector.getElem_pop] using hlo i h
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using htop

theorem indexedRow_checked {aff : Prop}
    (tile : Nat → SparsePair → SparsePair → Word 39 → Word 39 → Circuit K (Word 16))
    (u : SparsePair) (r : Word 39)
    (hu1 : aff → WordQ Affine u.1) (hu2 : aff → WordQ Affine u.2) (hr : aff → WordQ Affine r)
    (ht : ∀ i x s, (aff → WordQ Affine x.1) → (aff → WordQ Affine x.2) →
      (aff → WordQ Affine s) → Checked aff (tile i u x r s) GF2Core.AffineW) :
    ∀ {n : Nat} (xs : Vector SparsePair n) (ss : Vector (Word 39) n),
    (aff → SparsePairsAffine xs) → (aff → SparseWordsAffine ss) →
    Checked aff (indexedRow tile u r xs ss) SparseRowAffine
  | 0, _, _, _, _ => Checked.pure _ (by intro _ i hi; omega)
  | n+1, xs, ss, hx, hs => by
    have hxp : aff → SparsePairsAffine xs.pop := by
      intro h i hi; simpa only [Vector.getElem_pop] using hx h i (by omega)
    have hsp : aff → SparseWordsAffine ss.pop := by
      intro h i hi; simpa only [Vector.getElem_pop] using hs h i (by omega)
    unfold indexedRow
    refine Checked.bind (indexedRow_checked tile u r hu1 hu2 hr ht xs.pop ss.pop hxp hsp) fun lo hlo => ?_
    refine Checked.bind (ht n xs[n] ss[n] (fun h => (hx h n (by omega)).1)
      (fun h => (hx h n (by omega)).2) (fun h => hs h n (by omega))) fun hi hhi => ?_
    apply Checked.pure
    intro h i hbound
    by_cases hlt : i < n
    · rw [Vector.getElem_push_lt hlt]; exact hlo h i hlt
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using hhi h

theorem indexedRow_safe
    (tile : Nat → SparsePair → SparsePair → Word 39 → Word 39 → Circuit K (Word 16))
    (u : SparsePair) (r : Word 39) :
    ∀ {n : Nat} (xs : Vector SparsePair n) (ss : Vector (Word 39) n) {k : Nat},
    ReadsW k u.1 → ReadsW k u.2 → ReadsW k r →
    SparsePairsReads k xs → SparseWordsReads k ss →
    (∀ i x s k, ReadsW k u.1 → ReadsW k u.2 → ReadsW k r →
      ReadsW k x.1 → ReadsW k x.2 → ReadsW k s →
      Safe k (tile i u x r s) (fun m w => ReadsW m w)) →
    Safe k (indexedRow tile u r xs ss) SparseRowReads
  | 0, _, _, _, _, _, _, _, _, _ => Safe.pure _ (by intro _ _ i hi; omega)
  | n+1, xs, ss, k, hu1, hu2, hr, hx, hs, ht => by
    have hxp : SparsePairsReads k xs.pop := by
      intro i hi; simpa only [Vector.getElem_pop] using hx i (by omega)
    have hsp : SparseWordsReads k ss.pop := by
      intro i hi; simpa only [Vector.getElem_pop] using hs i (by omega)
    unfold indexedRow
    refine Safe.bind (indexedRow_safe tile u r xs.pop ss.pop hu1 hu2 hr hxp hsp ht) fun m hm lo hlo => ?_
    refine Safe.bind (ht n xs[n] ss[n] m (readsW_mono hu1 hm) (readsW_mono hu2 hm)
      (readsW_mono hr hm) (readsW_mono (hx n (by omega)).1 hm)
      (readsW_mono (hx n (by omega)).2 hm) (readsW_mono (hs n (by omega)) hm)) fun p hp hi hhi => ?_
    apply Safe.pure
    intro q hq i hbound
    by_cases hlt : i < n
    · rw [Vector.getElem_push_lt hlt]; exact readsW_mono (hlo i hlt) (by omega)
    · have : i = n := by omega
      subst i
      simpa only [Vector.getElem_push, Nat.add_sub_cancel, Nat.lt_irrefl, dite_false] using readsW_mono hhi hq

end GF2BatchTileTree
