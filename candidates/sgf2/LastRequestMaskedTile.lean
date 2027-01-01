import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.LastRequestTileSchedule
import Solution.BabyJubJubScalarMulGF2.MaskedBridge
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
import Solution.BabyJubJubScalarMulGF2.SparseTileMetadata
import Solution.BabyJubJubScalarMulGF2.WeierTable17

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def maskWord16 (mask : Vector Bool 16) (w : Word 16) : Word 16 :=
  Vector.ofFn fun j => if mask[j.val] then (0 : Wire) else w[j.val]

theorem maskWord16_law {Q : Wire → Prop} (L : WireLaw Q)
    (mask : Vector Bool 16) (w : Word 16) (h : WordQ Q w) :
    WordQ Q (maskWord16 mask w) := by
  intro j hj
  simp only [maskWord16, Vector.getElem_ofFn]
  by_cases hm : mask[j] = true
  · simp only [hm, ↓reduceIte]
    exact L.const 0
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    exact h j hj

def scheduledTileMask {n : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (mask : Vector Bool 16)
    (A B X Y : Word 16) (r s : Word 39) : Circuit K (Word 16) := do
  let q ← colAnd (tileSelect (sparseLeft A Y) sel) (tileSelect (sparseRight B X) sel)
  let rr := innerFull r
  let ss := innerFull s
  pure (maskWord16 mask (r47Out (tileReconstruct q rr ss rec useR) rr ss))

theorem scheduledTileMask_cost {n : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (mask : Vector Bool 16)
    (A B X Y : Word 16) (r s : Word 39) :
    CostIs (scheduledTileMask sel rec useR mask A B X Y r s) ⟨n, n⟩ := by
  unfold scheduledTileMask
  exact costIs_eq (CostIs.bind (colAnd_cost _ _) fun _ => CostIs.pure _) rfl

theorem scheduledTileMask_elab {n : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (mask : Vector Bool 16)
    (A B X Y : Word 16) (r s : Word 39) :
    ElabSpec (scheduledTileMask sel rec useR mask A B X Y r s) n := by
  unfold scheduledTileMask
  exact (ElabSpec.bind (colAnd_elab _ _) fun _ => ElabSpec.pure _).eq (by omega)

theorem scheduledTileMask_checked {aff : Prop} {n : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (mask : Vector Bool 16)
    (A B X Y : Word 16) (r s : Word 39)
    (hA : aff → WordQ Affine A) (hB : aff → WordQ Affine B)
    (hX : aff → WordQ Affine X) (hY : aff → WordQ Affine Y)
    (hr : aff → WordQ Affine r) (hs : aff → WordQ Affine s) :
    Checked aff (scheduledTileMask sel rec useR mask A B X Y r s) GF2Core.AffineW := by
  unfold scheduledTileMask
  refine Checked.bind (colAnd_checked _ _
    (fun h => tileSelect_law _ sel (sparseLeft_law affineLaw A Y (hA h) (hY h)))
    (fun h => tileSelect_law _ sel (sparseRight_law affineLaw B X (hB h) (hX h)))) fun q hq => ?_
  exact Checked.pure _ (fun h => maskWord16_law affineLaw mask _ (fun j hj =>
    law_output affineLaw _ _ _
      (tileReconstruct_law affineLaw q _ _ rec useR (hq h)
        (law_innerFull affineLaw r (hr h)) (law_innerFull affineLaw s (hs h)))
      (law_innerFull affineLaw r (hr h)) (law_innerFull affineLaw s (hs h)) j hj))

theorem scheduledTileMask_safe {n m : Nat} (sel : Vector (Fin 47) n)
    (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (mask : Vector Bool 16)
    (A B X Y : Word 16) (r s : Word 39)
    (hA : WordQ (Reads m) A) (hB : WordQ (Reads m) B)
    (hX : WordQ (Reads m) X) (hY : WordQ (Reads m) Y)
    (hr : WordQ (Reads m) r) (hs : WordQ (Reads m) s) :
    Safe m (scheduledTileMask sel rec useR mask A B X Y r s) (fun k w => ReadsW k w) := by
  unfold scheduledTileMask
  refine Safe.bind (colAnd_safe _ _
    (tileSelect_law _ sel (sparseLeft_law (readsLaw m) A Y hA hY))
    (tileSelect_law _ sel (sparseRight_law (readsLaw m) B X hB hX))) fun p hp q hq => ?_
  refine Safe.pure _ fun t ht => ?_
  exact maskWord16_law (readsLaw t) mask _ (fun j hj =>
    law_output (readsLaw t) _ _ _
      (tileReconstruct_law (readsLaw t) q _ _ rec useR (readsW_mono hq ht)
        (law_innerFull (readsLaw t) r (readsW_mono hr (by omega)))
        (law_innerFull (readsLaw t) s (readsW_mono hs (by omega))))
      (law_innerFull (readsLaw t) r (readsW_mono hr (by omega)))
      (law_innerFull (readsLaw t) s (readsW_mono hs (by omega))) j hj)

theorem tileReconValue_eq_reconstruct (env : Environment K) {n : Nat}
    (sel : Vector (Fin 47) n) (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (L R : Word 47) (q : Word n) (r s : Word 47)
    (hq : ∀ i (hi : i < n), q[i].eval env =
      (tileSelect L sel)[i].eval env * (tileSelect R sel)[i].eval env)
    (j : Fin 47) :
    tileReconValue sel rec useR L R r s env j =
      (tileReconstruct q r s rec useR)[j.val].eval env := by
  unfold tileReconValue tileReconstruct
  rw [Vector.getElem_ofFn]
  cases hrec : rec[j] with
  | some i =>
      simp only [hrec]
      rw [hq i i.isLt]
      simp only [tileSelect, Vector.getElem_ofFn, Fin.eta]
      rfl
  | none =>
      simp only [hrec]
      by_cases hu : useR[j] = true <;> simp [hu]

theorem sparse_projection_at (env : Environment K) (A B X Y : Word 16)
    (q : Word 47) (r s : Word 39)
    (i : Nat) (hi : i < 47)
    (dropped exR exS : List Nat)
    (hnot : i ∉ dropped)
    (hexR : ∀ k (hk : k < 39), k ∈ exR → (innerIndices[k]).val ∈ dropped)
    (hexS : ∀ k (hk : k < 39), k ∈ exS → (innerIndices[k]).val ∈ dropped)
    (hqi : q[i].eval env = (sparseLeft A Y)[i].eval env * (sparseRight B X)[i].eval env)
    (hr : ∀ k (hk : k < 39), k ∉ exR → r[k].eval env = (innerKeep (r47Left A))[k].eval env * (innerKeep (r47Left B))[k].eval env)
    (hs : ∀ k (hk : k < 39), k ∉ exS → s[k].eval env = (innerKeep (r47Right X))[k].eval env * (innerKeep (r47Right Y))[k].eval env)
    (hB : ∀ k (hk : k < 16), k % 4 = 3 → B[k].eval env = 0)
    (hY : ∀ k (hk : k < 16), 12 ≤ k → Y[k].eval env = 0) :
    q[i].eval env + (innerFull r)[i].eval env + (innerFull s)[i].eval env =
      (r47Left A)[i].eval env * (r47Right X)[i].eval env +
      (r47Left B)[i].eval env * (r47Right Y)[i].eval env := by
  by_cases h15 : i = 15
  · subst i
    have hb : isOmitted 15 = true := rfl
    have hleft := sparse_omitted_left A Y 15 (by decide) hb
    have hright := sparse_omitted_right B X 15 (by decide) hb
    have hr' := sparse_omitted_full env r 15 (by decide) (Or.inl rfl)
    have hs' := sparse_omitted_full env s 15 (by decide) (Or.inl rfl)
    have hz := sparse_omitted_zero env B Y hB hY 15 (by decide) (Or.inl rfl)
    rw [hleft, hright] at hqi
    rw [hr', hs', hz, hqi]; simp only [add_zero]
  by_cases h17 : i = 17
  · subst i
    have hb : isOmitted 17 = true := rfl
    have hleft := sparse_omitted_left A Y 17 (by decide) hb
    have hright := sparse_omitted_right B X 17 (by decide) hb
    have hr' := sparse_omitted_full env r 17 (by decide) (Or.inr (Or.inl rfl))
    have hs' := sparse_omitted_full env s 17 (by decide) (Or.inr (Or.inl rfl))
    have hz := sparse_omitted_zero env B Y hB hY 17 (by decide) (Or.inr (Or.inl rfl))
    rw [hleft, hright] at hqi
    rw [hr', hs', hz, hqi]; simp only [add_zero]
  by_cases h19 : i = 19
  · subst i
    have hb : isOmitted 19 = true := rfl
    have hleft := sparse_omitted_left A Y 19 (by decide) hb
    have hright := sparse_omitted_right B X 19 (by decide) hb
    have hr' := sparse_omitted_full env r 19 (by decide) (Or.inr (Or.inr (Or.inl rfl)))
    have hs' := sparse_omitted_full env s 19 (by decide) (Or.inr (Or.inr (Or.inl rfl)))
    have hz := sparse_omitted_zero env B Y hB hY 19 (by decide) (Or.inr (Or.inr (Or.inl rfl)))
    rw [hleft, hright] at hqi
    rw [hr', hs', hz, hqi]; simp only [add_zero]
  by_cases h26 : i = 26
  · subst i
    have hb : isOmitted 26 = true := rfl
    have hleft := sparse_omitted_left A Y 26 (by decide) hb
    have hright := sparse_omitted_right B X 26 (by decide) hb
    have hr' := sparse_omitted_full env r 26 (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hs' := sparse_omitted_full env s 26 (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hz := sparse_omitted_zero env B Y hB hY 26 (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [hleft, hright] at hqi
    rw [hr', hs', hz, hqi]; simp only [add_zero]
  by_cases h29 : i = 29
  · subst i
    have hb : isOmitted 29 = true := rfl
    have hleft := sparse_omitted_left A Y 29 (by decide) hb
    have hright := sparse_omitted_right B X 29 (by decide) hb
    have hr' := sparse_omitted_full env r 29 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hs' := sparse_omitted_full env s 29 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    have hz := sparse_omitted_zero env B Y hB hY 29 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    rw [hleft, hright] at hqi
    rw [hr', hs', hz, hqi]; simp only [add_zero]
  by_cases h30 : i = 30
  · subst i
    have hb : isOmitted 30 = true := rfl
    have hleft := sparse_omitted_left A Y 30 (by decide) hb
    have hright := sparse_omitted_right B X 30 (by decide) hb
    have hr' := sparse_omitted_full env r 30 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hs' := sparse_omitted_full env s 30 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have hz := sparse_omitted_zero env B Y hB hY 30 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    rw [hleft, hright] at hqi
    rw [hr', hs', hz, hqi]; simp only [add_zero]
  by_cases h34 : i = 34
  · subst i
    have hb : isOmitted 34 = true := rfl
    have hleft := sparse_omitted_left A Y 34 (by decide) hb
    have hright := sparse_omitted_right B X 34 (by decide) hb
    have hr' := sparse_omitted_full env r 34 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    have hs' := sparse_omitted_full env s 34 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    have hz := sparse_omitted_zero env B Y hB hY 34 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    rw [hleft, hright] at hqi
    rw [hr', hs', hz, hqi]; simp only [add_zero]
  by_cases h39 : i = 39
  · subst i
    have hb : isOmitted 39 = true := rfl
    have hleft := sparse_omitted_left A Y 39 (by decide) hb
    have hright := sparse_omitted_right B X 39 (by decide) hb
    have hr' := sparse_omitted_full env r 39 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    have hs' := sparse_omitted_full env s 39 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    have hz := sparse_omitted_zero env B Y hB hY 39 (by decide) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    rw [hleft, hright] at hqi
    rw [hr', hs', hz, hqi]; simp only [add_zero]
  obtain ⟨j, hj⟩ := innerIndices_cover ⟨i, hi⟩ h15 h17 h19 h26 h29 h30 h34 h39
  change (innerIndices[j.val]).val = i at hj
  have hqi' : q[(innerIndices[j.val]).val].eval env =
      (sparseLeft A Y)[(innerIndices[j.val]).val].eval env *
      (sparseRight B X)[(innerIndices[j.val]).val].eval env := by
    simpa only [hj] using hqi
  have hkeep : q[(innerIndices[j.val]).val].eval env +
      (innerFull r)[(innerIndices[j.val]).val].eval env +
      (innerFull s)[(innerIndices[j.val]).val].eval env =
      (r47Left A)[(innerIndices[j.val]).val].eval env * (r47Right X)[(innerIndices[j.val]).val].eval env +
      (r47Left B)[(innerIndices[j.val]).val].eval env * (r47Right Y)[(innerIndices[j.val]).val].eval env := by
    have qj : (innerKeep q)[j.val].eval env =
        (innerKeep (r47MixedLeft A Y))[j.val].eval env *
        (innerKeep (r47MixedRight B X))[j.val].eval env := by
      rw [← sparse_kept_left A Y, ← sparse_kept_right B X]
      rw [innerKeep_index, innerKeep_index, innerKeep_index]
      exact hqi'
    have hjR : j.val ∉ exR := by
      intro hm
      apply hnot
      rw [← hj]
      exact hexR j.val j.isLt hm
    have hjS : j.val ∉ exS := by
      intro hm
      apply hnot
      rw [← hj]
      exact hexS j.val j.isLt hm
    have rj := hr j.val j.isLt hjR
    have sj := hs j.val j.isLt hjS
    simp only [innerKeep_index] at qj
    rw [innerKeep_index, innerKeep_index] at rj
    rw [innerKeep_index, innerKeep_index] at sj
    simp only [innerFull_index]
    rw [mixed_left_index A Y (innerIndices[j.val]), mixed_right_index B X (innerIndices[j.val])] at qj
    simp only [Expression.eval] at qj
    rw [qj, rj, sj]
    ring_nf
    simp only [show (2 : K) = 0 by decide, zero_mul, mul_zero, zero_add, add_zero]
  simpa only [hj] using hkeep

theorem tileResult_mask_of_recon (env : Environment K)
    (A B X Y : Word 16) (q r s : Word 47) (mask : Vector Bool 16)
    (dropped : List Nat)
    (hgood : ∀ t (ht : t < 47), t ∉ dropped →
      q[t].eval env + r[t].eval env + s[t].eval env =
        (r47Left A)[t].eval env * (r47Right X)[t].eval env +
        (r47Left B)[t].eval env * (r47Right Y)[t].eval env)
    (hmaskzero : ∀ i j : Fin 4, mask[tileIndex i j] = true → tileRhsAt env A B X Y i j = 0)
    (hdisj : ∀ k (hk : k < 16), mask[k] = false → ∀ t, t ∈ usedIndices k → t ∉ dropped) :
    tileResult env A B X Y (maskWord16 mask (r47Out q r s)) := by
  rw [tileResult_pointwise]
  intro i j
  let k : Fin 16 := tileIndex i j
  change (maskWord16 mask (r47Out q r s))[k.val].eval env = tileRhsAt env A B X Y i j
  by_cases hm : mask[k.val] = true
  · have hz := hmaskzero i j hm
    have hout : (maskWord16 mask (r47Out q r s))[k.val] = (0 : Wire) := by
      simp [maskWord16, hm]
    rw [hout]
    simp only [Expression.eval, hz]
  · have hkf : mask[k.val] = false := Bool.eq_false_iff.mpr hm
    have hout : (maskWord16 mask (r47Out q r s))[k.val] = (r47Out q r s)[k.val] := by
      simp [maskWord16, hkf]
    rw [hout]
    have hqk : ∀ t (ht : t < 47), t ∈ usedIndices k.val →
        q[t].eval env + r[t].eval env + s[t].eval env =
          (r47Left A)[t].eval env * (r47Right X)[t].eval env +
          (r47Left B)[t].eval env * (r47Right Y)[t].eval env := by
      intro t ht hmem
      exact hgood t ht (hdisj k.val k.isLt hkf t hmem)
    have hb := maskedBridge env A B X Y q r s k hqk
    have hk4 : (⟨k.val / 4, by omega⟩ : Fin 4) = i := by
      ext; simp [k, tileIndex]; omega
    have hkmod : (⟨k.val % 4, by omega⟩ : Fin 4) = j := by
      ext; simp [k, tileIndex]
    simpa only [hk4, hkmod] using hb

theorem scheduledTileMask_sound (env : Environment K) {n : Nat}
    (sel : Vector (Fin 47) n) (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (mask : Vector Bool 16) (dropped : List Nat)
    (A B X Y : Word 16) (r s : Word 39)
    (exR exS : List Nat)
    (hr : sparseReqRelExcl env (A, B) r exR)
    (hs : sparseTabRelExcl env (X, Y) s exS)
    (hexR : ∀ k (hk : k < 39), k ∈ exR → (innerIndices[k]).val ∈ dropped)
    (hexS : ∀ k (hk : k < 39), k ∈ exS → (innerIndices[k]).val ∈ dropped)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env = 0)
    (hrec : ∀ j : Fin 47, j.val ∉ dropped →
      tileReconValue sel rec useR (sparseLeft A Y) (sparseRight B X) (innerFull r) (innerFull s) env j =
        (sparseLeft A Y)[j.val].eval env * (sparseRight B X)[j.val].eval env)
    (hmaskzero : ∀ i j : Fin 4, mask[tileIndex i j] = true → tileRhsAt env A B X Y i j = 0)
    (hdisj : ∀ k (hk : k < 16), mask[k] = false → ∀ t, t ∈ usedIndices k → t ∉ dropped) :
    soundJudge env (scheduledTileMask sel rec useR mask A B X Y r s) (tileResult env A B X Y) := by
  unfold scheduledTileMask
  apply soundJudge.bind (colAnd_sound env _ _)
  intro q hq
  apply soundJudge.pure
  have hqfull : ∀ t (ht : t < 47), t ∉ dropped →
      (tileReconstruct q (innerFull r) (innerFull s) rec useR)[t].eval env =
        (sparseLeft A Y)[t].eval env * (sparseRight B X)[t].eval env := by
    intro t ht hnot
    rw [← tileReconValue_eq_reconstruct env sel rec useR (sparseLeft A Y) (sparseRight B X)
      q (innerFull r) (innerFull s) hq ⟨t, ht⟩]
    exact hrec ⟨t, ht⟩ hnot
  apply tileResult_mask_of_recon env A B X Y
    (tileReconstruct q (innerFull r) (innerFull s) rec useR) (innerFull r) (innerFull s) mask dropped
  · intro t ht hnot
    have hqi := hqfull t ht hnot
    exact sparse_projection_at env A B X Y
      (tileReconstruct q (innerFull r) (innerFull s) rec useR) r s t ht dropped exR exS hnot hexR hexS hqi hr hs hB hY
  · exact hmaskzero
  · exact hdisj

theorem scheduledTileMask_complete (env : ProverEnvironment K) {n : Nat}
    (sel : Vector (Fin 47) n) (rec : Vector (Option (Fin n)) 47) (useR : Vector Bool 47)
    (mask : Vector Bool 16) (dropped : List Nat)
    (A B X Y : Word 16) (r s : Word 39)
    (exR exS : List Nat)
    (hr : sparseReqRelExcl env.toEnvironment (A, B) r exR)
    (hs : sparseTabRelExcl env.toEnvironment (X, Y) s exS)
    (hexR : ∀ k (hk : k < 39), k ∈ exR → (innerIndices[k]).val ∈ dropped)
    (hexS : ∀ k (hk : k < 39), k ∈ exS → (innerIndices[k]).val ∈ dropped)
    (hB : ∀ i (hi : i < 16), i % 4 = 3 → B[i].eval env.toEnvironment = 0)
    (hY : ∀ i (hi : i < 16), 12 ≤ i → Y[i].eval env.toEnvironment = 0)
    (hrec : ∀ j : Fin 47, j.val ∉ dropped →
      tileReconValue sel rec useR (sparseLeft A Y) (sparseRight B X) (innerFull r) (innerFull s) env.toEnvironment j =
        (sparseLeft A Y)[j.val].eval env.toEnvironment * (sparseRight B X)[j.val].eval env.toEnvironment)
    (hmaskzero : ∀ i j : Fin 4, mask[tileIndex i j] = true → tileRhsAt env.toEnvironment A B X Y i j = 0)
    (hdisj : ∀ k (hk : k < 16), mask[k] = false → ∀ t, t ∈ usedIndices k → t ∉ dropped) :
    completeJudge env (scheduledTileMask sel rec useR mask A B X Y r s) (tileResult env.toEnvironment A B X Y) := by
  unfold scheduledTileMask
  apply completeJudge.bind (colAnd_complete env _ _)
  intro q hq
  apply completeJudge.pure
  have hqfull : ∀ t (ht : t < 47), t ∉ dropped →
      (tileReconstruct q (innerFull r) (innerFull s) rec useR)[t].eval env.toEnvironment =
        (sparseLeft A Y)[t].eval env.toEnvironment * (sparseRight B X)[t].eval env.toEnvironment := by
    intro t ht hnot
    rw [← tileReconValue_eq_reconstruct env.toEnvironment sel rec useR (sparseLeft A Y) (sparseRight B X)
      q (innerFull r) (innerFull s) hq ⟨t, ht⟩]
    exact hrec ⟨t, ht⟩ hnot
  apply tileResult_mask_of_recon env.toEnvironment A B X Y
    (tileReconstruct q (innerFull r) (innerFull s) rec useR) (innerFull r) (innerFull s) mask dropped
  · intro t ht hnot
    have hqi := hqfull t ht hnot
    exact sparse_projection_at env.toEnvironment A B X Y
      (tileReconstruct q (innerFull r) (innerFull s) rec useR) r s t ht dropped exR exS hnot hexR hexS hqi hr hs hB hY
  · exact hmaskzero
  · exact hdisj

end GF2BatchTileTree
