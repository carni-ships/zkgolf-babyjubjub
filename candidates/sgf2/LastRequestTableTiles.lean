import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.LastRequestMaskDisj
import Solution.BabyJubJubScalarMulGF2.LastRequestMaskZero
import Solution.BabyJubJubScalarMulGF2.LastRequestMaskedTile
import Solution.BabyJubJubScalarMulGF2.LastRequestTileSchedules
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
import Solution.BabyJubJubScalarMulGF2.SparseTileMetadata

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def tableTile (final : Bool) (i : Nat) (u x : SparsePair) (r s : Word 39) : Circuit K (Word 16) :=
  if final then
    if i = 137 then scheduledTileMask f137Sel f137Rec f137UseR f137Mask u.1 u.2 x.1 x.2 r s
    else if i = 274 then scheduledTileMask f274Sel f274Rec f274UseR f274Mask u.1 u.2 x.1 x.2 r s
    else if i = 283 then scheduledTileMask f283Sel f283Rec f283UseR f283Mask u.1 u.2 x.1 x.2 r s
    else scheduledTileMask ordFinalSel ordFinalRec ordFinalUseR ordFinalMask u.1 u.2 x.1 x.2 r s
  else
    if i = 137 then scheduledTileMask nf137Sel nf137Rec nf137UseR nf137Mask u.1 u.2 x.1 x.2 r s
    else if i = 274 then scheduledTileMask nf274Sel nf274Rec nf274UseR nf274Mask u.1 u.2 x.1 x.2 r s
    else if i = 283 then scheduledTileMask nf283Sel nf283Rec nf283UseR nf283Mask u.1 u.2 x.1 x.2 r s
    else sparsePairTile u.1 u.2 x.1 x.2 r s

def tableTileCount (final : Bool) (i : Nat) : Count :=
  if final then
    if i = 137 then ⟨36,36⟩ else if i = 274 then ⟨40,40⟩ else if i = 283 then ⟨33,33⟩ else ⟨43,43⟩
  else
    if i = 137 then ⟨43,43⟩ else if i = 274 then ⟨43,43⟩ else if i = 283 then ⟨38,38⟩ else ⟨47,47⟩

def tableTileNat (final : Bool) (i : Nat) : Nat :=
  if final then
    if i = 137 then 36 else if i = 274 then 40 else if i = 283 then 33 else 43
  else
    if i = 137 then 43 else if i = 274 then 43 else if i = 283 then 38 else 47

theorem tableTile_cost (final : Bool) (i : Nat) (u x : SparsePair) (r s : Word 39) :
    CostIs (tableTile final i u x r s) (tableTileCount final i) := by
  unfold tableTile tableTileCount
  cases final
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h137 : i = 137
    · subst i; simp; exact scheduledTileMask_cost nf137Sel nf137Rec nf137UseR nf137Mask u.1 u.2 x.1 x.2 r s
    · by_cases h274 : i = 274
      · subst i; simp; exact scheduledTileMask_cost nf274Sel nf274Rec nf274UseR nf274Mask u.1 u.2 x.1 x.2 r s
      · by_cases h283 : i = 283
        · subst i; simp; exact scheduledTileMask_cost nf283Sel nf283Rec nf283UseR nf283Mask u.1 u.2 x.1 x.2 r s
        · simp [h137, h274, h283]; exact sparsePairTile_cost u.1 u.2 x.1 x.2 r s
  · simp only [↓reduceIte]
    by_cases h137 : i = 137
    · subst i; simp; exact scheduledTileMask_cost f137Sel f137Rec f137UseR f137Mask u.1 u.2 x.1 x.2 r s
    · by_cases h274 : i = 274
      · subst i; simp; exact scheduledTileMask_cost f274Sel f274Rec f274UseR f274Mask u.1 u.2 x.1 x.2 r s
      · by_cases h283 : i = 283
        · subst i; simp; exact scheduledTileMask_cost f283Sel f283Rec f283UseR f283Mask u.1 u.2 x.1 x.2 r s
        · simp [h137, h274, h283]; exact scheduledTileMask_cost ordFinalSel ordFinalRec ordFinalUseR ordFinalMask u.1 u.2 x.1 x.2 r s

theorem tableTile_elab (final : Bool) (i : Nat) (u x : SparsePair) (r s : Word 39) :
    ElabSpec (tableTile final i u x r s) (tableTileNat final i) := by
  unfold tableTile tableTileNat
  cases final
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h137 : i = 137
    · subst i; simp; exact scheduledTileMask_elab nf137Sel nf137Rec nf137UseR nf137Mask u.1 u.2 x.1 x.2 r s
    · by_cases h274 : i = 274
      · subst i; simp; exact scheduledTileMask_elab nf274Sel nf274Rec nf274UseR nf274Mask u.1 u.2 x.1 x.2 r s
      · by_cases h283 : i = 283
        · subst i; simp; exact scheduledTileMask_elab nf283Sel nf283Rec nf283UseR nf283Mask u.1 u.2 x.1 x.2 r s
        · simp [h137, h274, h283]; exact sparsePairTile_elab u.1 u.2 x.1 x.2 r s
  · simp only [↓reduceIte]
    by_cases h137 : i = 137
    · subst i; simp; exact scheduledTileMask_elab f137Sel f137Rec f137UseR f137Mask u.1 u.2 x.1 x.2 r s
    · by_cases h274 : i = 274
      · subst i; simp; exact scheduledTileMask_elab f274Sel f274Rec f274UseR f274Mask u.1 u.2 x.1 x.2 r s
      · by_cases h283 : i = 283
        · subst i; simp; exact scheduledTileMask_elab f283Sel f283Rec f283UseR f283Mask u.1 u.2 x.1 x.2 r s
        · simp [h137, h274, h283]; exact scheduledTileMask_elab ordFinalSel ordFinalRec ordFinalUseR ordFinalMask u.1 u.2 x.1 x.2 r s

theorem tableTile_checked {aff : Prop} (final : Bool) (i : Nat)
    (u x : SparsePair) (r s : Word 39)
    (hA : aff → WordQ Affine u.1) (hB : aff → WordQ Affine u.2)
    (hX : aff → WordQ Affine x.1) (hY : aff → WordQ Affine x.2)
    (hr : aff → WordQ Affine r) (hs : aff → WordQ Affine s) :
    Checked aff (tableTile final i u x r s) GF2Core.AffineW := by
  unfold tableTile
  cases final
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h137 : i = 137
    · subst i; simp; exact scheduledTileMask_checked nf137Sel nf137Rec nf137UseR nf137Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
    · by_cases h274 : i = 274
      · subst i; simp; exact scheduledTileMask_checked nf274Sel nf274Rec nf274UseR nf274Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
      · by_cases h283 : i = 283
        · subst i; simp; exact scheduledTileMask_checked nf283Sel nf283Rec nf283UseR nf283Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
        · simp [h137, h274, h283]; exact sparsePairTile_checked u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
  · simp only [↓reduceIte]
    by_cases h137 : i = 137
    · subst i; simp; exact scheduledTileMask_checked f137Sel f137Rec f137UseR f137Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
    · by_cases h274 : i = 274
      · subst i; simp; exact scheduledTileMask_checked f274Sel f274Rec f274UseR f274Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
      · by_cases h283 : i = 283
        · subst i; simp; exact scheduledTileMask_checked f283Sel f283Rec f283UseR f283Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
        · simp [h137, h274, h283]; exact scheduledTileMask_checked ordFinalSel ordFinalRec ordFinalUseR ordFinalMask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs

theorem tableTile_safe {k : Nat} (final : Bool) (i : Nat)
    (u x : SparsePair) (r s : Word 39)
    (hA : WordQ (Reads k) u.1) (hB : WordQ (Reads k) u.2)
    (hX : WordQ (Reads k) x.1) (hY : WordQ (Reads k) x.2)
    (hr : WordQ (Reads k) r) (hs : WordQ (Reads k) s) :
    Safe k (tableTile final i u x r s) (fun m w => ReadsW m w) := by
  unfold tableTile
  cases final
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h137 : i = 137
    · subst i; simp; exact scheduledTileMask_safe nf137Sel nf137Rec nf137UseR nf137Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
    · by_cases h274 : i = 274
      · subst i; simp; exact scheduledTileMask_safe nf274Sel nf274Rec nf274UseR nf274Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
      · by_cases h283 : i = 283
        · subst i; simp; exact scheduledTileMask_safe nf283Sel nf283Rec nf283UseR nf283Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
        · simp [h137, h274, h283]; exact sparsePairTile_safe u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
  · simp only [↓reduceIte]
    by_cases h137 : i = 137
    · subst i; simp; exact scheduledTileMask_safe f137Sel f137Rec f137UseR f137Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
    · by_cases h274 : i = 274
      · subst i; simp; exact scheduledTileMask_safe f274Sel f274Rec f274UseR f274Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
      · by_cases h283 : i = 283
        · subst i; simp; exact scheduledTileMask_safe f283Sel f283Rec f283UseR f283Mask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs
        · simp [h137, h274, h283]; exact scheduledTileMask_safe ordFinalSel ordFinalRec ordFinalUseR ordFinalMask u.1 u.2 x.1 x.2 r s hA hB hX hY hr hs

theorem hex_req15 (D : List Nat) (h37 : 37 ∈ D) :
    ∀ k (hk : k < 39), k ∈ req15Excl → (innerIndices[k]).val ∈ D := by
  intro k hk hmem
  have hk30 : k = 30 := by simpa [req15Excl] using hmem
  subst k
  simpa [innerIndices] using h37

theorem hex_tab137 (D : List Nat) (h36 : 36 ∈ D) :
    ∀ k (hk : k < 39), k ∈ table137Excl → (innerIndices[k]).val ∈ D := by
  intro k hk hmem
  have hk29 : k = 29 := by simpa [table137Excl] using hmem
  subst k
  simpa [innerIndices] using h36

theorem hex_tab274 (D : List Nat) (h37 : 37 ∈ D) :
    ∀ k (hk : k < 39), k ∈ table274Excl → (innerIndices[k]).val ∈ D := by
  intro k hk hmem
  have hk30 : k = 30 := by simpa [table274Excl] using hmem
  subst k
  simpa [innerIndices] using h37

theorem hex_nil (D : List Nat) :
    ∀ k (hk : k < 39), k ∈ [] → (innerIndices[k]).val ∈ D := by
  intro k hk hmem
  cases hmem

theorem tableTile_sound_final (env : Environment K) (i : Nat)
    (u x : SparsePair) (r s : Word 39)
    (hr : sparseReqRelExcl env u r (reqCorrExcl 15))
    (hs : sparseTabRelExcl env x s (tableCorrExcl i))
    (hB3 : ∀ k (hk : k < 16), k % 4 = 3 → u.2[k].eval env = 0)
    (hY : ∀ k (hk : k < 16), 12 ≤ k → x.2[k].eval env = 0)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → u.1[k].eval env = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → u.2[k].eval env = 0)
    (h137x : i = 137 → ∀ k (hk : k < 16), k % 4 = 1 → x.1[k].eval env = 0)
    (h137y : i = 137 → ∀ k (hk : k < 16), k % 4 = 1 → x.2[k].eval env = 0)
    (h274x : i = 274 → ∀ k (hk : k < 16), k % 4 = 3 → x.1[k].eval env = 0)
    (h274y : i = 274 → ∀ k (hk : k < 16), k % 4 = 3 → x.2[k].eval env = 0)
    (h283x : i = 283 → ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → x.1[k].eval env = 0)
    (h283y : i = 283 → ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → x.2[k].eval env = 0) :
    soundJudge env (tableTile true i u x r s) (tileResult env u.1 u.2 x.1 x.2) := by
  unfold tableTile
  simp only [↓reduceIte]
  by_cases h137 : i = 137
  · subst i; simp only [↓reduceIte]
    have hr' : sparseReqRelExcl env u r req15Excl := by simpa [reqCorrExcl, req15Excl] using hr
    have hs' : sparseTabRelExcl env x s table137Excl := by simpa [tableCorrExcl, table137Excl] using hs
    exact scheduledTileMask_sound env f137Sel f137Rec f137UseR f137Mask f137Dropped u.1 u.2 x.1 x.2 r s
      req15Excl table137Excl hr' hs'
      (hex_req15 f137Dropped (by decide)) (hex_tab137 f137Dropped (by decide))
      hB3 hY
      (f137_recon env u.1 u.2 x.1 x.2 r s req15Excl table137Excl hr' hs'
        hA hB hB3 hY (h137x rfl) (h137y rfl)
        (by decide) (by decide) (by decide) (by decide))
      (f137_maskzero env u.1 u.2 x.1 x.2 hA hB (h137x rfl) (h137y rfl))
      (f137_hdisj)
  · by_cases h274 : i = 274
    · subst i; simp only [h137, ↓reduceIte]
      have hr' : sparseReqRelExcl env u r req15Excl := by simpa [reqCorrExcl, req15Excl] using hr
      have hs' : sparseTabRelExcl env x s table274Excl := by simpa [tableCorrExcl, table274Excl] using hs
      exact scheduledTileMask_sound env f274Sel f274Rec f274UseR f274Mask f274Dropped u.1 u.2 x.1 x.2 r s
        req15Excl table274Excl hr' hs'
        (hex_req15 f274Dropped (by decide)) (hex_tab274 f274Dropped (by decide))
        hB3 hY
        (f274_recon env u.1 u.2 x.1 x.2 r s req15Excl table274Excl hr' hs'
          hA hB (h274x rfl) (h274y rfl)
          (by decide) (by decide) (by decide) (by decide))
        (f274_maskzero env u.1 u.2 x.1 x.2 hA hB (h274x rfl) (h274y rfl))
        (f274_hdisj)
    · by_cases h283 : i = 283
      · subst i; simp only [h137, h274, ↓reduceIte]
        have hr' : sparseReqRelExcl env u r req15Excl := by simpa [reqCorrExcl, req15Excl] using hr
        have hs' : sparseTabRelExcl env x s [] := by simpa [tableCorrExcl] using hs
        exact scheduledTileMask_sound env f283Sel f283Rec f283UseR f283Mask f283Dropped u.1 u.2 x.1 x.2 r s
          req15Excl [] hr' hs'
          (hex_req15 f283Dropped (by decide)) (hex_nil f283Dropped)
          hB3 hY
          (f283_recon env u.1 u.2 x.1 x.2 r s req15Excl [] hr' hs'
            hA hB hB3 hY (h283x rfl) (h283y rfl)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (f283_maskzero env u.1 u.2 x.1 x.2 hA hB (h283x rfl) (h283y rfl))
          (f283_hdisj)
      · simp only [h137, h274, h283, ↓reduceIte]
        have hr' : sparseReqRelExcl env u r req15Excl := by simpa [reqCorrExcl, req15Excl] using hr
        have hs' : sparseTabRelExcl env x s [] := by simpa [tableCorrExcl, h137, h274] using hs
        exact scheduledTileMask_sound env ordFinalSel ordFinalRec ordFinalUseR ordFinalMask ordFinalDropped u.1 u.2 x.1 x.2 r s
          req15Excl [] hr' hs'
          (hex_req15 ordFinalDropped (by decide)) (hex_nil ordFinalDropped)
          hB3 hY
          (ordFinal_recon env u.1 u.2 x.1 x.2 r s [] hs' hA hB (by decide) (by decide))
          (ordFinal_maskzero env u.1 u.2 x.1 x.2 hA hB)
          (ordFinal_hdisj)

theorem tableTile_sound_nonfinal (env : Environment K) (i : Nat)
    (u x : SparsePair) (r s : Word 39)
    (hr : sparseReqRel env u r)
    (hs : sparseTabRelExcl env x s (tableCorrExcl i))
    (hB3 : ∀ k (hk : k < 16), k % 4 = 3 → u.2[k].eval env = 0)
    (hY : ∀ k (hk : k < 16), 12 ≤ k → x.2[k].eval env = 0)
    (h137x : i = 137 → ∀ k (hk : k < 16), k % 4 = 1 → x.1[k].eval env = 0)
    (h137y : i = 137 → ∀ k (hk : k < 16), k % 4 = 1 → x.2[k].eval env = 0)
    (h274x : i = 274 → ∀ k (hk : k < 16), k % 4 = 3 → x.1[k].eval env = 0)
    (h274y : i = 274 → ∀ k (hk : k < 16), k % 4 = 3 → x.2[k].eval env = 0)
    (h283x : i = 283 → ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → x.1[k].eval env = 0)
    (h283y : i = 283 → ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → x.2[k].eval env = 0) :
    soundJudge env (tableTile false i u x r s) (tileResult env u.1 u.2 x.1 x.2) := by
  unfold tableTile
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h137 : i = 137
  · subst i; simp only [↓reduceIte]
    have hs' : sparseTabRelExcl env x s table137Excl := by simpa [tableCorrExcl, table137Excl] using hs
    exact scheduledTileMask_sound env nf137Sel nf137Rec nf137UseR nf137Mask nf137Dropped u.1 u.2 x.1 x.2 r s
      [] table137Excl (sparseReqRel_excl_nil hr) hs'
      (hex_nil nf137Dropped) (hex_tab137 nf137Dropped (by decide))
      hB3 hY
      (nf137_recon env u.1 u.2 x.1 x.2 r s [] (sparseReqRel_excl_nil hr)
        (h137x rfl) (h137y rfl) (by decide) (by decide))
      (nf137_maskzero env u.1 u.2 x.1 x.2 (h137x rfl) (h137y rfl))
      (nf137_hdisj)
  · by_cases h274 : i = 274
    · subst i; simp only [h137, ↓reduceIte]
      have hs' : sparseTabRelExcl env x s table274Excl := by simpa [tableCorrExcl, table274Excl] using hs
      exact scheduledTileMask_sound env nf274Sel nf274Rec nf274UseR nf274Mask nf274Dropped u.1 u.2 x.1 x.2 r s
        [] table274Excl (sparseReqRel_excl_nil hr) hs'
        (hex_nil nf274Dropped) (hex_tab274 nf274Dropped (by decide))
        hB3 hY
        (nf274_recon env u.1 u.2 x.1 x.2 r s [] (sparseReqRel_excl_nil hr)
          (h274x rfl) (h274y rfl) (by decide) (by decide))
        (nf274_maskzero env u.1 u.2 x.1 x.2 (h274x rfl) (h274y rfl))
        (nf274_hdisj)
    · by_cases h283 : i = 283
      · subst i; simp only [h137, h274, ↓reduceIte]
        have hs' : sparseTabRelExcl env x s [] := by simpa [tableCorrExcl] using hs
        exact scheduledTileMask_sound env nf283Sel nf283Rec nf283UseR nf283Mask nf283Dropped u.1 u.2 x.1 x.2 r s
          [] [] (sparseReqRel_excl_nil hr) hs'
          (hex_nil nf283Dropped) (hex_nil nf283Dropped)
          hB3 hY
          (nf283_recon env u.1 u.2 x.1 x.2 r s [] (sparseReqRel_excl_nil hr)
            (h283x rfl) (h283y rfl)
            (by decide) (by decide) (by decide) (by decide))
          (nf283_maskzero env u.1 u.2 x.1 x.2 (h283x rfl) (h283y rfl))
          (nf283_hdisj)
      · simp only [h137, h274, h283, ↓reduceIte]
        exact sparsePairTile_sound env u.1 u.2 x.1 x.2 r s hr
          (sparseTabRel_excl_nil_inv (by simpa [tableCorrExcl, h137, h274] using hs)) hB3 hY

theorem tableTile_complete_final (env : ProverEnvironment K) (i : Nat)
    (u x : SparsePair) (r s : Word 39)
    (hr : sparseReqRelExcl env.toEnvironment u r (reqCorrExcl 15))
    (hs : sparseTabRelExcl env.toEnvironment x s (tableCorrExcl i))
    (hB3 : ∀ k (hk : k < 16), k % 4 = 3 → u.2[k].eval env.toEnvironment = 0)
    (hY : ∀ k (hk : k < 16), 12 ≤ k → x.2[k].eval env.toEnvironment = 0)
    (hA : ∀ k (hk : k < 16), 12 ≤ k → u.1[k].eval env.toEnvironment = 0)
    (hB : ∀ k (hk : k < 16), 12 ≤ k → u.2[k].eval env.toEnvironment = 0)
    (h137x : i = 137 → ∀ k (hk : k < 16), k % 4 = 1 → x.1[k].eval env.toEnvironment = 0)
    (h137y : i = 137 → ∀ k (hk : k < 16), k % 4 = 1 → x.2[k].eval env.toEnvironment = 0)
    (h274x : i = 274 → ∀ k (hk : k < 16), k % 4 = 3 → x.1[k].eval env.toEnvironment = 0)
    (h274y : i = 274 → ∀ k (hk : k < 16), k % 4 = 3 → x.2[k].eval env.toEnvironment = 0)
    (h283x : i = 283 → ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → x.1[k].eval env.toEnvironment = 0)
    (h283y : i = 283 → ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → x.2[k].eval env.toEnvironment = 0) :
    completeJudge env (tableTile true i u x r s) (tileResult env.toEnvironment u.1 u.2 x.1 x.2) := by
  unfold tableTile
  simp only [↓reduceIte]
  by_cases h137 : i = 137
  · subst i; simp only [↓reduceIte]
    have hr' : sparseReqRelExcl env.toEnvironment u r req15Excl := by simpa [reqCorrExcl, req15Excl] using hr
    have hs' : sparseTabRelExcl env.toEnvironment x s table137Excl := by simpa [tableCorrExcl, table137Excl] using hs
    exact scheduledTileMask_complete env f137Sel f137Rec f137UseR f137Mask f137Dropped u.1 u.2 x.1 x.2 r s
      req15Excl table137Excl hr' hs'
      (hex_req15 f137Dropped (by decide)) (hex_tab137 f137Dropped (by decide))
      hB3 hY
      (f137_recon env.toEnvironment u.1 u.2 x.1 x.2 r s req15Excl table137Excl hr' hs'
        hA hB hB3 hY (h137x rfl) (h137y rfl)
        (by decide) (by decide) (by decide) (by decide))
      (f137_maskzero env.toEnvironment u.1 u.2 x.1 x.2 hA hB (h137x rfl) (h137y rfl))
      (f137_hdisj)
  · by_cases h274 : i = 274
    · subst i; simp only [h137, ↓reduceIte]
      have hr' : sparseReqRelExcl env.toEnvironment u r req15Excl := by simpa [reqCorrExcl, req15Excl] using hr
      have hs' : sparseTabRelExcl env.toEnvironment x s table274Excl := by simpa [tableCorrExcl, table274Excl] using hs
      exact scheduledTileMask_complete env f274Sel f274Rec f274UseR f274Mask f274Dropped u.1 u.2 x.1 x.2 r s
        req15Excl table274Excl hr' hs'
        (hex_req15 f274Dropped (by decide)) (hex_tab274 f274Dropped (by decide))
        hB3 hY
        (f274_recon env.toEnvironment u.1 u.2 x.1 x.2 r s req15Excl table274Excl hr' hs'
          hA hB (h274x rfl) (h274y rfl)
          (by decide) (by decide) (by decide) (by decide))
        (f274_maskzero env.toEnvironment u.1 u.2 x.1 x.2 hA hB (h274x rfl) (h274y rfl))
        (f274_hdisj)
    · by_cases h283 : i = 283
      · subst i; simp only [h137, h274, ↓reduceIte]
        have hr' : sparseReqRelExcl env.toEnvironment u r req15Excl := by simpa [reqCorrExcl, req15Excl] using hr
        have hs' : sparseTabRelExcl env.toEnvironment x s [] := by simpa [tableCorrExcl] using hs
        exact scheduledTileMask_complete env f283Sel f283Rec f283UseR f283Mask f283Dropped u.1 u.2 x.1 x.2 r s
          req15Excl [] hr' hs'
          (hex_req15 f283Dropped (by decide)) (hex_nil f283Dropped)
          hB3 hY
          (f283_recon env.toEnvironment u.1 u.2 x.1 x.2 r s req15Excl [] hr' hs'
            hA hB hB3 hY (h283x rfl) (h283y rfl)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (f283_maskzero env.toEnvironment u.1 u.2 x.1 x.2 hA hB (h283x rfl) (h283y rfl))
          (f283_hdisj)
      · simp only [h137, h274, h283, ↓reduceIte]
        have hr' : sparseReqRelExcl env.toEnvironment u r req15Excl := by simpa [reqCorrExcl, req15Excl] using hr
        have hs' : sparseTabRelExcl env.toEnvironment x s [] := by simpa [tableCorrExcl, h137, h274] using hs
        exact scheduledTileMask_complete env ordFinalSel ordFinalRec ordFinalUseR ordFinalMask ordFinalDropped u.1 u.2 x.1 x.2 r s
          req15Excl [] hr' hs'
          (hex_req15 ordFinalDropped (by decide)) (hex_nil ordFinalDropped)
          hB3 hY
          (ordFinal_recon env.toEnvironment u.1 u.2 x.1 x.2 r s [] hs' hA hB (by decide) (by decide))
          (ordFinal_maskzero env.toEnvironment u.1 u.2 x.1 x.2 hA hB)
          (ordFinal_hdisj)

theorem tableTile_complete_nonfinal (env : ProverEnvironment K) (i : Nat)
    (u x : SparsePair) (r s : Word 39)
    (hr : sparseReqRel env.toEnvironment u r)
    (hs : sparseTabRelExcl env.toEnvironment x s (tableCorrExcl i))
    (hB3 : ∀ k (hk : k < 16), k % 4 = 3 → u.2[k].eval env.toEnvironment = 0)
    (hY : ∀ k (hk : k < 16), 12 ≤ k → x.2[k].eval env.toEnvironment = 0)
    (h137x : i = 137 → ∀ k (hk : k < 16), k % 4 = 1 → x.1[k].eval env.toEnvironment = 0)
    (h137y : i = 137 → ∀ k (hk : k < 16), k % 4 = 1 → x.2[k].eval env.toEnvironment = 0)
    (h274x : i = 274 → ∀ k (hk : k < 16), k % 4 = 3 → x.1[k].eval env.toEnvironment = 0)
    (h274y : i = 274 → ∀ k (hk : k < 16), k % 4 = 3 → x.2[k].eval env.toEnvironment = 0)
    (h283x : i = 283 → ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → x.1[k].eval env.toEnvironment = 0)
    (h283y : i = 283 → ∀ k (hk : k < 16), (k % 4 = 2 ∨ k % 4 = 3) → x.2[k].eval env.toEnvironment = 0) :
    completeJudge env (tableTile false i u x r s) (tileResult env.toEnvironment u.1 u.2 x.1 x.2) := by
  unfold tableTile
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h137 : i = 137
  · subst i; simp only [↓reduceIte]
    have hs' : sparseTabRelExcl env.toEnvironment x s table137Excl := by simpa [tableCorrExcl, table137Excl] using hs
    exact scheduledTileMask_complete env nf137Sel nf137Rec nf137UseR nf137Mask nf137Dropped u.1 u.2 x.1 x.2 r s
      [] table137Excl (sparseReqRel_excl_nil hr) hs'
      (hex_nil nf137Dropped) (hex_tab137 nf137Dropped (by decide))
      hB3 hY
      (nf137_recon env.toEnvironment u.1 u.2 x.1 x.2 r s [] (sparseReqRel_excl_nil hr)
        (h137x rfl) (h137y rfl) (by decide) (by decide))
      (nf137_maskzero env.toEnvironment u.1 u.2 x.1 x.2 (h137x rfl) (h137y rfl))
      (nf137_hdisj)
  · by_cases h274 : i = 274
    · subst i; simp only [h137, ↓reduceIte]
      have hs' : sparseTabRelExcl env.toEnvironment x s table274Excl := by simpa [tableCorrExcl, table274Excl] using hs
      exact scheduledTileMask_complete env nf274Sel nf274Rec nf274UseR nf274Mask nf274Dropped u.1 u.2 x.1 x.2 r s
        [] table274Excl (sparseReqRel_excl_nil hr) hs'
        (hex_nil nf274Dropped) (hex_tab274 nf274Dropped (by decide))
        hB3 hY
        (nf274_recon env.toEnvironment u.1 u.2 x.1 x.2 r s [] (sparseReqRel_excl_nil hr)
          (h274x rfl) (h274y rfl) (by decide) (by decide))
        (nf274_maskzero env.toEnvironment u.1 u.2 x.1 x.2 (h274x rfl) (h274y rfl))
        (nf274_hdisj)
    · by_cases h283 : i = 283
      · subst i; simp only [h137, h274, ↓reduceIte]
        have hs' : sparseTabRelExcl env.toEnvironment x s [] := by simpa [tableCorrExcl] using hs
        exact scheduledTileMask_complete env nf283Sel nf283Rec nf283UseR nf283Mask nf283Dropped u.1 u.2 x.1 x.2 r s
          [] [] (sparseReqRel_excl_nil hr) hs'
          (hex_nil nf283Dropped) (hex_nil nf283Dropped)
          hB3 hY
          (nf283_recon env.toEnvironment u.1 u.2 x.1 x.2 r s [] (sparseReqRel_excl_nil hr)
            (h283x rfl) (h283y rfl)
            (by decide) (by decide) (by decide) (by decide))
          (nf283_maskzero env.toEnvironment u.1 u.2 x.1 x.2 (h283x rfl) (h283y rfl))
          (nf283_hdisj)
      · simp only [h137, h274, h283, ↓reduceIte]
        exact sparsePairTile_complete env u.1 u.2 x.1 x.2 r s hr
          (sparseTabRel_excl_nil_inv (by simpa [tableCorrExcl, h137, h274] using hs)) hB3 hY

end GF2BatchTileTree
