import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.Triple
namespace Solution.BabyJubJubScalarMulGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod

/-!
The three remaining Fermat factors divide 2^96-1. Preserve the two-unit
bias through intermediate Mersenne folds of widths 48, 24 and 32.
-/
private theorem last_fold (e : Environment K) {w : ℕ} (s : Word (2*w) × Wire) (z : ℤ)
    (hz : (wordVal e s.1 : ℤ) + (s.2.eval e).val ≡ z + 2 [ZMOD (modVal .mers (2*w) : ℤ)])
    (f : Word w × Wire)
    (hf : wordVal e (sliceWord 0 w s.1) + wordVal e (notWord (sliceWord w w s.1)) + (s.2.eval e).val =
      wordVal e f.1 + 2^w * (f.2.eval e).val) :
    (wordVal e (f.1.push f.2) : ℤ) ≡ z [ZMOD (modVal .ferm w : ℤ)] := by
  have hs := wordVal_split2w e s.1
  have hd : (modVal .mers (2*w) : ℤ) = (modVal .mers w : ℤ) * (modVal .ferm w : ℤ) := by
    simp only [modVal, Nat.cast_sub (Nat.one_le_pow (2*w) 2 (by decide)),
      Nat.cast_sub (Nat.one_le_pow w 2 (by decide))]
    push_cast
    rw [show 2*w = w+w by omega, pow_add]
    ring
  have hn := wordVal_notWord e (sliceWord w w s.1)
  have hf' := hz.of_dvd (show (modVal .ferm w : ℤ) ∣ _ from ⟨_, hd.trans (mul_comm _ _)⟩)
  have hsub := hf'.sub (Int.ModEq.refl 2)
  rw [add_sub_cancel_right] at hsub
  refine Int.ModEq.trans ?_ hsub
  rw [Int.modEq_iff_dvd, wordVal_push]
  refine ⟨(wordVal e (sliceWord w w s.1) : ℤ) - 1, ?_⟩
  simp only [modVal]
  zify at hf hs hn
  push_cast
  linear_combination hs + hf - hn

private theorem step48 (e : Environment K) (s : Word 96 × Wire) (z : ℤ)
    (hp : 0 < wordVal e s.1 + (s.2.eval e).val)
    (hz : (wordVal e s.1 : ℤ) + (s.2.eval e).val ≡ z + 2 [ZMOD (modVal .mers 96 : ℤ)])
    (m : Word 48 × Wire)
    (hm : wordVal e (sliceWord 0 48 s.1) + wordVal e (sliceWord 48 48 s.1) + (s.2.eval e).val =
      wordVal e m.1 + 2^48 * (m.2.eval e).val) :
    0 < wordVal e m.1 + (m.2.eval e).val ∧
    (wordVal e m.1 : ℤ) + (m.2.eval e).val ≡ z + 2 [ZMOD (modVal .mers 48 : ℤ)] := by
  have hs := wordVal_split2w e (w:=48) s.1
  constructor
  · norm_num at hm hs
    omega
  refine Int.ModEq.trans ?_ (hz.of_dvd (show (modVal .mers 48 : ℤ) ∣ _ by decide))
  rw [Int.modEq_iff_dvd]
  refine ⟨(wordVal e (sliceWord 48 48 s.1) : ℤ) + (m.2.eval e).val, ?_⟩
  zify at hm hs
  rw [show (modVal .mers 48 : ℤ) = 281474976710655 by decide]
  push_cast
  omega

private theorem step32 (e : Environment K) (s : Word 96 × Wire) (z : ℤ)
    (hz : (wordVal e s.1 : ℤ) + (s.2.eval e).val ≡ z + 2 [ZMOD (modVal .mers 96 : ℤ)])
    (r m : Word 32 × Wire)
    (hr : wordVal e (sliceWord 0 32 s.1) + wordVal e (sliceWord 32 32 s.1) + (s.2.eval e).val =
      wordVal e r.1 + 2^32 * (r.2.eval e).val)
    (hm : wordVal e r.1 + wordVal e (sliceWord 64 32 s.1) + (r.2.eval e).val =
      wordVal e m.1 + 2^32 * (m.2.eval e).val) :
    (wordVal e m.1 : ℤ) + (m.2.eval e).val ≡ z + 2 [ZMOD (modVal .mers 32 : ℤ)] := by
  have hd : (sliceWord 0 32 s.1 ++ sliceWord 32 32 s.1) ++ sliceWord 64 32 s.1 = s.1 := by
    ext i hi
    by_cases h : i < 64
    · rw [Vector.getElem_append_left h]
      by_cases h' : i < 32
      · rw [Vector.getElem_append_left h']; simp [sliceWord, hi]
      · rw [Vector.getElem_append_right (by omega) (by omega)]
        simp [sliceWord, Nat.add_sub_of_le (show 32 ≤ i by omega), hi]
    · rw [Vector.getElem_append_right (by omega) (by omega)]
      simp [sliceWord, Nat.add_sub_of_le (show 32+32 ≤ i by omega), hi]
  have hs := congrArg (wordVal e) hd
  rw [wordVal_append, wordVal_append] at hs
  refine Int.ModEq.trans ?_ (hz.of_dvd (show (modVal .mers 32 : ℤ) ∣ _ by decide))
  rw [Int.modEq_iff_dvd]
  refine ⟨(wordVal e (sliceWord 32 32 s.1) : ℤ) + (2^32+1)*wordVal e (sliceWord 64 32 s.1) +
    (r.2.eval e).val + (m.2.eval e).val, ?_⟩
  zify at hm hr hs
  rw [show (modVal .mers 32 : ℤ) = 4294967295 by decide]
  push_cast
  omega

def fermTree {N : ℕ} (y : Word N) : Circuit K (Word 17 × Word 25 × Word 13) := do
  let (s, c) ← wallaceMod .mers (splitChunks 96 y)
  let (a, i) ← rippleAddCin s c 1
  let (b, j) ← rippleAddCin (sliceWord 0 48 a) (sliceWord 48 48 a) i
  let (m, k) ← rippleAddCin (sliceWord 0 24 b) (sliceWord 24 24 b) j
  let (f, p) ← rippleAddCin (sliceWord 0 24 b) (notWord (sliceWord 24 24 b)) j
  let (g, q) ← rippleAddCin (sliceWord 0 12 m) (notWord (sliceWord 12 12 m)) k
  let (u, t) ← rippleAddCin (sliceWord 0 32 a) (sliceWord 32 32 a) i
  let (v, r) ← rippleAddCin u (sliceWord 64 32 a) t
  let (h, l) ← rippleAddCin (sliceWord 0 16 v) (notWord (sliceWord 16 16 v)) r
  return (h.push l, f.push p, g.push q)

def fermTreeElab (N : ℕ) : ℕ := (numChunks N 96 - 2) * 96 + 284

def fermTreeCost (N : ℕ) : Count := ⟨fermTreeElab N, fermTreeElab N⟩

theorem fermTree_cost {N : ℕ} (y : Word N) :
    CostIs (fermTree y) (fermTreeCost N) := by
  unfold fermTree
  refine costIs_eq
    (CostIs.bind (wallaceMod_cost .mers _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _) ?_
  simp only [splitChunks_length, fermTreeElab, fermTreeCost, HAdd.hAdd, Add.add, Count.add, Count.zero]

theorem fermTree_elab {N : ℕ} (y : Word N) :
    ElabSpec (fermTree y) (fermTreeElab N) := by
  unfold fermTree
  refine ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .mers _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _) ?_
  simp only [splitChunks_length, fermTreeElab]

theorem fermTree_sound (e : Environment K) {N : ℕ} (y : Word N)
    (z : ℤ) (hy : (wordVal e y : ℤ) ≡ z + 1 [ZMOD (modVal .mers 96 : ℤ)]) :
    soundJudge e (fermTree y) (fun r =>
      (wordVal e r.1 : ℤ) ≡ z [ZMOD (modVal .ferm 16 : ℤ)] ∧
      (wordVal e r.2.1 : ℤ) ≡ z [ZMOD (modVal .ferm 24 : ℤ)] ∧
      (wordVal e r.2.2 : ℤ) ≡ z [ZMOD (modVal .ferm 12 : ℤ)]) := by
  unfold fermTree
  refine soundJudge.bind (wallaceMod_sound .mers e (by decide) _) fun s hs =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun a ha =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun b hb =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun m hm =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun f hf =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun g hg =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun u hu =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun v hv =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun h hh =>
    soundJudge.pure _ ?_
  have p := root_val e (by decide) y z hy s a hs ha
  have q := step48 e a z p.1 p.2 b hb
  have t := fork_val e (w:=24) b z q.1 q.2 m f hm hf
  have r := step32 e a z p.2 u v hu hv
  exact ⟨last_fold e (w:=16) v z r h hh, t.2.2, last_fold e (w:=12) m z t.2.1 g hg⟩

theorem fermTree_complete (e : ProverEnvironment K) {N : ℕ} (y : Word N)
    (z : ℤ) (hy : (wordVal e.toEnvironment y : ℤ) ≡ z + 1 [ZMOD (modVal .mers 96 : ℤ)]) :
    completeJudge e (fermTree y) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ z [ZMOD (modVal .ferm 16 : ℤ)] ∧
      (wordVal e.toEnvironment r.2.1 : ℤ) ≡ z [ZMOD (modVal .ferm 24 : ℤ)] ∧
      (wordVal e.toEnvironment r.2.2 : ℤ) ≡ z [ZMOD (modVal .ferm 12 : ℤ)]) := by
  unfold fermTree
  refine completeJudge.bind (wallaceMod_complete .mers e (by decide) _) fun s hs =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun a ha =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun b hb =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun m hm =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun f hf =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun g hg =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun u hu =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun v hv =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun h hh =>
    completeJudge.pure _ ?_
  have p := root_val e.toEnvironment (by decide) y z hy s a hs ha
  have q := step48 e.toEnvironment a z p.1 p.2 b hb
  have t := fork_val e.toEnvironment (w:=24) b z q.1 q.2 m f hm hf
  have r := step32 e.toEnvironment a z p.2 u v hu hv
  exact ⟨last_fold e.toEnvironment (w:=16) v z r h hh, t.2.2, last_fold e.toEnvironment (w:=12) m z t.2.1 g hg⟩


private theorem push_aff {w : ℕ} {r : Word w × Wire} (h : GF2Core.AffineW r.1 ∧ Affine r.2) :
    GF2Core.AffineW (r.1.push r.2) := by
  intro i hi
  rw [Vector.getElem_push]; split_ifs with hl
  · exact h.1 i hl
  · exact h.2

private theorem push_read {n k w : ℕ} {r : Word w × Wire} (h : ReadsW n r.1 ∧ Reads n r.2)
    (hn : n ≤ k) : ReadsW k (r.1.push r.2) := by
  intro i hi
  rw [Vector.getElem_push]; split_ifs with hl
  · exact (h.1 i hl).mono hn
  · exact h.2.mono hn

theorem fermTree_checked {aff : Prop} {N : ℕ} {y : Word N} (hy : aff → GF2Core.AffineW y) :
    Checked aff (fermTree y) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2.1 ∧
      GF2Core.AffineW r.2.2) := by
  unfold fermTree
  refine Checked.bind (wallaceMod_checked .mers _ fun h => affine_splitChunks _ (hy h)) fun s hs =>
    Checked.bind (rippleAddCin_checked _ _ 1 (fun h => (hs h).1)
      (fun h => (hs h).2) (fun _ => affine_const 1)) fun a ha =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (ha h).1)
      (fun h => affine_sliceWord _ _ (ha h).1) (fun h => (ha h).2)) fun b hb =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (hb h).1)
      (fun h => affine_sliceWord _ _ (hb h).1) (fun h => (hb h).2)) fun m hm =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (hb h).1)
      (fun h => affine_notWord (affine_sliceWord _ _ (hb h).1)) (fun h => (hb h).2)) fun f hf =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (hm h).1)
      (fun h => affine_notWord (affine_sliceWord _ _ (hm h).1)) (fun h => (hm h).2)) fun g hg =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (ha h).1)
      (fun h => affine_sliceWord _ _ (ha h).1) (fun h => (ha h).2)) fun u hu =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => (hu h).1)
      (fun h => affine_sliceWord _ _ (ha h).1) (fun h => (hu h).2)) fun v hv =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (hv h).1)
      (fun h => affine_notWord (affine_sliceWord _ _ (hv h).1)) (fun h => (hv h).2)) fun l hl =>
    Checked.pure _ fun h => ⟨push_aff (hl h), push_aff (hf h), push_aff (hg h)⟩

theorem fermTree_safe {n N : ℕ} {y : Word N} (hy : ReadsW n y) :
    Safe n (fermTree y) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2.1 ∧ ReadsW m r.2.2) := by
  unfold fermTree
  refine Safe.bind (wallaceMod_safe .mers _ (reads_splitChunks _ hy)) fun _ _ s hs =>
    Safe.bind (rippleAddCin_safe _ _ 1 hs.1 hs.2 (Reads.const _ 1)) fun _ _ a ha =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ ha.1)
      (reads_sliceWord _ _ ha.1) ha.2) fun _ h3 b hb =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ hb.1)
      (reads_sliceWord _ _ hb.1) hb.2) fun _ h4 m hm =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ (hb.1.mono h4))
      (reads_notWord (reads_sliceWord _ _ (hb.1.mono h4))) (hb.2.mono h4)) fun _ h5 f hf =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ (hm.1.mono h5))
      (reads_notWord (reads_sliceWord _ _ (hm.1.mono h5))) (hm.2.mono h5)) fun _ h6 g hg =>
    let ha' := ((h3.trans h4).trans h5).trans h6
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ (ha.1.mono ha'))
      (reads_sliceWord _ _ (ha.1.mono ha')) (ha.2.mono ha')) fun _ h7 u hu =>
    Safe.bind (rippleAddCin_safe _ _ _ hu.1
      (reads_sliceWord _ _ (ha.1.mono (ha'.trans h7))) hu.2) fun _ h8 v hv =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ hv.1)
      (reads_notWord (reads_sliceWord _ _ hv.1)) hv.2) fun _ h9 l hl =>
    Safe.pure _ fun _ h10 =>
      let h' := h7.trans (h8.trans (h9.trans h10))
      ⟨push_read hl h10, push_read hf (h6.trans h'), push_read hg h'⟩

end Solution.BabyJubJubScalarMulGF2.GF2RnsOps
