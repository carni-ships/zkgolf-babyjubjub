import Solution.BabyJubJubScalarMulFixedBaseGF2.Triple
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod

/-- The two-output version saves a separate initial correction. -/
def biasedPair {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (y : Word N) :
    Circuit K (Word w × Word (w+1)) := do
  let (s, c) ← wallaceMod .mers (splitChunks (2*w) y)
  let (a, i) ← rippleAddCin s c 1
  let l := sliceWord 0 w a
  let h := sliceWord w w a
  let (m, k) ← rippleAddCin l h i
  let rev ← rippleAddCin (notWord m) (constWord w 1) ((1 : Wire) + k)
  let (f, q) ← rippleAddCin l (notWord h) i
  return (finish hw rev, f.push q)

def biasedPairElab (w N : ℕ) : ℕ := (numChunks N (2*w) - 2) * (2*w) + 5*w

def biasedPairCost (w N : ℕ) : Count := ⟨biasedPairElab w N, biasedPairElab w N⟩

theorem biasedPair_cost {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (y : Word N) :
    CostIs (biasedPair w hw y) (biasedPairCost w N) := by
  unfold biasedPair
  refine costIs_eq
    (CostIs.bind (wallaceMod_cost .mers _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _) ?_
  simp only [splitChunks_length, biasedPairCost, biasedPairElab,
    HAdd.hAdd, Add.add, Count.add, Count.zero]
  simp only [show ∀ (x y : ℕ), Nat.add x y = x + y from fun _ _ => rfl]
  congr 1 <;> omega

theorem biasedPair_elab {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (y : Word N) :
    ElabSpec (biasedPair w hw y) (biasedPairElab w N) := by
  unfold biasedPair
  refine ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .mers _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _) ?_
  simp only [splitChunks_length, biasedPairElab]
  omega

theorem biasedPair_checked {aff : Prop} {N : ℕ} {y : Word N} (w : ℕ) (hw : 1 ≤ w)
    (hy : aff → GF2Core.AffineW y) :
    Checked aff (biasedPair w hw y) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  unfold biasedPair
  refine Checked.bind (wallaceMod_checked .mers _ fun h => affine_splitChunks _ (hy h)) fun s hs =>
    Checked.bind (rippleAddCin_checked _ _ 1 (fun h => (hs h).1)
      (fun h => (hs h).2) (fun _ => affine_const 1)) fun a ha =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (ha h).1)
      (fun h => affine_sliceWord _ _ (ha h).1) (fun h => (ha h).2)) fun m hm =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_notWord (hm h).1)
      (fun _ => affine_constWord w 1) (fun h => affine_add (affine_const 1) (hm h).2)) fun r hr =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (ha h).1)
      (fun h => affine_notWord (affine_sliceWord _ _ (ha h).1)) (fun h => (ha h).2)) fun f hf =>
    Checked.pure _ fun h => ⟨affine_notWord (affine_setBit0 (hr h).1
      (affine_add ((hr h).1 0 (by omega)) (hr h).2)),
      fun i hi => by rw [Vector.getElem_push]; split_ifs with hlt; exact (hf h).1 i hlt; exact (hf h).2⟩

theorem biasedPair_safe {n N : ℕ} {y : Word N} (w : ℕ) (hw : 1 ≤ w) (hy : ReadsW n y) :
    Safe n (biasedPair w hw y) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  unfold biasedPair
  refine Safe.bind (wallaceMod_safe .mers _ (reads_splitChunks _ hy)) fun _ _ s hs =>
    Safe.bind (rippleAddCin_safe _ _ 1 hs.1 hs.2 (Reads.const _ 1)) fun _ _ a ha =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ ha.1)
      (reads_sliceWord _ _ ha.1) ha.2) fun _ h3 m hm =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_notWord hm.1)
      (ReadsW.constWord _ w 1) (Reads.add (Reads.const _ 1) hm.2)) fun _ h4 r hr =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ (ha.1.mono (h3.trans h4)))
      (reads_notWord (reads_sliceWord _ _ (ha.1.mono (h3.trans h4)))) (ha.2.mono (h3.trans h4))) fun _ h5 f hf =>
    Safe.pure _ fun _ h6 => ⟨(reads_notWord (reads_setBit0 hr.1
      (Reads.add (hr.1 0 (by omega)) hr.2))).mono (h5.trans h6),
      fun i hi => by
        rw [Vector.getElem_push]; split_ifs with hlt
        · exact (hf.1 i hlt).mono h6
        · exact hf.2.mono h6⟩

theorem biasedPair_sound (e : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w)
    (y : Word N) (z : ℤ) (hy : (wordVal e y : ℤ) ≡ z + 1 [ZMOD (modVal .mers (2*w) : ℤ)]) :
    soundJudge e (biasedPair w hw y) (fun r =>
      (wordVal e r.1 : ℤ) ≡ z [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ z [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold biasedPair
  refine soundJudge.bind (wallaceMod_sound .mers e (show 1 ≤ 2*w by omega) _) fun s hs =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun a ha =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun m hm =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun r hr =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun f hf =>
    soundJudge.pure _ ?_
  have p := root_val e (by omega) y z hy s a hs ha
  have t := fork_val e a z p.1 p.2 m f hm hf
  have h := ((finish_val e hw m r t.1 hr).trans t.2.1).sub (Int.ModEq.refl 2)
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  exact ⟨h, t.2.2⟩

theorem biasedPair_complete (e : ProverEnvironment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w)
    (y : Word N) (z : ℤ) (hy : (wordVal e.toEnvironment y : ℤ) ≡ z + 1 [ZMOD (modVal .mers (2*w) : ℤ)]) :
    completeJudge e (biasedPair w hw y) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ z [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ z [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold biasedPair
  refine completeJudge.bind (wallaceMod_complete .mers e (show 1 ≤ 2*w by omega) _) fun s hs =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun a ha =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun m hm =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun r hr =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun f hf =>
    completeJudge.pure _ ?_
  have p := root_val e.toEnvironment (by omega) y z hy s a hs ha
  have t := fork_val e.toEnvironment a z p.1 p.2 m f hm hf
  have h := ((finish_val e.toEnvironment hw m r t.1 hr).trans t.2.1).sub (Int.ModEq.refl 2)
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  exact ⟨h, t.2.2⟩

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
