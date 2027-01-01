import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.ReverseTargets


section

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod

/-!
From y = x+1 modulo 2^(4w)-1, inject one more unit in the root adder.
For a fold from 2w bits to w, with B=2^w and input L+BH+c representing x+2,
the Fermat output L+(B-1-H)+c already represents x modulo B+1.
The Mersenne branch retains the bias through the next split. At the end
one complemented adder and a bit toggle remove it, including the wrap case.
-/

def finish {w : ℕ} (hw : 1 ≤ w) (r : Word w × Wire) : Word w :=
  notWord (setBit0 r.1 (r.1[0]'(by omega) + r.2))

def biasedTriple {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (y : Word N) :
    Circuit K ((Word w × Word (w+1)) × Word (2*w+1)) := do
  let (s, c) ← wallaceMod .mers (splitChunks (2*(2*w)) y)
  let (a, i) ← rippleAddCin s c 1
  let l := sliceWord 0 (2*w) a
  let h := sliceWord (2*w) (2*w) a
  let (b, j) ← rippleAddCin l h i
  let u := sliceWord 0 w b
  let v := sliceWord w w b
  let (m, k) ← rippleAddCin u v j
  let rev ← rippleAddCin (notWord m) (constWord w 1) ((1 : Wire) + k)
  let (f, q) ← rippleAddCin u (notWord v) j
  let (g, t) ← rippleAddCin l (notWord h) i
  return ((finish hw rev, f.push q), g.push t)

def biasedTripleElab (w N : ℕ) : ℕ := (numChunks N (2*(2*w)) - 2) * (2*(2*w)) + 11*w

def biasedTripleCost (w N : ℕ) : Count := ⟨biasedTripleElab w N, biasedTripleElab w N⟩

theorem biasedTriple_cost {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (y : Word N) :
    CostIs (biasedTriple w hw y) (biasedTripleCost w N) := by
  unfold biasedTriple
  refine costIs_eq
    (CostIs.bind (wallaceMod_cost .mers _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _) ?_
  simp only [splitChunks_length, biasedTripleCost, biasedTripleElab,
    HAdd.hAdd, Add.add, Count.add, Count.zero]
  simp only [show ∀ (x y : ℕ), Nat.add x y = x + y from fun _ _ => rfl]
  congr 1 <;> omega

theorem biasedTriple_elab {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (y : Word N) :
    ElabSpec (biasedTriple w hw y) (biasedTripleElab w N) := by
  unfold biasedTriple
  refine ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .mers _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _) ?_
  simp only [splitChunks_length, biasedTripleElab]
  omega

theorem biasedTriple_checked {aff : Prop} {N : ℕ} {y : Word N} (w : ℕ) (hw : 1 ≤ w)
    (hy : aff → GF2Core.AffineW y) :
    Checked aff (biasedTriple w hw y)
      (fun r => GF2Core.AffineW r.1.1 ∧ GF2Core.AffineW r.1.2 ∧ GF2Core.AffineW r.2) := by
  unfold biasedTriple
  refine Checked.bind (wallaceMod_checked .mers _ fun h => affine_splitChunks _ (hy h)) fun s hs =>
    Checked.bind (rippleAddCin_checked _ _ 1 (fun h => (hs h).1)
      (fun h => (hs h).2) (fun _ => affine_const 1)) fun a ha =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (ha h).1)
      (fun h => affine_sliceWord _ _ (ha h).1) (fun h => (ha h).2)) fun b hb =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (hb h).1)
      (fun h => affine_sliceWord _ _ (hb h).1) (fun h => (hb h).2)) fun m hm =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_notWord (hm h).1)
      (fun _ => affine_constWord w 1) (fun h => affine_add (affine_const 1) (hm h).2)) fun r hr =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (hb h).1)
      (fun h => affine_notWord (affine_sliceWord _ _ (hb h).1)) (fun h => (hb h).2)) fun f hf =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (ha h).1)
      (fun h => affine_notWord (affine_sliceWord _ _ (ha h).1)) (fun h => (ha h).2)) fun g hg =>
    Checked.pure _ fun h => ⟨affine_notWord (affine_setBit0 (hr h).1
      (affine_add ((hr h).1 0 (by omega)) (hr h).2)),
      fun i hi => by rw [Vector.getElem_push]; split_ifs with hlt; exact (hf h).1 i hlt; exact (hf h).2,
      fun i hi => by rw [Vector.getElem_push]; split_ifs with hlt; exact (hg h).1 i hlt; exact (hg h).2⟩

theorem biasedTriple_safe {n N : ℕ} {y : Word N} (w : ℕ) (hw : 1 ≤ w) (hy : ReadsW n y) :
    Safe n (biasedTriple w hw y) (fun m r => ReadsW m r.1.1 ∧ ReadsW m r.1.2 ∧ ReadsW m r.2) := by
  unfold biasedTriple
  refine Safe.bind (wallaceMod_safe .mers _ (reads_splitChunks _ hy)) fun _ _ s hs =>
    Safe.bind (rippleAddCin_safe _ _ 1 hs.1 hs.2 (Reads.const _ 1)) fun _ _ a ha =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ ha.1)
      (reads_sliceWord _ _ ha.1) ha.2) fun _ h3 b hb =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ hb.1)
      (reads_sliceWord _ _ hb.1) hb.2) fun _ h4 m hm =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_notWord hm.1)
      (ReadsW.constWord _ w 1) (Reads.add (Reads.const _ 1) hm.2)) fun _ h5 r hr =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ (hb.1.mono (h4.trans h5)))
      (reads_notWord (reads_sliceWord _ _ (hb.1.mono (h4.trans h5)))) (hb.2.mono (h4.trans h5))) fun _ h6 f hf =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ (ha.1.mono (((h3.trans h4).trans h5).trans h6)))
      (reads_notWord (reads_sliceWord _ _ (ha.1.mono (((h3.trans h4).trans h5).trans h6))))
      (ha.2.mono (((h3.trans h4).trans h5).trans h6))) fun _ h7 g hg =>
    Safe.pure _ fun _ h8 => ⟨(reads_notWord (reads_setBit0 hr.1
      (Reads.add (hr.1 0 (by omega)) hr.2))).mono ((h6.trans h7).trans h8),
      fun i hi => by
        rw [Vector.getElem_push]; split_ifs with hlt
        · exact (hf.1 i hlt).mono (h7.trans h8)
        · exact hf.2.mono (h7.trans h8),
      fun i hi => by
        rw [Vector.getElem_push]; split_ifs with hlt
        · exact (hg.1 i hlt).mono h8
        · exact hg.2.mono h8⟩

/-- The high carry of the complemented subtractor can be 1 only for
    the unique underflow, in which case all of its low bits are 0. -/
theorem finish_val (e : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (m r : Word w × Wire) (hp : 0 < wordVal e m.1 + (m.2.eval e).val)
    (hr : wordVal e (notWord m.1) + wordVal e (constWord w 1) + (Expression.eval e ((1 : Wire) + m.2)).val =
      wordVal e r.1 + 2^w * (r.2.eval e).val) :
    (wordVal e (finish hw r) : ℤ) + 2 ≡
      (wordVal e m.1 : ℤ) + (m.2.eval e).val [ZMOD (modVal .mers w : ℤ)] := by
  have h := wordVal_notWord e m.1
  have hc := f2_val_lt (m.2.eval e)
  have hw' : 1 < 2^w := Nat.one_lt_two_pow (by omega)
  rw [wordVal_constWord, Nat.mod_eq_of_lt hw'] at hr
  simp only [Expression.eval, f2_not_val] at hr
  have eq : wordVal e r.1 + 2^w * (r.2.eval e).val +
      (wordVal e m.1 + (m.2.eval e).val) = 2^w + 1 := by omega
  let bit := r.1[0]'(by omega)
  have hbit : ((bit + r.2).eval e).val = (bit.eval e).val + (r.2.eval e).val := by
    rcases f2_cases (r.2.eval e) with h0 | h1
    · simp [Expression.eval, h0]
    · rw [h1, show (1 : K).val = 1 by decide, mul_one] at eq
      have hl := wordVal_setBit0 e hw r.1 0
      simp only [Expression.eval, ZMod.val_zero] at hl
      have h0 : (bit.eval e).val = 0 := by unfold bit; omega
      have hb : bit.eval e = 0 := ZMod.val_injective _ (by simpa using h0)
      simp [Expression.eval, hb]
  have ht := wordVal_setBit0 e hw r.1 (bit + r.2)
  rw [hbit] at ht
  have hn := wordVal_notWord e (setBit0 r.1 (bit + r.2))
  change wordVal e _ + (bit.eval e).val = _ at ht
  unfold finish
  rw [Int.modEq_iff_dvd]
  refine ⟨-((r.2.eval e).val : ℤ), ?_⟩
  simp only [modVal, Nat.cast_sub hw'.le]
  zify at ht hn eq
  push_cast
  linear_combination eq - hn + ht

/-- Folding through either half preserves both the bias and strict positivity. -/
theorem fork_val (e : Environment K) {w : ℕ} (s : Word (2*w) × Wire) (z : ℤ)
    (hp : 0 < wordVal e s.1 + (s.2.eval e).val)
    (hz : (wordVal e s.1 : ℤ) + (s.2.eval e).val ≡ z + 2 [ZMOD (modVal .mers (2*w) : ℤ)])
    (m f : Word w × Wire)
    (hm : wordVal e (sliceWord 0 w s.1) + wordVal e (sliceWord w w s.1) + (s.2.eval e).val =
      wordVal e m.1 + 2^w * (m.2.eval e).val)
    (hf : wordVal e (sliceWord 0 w s.1) + wordVal e (notWord (sliceWord w w s.1)) + (s.2.eval e).val =
      wordVal e f.1 + 2^w * (f.2.eval e).val) :
    0 < wordVal e m.1 + (m.2.eval e).val ∧
    (wordVal e m.1 : ℤ) + (m.2.eval e).val ≡ z + 2 [ZMOD (modVal .mers w : ℤ)] ∧
    (wordVal e (f.1.push f.2) : ℤ) ≡ z [ZMOD (modVal .ferm w : ℤ)] := by
  have hs := wordVal_split2w e s.1
  have hd : (modVal .mers (2*w) : ℤ) = (modVal .mers w : ℤ) * (modVal .ferm w : ℤ) := by
    simp only [modVal, Nat.cast_sub (Nat.one_le_pow (2*w) 2 (by decide)),
      Nat.cast_sub (Nat.one_le_pow w 2 (by decide))]
    push_cast
    rw [show 2*w = w+w by omega, pow_add]
    ring
  have hn := wordVal_notWord e (sliceWord w w s.1)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! he
    have h0 : (m.2.eval e).val = 0 := by omega
    rw [h0, mul_zero] at hm
    have h1 : wordVal e (sliceWord w w s.1) = 0 := by omega
    rw [h1, mul_zero] at hs
    omega
  · refine Int.ModEq.trans ?_ (hz.of_dvd (show (modVal .mers w : ℤ) ∣ _ from ⟨_, hd⟩))
    rw [Int.modEq_iff_dvd]
    refine ⟨(wordVal e (sliceWord w w s.1) : ℤ) + (m.2.eval e).val, ?_⟩
    simp only [modVal, Nat.cast_sub (Nat.one_le_pow w 2 (by decide))]
    zify at hm hs
    push_cast
    linear_combination hs + hm
  · have hf' := hz.of_dvd (show (modVal .ferm w : ℤ) ∣ _ from ⟨_, hd.trans (mul_comm _ _)⟩)
    have hsub := hf'.sub (Int.ModEq.refl 2)
    rw [add_sub_cancel_right] at hsub
    refine Int.ModEq.trans ?_ hsub
    rw [Int.modEq_iff_dvd, wordVal_push]
    refine ⟨(wordVal e (sliceWord w w s.1) : ℤ) - 1, ?_⟩
    simp only [modVal]
    zify at hf hs hn
    push_cast
    linear_combination hs + hf - hn

theorem root_val (e : Environment K) {N w : ℕ} (hw : 1 ≤ w)
    (y : Word N) (z : ℤ) (hy : (wordVal e y : ℤ) ≡ z + 1 [ZMOD (modVal .mers w : ℤ)])
    (s : Word w × Word w) (a : Word w × Wire)
    (hs : (wordVal e s.1 : ℤ) + wordVal e s.2 ≡ listWordSum e (splitChunks w y) +
        ((((splitChunks w y).length - 2) * csaBias .mers : ℕ) : ℤ) [ZMOD (modVal .mers w : ℤ)])
    (ha : wordVal e s.1 + wordVal e s.2 + (Expression.eval e (1 : Wire)).val =
      wordVal e a.1 + 2^w * (a.2.eval e).val) :
    0 < wordVal e a.1 + (a.2.eval e).val ∧
    (wordVal e a.1 : ℤ) + (a.2.eval e).val ≡ z + 2 [ZMOD (modVal .mers w : ℤ)] := by
  simp only [Expression.eval, show (1 : K).val = 1 by decide] at ha
  constructor
  · by_cases h : (a.2.eval e).val = 0
    · rw [h, mul_zero] at ha
      omega
    · omega
  simp only [csaBias, mul_zero, Nat.cast_zero, add_zero] at hs
  have h := weightedChunkSum_mod_mers e (w := w) hw (splitChunks w y)
  rw [weightedChunkSum_splitChunks e w hw y] at h
  have hr := ((hs.trans h.symm).trans hy).add (Int.ModEq.refl 1)
  rw [show z + 1 + 1 = z + 2 by ring] at hr
  refine Int.ModEq.trans ?_ hr
  rw [Int.modEq_iff_dvd]
  refine ⟨(a.2.eval e).val, ?_⟩
  simp only [modVal, Nat.cast_sub (Nat.one_le_pow w 2 (by decide))]
  zify at ha
  push_cast
  linear_combination ha

theorem biasedTriple_sound (e : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w)
    (y : Word N) (z : ℤ) (hy : (wordVal e y : ℤ) ≡ z + 1 [ZMOD (modVal .mers (2*(2*w)) : ℤ)]) :
    soundJudge e (biasedTriple w hw y) (fun r =>
      (wordVal e r.1.1 : ℤ) ≡ z [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e r.1.2 : ℤ) ≡ z [ZMOD (modVal .ferm w : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ z [ZMOD (modVal .ferm (2*w) : ℤ)]) := by
  unfold biasedTriple
  refine soundJudge.bind (wallaceMod_sound .mers e (show 1 ≤ 2*(2*w) by omega) _) fun s hs =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun a ha =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun b hb =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun m hm =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun r hr =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun f hf =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun g hg =>
    soundJudge.pure _ ?_
  have p := root_val e (by omega) y z hy s a hs ha
  have q := fork_val e a z p.1 p.2 b g hb hg
  have t := fork_val e b z q.1 q.2.1 m f hm hf
  have h := ((finish_val e hw m r t.1 hr).trans t.2.1).sub (Int.ModEq.refl 2)
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  exact ⟨h, t.2.2, q.2.2⟩

theorem biasedTriple_complete (e : ProverEnvironment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w)
    (y : Word N) (z : ℤ) (hy : (wordVal e.toEnvironment y : ℤ) ≡ z + 1 [ZMOD (modVal .mers (2*(2*w)) : ℤ)]) :
    completeJudge e (biasedTriple w hw y) (fun r =>
      (wordVal e.toEnvironment r.1.1 : ℤ) ≡ z [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e.toEnvironment r.1.2 : ℤ) ≡ z [ZMOD (modVal .ferm w : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ z [ZMOD (modVal .ferm (2*w) : ℤ)]) := by
  unfold biasedTriple
  refine completeJudge.bind (wallaceMod_complete .mers e (show 1 ≤ 2*(2*w) by omega) _) fun s hs =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun a ha =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun b hb =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun m hm =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun r hr =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun f hf =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun g hg =>
    completeJudge.pure _ ?_
  have p := root_val e.toEnvironment (by omega) y z hy s a hs ha
  have q := fork_val e.toEnvironment a z p.1 p.2 b g hb hg
  have t := fork_val e.toEnvironment b z q.1 q.2.1 m f hm hf
  have h := ((finish_val e.toEnvironment hw m r t.1 hr).trans t.2.1).sub (Int.ModEq.refl 2)
  rw [add_sub_cancel_right, add_sub_cancel_right] at h
  exact ⟨h, t.2.2, q.2.2⟩

end Solution.BabyJubJubScalarMulGF2.GF2RnsOps

end

section

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod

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

end Solution.BabyJubJubScalarMulGF2.GF2RnsOps

end
