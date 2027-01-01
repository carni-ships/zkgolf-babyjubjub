import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsMul
import Mathlib.Tactic.LinearCombination
namespace Solution.BabyJubJubScalarMulGF2.FastPair17
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps

def circuit (x : Word 256) : Circuit K (Word 17 × Word 18) := Pad.pair 17 254 131071 x

theorem bias : Pad.Bias 17 254 131071 := by decide

theorem cost (x : Word 256) : CostIs (circuit x) ⟨273, 273⟩ := by
  exact Pad.pair_cost 17 254 131071 x

theorem elab_spec (x : Word 256) : ElabSpec (circuit x) 273 := by
  exact Pad.pair_elab 17 254 131071 x

theorem checked {aff : Prop} {x : Word 256} (hx : aff → GF2Core.AffineW x) :
    Checked aff (circuit x) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Pad.pair_checked 17 254 131071 hx

theorem safe {n : ℕ} {x : Word 256} (hx : ReadsW n x) :
    Safe n (circuit x) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) :=
  Pad.pair_safe 17 254 131071 hx

theorem sound (e : Environment K) (x : Word 256) :
    soundJudge e (circuit x) (fun r =>
      (wordVal e r.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers 17 : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm 17 : ℤ)]) :=
  Pad.pair_sound e 17 254 131071 x (by decide) bias

theorem complete (e : ProverEnvironment K) (x : Word 256) :
    completeJudge e (circuit x) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers 17 : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm 17 : ℤ)]) :=
  Pad.pair_complete e 17 254 131071 x (by decide) bias

attribute [local irreducible] circuit reducePair Pad.pair

def fastPair {N : ℕ} (w : ℕ) (x : Word N) : Circuit K (Word w × Word (w+1)) :=
  if h : N = 256 ∧ w = 17 then by
    obtain ⟨rfl, rfl⟩ := h
    exact circuit x
  else reducePair w x

def fastCost (N w : ℕ) : Count :=
  if N = 256 ∧ w = 17 then ⟨273, 273⟩ else reducePairCost N w

def fastElab (N w : ℕ) : ℕ :=
  if N = 256 ∧ w = 17 then 273 else reducePairElab N w

theorem fast_cost {N : ℕ} (w : ℕ) (x : Word N) : CostIs (fastPair w x) (fastCost N w) := by
  by_cases h : N = 256 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact cost x
  · simpa only [fastPair, fastCost, dif_neg h, if_neg h] using reducePair_cost w x

theorem fast_elab {N : ℕ} (w : ℕ) (x : Word N) : ElabSpec (fastPair w x) (fastElab N w) := by
  by_cases h : N = 256 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact elab_spec x
  · simpa only [fastPair, fastElab, dif_neg h, if_neg h] using reducePair_elab w x

theorem fast_checked {aff : Prop} {N : ℕ} {x : Word N} (w : ℕ) (hx : aff → GF2Core.AffineW x) :
    Checked aff (fastPair w x) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  by_cases h : N = 256 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact checked hx
  · simpa only [fastPair, dif_neg h] using reducePair_checked w x hx

theorem fast_safe {n N : ℕ} {x : Word N} (w : ℕ) (hx : ReadsW n x) :
    Safe n (fastPair w x) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  by_cases h : N = 256 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact safe hx
  · simpa only [fastPair, dif_neg h] using reducePair_safe w x hx

theorem fast_sound (e : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    soundJudge e (fastPair w x) (fun r =>
      (wordVal e r.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm w : ℤ)]) := by
  by_cases h : N = 256 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact sound e x
  · simpa only [fastPair, dif_neg h] using reducePair_sound e w hw x

theorem fast_complete (e : ProverEnvironment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    completeJudge e (fastPair w x) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm w : ℤ)]) := by
  by_cases h : N = 256 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact complete e x
  · simpa only [fastPair, dif_neg h] using reducePair_complete e w hw x

def fastMersTarget (N w : ℕ) : Bool :=
  (N = 254 ∧ w = 31) ∨ (N = 255 ∧ w = 31) ∨ (N = 256 ∧ w = 31)

theorem isFastPair_of_fastMersTarget {N w : ℕ} (h : fastMersTarget N w = true) :
    isFastPair N w = true := by
  unfold fastMersTarget at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h | h
  · obtain ⟨rfl, rfl⟩ := h; decide
  · obtain ⟨rfl, rfl⟩ := h; decide
  · obtain ⟨rfl, rfl⟩ := h; decide

private theorem count_add_zero_fp (c : Count) : c + Count.zero = c := by cases c; rfl

def fastPairMers {N : ℕ} (w : ℕ) (x : Word N) : Circuit K (Word w) :=
  if h : fastMersTarget N w = true then
    reducePairMers w (isFastPair_of_fastMersTarget h) x
  else do
    let r ← fastPair w x
    return r.1

def fastMersCost (N w : ℕ) : Count :=
  if fastMersTarget N w then reducePairMersCost N w else fastCost N w

def fastMersElab (N w : ℕ) : ℕ :=
  if fastMersTarget N w then reducePairMersElab N w else fastElab N w

theorem fastMers_cost {N : ℕ} (w : ℕ) (x : Word N) : CostIs (fastPairMers w x) (fastMersCost N w) := by
  unfold fastPairMers
  by_cases h : fastMersTarget N w = true
  · rw [dif_pos h]
    exact costIs_eq (reducePairMers_cost w (isFastPair_of_fastMersTarget h) x)
      (by simp [fastMersCost, h])
  · rw [dif_neg h]
    refine costIs_eq (CostIs.bind (fast_cost w x) fun r => CostIs.pure r.1) ?_
    simp [fastMersCost, h, count_add_zero_fp]

theorem fastMers_elab {N : ℕ} (w : ℕ) (x : Word N) : ElabSpec (fastPairMers w x) (fastMersElab N w) := by
  unfold fastPairMers
  by_cases h : fastMersTarget N w = true
  · rw [dif_pos h]
    exact ElabSpec.eq (reducePairMers_elab w (isFastPair_of_fastMersTarget h) x)
      (by simp [fastMersElab, h])
  · rw [dif_neg h]
    refine ElabSpec.eq (ElabSpec.bind (fast_elab w x) fun r => ElabSpec.pure r.1) ?_
    simp [fastMersElab, h]

theorem fastMers_checked {aff : Prop} {N : ℕ} {x : Word N} (w : ℕ)
    (hx : aff → GF2Core.AffineW x) :
    Checked aff (fastPairMers w x) (fun r => GF2Core.AffineW r) := by
  unfold fastPairMers
  by_cases h : fastMersTarget N w = true
  · rw [dif_pos h]
    exact reducePairMers_checked w (isFastPair_of_fastMersTarget h) x hx
  · rw [dif_neg h]
    refine Checked.bind (fast_checked w hx) fun r hr => ?_
    exact Checked.pure r.1 (fun h' => (hr h').1)

theorem fastMers_safe {n N : ℕ} {x : Word N} (w : ℕ) (hx : ReadsW n x) :
    Safe n (fastPairMers w x) (fun m r => ReadsW m r) := by
  unfold fastPairMers
  by_cases h : fastMersTarget N w = true
  · rw [dif_pos h]
    exact reducePairMers_safe w (isFastPair_of_fastMersTarget h) x hx
  · rw [dif_neg h]
    refine Safe.bind (fast_safe w hx) fun _ _ r hr => ?_
    exact Safe.pure r.1 (fun k hk => (hr.1.mono hk))

theorem fastMers_sound (e : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    soundJudge e (fastPairMers w x) (fun r =>
      (wordVal e r : ℤ) ≡ wordVal e x [ZMOD (modVal .mers w : ℤ)]) := by
  unfold fastPairMers
  by_cases h : fastMersTarget N w = true
  · rw [dif_pos h]
    exact reducePairMers_sound e w (isFastPair_of_fastMersTarget h) x
  · rw [dif_neg h]
    refine soundJudge.bind (fast_sound e w hw x) fun r hr => ?_
    exact soundJudge.pure r.1 hr.1

theorem fastMers_complete (e : ProverEnvironment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    completeJudge e (fastPairMers w x) (fun r =>
      (wordVal e.toEnvironment r : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers w : ℤ)]) := by
  unfold fastPairMers
  by_cases h : fastMersTarget N w = true
  · rw [dif_pos h]
    exact reducePairMers_complete e w (isFastPair_of_fastMersTarget h) x
  · rw [dif_neg h]
    refine completeJudge.bind (fast_complete e w hw x) fun r hr => ?_
    exact completeJudge.pure r.1 hr.1

theorem fastMersCost_254_31 : fastMersCost 254 31 = ⟨278, 278⟩ := by decide +kernel
theorem fastMersCost_255_31 : fastMersCost 255 31 = ⟨278, 278⟩ := by decide +kernel
theorem fastMersCost_256_31 : fastMersCost 256 31 = ⟨278, 278⟩ := by decide +kernel
theorem fastMersElab_254_31 : fastMersElab 254 31 = 278 := by decide +kernel
theorem fastMersElab_255_31 : fastMersElab 255 31 = 278 := by decide +kernel
theorem fastMersElab_256_31 : fastMersElab 256 31 = 278 := by decide +kernel

end Solution.BabyJubJubScalarMulGF2.FastPair17

