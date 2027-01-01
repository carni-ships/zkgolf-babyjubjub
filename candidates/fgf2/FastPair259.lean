import Solution.BabyJubJubScalarMulFixedBaseGF2.FastPair17
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.FastPair259
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps

def circuit (x : Word 259) : Circuit K (Word 17 × Word 18) := Pad.pair 17 254 131071 x

theorem bias : Pad.Bias 17 254 131071 := by decide

theorem cost (x : Word 259) : CostIs (circuit x) ⟨276, 276⟩ := by
  exact Pad.pair_cost 17 254 131071 x

theorem elab_spec (x : Word 259) : ElabSpec (circuit x) 276 := by
  exact Pad.pair_elab 17 254 131071 x

theorem checked {aff : Prop} {x : Word 259} (hx : aff → GF2Core.AffineW x) :
    Checked aff (circuit x) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Pad.pair_checked 17 254 131071 hx

theorem safe {n : ℕ} {x : Word 259} (hx : ReadsW n x) :
    Safe n (circuit x) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) :=
  Pad.pair_safe 17 254 131071 hx

theorem sound (e : Environment K) (x : Word 259) :
    soundJudge e (circuit x) (fun r =>
      (wordVal e r.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers 17 : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm 17 : ℤ)]) :=
  Pad.pair_sound e 17 254 131071 x (by decide) bias

theorem complete (e : ProverEnvironment K) (x : Word 259) :
    completeJudge e (circuit x) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers 17 : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm 17 : ℤ)]) :=
  Pad.pair_complete e 17 254 131071 x (by decide) bias

attribute [local irreducible] circuit reducePair Pad.pair

def fastPair {N : ℕ} (w : ℕ) (x : Word N) : Circuit K (Word w × Word (w+1)) :=
  if h : N = 259 ∧ w = 17 then by
    obtain ⟨rfl, rfl⟩ := h
    exact circuit x
  else FastPair17.fastPair w x

def fastCost (N w : ℕ) : Count :=
  if N = 259 ∧ w = 17 then ⟨276, 276⟩ else FastPair17.fastCost N w

def fastElab (N w : ℕ) : ℕ :=
  if N = 259 ∧ w = 17 then 276 else FastPair17.fastElab N w

theorem fast_cost {N : ℕ} (w : ℕ) (x : Word N) : CostIs (fastPair w x) (fastCost N w) := by
  by_cases h : N = 259 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact cost x
  · simpa only [fastPair, fastCost, dif_neg h, if_neg h] using FastPair17.fast_cost w x

theorem fast_elab {N : ℕ} (w : ℕ) (x : Word N) : ElabSpec (fastPair w x) (fastElab N w) := by
  by_cases h : N = 259 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact elab_spec x
  · simpa only [fastPair, fastElab, dif_neg h, if_neg h] using FastPair17.fast_elab w x

theorem fast_checked {aff : Prop} {N : ℕ} {x : Word N} (w : ℕ) (hx : aff → GF2Core.AffineW x) :
    Checked aff (fastPair w x) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  by_cases h : N = 259 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact checked hx
  · simpa only [fastPair, dif_neg h] using FastPair17.fast_checked w hx

theorem fast_safe {n N : ℕ} {x : Word N} (w : ℕ) (hx : ReadsW n x) :
    Safe n (fastPair w x) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  by_cases h : N = 259 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact safe hx
  · simpa only [fastPair, dif_neg h] using FastPair17.fast_safe w hx

theorem fast_sound (e : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    soundJudge e (fastPair w x) (fun r =>
      (wordVal e r.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm w : ℤ)]) := by
  by_cases h : N = 259 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact sound e x
  · simpa only [fastPair, dif_neg h] using FastPair17.fast_sound e w hw x

theorem fast_complete (e : ProverEnvironment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    completeJudge e (fastPair w x) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm w : ℤ)]) := by
  by_cases h : N = 259 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact complete e x
  · simpa only [fastPair, dif_neg h] using FastPair17.fast_complete e w hw x
end Solution.BabyJubJubScalarMulFixedBaseGF2.FastPair259
