import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.FastRns
import Solution.BabyJubJubScalarMulGF2.GF2RnsMul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace Solution.BabyJubJubScalarMulGF2.FastRns257
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.FastPair17
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024


private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; rfl

private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change Count.mk _ _ = Count.mk _ _
  simp [Nat.add_assoc]

/-! ## N = 257 specialization of the pair conversion using `Pad.pair` for width 17 -/

def fastPair17_257 (x : Word 257) : Circuit K (Word 17 × Word 18) := Pad.pair 17 254 131071 x

theorem bias17_257 : Pad.Bias 17 254 131071 := by decide

theorem cost17_257 (x : Word 257) : CostIs (fastPair17_257 x) ⟨274, 274⟩ := by
  exact Pad.pair_cost 17 254 131071 x

theorem elab17_257 (x : Word 257) : ElabSpec (fastPair17_257 x) 274 := by
  exact Pad.pair_elab 17 254 131071 x

theorem checked17_257 {aff : Prop} {x : Word 257} (hx : aff → GF2Core.AffineW x) :
    Checked aff (fastPair17_257 x) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Pad.pair_checked 17 254 131071 hx

theorem safe17_257 {n : ℕ} {x : Word 257} (hx : ReadsW n x) :
    Safe n (fastPair17_257 x) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) :=
  Pad.pair_safe 17 254 131071 hx

theorem sound17_257 (e : Environment K) (x : Word 257) :
    soundJudge e (fastPair17_257 x) (fun r =>
      (wordVal e r.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers 17 : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm 17 : ℤ)]) :=
  Pad.pair_sound e 17 254 131071 x (by decide) bias17_257

theorem complete17_257 (e : ProverEnvironment K) (x : Word 257) :
    completeJudge e (fastPair17_257 x) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers 17 : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm 17 : ℤ)]) :=
  Pad.pair_complete e 17 254 131071 x (by decide) bias17_257

attribute [local irreducible] fastPair17_257 reducePair Pad.pair

def fastPair {N : ℕ} (w : ℕ) (x : Word N) : Circuit K (Word w × Word (w+1)) :=
  if h : N = 257 ∧ w = 17 then by
    obtain ⟨rfl, rfl⟩ := h
    exact fastPair17_257 x
  else FastPair17.fastPair w x

def fastCost (N w : ℕ) : Count :=
  if N = 257 ∧ w = 17 then ⟨274, 274⟩ else FastPair17.fastCost N w

def fastElab (N w : ℕ) : ℕ :=
  if N = 257 ∧ w = 17 then 274 else FastPair17.fastElab N w

theorem fast_cost {N : ℕ} (w : ℕ) (x : Word N) : CostIs (fastPair w x) (fastCost N w) := by
  by_cases h : N = 257 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact cost17_257 x
  · simpa only [fastPair, fastCost, dif_neg h, if_neg h] using FastPair17.fast_cost w x

theorem fast_elab {N : ℕ} (w : ℕ) (x : Word N) : ElabSpec (fastPair w x) (fastElab N w) := by
  by_cases h : N = 257 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact elab17_257 x
  · simpa only [fastPair, fastElab, dif_neg h, if_neg h] using FastPair17.fast_elab w x

theorem fast_checked {aff : Prop} {N : ℕ} {x : Word N} (w : ℕ) (hx : aff → GF2Core.AffineW x) :
    Checked aff (fastPair w x) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  by_cases h : N = 257 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact checked17_257 hx
  · simpa only [fastPair, dif_neg h] using FastPair17.fast_checked w hx

theorem fast_safe {n N : ℕ} {x : Word N} (w : ℕ) (hx : ReadsW n x) :
    Safe n (fastPair w x) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  by_cases h : N = 257 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact safe17_257 hx
  · simpa only [fastPair, dif_neg h] using FastPair17.fast_safe w hx

theorem fast_sound (e : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    soundJudge e (fastPair w x) (fun r =>
      (wordVal e r.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm w : ℤ)]) := by
  by_cases h : N = 257 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact sound17_257 e x
  · simpa only [fastPair, dif_neg h] using FastPair17.fast_sound e w hw x

theorem fast_complete (e : ProverEnvironment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    completeJudge e (fastPair w x) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm w : ℤ)]) := by
  by_cases h : N = 257 ∧ w = 17
  · obtain ⟨rfl, rfl⟩ := h
    exact complete17_257 e x
  · simpa only [fastPair, dif_neg h] using FastPair17.fast_complete e w hw x

def fastToPairVec257 {N : ℕ} (x : Word N) : (ws : List ℕ) → AllPos ws → Circuit K (PairVec ws)
  | [], _ => pure .nil
  | w :: ws, hws => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let (m, f) ← fastPair w x
    let rest ← fastToPairVec257 x ws (fun u hu => hws u (List.mem_cons_of_mem w hu))
    return .cons m f rest

def fastToPairVec257Cost (N : ℕ) : List ℕ → Count
  | [] => Count.zero
  | w :: ws => fastCost N w + fastToPairVec257Cost N ws

def fastToPairVec257Elab (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => fastElab N w + fastToPairVec257Elab N ws

theorem fastToPairVec257_cost {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws), CostIs (fastToPairVec257 x ws hws) (fastToPairVec257Cost N ws)
  | [], _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws =>
    costIs_eq
      (CostIs.bind (fast_cost w x) fun _ =>
       CostIs.bind (fastToPairVec257_cost x ws _) fun _ => CostIs.pure _)
      (by simp [fastToPairVec257Cost, count_add_zero])

theorem fastToPairVec257_elab {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws), ElabSpec (fastToPairVec257 x ws hws) (fastToPairVec257Elab N ws)
  | [], _ => ElabSpec.pure _
  | w :: ws, hws =>
    ElabSpec.eq
      (ElabSpec.bind (fast_elab w x) fun _ =>
       ElabSpec.bind (fastToPairVec257_elab x ws _) fun _ => ElabSpec.pure _)
      (by simp [fastToPairVec257Elab])

theorem fastToPairVec257_checked {aff : Prop} {N : ℕ} {x : Word N} (hx : aff → GF2Core.AffineW x) :
    ∀ (ws : List ℕ) (hws : AllPos ws), Checked aff (fastToPairVec257 x ws hws) PairAffine
  | [], _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws =>
    Checked.bind (fast_checked w hx) fun _ hr =>
    Checked.bind (fastToPairVec257_checked hx ws _) fun _ hrest =>
    Checked.pure _ fun h => ⟨(hr h).1, (hr h).2, hrest h⟩

theorem fastToPairVec257_safe {n N : ℕ} {x : Word N} (hx : ReadsW n x) :
    ∀ (ws : List ℕ) (hws : AllPos ws), Safe n (fastToPairVec257 x ws hws) (fun m v => PairReads m v)
  | [], _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws =>
    Safe.bind (fast_safe w hx) fun _ hm1 r hr =>
    Safe.bind (fastToPairVec257_safe (fun i hi => (hx i hi).mono hm1) ws _) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hr.1 i hi).mono (le_trans hm2 hm3),
       fun i hi => (hr.2 i hi).mono (le_trans hm2 hm3),
       pairReads_mono hm3 hrest⟩

theorem fastToPairVec257_sound (env : Environment K) {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws),
      soundJudge env (fastToPairVec257 x ws hws) (fun v => PairRepresents env v (wordVal env x : ℤ))
  | [], _ => soundJudge.pure _ trivial
  | w :: ws, hws =>
    soundJudge.bind (fast_sound env w (hws w (List.mem_cons_self ..)) x) fun _ hr =>
    soundJudge.bind (fastToPairVec257_sound env x ws _) fun _ hrest =>
    soundJudge.pure _ ⟨hr.1, hr.2, hrest⟩

theorem fastToPairVec257_complete (env : ProverEnvironment K) {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws),
      completeJudge env (fastToPairVec257 x ws hws) (fun v => PairRepresents env.toEnvironment v (wordVal env.toEnvironment x : ℤ))
  | [], _ => completeJudge.pure _ trivial
  | w :: ws, hws =>
    completeJudge.bind (fast_complete env w (hws w (List.mem_cons_self ..)) x) fun _ hr =>
    completeJudge.bind (fastToPairVec257_complete env x ws _) fun _ hrest =>
    completeJudge.pure _ ⟨hr.1, hr.2, hrest⟩

private def pairWsTail : List ℕ := [17, 25, 29, 31]

private theorem pairWsTail_pos : AllPos pairWsTail := by
  intro w hw
  simp only [pairWsTail, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> omega

/-- Each paired channel and its double-width Fermat sibling share a first reduction. -/
def fastToRns257 {N : ℕ} (x : Word N) : Circuit K RnsVal := do
  let p2 := reducePow2 pow2W x
  let taps ← biasPrefix x
  let ((m7, f7), f14) ← Pad.triple 7 256 12549886 x
  let ((m9, f9), f18) ← Pad.triple 9 256 3219124216 x
  let ((m11, f11), f22) ← biasedTriple 11 (by decide) (atPeriod 220 x taps)
  let ((m13, f13), f26) ← biasedTriple 13 (by decide) (atPeriod 208 x taps)
  let (m19, f19) ← Pad.pair 19 246 524287 x
  let (m23, f23) ← Pad.pair 23 252 8388607 x
  let (f16, f24, f12) ← fermTree (atPeriod 192 x taps)
  let restPairs ← fastToPairVec257 x pairWsTail pairWsTail_pos
  return ⟨p2, .cons m7 f7 (.cons m9 f9 (.cons m11 f11 (.cons m13 f13 (.cons m19 f19 (.cons m23 f23 (restPairs)))))), .cons f14 (.cons f18 (.cons f22 (.cons f26 (.cons f16 (.cons f24 (.cons f12 (.nil)))))))⟩

def fastToRns257Cost (N : ℕ) : Count :=
  prefixCost N + Pad.tripleCost 7 256 12549886 N + Pad.tripleCost 9 256 3219124216 N + biasedTripleCost 11 (tapLen N 220) + biasedTripleCost 13 (tapLen N 208) + Pad.pairCost 19 246 524287 N + Pad.pairCost 23 252 8388607 N + fermTreeCost (tapLen N 192) + fastToPairVec257Cost N pairWsTail

def fastToRns257Elab (N : ℕ) : ℕ :=
  (N-252+60-1) + Pad.tripleElab 7 256 12549886 N + Pad.tripleElab 9 256 3219124216 N + biasedTripleElab 11 (tapLen N 220) + biasedTripleElab 13 (tapLen N 208) + Pad.pairElab 19 246 524287 N + Pad.pairElab 23 252 8388607 N + fermTreeElab (tapLen N 192) + fastToPairVec257Elab N pairWsTail

theorem fastToRns257_cost {N : ℕ} (x : Word N) : CostIs (fastToRns257 x) (fastToRns257Cost N) :=
  costIs_eq
    (CostIs.bind (biasPrefix_cost x) fun taps =>
     CostIs.bind (Pad.triple_cost 7 256 12549886 x) fun _ =>
     CostIs.bind (Pad.triple_cost 9 256 3219124216 x) fun _ =>
     CostIs.bind (biasedTriple_cost 11 (by decide) (atPeriod 220 x taps)) fun _ =>
     CostIs.bind (biasedTriple_cost 13 (by decide) (atPeriod 208 x taps)) fun _ =>
     CostIs.bind (Pad.pair_cost 19 246 524287 x) fun _ =>
     CostIs.bind (Pad.pair_cost 23 252 8388607 x) fun _ =>
     CostIs.bind (fermTree_cost (atPeriod 192 x taps)) fun _ =>
     CostIs.bind (fastToPairVec257_cost x pairWsTail pairWsTail_pos) fun _ => CostIs.pure _)
    (by simp [fastToRns257Cost, count_add_zero, count_add_assoc])

theorem fastToRns257_elab {N : ℕ} (x : Word N) : ElabSpec (fastToRns257 x) (fastToRns257Elab N) :=
  ElabSpec.eq
    (ElabSpec.bind (biasPrefix_elab x) fun taps =>
     ElabSpec.bind (Pad.triple_elab 7 256 12549886 x) fun _ =>
     ElabSpec.bind (Pad.triple_elab 9 256 3219124216 x) fun _ =>
     ElabSpec.bind (biasedTriple_elab 11 (by decide) (atPeriod 220 x taps)) fun _ =>
     ElabSpec.bind (biasedTriple_elab 13 (by decide) (atPeriod 208 x taps)) fun _ =>
     ElabSpec.bind (Pad.pair_elab 19 246 524287 x) fun _ =>
     ElabSpec.bind (Pad.pair_elab 23 252 8388607 x) fun _ =>
     ElabSpec.bind (fermTree_elab (atPeriod 192 x taps)) fun _ =>
     ElabSpec.bind (fastToPairVec257_elab x pairWsTail pairWsTail_pos) fun _ => ElabSpec.pure _)
    (by simp [fastToRns257Elab, add_assoc])

theorem fastToRns257_checked {aff : Prop} {N : ℕ} {x : Word N} (hx : aff → GF2Core.AffineW x) :
    Checked aff (fastToRns257 x) RnsAffine :=
  Checked.bind (biasPrefix_checked hx) fun taps ht =>
  Checked.bind (Pad.triple_checked 7 256 12549886 hx) fun _ h1 =>
  Checked.bind (Pad.triple_checked 9 256 3219124216 hx) fun _ h2 =>
  Checked.bind (biasedTriple_checked 11 (by decide) (fun h => atPeriod_aff 220 (hx h) (ht h))) fun _ h3 =>
  Checked.bind (biasedTriple_checked 13 (by decide) (fun h => atPeriod_aff 208 (hx h) (ht h))) fun _ h4 =>
  Checked.bind (Pad.pair_checked 19 246 524287 hx) fun _ h5 =>
  Checked.bind (Pad.pair_checked 23 252 8388607 hx) fun _ h6 =>
  Checked.bind (fermTree_checked (fun h => atPeriod_aff 192 (hx h) (ht h))) fun _ h7 =>
  Checked.bind (fastToPairVec257_checked hx pairWsTail pairWsTail_pos) fun _ hp =>
  Checked.pure _ fun h =>
    ⟨affine_sliceWord 0 pow2W (hx h),
     ⟨(h1 h).1,
      (h1 h).2.1,
      (h2 h).1,
      (h2 h).2.1,
      (h3 h).1,
      (h3 h).2.1,
      (h4 h).1,
      (h4 h).2.1,
      (h5 h).1,
      (h5 h).2,
      (h6 h).1,
      (h6 h).2,
      hp h⟩,
     ⟨(h1 h).2.2,
      (h2 h).2.2,
      (h3 h).2.2,
      (h4 h).2.2,
      (h7 h).1,
      (h7 h).2.1,
      (h7 h).2.2,
      trivial⟩⟩

theorem fastToRns257_safe {n N : ℕ} {x : Word N} (hx : ReadsW n x) :
    Safe n (fastToRns257 x) (fun m v => RnsReads m v) :=
  Safe.bind (biasPrefix_safe hx) fun _ hm0 taps ht =>
  Safe.bind (Pad.triple_safe 7 256 12549886 (hx.mono (by omega))) fun _ hm1 _ h1 =>
  Safe.bind (Pad.triple_safe 9 256 3219124216 (hx.mono (by omega))) fun _ hm2 _ h2 =>
  Safe.bind (biasedTriple_safe 11 (by decide) ((atPeriod_read 220 (hx.mono hm0) ht).mono (le_trans hm1 hm2))) fun _ hm3 _ h3 =>
  Safe.bind (biasedTriple_safe 13 (by decide) ((atPeriod_read 208 (hx.mono hm0) ht).mono (le_trans hm1 (le_trans hm2 hm3)))) fun _ hm4 _ h4 =>
  Safe.bind (Pad.pair_safe 19 246 524287 (hx.mono (by omega))) fun _ hm5 _ h5 =>
  Safe.bind (Pad.pair_safe 23 252 8388607 (hx.mono (by omega))) fun _ hm6 _ h6 =>
  Safe.bind (fermTree_safe ((atPeriod_read 192 (hx.mono hm0) ht).mono (le_trans hm1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6))))))) fun _ hm7 _ h7 =>
  Safe.bind (fastToPairVec257_safe (fun i hi => ((hx i hi).mono hm0).mono (le_trans hm1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 hm7))))))) pairWsTail pairWsTail_pos) fun _ hm8 _ hp =>
  Safe.pure _ fun _ hm9 =>
    ⟨fun i hi => (reads_sliceWord 0 pow2W hx i hi).mono (le_trans hm0 (le_trans hm1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))))))),
     ⟨fun i hi => (h1.1 i hi).mono (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))))),
      fun i hi => (h1.2.1 i hi).mono (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))))),
      fun i hi => (h2.1 i hi).mono (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))))),
      fun i hi => (h2.2.1 i hi).mono (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))))),
      fun i hi => (h3.1 i hi).mono (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))),
      fun i hi => (h3.2.1 i hi).mono (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))),
      fun i hi => (h4.1 i hi).mono (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))),
      fun i hi => (h4.2.1 i hi).mono (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))),
      fun i hi => (h5.1 i hi).mono (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))),
      fun i hi => (h5.2 i hi).mono (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))),
      fun i hi => (h6.1 i hi).mono (le_trans hm7 (le_trans hm8 hm9)),
      fun i hi => (h6.2 i hi).mono (le_trans hm7 (le_trans hm8 hm9)),
      pairReads_mono hm9 hp⟩,
     ⟨fun i hi => (h1.2.2 i hi).mono (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))))),
      fun i hi => (h2.2.2 i hi).mono (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))))),
      fun i hi => (h3.2.2 i hi).mono (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))),
      fun i hi => (h4.2.2 i hi).mono (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))),
      fun i hi => (h7.1 i hi).mono (le_trans hm8 hm9),
      fun i hi => (h7.2.1 i hi).mono (le_trans hm8 hm9),
      fun i hi => (h7.2.2 i hi).mono (le_trans hm8 hm9),
      trivial⟩⟩

theorem fastToRns257_sound (env : Environment K) {N : ℕ} (hN : pow2W ≤ N) (x : Word N) :
    soundJudge env (fastToRns257 x) (fun v => RnsRepresents env v (wordVal env x : ℤ)) :=
  soundJudge.bind (biasPrefix_sound env x) fun taps ht =>
  soundJudge.bind (Pad.triple_sound env 7 256 12549886 x (by decide) (by decide) (by decide)) fun _ h1 =>
  soundJudge.bind (Pad.triple_sound env 9 256 3219124216 x (by decide) (by decide) (by decide)) fun _ h2 =>
  soundJudge.bind (biasedTriple_sound env 11 (by decide) (atPeriod 220 x taps) _ ((atPeriod_val env 220 (by decide) ht).of_dvd (by decide))) fun _ h3 =>
  soundJudge.bind (biasedTriple_sound env 13 (by decide) (atPeriod 208 x taps) _ ((atPeriod_val env 208 (by decide) ht).of_dvd (by decide))) fun _ h4 =>
  soundJudge.bind (Pad.pair_sound env 19 246 524287 x (by decide) (by decide)) fun _ h5 =>
  soundJudge.bind (Pad.pair_sound env 23 252 8388607 x (by decide) (by decide)) fun _ h6 =>
  soundJudge.bind (fermTree_sound env (atPeriod 192 x taps) _ ((atPeriod_val env 192 (by decide) ht).of_dvd (by decide))) fun _ h7 =>
  soundJudge.bind (fastToPairVec257_sound env x pairWsTail pairWsTail_pos) fun _ hp =>
  soundJudge.pure _
    ⟨by rw [reducePow2, modVal]; push_cast; exact wordVal_sliceWord_zero env pow2W x hN,
     ⟨h1.1,
      h1.2.1,
      h2.1,
      h2.2.1,
      h3.1,
      h3.2.1,
      h4.1,
      h4.2.1,
      h5.1,
      h5.2,
      h6.1,
      h6.2,
      hp⟩,
     ⟨h1.2.2,
      h2.2.2,
      h3.2.2,
      h4.2.2,
      h7.1,
      h7.2.1,
      h7.2.2,
      trivial⟩⟩

theorem fastToRns257_complete (env : ProverEnvironment K) {N : ℕ} (hN : pow2W ≤ N) (x : Word N) :
    completeJudge env (fastToRns257 x) (fun v => RnsRepresents env.toEnvironment v (wordVal env.toEnvironment x : ℤ)) :=
  completeJudge.bind (biasPrefix_complete env x) fun taps ht =>
  completeJudge.bind (Pad.triple_complete env 7 256 12549886 x (by decide) (by decide) (by decide)) fun _ h1 =>
  completeJudge.bind (Pad.triple_complete env 9 256 3219124216 x (by decide) (by decide) (by decide)) fun _ h2 =>
  completeJudge.bind (biasedTriple_complete env 11 (by decide) (atPeriod 220 x taps) _ ((atPeriod_val env.toEnvironment 220 (by decide) ht).of_dvd (by decide))) fun _ h3 =>
  completeJudge.bind (biasedTriple_complete env 13 (by decide) (atPeriod 208 x taps) _ ((atPeriod_val env.toEnvironment 208 (by decide) ht).of_dvd (by decide))) fun _ h4 =>
  completeJudge.bind (Pad.pair_complete env 19 246 524287 x (by decide) (by decide)) fun _ h5 =>
  completeJudge.bind (Pad.pair_complete env 23 252 8388607 x (by decide) (by decide)) fun _ h6 =>
  completeJudge.bind (fermTree_complete env (atPeriod 192 x taps) _ ((atPeriod_val env.toEnvironment 192 (by decide) ht).of_dvd (by decide))) fun _ h7 =>
  completeJudge.bind (fastToPairVec257_complete env x pairWsTail pairWsTail_pos) fun _ hp =>
  completeJudge.pure _
    ⟨by rw [reducePow2, modVal]; push_cast; exact wordVal_sliceWord_zero env.toEnvironment pow2W x hN,
     ⟨h1.1,
      h1.2.1,
      h2.1,
      h2.2.1,
      h3.1,
      h3.2.1,
      h4.1,
      h4.2.1,
      h5.1,
      h5.2,
      h6.1,
      h6.2,
      hp⟩,
     ⟨h1.2.2,
      h2.2.2,
      h3.2.2,
      h4.2.2,
      h7.1,
      h7.2.1,
      h7.2.2,
      trivial⟩⟩




end Solution.BabyJubJubScalarMulGF2.FastRns257
