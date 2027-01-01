import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.FastRns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.TangentSkipRep

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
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

private theorem count_add_zero_fs (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_add_assoc_fs (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

def fastPairSkip31 {N : ℕ} (w : ℕ) (x : Word N) : Circuit K (Word w × Word (w + 1)) :=
  if h : w = 31 then by
    subst h
    exact (do
      let m ← fastPairMers 31 x
      pure (m, sliceWord 0 32 x))
  else fastPair w x

def fastPairSkip31Cost (N w : ℕ) : Count :=
  if w = 31 then fastMersCost N 31 else fastCost N w

def fastPairSkip31Elab (N w : ℕ) : ℕ :=
  if w = 31 then fastMersElab N 31 else fastElab N w

theorem fastPairSkip31_cost {N : ℕ} (w : ℕ) (x : Word N) :
    CostIs (fastPairSkip31 w x) (fastPairSkip31Cost N w) := by
  unfold fastPairSkip31
  by_cases h : w = 31
  · rw [dif_pos h]
    subst h
    refine costIs_eq (CostIs.bind (fastMers_cost 31 x) fun m => CostIs.pure (m, sliceWord 0 32 x)) ?_
    simp [fastPairSkip31Cost, count_add_zero_fs]
  · rw [dif_neg h]
    exact costIs_eq (fast_cost w x) (by simp [fastPairSkip31Cost, h])

theorem fastPairSkip31_elab {N : ℕ} (w : ℕ) (x : Word N) :
    ElabSpec (fastPairSkip31 w x) (fastPairSkip31Elab N w) := by
  unfold fastPairSkip31
  by_cases h : w = 31
  · rw [dif_pos h]
    subst h
    refine ElabSpec.eq (ElabSpec.bind (fastMers_elab 31 x) fun m => ElabSpec.pure (m, sliceWord 0 32 x)) ?_
    simp [fastPairSkip31Elab]
  · rw [dif_neg h]
    exact ElabSpec.eq (fast_elab w x) (by simp [fastPairSkip31Elab, h])

theorem fastPairSkip31_checked {aff : Prop} {N : ℕ} {x : Word N} (w : ℕ)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x) :
    Checked aff (fastPairSkip31 w x) (fun r => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW r.1 ∧ Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW r.2) := by
  unfold fastPairSkip31
  by_cases h : w = 31
  · rw [dif_pos h]
    subst h
    refine Checked.bind (fastMers_checked 31 hx) fun m hm => ?_
    exact Checked.pure (m, sliceWord 0 32 x) (fun h' => ⟨hm h', affine_sliceWord 0 32 (hx h')⟩)
  · rw [dif_neg h]
    exact fast_checked w hx

theorem fastPairSkip31_safe {n N : ℕ} {x : Word N} (w : ℕ) (hx : ReadsW n x) :
    Safe n (fastPairSkip31 w x) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  unfold fastPairSkip31
  by_cases h : w = 31
  · rw [dif_pos h]
    subst h
    refine Safe.bind (fastMers_safe 31 hx) fun _ hmn m hm => ?_
    exact Safe.pure (m, sliceWord 0 32 x) (fun _ hk => ⟨hm.mono hk, reads_sliceWord 0 32 (hx.mono (le_trans hmn hk))⟩)
  · rw [dif_neg h]
    exact fast_safe w hx

theorem fastPairSkip31_sound (e : Environment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    soundJudge e (fastPairSkip31 w x) (fun r =>
      (wordVal e r.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers w : ℤ)] ∧
      (w = 31 ∨ (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm w : ℤ)])) := by
  unfold fastPairSkip31
  by_cases h : w = 31
  · rw [dif_pos h]
    subst h
    refine soundJudge.bind (fastMers_sound e 31 (by decide) x) fun m hm => ?_
    exact soundJudge.pure (m, sliceWord 0 32 x) ⟨hm, Or.inl rfl⟩
  · rw [dif_neg h]
    exact soundJudge.weaken (fast_sound e w hw x) (fun r hr => ⟨hr.1, Or.inr hr.2⟩)

theorem fastPairSkip31_complete (e : ProverEnvironment K) {N : ℕ} (w : ℕ) (hw : 1 ≤ w) (x : Word N) :
    completeJudge e (fastPairSkip31 w x) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers w : ℤ)] ∧
      (w = 31 ∨ (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm w : ℤ)])) := by
  unfold fastPairSkip31
  by_cases h : w = 31
  · rw [dif_pos h]
    subst h
    refine completeJudge.bind (fastMers_complete e 31 (by decide) x) fun m hm => ?_
    exact completeJudge.pure (m, sliceWord 0 32 x) ⟨hm, Or.inl rfl⟩
  · rw [dif_neg h]
    exact completeJudge.weaken (fast_complete e w hw x) (fun r hr => ⟨hr.1, Or.inr hr.2⟩)

private def pairWsTailSkip : List ℕ := [17, 25, 29, 31]

private theorem pairWsTailSkip_pos : AllPos pairWsTailSkip := by
  intro w hw
  simp only [pairWsTailSkip, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> omega

def fastToPairVecSkip31 {N : ℕ} (x : Word N) : (ws : List ℕ) → AllPos ws → Circuit K (PairVec ws)
  | [], _ => pure .nil
  | w :: ws, hws => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let (m, f) ← fastPairSkip31 w x
    let rest ← fastToPairVecSkip31 x ws (fun u hu => hws u (List.mem_cons_of_mem w hu))
    return .cons m f rest

def fastToPairVecSkip31Cost (N : ℕ) : List ℕ → Count
  | [] => Count.zero
  | w :: ws => fastPairSkip31Cost N w + fastToPairVecSkip31Cost N ws

def fastToPairVecSkip31Elab (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => fastPairSkip31Elab N w + fastToPairVecSkip31Elab N ws

theorem fastToPairVecSkip31_cost {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws),
      CostIs (fastToPairVecSkip31 x ws hws) (fastToPairVecSkip31Cost N ws)
  | [], _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws =>
    costIs_eq
      (CostIs.bind (fastPairSkip31_cost w x) fun _ =>
       CostIs.bind (fastToPairVecSkip31_cost x ws _) fun _ => CostIs.pure _)
      (by simp [fastToPairVecSkip31Cost, count_add_zero_fs])

theorem fastToPairVecSkip31_elab {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws), ElabSpec (fastToPairVecSkip31 x ws hws) (fastToPairVecSkip31Elab N ws)
  | [], _ => ElabSpec.pure _
  | w :: ws, hws =>
    ElabSpec.eq
      (ElabSpec.bind (fastPairSkip31_elab w x) fun _ =>
       ElabSpec.bind (fastToPairVecSkip31_elab x ws _) fun _ => ElabSpec.pure _)
      (by simp [fastToPairVecSkip31Elab])

theorem fastToPairVecSkip31_checked {aff : Prop} {N : ℕ} {x : Word N}
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x) :
    ∀ (ws : List ℕ) (hws : AllPos ws), Checked aff (fastToPairVecSkip31 x ws hws) PairAffine
  | [], _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws =>
    Checked.bind (fastPairSkip31_checked w hx) fun _ hr =>
    Checked.bind (fastToPairVecSkip31_checked hx ws _) fun _ hrest =>
    Checked.pure _ fun h => ⟨(hr h).1, (hr h).2, hrest h⟩

theorem fastToPairVecSkip31_safe {n N : ℕ} {x : Word N} (hx : ReadsW n x) :
    ∀ (ws : List ℕ) (hws : AllPos ws), Safe n (fastToPairVecSkip31 x ws hws) (fun m v => PairReads m v)
  | [], _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws =>
    Safe.bind (fastPairSkip31_safe w hx) fun _ hm1 r hr =>
    Safe.bind (fastToPairVecSkip31_safe (fun i hi => (hx i hi).mono hm1) ws _) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hr.1 i hi).mono (le_trans hm2 hm3),
       fun i hi => (hr.2 i hi).mono (le_trans hm2 hm3),
       pairReads_mono hm3 hrest⟩

theorem fastToPairVecSkip31_sound (env : Environment K) {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws),
      soundJudge env (fastToPairVecSkip31 x ws hws) (fun v => PairRepresentsSkip 31 env v (wordVal env x : ℤ))
  | [], _ => soundJudge.pure _ trivial
  | w :: ws, hws =>
    soundJudge.bind (fastPairSkip31_sound env w (hws w (List.mem_cons_self ..)) x) fun _ hr =>
    soundJudge.bind (fastToPairVecSkip31_sound env x ws _) fun _ hrest =>
    soundJudge.pure _ ⟨hr.1, hr.2, hrest⟩

theorem fastToPairVecSkip31_complete (env : ProverEnvironment K) {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws),
      completeJudge env (fastToPairVecSkip31 x ws hws)
        (fun v => PairRepresentsSkip 31 env.toEnvironment v (wordVal env.toEnvironment x : ℤ))
  | [], _ => completeJudge.pure _ trivial
  | w :: ws, hws =>
    completeJudge.bind (fastPairSkip31_complete env w (hws w (List.mem_cons_self ..)) x) fun _ hr =>
    completeJudge.bind (fastToPairVecSkip31_complete env x ws _) fun _ hrest =>
    completeJudge.pure _ ⟨hr.1, hr.2, hrest⟩

def fastToRnsSkip31 {N : ℕ} (x : Word N) : Circuit K RnsVal := do
  let p2 := reducePow2 pow2W x
  let taps ← biasPrefix x
  let ((m7, f7), f14) ← Pad.triple 7 256 12549886 x
  let ((m9, f9), f18) ← Pad.triple 9 256 3219124216 x
  let ((m11, f11), f22) ← biasedTriple 11 (by decide) (atPeriod 220 x taps)
  let ((m13, f13), f26) ← biasedTriple 13 (by decide) (atPeriod 208 x taps)
  let (m19, f19) ← Pad.pair 19 246 524287 x
  let (m23, f23) ← Pad.pair 23 252 8388607 x
  let (f16, f24, f12) ← fermTree (atPeriod 192 x taps)
  let restPairs ← fastToPairVecSkip31 x pairWsTailSkip pairWsTailSkip_pos
  return ⟨p2, .cons m7 f7 (.cons m9 f9 (.cons m11 f11 (.cons m13 f13 (.cons m19 f19 (.cons m23 f23 (restPairs)))))), .cons f14 (.cons f18 (.cons f22 (.cons f26 (.cons f16 (.cons f24 (.cons f12 (.nil)))))))⟩

def fastToRnsSkip31Cost (N : ℕ) : Count :=
  prefixCost N + Pad.tripleCost 7 256 12549886 N + Pad.tripleCost 9 256 3219124216 N + biasedTripleCost 11 (tapLen N 220) + biasedTripleCost 13 (tapLen N 208) + Pad.pairCost 19 246 524287 N + Pad.pairCost 23 252 8388607 N + fermTreeCost (tapLen N 192) + fastToPairVecSkip31Cost N pairWsTailSkip

def fastToRnsSkip31Elab (N : ℕ) : ℕ :=
  (N-252+60-1) + Pad.tripleElab 7 256 12549886 N + Pad.tripleElab 9 256 3219124216 N + biasedTripleElab 11 (tapLen N 220) + biasedTripleElab 13 (tapLen N 208) + Pad.pairElab 19 246 524287 N + Pad.pairElab 23 252 8388607 N + fermTreeElab (tapLen N 192) + fastToPairVecSkip31Elab N pairWsTailSkip

theorem fastToRnsSkip31_cost {N : ℕ} (x : Word N) :
    CostIs (fastToRnsSkip31 x) (fastToRnsSkip31Cost N) :=
  costIs_eq
    (CostIs.bind (biasPrefix_cost x) fun taps =>
     CostIs.bind (Pad.triple_cost 7 256 12549886 x) fun _ =>
     CostIs.bind (Pad.triple_cost 9 256 3219124216 x) fun _ =>
     CostIs.bind (biasedTriple_cost 11 (by decide) (atPeriod 220 x taps)) fun _ =>
     CostIs.bind (biasedTriple_cost 13 (by decide) (atPeriod 208 x taps)) fun _ =>
     CostIs.bind (Pad.pair_cost 19 246 524287 x) fun _ =>
     CostIs.bind (Pad.pair_cost 23 252 8388607 x) fun _ =>
     CostIs.bind (fermTree_cost (atPeriod 192 x taps)) fun _ =>
     CostIs.bind (fastToPairVecSkip31_cost x pairWsTailSkip pairWsTailSkip_pos) fun _ => CostIs.pure _)
    (by simp [fastToRnsSkip31Cost, count_add_zero_fs, count_add_assoc_fs])

theorem fastToRnsSkip31_elab {N : ℕ} (x : Word N) :
    ElabSpec (fastToRnsSkip31 x) (fastToRnsSkip31Elab N) :=
  ElabSpec.eq
    (ElabSpec.bind (biasPrefix_elab x) fun taps =>
     ElabSpec.bind (Pad.triple_elab 7 256 12549886 x) fun _ =>
     ElabSpec.bind (Pad.triple_elab 9 256 3219124216 x) fun _ =>
     ElabSpec.bind (biasedTriple_elab 11 (by decide) (atPeriod 220 x taps)) fun _ =>
     ElabSpec.bind (biasedTriple_elab 13 (by decide) (atPeriod 208 x taps)) fun _ =>
     ElabSpec.bind (Pad.pair_elab 19 246 524287 x) fun _ =>
     ElabSpec.bind (Pad.pair_elab 23 252 8388607 x) fun _ =>
     ElabSpec.bind (fermTree_elab (atPeriod 192 x taps)) fun _ =>
     ElabSpec.bind (fastToPairVecSkip31_elab x pairWsTailSkip pairWsTailSkip_pos) fun _ => ElabSpec.pure _)
    (by simp [fastToRnsSkip31Elab, add_assoc])

theorem fastToRnsSkip31_checked {aff : Prop} {N : ℕ} {x : Word N}
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x) :
    Checked aff (fastToRnsSkip31 x) RnsAffine :=
  Checked.bind (biasPrefix_checked hx) fun taps ht =>
  Checked.bind (Pad.triple_checked 7 256 12549886 hx) fun _ h1 =>
  Checked.bind (Pad.triple_checked 9 256 3219124216 hx) fun _ h2 =>
  Checked.bind (biasedTriple_checked 11 (by decide) (fun h => atPeriod_aff 220 (hx h) (ht h))) fun _ h3 =>
  Checked.bind (biasedTriple_checked 13 (by decide) (fun h => atPeriod_aff 208 (hx h) (ht h))) fun _ h4 =>
  Checked.bind (Pad.pair_checked 19 246 524287 hx) fun _ h5 =>
  Checked.bind (Pad.pair_checked 23 252 8388607 hx) fun _ h6 =>
  Checked.bind (fermTree_checked (fun h => atPeriod_aff 192 (hx h) (ht h))) fun _ h7 =>
  Checked.bind (fastToPairVecSkip31_checked hx pairWsTailSkip pairWsTailSkip_pos) fun _ hp =>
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

theorem fastToRnsSkip31_safe {n N : ℕ} {x : Word N} (hx : ReadsW n x) :
    Safe n (fastToRnsSkip31 x) (fun m v => RnsReads m v) :=
  Safe.bind (biasPrefix_safe hx) fun _ hm0 taps ht =>
  Safe.bind (Pad.triple_safe 7 256 12549886 (hx.mono (by omega))) fun _ hm1 _ h1 =>
  Safe.bind (Pad.triple_safe 9 256 3219124216 (hx.mono (by omega))) fun _ hm2 _ h2 =>
  Safe.bind (biasedTriple_safe 11 (by decide) ((atPeriod_read 220 (hx.mono hm0) ht).mono (le_trans hm1 hm2))) fun _ hm3 _ h3 =>
  Safe.bind (biasedTriple_safe 13 (by decide) ((atPeriod_read 208 (hx.mono hm0) ht).mono (le_trans hm1 (le_trans hm2 hm3)))) fun _ hm4 _ h4 =>
  Safe.bind (Pad.pair_safe 19 246 524287 (hx.mono (by omega))) fun _ hm5 _ h5 =>
  Safe.bind (Pad.pair_safe 23 252 8388607 (hx.mono (by omega))) fun _ hm6 _ h6 =>
  Safe.bind (fermTree_safe ((atPeriod_read 192 (hx.mono hm0) ht).mono (le_trans hm1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6))))))) fun _ hm7 _ h7 =>
  Safe.bind (fastToPairVecSkip31_safe (fun i hi => ((hx i hi).mono hm0).mono (le_trans hm1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 hm7))))))) pairWsTailSkip pairWsTailSkip_pos) fun _ hm8 _ hp =>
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

theorem fastToRnsSkip31_sound (env : Environment K) {N : ℕ} (hN : pow2W ≤ N) (x : Word N) :
    soundJudge env (fastToRnsSkip31 x) (fun v => RnsRepresentsSkip 31 env v (wordVal env x : ℤ)) :=
  soundJudge.bind (biasPrefix_sound env x) fun taps ht =>
  soundJudge.bind (Pad.triple_sound env 7 256 12549886 x (by decide) (by decide) (by decide)) fun _ h1 =>
  soundJudge.bind (Pad.triple_sound env 9 256 3219124216 x (by decide) (by decide) (by decide)) fun _ h2 =>
  soundJudge.bind (biasedTriple_sound env 11 (by decide) (atPeriod 220 x taps) _ ((atPeriod_val env 220 (by decide) ht).of_dvd (by decide))) fun _ h3 =>
  soundJudge.bind (biasedTriple_sound env 13 (by decide) (atPeriod 208 x taps) _ ((atPeriod_val env 208 (by decide) ht).of_dvd (by decide))) fun _ h4 =>
  soundJudge.bind (Pad.pair_sound env 19 246 524287 x (by decide) (by decide)) fun _ h5 =>
  soundJudge.bind (Pad.pair_sound env 23 252 8388607 x (by decide) (by decide)) fun _ h6 =>
  soundJudge.bind (fermTree_sound env (atPeriod 192 x taps) _ ((atPeriod_val env 192 (by decide) ht).of_dvd (by decide))) fun _ h7 =>
  soundJudge.bind (fastToPairVecSkip31_sound env x pairWsTailSkip pairWsTailSkip_pos) fun _ hp =>
  soundJudge.pure _
    ⟨by rw [reducePow2, modVal]; push_cast; exact wordVal_sliceWord_zero env pow2W x hN,
     ⟨h1.1,
      Or.inr h1.2.1,
      h2.1,
      Or.inr h2.2.1,
      h3.1,
      Or.inr h3.2.1,
      h4.1,
      Or.inr h4.2.1,
      h5.1,
      Or.inr h5.2,
      h6.1,
      Or.inr h6.2,
      hp⟩,
     ⟨h1.2.2,
      h2.2.2,
      h3.2.2,
      h4.2.2,
      h7.1,
      h7.2.1,
      h7.2.2,
      trivial⟩⟩

theorem fastToRnsSkip31_complete (env : ProverEnvironment K) {N : ℕ} (hN : pow2W ≤ N) (x : Word N) :
    completeJudge env (fastToRnsSkip31 x) (fun v => RnsRepresentsSkip 31 env.toEnvironment v (wordVal env.toEnvironment x : ℤ)) :=
  completeJudge.bind (biasPrefix_complete env x) fun taps ht =>
  completeJudge.bind (Pad.triple_complete env 7 256 12549886 x (by decide) (by decide) (by decide)) fun _ h1 =>
  completeJudge.bind (Pad.triple_complete env 9 256 3219124216 x (by decide) (by decide) (by decide)) fun _ h2 =>
  completeJudge.bind (biasedTriple_complete env 11 (by decide) (atPeriod 220 x taps) _ ((atPeriod_val env.toEnvironment 220 (by decide) ht).of_dvd (by decide))) fun _ h3 =>
  completeJudge.bind (biasedTriple_complete env 13 (by decide) (atPeriod 208 x taps) _ ((atPeriod_val env.toEnvironment 208 (by decide) ht).of_dvd (by decide))) fun _ h4 =>
  completeJudge.bind (Pad.pair_complete env 19 246 524287 x (by decide) (by decide)) fun _ h5 =>
  completeJudge.bind (Pad.pair_complete env 23 252 8388607 x (by decide) (by decide)) fun _ h6 =>
  completeJudge.bind (fermTree_complete env (atPeriod 192 x taps) _ ((atPeriod_val env.toEnvironment 192 (by decide) ht).of_dvd (by decide))) fun _ h7 =>
  completeJudge.bind (fastToPairVecSkip31_complete env x pairWsTailSkip pairWsTailSkip_pos) fun _ hp =>
  completeJudge.pure _
    ⟨by rw [reducePow2, modVal]; push_cast; exact wordVal_sliceWord_zero env.toEnvironment pow2W x hN,
     ⟨h1.1,
      Or.inr h1.2.1,
      h2.1,
      Or.inr h2.2.1,
      h3.1,
      Or.inr h3.2.1,
      h4.1,
      Or.inr h4.2.1,
      h5.1,
      Or.inr h5.2,
      h6.1,
      Or.inr h6.2,
      hp⟩,
     ⟨h1.2.2,
      h2.2.2,
      h3.2.2,
      h4.2.2,
      h7.1,
      h7.2.1,
      h7.2.2,
      trivial⟩⟩





end GF2BatchTileTree.HighWindow
