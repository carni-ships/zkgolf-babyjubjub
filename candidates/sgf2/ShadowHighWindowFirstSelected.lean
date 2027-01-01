import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.DeferredFirstBounds
import Solution.BabyJubJubScalarMulGF2.DeferredFirstComplete
import Solution.BabyJubJubScalarMulGF2.DeferredSlopeCore
import Solution.BabyJubJubScalarMulGF2.HighWindowFirst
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
import Solution.BabyJubJubScalarMulGF2.NineReceiver
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
import Solution.BabyJubJubScalarMulGF2.SelectedCore
import Solution.BabyJubJubScalarMulGF2.SemanticBound
import Solution.BabyJubJubScalarMulGF2.ShadowAddLamReader
import Solution.BabyJubJubScalarMulGF2.DoubleYHint
import Solution.BabyJubJubScalarMulGF2.ShadowHighX3Selected

namespace GF2BatchTileTree.HighWindowFirstSelected
open Challenge.F2Bits Challenge.WitgenIR Challenge.CostR1CS Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Core GF2Arith GF2Witgen GF2WitgenRns GF2MontRnsStep GF2RnsVec GF2RnsExtra WeierRnsStep WeierWitgen GF2MontHelpers
open GF2BatchTileTree.HighWindow GF2BatchTileTree.ShadowAddLamReader GF2BatchTileTree.ShadowSelectorReader
open GF2BatchTileTree
open Solution.BabyJubJubScalarMulGF2.HighWindowFirst
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
attribute [local irreducible] shadow508IR
attribute [local irreducible] DeferredBounds.T DeferredBounds.B DeferredBounds.Q DeferredBounds.C32
attribute [local irreducible] NineRow.receiver fastToRns rnsSub witnessPair510 allocWord highX3NZSelected selectedAddLamFirstHintIR

/-- The original first-step constraints with selector-backed witness IRs. -/
def circuit (xp : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (h : DoubleYHint.Hint)
    (xpR rawYR uR vR : RnsVal) : Circuit K ((Word 254 × RnsVal) × (Word 254 × RnsVal)) := do
  let denR ← rnsSub uR xpR
  let (m, k) ← witnessPair510 (selectedAddLamFirstHintIR xp flags sign rows h)
  DeferredGuard.guard k[253] k[254] k[255] (0 : Wire)
  let mR ← fastToRns m
  let kR ← fastToRns k
  NineRow.receiver mR denR rawYR vR kR
  let z ← highX3NZSelected m xp flags sign rows 0 mR xpR uR
  pure ((m,mR),z)

private theorem assoc (a b c : Count) : (a+b)+c = a+(b+c) := by cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem add_zero (a : Count) : a + Count.zero = a := by cases a; rfl

theorem circuit_cost (xp : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (h : DoubleYHint.Hint) (xpR rawYR uR vR : RnsVal) :
    CostIs (circuit xp flags sign rows h xpR rawYR uR vR) cost := by
  unfold circuit
  refine costIs_eq (CostIs.bind (rnsSub_cost uR xpR) fun denR =>
    CostIs.bind (witnessPair510_cost _) fun mk =>
    CostIs.bind (DeferredGuard.guard_cost _ _ _ _) fun _ =>
    CostIs.bind (fastToRns_cost mk.1) fun mR =>
    CostIs.bind (fastToRns_cost mk.2) fun kR =>
    CostIs.bind (NineRow.receiver_cost mR denR rawYR vR kR) fun _ =>
    CostIs.bind (highX3NZSelected_cost mk.1 xp flags sign rows 0 mR xpR uR) fun z =>
    CostIs.pure ((mk.1,mR),z)) (by simp only [cost, assoc, add_zero])


theorem circuit_elab (xp : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (h : DoubleYHint.Hint) (xpR rawYR uR vR : RnsVal) :
    ElabSpec (circuit xp flags sign rows h xpR rawYR uR vR) elabCount := by
  unfold circuit
  refine ElabSpec.eq (ElabSpec.bind (rnsSub_elab uR xpR) fun denR =>
    ElabSpec.bind (witnessPair510_elab _) fun mk =>
    ElabSpec.bind (DeferredGuard.guard_elab _ _ _ _) fun _ =>
    ElabSpec.bind (fastToRns_elab mk.1) fun mR =>
    ElabSpec.bind (fastToRns_elab mk.2) fun kR =>
    ElabSpec.bind (NineRow.receiver_elab mR denR rawYR vR kR) fun _ =>
    ElabSpec.bind (highX3NZSelected_elab mk.1 xp flags sign rows 0 mR xpR uR) fun z =>
    ElabSpec.pure ((mk.1,mR),z)) (by simp only [elabCount, Nat.add_assoc, Nat.add_zero])


theorem circuit_semantic_sound (env : Environment K) (xp : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (h : DoubleYHint.Hint)
    (xpR rawYR uR vR : RnsVal) (y : ℤ) (uval vval : ℕ)
    (hubound : uval < 2 ^ 254) (hvbound : vval < 2 ^ 254)
    (hxp : RnsRepresents env xpR (wordVal env xp)) (hy : RnsRepresents env rawYR y)
    (hu : RnsRepresents env uR (uval)) (hv : RnsRepresents env vR ((vval : ℤ) + (NineRow.offset : ℤ)))
    (hybound : |y| ≤ DeferredBounds.B) :
    soundJudge env (circuit xp flags sign rows h xpR rawYR uR vR) (fun r =>
      (∃ k : Word 256, (wordVal env r.1.1 : ℤ) * ((uval : ℤ) - wordVal env xp) + y - vval -
        (Specs.BabyJubJub.q : ℤ) * wordVal env k + (dblBiasQ : ℤ) = 0) ∧
      (wordVal env r.2.1 : Specs.BabyJubJub.Fq) = (wordVal env r.1.1 : Specs.BabyJubJub.Fq)^2 - wordVal env xp - uval ∧
      RnsRepresents env r.1.2 (wordVal env r.1.1) ∧ RnsRepresents env r.2.2 (wordVal env r.2.1)) := by
  unfold circuit
  refine soundJudge.bind (rnsSub_sound env hu hxp) fun denR hden => ?_
  refine soundJudge.bind (witnessPair510_sound env _) fun mk _ => ?_
  refine soundJudge.bind (DeferredGuard.guard_sound env mk.2[253] mk.2[254] mk.2[255] (0 : Wire)) fun _ hg => ?_
  have hguard : 2^253 ≤ wordVal env mk.2 := (DeferredGuard.word_guard256_iff env mk.2).mp hg
  refine soundJudge.bind (fastToRns_sound env (by simp [pow2W]) mk.1) fun mR hm => ?_
  refine soundJudge.bind (fastToRns_sound env (by simp [pow2W]) mk.2) fun kR hk => ?_
  refine soundJudge.bind (NineRow.receiver_sound env mR denR rawYR vR kR _ _ _ _ _ hm hden hy hv hk
    (DeferredFirstCore.first_bound_semantic_guarded env mk.1 xp uval vval mk.2 y hubound hvbound hybound hguard)) fun _ heq => ?_
  refine soundJudge.bind (highX3NZSelected_semantic_sound env mk.1 xp flags sign rows 0 mR xpR uR uval hubound hm hxp hu) fun z hz => ?_
  exact soundJudge.pure ((mk.1,mR),z) ⟨⟨mk.2,heq⟩, hz.1, hm, hz.2⟩

theorem circuit_checked {aff : Prop} (xp : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (h : DoubleYHint.Hint)
    (xpR rawYR uR vR : RnsVal)
    (hxpR : aff → RnsAffine xpR) (hyR : aff → RnsAffine rawYR)
    (huR : aff → RnsAffine uR) (hvR : aff → RnsAffine vR) :
    Checked aff (circuit xp flags sign rows h xpR rawYR uR vR)
      (fun r => GF2Core.AffineW r.1.1 ∧ RnsAffine r.1.2 ∧ GF2Core.AffineW r.2.1 ∧ RnsAffine r.2.2) := by
  unfold circuit
  refine Checked.bind (rnsSub_checked huR hxpR) fun den hden => ?_
  refine Checked.bind (witnessPair510_checked _ (isIR_selectedAddLamFirstHintIR xp flags sign rows h)) fun mk hmk => ?_
  refine Checked.bind (DeferredGuard.guard_checked _ _ _ _
    (fun h => (hmk h).2 253 (by decide)) (fun h => (hmk h).2 254 (by decide))
    (fun h => (hmk h).2 255 (by decide)) (fun _ => affine_const 0)) fun _ _ => ?_
  refine Checked.bind (fastToRns_checked (fun h => (hmk h).1)) fun mR hmR => ?_
  refine Checked.bind (fastToRns_checked (fun h => (hmk h).2)) fun kR hkR => ?_
  refine Checked.bind (NineRow.receiver_checked mR den rawYR vR kR hmR hden hyR hvR hkR) fun _ _ => ?_
  refine Checked.bind (highX3NZSelected_checked mk.1 xp flags sign rows 0 mR xpR uR (fun h => (hmk h).1) hmR hxpR huR) fun z hz => ?_
  exact Checked.pure ((mk.1,mR),z) (fun h => ⟨(hmk h).1, hmR h, (hz h).1, (hz h).2⟩)

private theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') : ReadsW m' w := fun i hi => (hw i hi).mono h

theorem circuit_safe {k : ℕ} (xp : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (h : DoubleYHint.Hint)
    (xpR rawYR uR vR : RnsVal)
    (hxp : ReadsW k xp) (hh : h.Reads k) (hf : ReadsW k flags) (hs : Reads k sign)
    (hr : ∀ j (hj : j < 8), ReadsM k rows[j].1 ∧ ReadsM k rows[j].2)
(hxpR : RnsReads k xpR) (hyR : RnsReads k rawYR)
    (huR : RnsReads k uR) (hvR : RnsReads k vR) :
    Safe k (circuit xp flags sign rows h xpR rawYR uR vR)
      (fun k r => ReadsW k r.1.1 ∧ RnsReads k r.1.2 ∧ ReadsW k r.2.1 ∧ RnsReads k r.2.2) := by
  unfold circuit
  refine Safe.bind (rnsSub_safe huR hxpR) fun k1 h1 den hden => ?_
  refine Safe.bind (witnessPair510_safe (selectedAddLamFirstHintIR xp flags sign rows h)
    (fun k' hk env env' hag => eval_selectedAddLamFirstHintIR_read_invariant xp yp flags sign rows helper
      (readsW_mono hxp (by omega)) (readsW_mono hyp (by omega)) (readsW_mono hh (by omega))
      (readsW_mono hf (by omega)) (hs.mono (by omega))
      (fun j hj => ⟨readsM_mono (hr j hj).1 (by omega), readsM_mono (hr j hj).2 (by omega)⟩)
      env env' hag)) fun k2 h2 mk hmk => ?_
  refine Safe.bind (DeferredGuard.guard_safe _ _ _ _
    (hmk.2 253 (by decide)) (hmk.2 254 (by decide)) (hmk.2 255 (by decide))
    (Reads.const _ (0 : K))) fun k2g h2g _ _ => ?_
  refine Safe.bind (fastToRns_safe (readsW_mono hmk.1 (by omega))) fun k3 h3 mR hmR => ?_
  refine Safe.bind (fastToRns_safe (readsW_mono hmk.2 (by omega))) fun k4 h4 kR hkR => ?_
  refine Safe.bind (NineRow.receiver_safe mR den rawYR vR kR
    (rnsReads_mono (by omega) hmR) (rnsReads_mono (by omega) hden)
    (rnsReads_mono (by omega) hyR) (rnsReads_mono (by omega) hvR) hkR) fun k6 h6 _ _ => ?_
  refine Safe.bind (highX3NZSelected_safe mk.1 xp flags sign rows 0 mR xpR uR
    (readsW_mono hmk.1 (by omega)) (readsW_mono hxp (by omega))
    (readsW_mono hf (by omega)) (hs.mono (by omega))
    (fun j hj => ⟨readsM_mono (hr j hj).1 (by omega), readsM_mono (hr j hj).2 (by omega)⟩)
    (rnsReads_mono (by omega) hmR) (rnsReads_mono (by omega) hxpR) (rnsReads_mono (by omega) huR)) fun k7 h7 z hz => ?_
  exact Safe.pure ((mk.1,mR),z) fun _ hk =>
    ⟨readsW_mono hmk.1 (by omega), rnsReads_mono (by omega) hmR,
      readsW_mono hz.1 hk, rnsReads_mono hk hz.2⟩


theorem circuit_complete (env : ProverEnvironment K) (xp u v : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (h : DoubleYHint.Hint)
    (xpR rawYR uR vR : RnsVal) (y : ℤ)
    (hxp : wordVal env.toEnvironment xp < Specs.BabyJubJub.q)
    (hh : h.LtQ env.toEnvironment)
    (hyp : (DoubleYHint.rawPair h env).1 < Specs.BabyJubJub.q)
    (hu : wordVal env.toEnvironment u < Specs.BabyJubJub.q)
    (hpointU : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval env)[i]'(by omega) = u[i].eval env.toEnvironment)
    (hpointV : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval env)[254+i]'(by omega) = v[i].eval env.toEnvironment)
    (hv : wordVal env.toEnvironment v < Specs.BabyJubJub.q)
    (hne : (wordVal env.toEnvironment xp : Specs.BabyJubJub.Fq) ≠ (wordVal env.toEnvironment u : Specs.BabyJubJub.Fq))
    (hxpR : RnsRepresents env.toEnvironment xpR (wordVal env.toEnvironment xp))
    (hyR : RnsRepresents env.toEnvironment rawYR y)
    (huR : RnsRepresents env.toEnvironment uR (wordVal env.toEnvironment u))
    (hvR : RnsRepresents env.toEnvironment vR ((wordVal env.toEnvironment v : ℤ) + (NineRow.offset : ℤ)))
    (hy : |y| ≤ DeferredBounds.Q*DeferredBounds.Q+DeferredBounds.Q)
    (hraw : y = ((DoubleYHint.rawPair h env).1 : ℤ) + (Specs.BabyJubJub.q : ℤ) *
      (((DoubleYHint.rawPair h env).2 : ℤ) - 2^254)) :
    completeJudge env (circuit xp flags sign rows h xpR rawYR uR vR) (fun r =>
      wordVal env.toEnvironment r.1.1 < Specs.BabyJubJub.q ∧
      wordVal env.toEnvironment r.2.1 < Specs.BabyJubJub.q ∧
      RnsRepresents env.toEnvironment r.1.2 (wordVal env.toEnvironment r.1.1) ∧
      RnsRepresents env.toEnvironment r.2.2 (wordVal env.toEnvironment r.2.1)) := by
  unfold circuit
  set E := env.toEnvironment
  refine completeJudge.bind (rnsSub_complete env huR hxpR) fun den hden => ?_
  have hden_ne : (0 : ℕ) = 0 →
      (if (0 : ℕ) = 0 then (wordVal E u : Specs.BabyJubJub.Fq) - (wordVal E xp : Specs.BabyJubJub.Fq)
       else 2 * ((DoubleYHint.rawPair h env).1 : Specs.BabyJubJub.Fq)) ≠ 0 := by
    intro _; rw [if_pos rfl]; exact sub_ne_zero.mpr (Ne.symm hne)
  have hspec := weierAddLamRaw_spec hxp hyp hu hv hden_ne
  have hagree := eval_selectedAddLamFirstHintIR_agrees_pointwise xp u v flags sign rows h env hpointU hpointV
  have heval := FusedWholeHint.eval_weierAddLamFirstHintIR xp u v 0 0 h (WeierWitgenHint.rawDigits_rem_len h) env
  rw [← hagree] at heval
  unfold weierAddLamFirstValue at heval
  have hz : ((0 : Wire).eval E).val = 0 := rfl
  simp only [← show E = env.toEnvironment from rfl, hz] at heval
  rcases hraw' : weierAddLamRaw (wordVal E xp) ((DoubleYHint.rawPair h env).1) (wordVal E u) (wordVal E v) 0 0 with ⟨vm,vk⟩
  rw [hraw'] at hspec heval
  dsimp only at hspec heval
  have hkwlt : (vk + (DoubleYHint.rawPair h env).2 + 3 * 2^254) % 2^256 < 2^256 :=
    Nat.mod_lt _ (by norm_num)
  refine completeJudge.bind (witnessPair510_complete env _ (lt_trans hspec.1 q_lt_2_254) hkwlt heval) fun mk hmk => ?_
  have hmlt : wordVal E mk.1 < Specs.BabyJubJub.q := by rw [hmk.1]; exact hspec.1
  have heq_vk : (vm : ℤ) * ((wordVal E u : ℤ) - wordVal E xp) + (DoubleYHint.rawPair h env).1 - wordVal E v -
      (Specs.BabyJubJub.q : ℤ) * (vk : ℤ) + (dblBiasQ : ℤ) = 0 := by
    have hs := hspec.2.2
    have hs' := congrArg Int.ofNat hs
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ↓reduceIte] at hs'
    dsimp only [E] at hs' ⊢
    change (vm : ℤ) * wordVal E u + (DoubleYHint.rawPair h env).1 + (dblBiasQ : ℤ) =
      (vk : ℤ) * (Specs.BabyJubJub.q : ℤ) + ((vm : ℤ) * wordVal E xp + wordVal E v) at hs'
    linear_combination hs'
  have hq : 0 ≤ DeferredBounds.Q := by unfold DeferredBounds.Q; positivity
  have hm0 : 0 ≤ (vm : ℤ) := Int.natCast_nonneg _
  have hxp0 : 0 ≤ (wordVal E xp : ℤ) := Int.natCast_nonneg _
  have hu0 : 0 ≤ (wordVal E u : ℤ) := Int.natCast_nonneg _
  have hv0 : 0 ≤ (wordVal E v : ℤ) := Int.natCast_nonneg _
  have hm1 : (vm : ℤ) ≤ DeferredBounds.Q := by unfold DeferredBounds.Q; exact le_of_lt (Int.ofNat_lt.mpr hspec.1)
  have hx1 : (wordVal E xp : ℤ) ≤ DeferredBounds.Q := by unfold DeferredBounds.Q; exact le_of_lt (Int.ofNat_lt.mpr hxp)
  have hu1 : (wordVal E u : ℤ) ≤ DeferredBounds.Q := by unfold DeferredBounds.Q; exact le_of_lt (Int.ofNat_lt.mpr hu)
  have hv1 : (wordVal E v : ℤ) ≤ DeferredBounds.Q := by unfold DeferredBounds.Q; exact le_of_lt (Int.ofNat_lt.mpr hv)
  have hp : |(vm : ℤ) * ((wordVal E u : ℤ) - wordVal E xp)| ≤ DeferredBounds.Q*DeferredBounds.Q := by
    rw [abs_le]; constructor <;> nlinarith
  have hrange := DeferredFirstBounds.honest_range
    ((vm : ℤ) * ((wordVal E u : ℤ) - wordVal E xp)) y (wordVal E v)
    ((DoubleYHint.rawPair h env).1) (vk : ℤ) ((DoubleYHint.rawPair h env).2) hp hy ⟨hv0,hv1⟩ (by
    simpa only [DeferredBounds.Q, DeferredBounds.firstBias] using heq_vk) (by
    simpa only [DeferredBounds.Q, DeferredBounds.T] using hraw)
  have hlo : 2^254 ≤ vk + (DoubleYHint.rawPair h env).2 := by
    have h := hrange.1
    unfold DeferredBounds.T at h
    exact_mod_cast (show (2^254 : ℤ) ≤ (vk : ℤ) + (DoubleYHint.rawPair h env).2 by linarith)
  have hhi : vk + (DoubleYHint.rawPair h env).2 - 2^254 < 2^256 := by
    have h := hrange.2
    unfold DeferredBounds.T at h
    have hsub : ((vk + (DoubleYHint.rawPair h env).2 - 2^254 : ℕ) : ℤ) =
        (vk : ℤ) + (DoubleYHint.rawPair h env).2 - 2^254 := by rw [Nat.cast_sub hlo]; push_cast; rfl
    rw [← hsub] at h
    exact_mod_cast h
  have hval : wordVal E mk.2 = vk + (DoubleYHint.rawPair h env).2 - 2^254 := by
    rw [hmk.2]
    have hsmod : (vk + (DoubleYHint.rawPair h env).2 + 3 * 2^254) % 2^256 =
        vk + (DoubleYHint.rawPair h env).2 - 2^254 := by
      have hp256 : (2:ℕ)^256 = 4 * 2^254 := by
        rw [show (256:ℕ) = 2 + 254 by decide, pow_add]
        norm_num
      have heqadd : vk + (DoubleYHint.rawPair h env).2 + 3 * 2^254 =
          (vk + (DoubleYHint.rawPair h env).2 - 2^254) + 2^256 := by
        rw [hp256]; omega
      rw [heqadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hsmod
  have hgrange := DeferredFirstBounds.honest_guard_range
    ((vm : ℤ) * ((wordVal E u : ℤ) - wordVal E xp)) y (wordVal E v)
    ((DoubleYHint.rawPair h env).1) (vk : ℤ) ((DoubleYHint.rawPair h env).2) hp hy ⟨hv0,hv1⟩ (by
    simpa only [DeferredBounds.Q, DeferredBounds.firstBias] using heq_vk) (by
    simpa only [DeferredBounds.Q, DeferredBounds.T] using hraw)
  have hguard : 2^253 ≤ wordVal E mk.2 := by
    have h1 := hgrange.1
    unfold DeferredBounds.T at h1
    have h2 : ((wordVal E mk.2 : ℕ) : ℤ) = (vk : ℤ) + ((DoubleYHint.rawPair h env).2 : ℤ) - (2^254 : ℤ) := by
      rw [hval, Nat.cast_sub hlo]; push_cast; ring
    have h3 : (2^253 : ℤ) ≤ ((wordVal E mk.2 : ℕ) : ℤ) := by linarith
    exact_mod_cast h3
  refine completeJudge.bind (DeferredGuard.guard_complete env (mk.2.get ⟨253, by decide⟩) (mk.2.get ⟨254, by decide⟩) (mk.2.get ⟨255, by decide⟩) (0 : Wire)
    ((DeferredGuard.word_guard256_iff E mk.2).mpr hguard)) fun _ _ => ?_
  refine completeJudge.bind (fastToRns_complete env (by simp [pow2W]) mk.1) fun mR hmR => ?_
  refine completeJudge.bind (fastToRns_complete env (by simp [pow2W]) mk.2) fun kR hkR => ?_
  have heq' : (wordVal E mk.1 : ℤ) * ((wordVal E u : ℤ) - wordVal E xp) + y - wordVal E v -
      (Specs.BabyJubJub.q : ℤ) * wordVal E mk.2 + (dblBiasQ : ℤ) = 0 := by
    have hs : (wordVal E mk.2 : ℤ) = (vk : ℤ) + (DoubleYHint.rawPair h env).2 - 2^254 := by
      rw [hval, Nat.cast_sub hlo]; push_cast; rfl
    rw [hmk.1, hs, hraw]
    linear_combination heq_vk
  refine completeJudge.bind (NineRow.receiver_complete env mR den rawYR vR kR _ _ _ _ _ hmR hden hyR hvR hkR heq') fun _ _ => ?_
  refine completeJudge.bind (highX3NZSelected_complete env mk.1 xp u flags sign rows 0 mR xpR uR hmlt hxp hu (by omega) (by simpa only [Nat.zero_add] using hpointU) hmR hxpR huR) fun z hz => ?_
  exact completeJudge.pure ((mk.1,mR),z) ⟨hmlt,hz.1,hmR,hz.2.2⟩







end GF2BatchTileTree.HighWindowFirstSelected
