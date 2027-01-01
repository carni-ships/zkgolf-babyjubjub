import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShadowSelectorReader
import Solution.BabyJubJubScalarMulGF2.TangentSquareNZ

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

open GF2BatchTileTree.ShadowSelectorReader
attribute [local irreducible] shadow508IR weierX3SelectedIR508 witnessPair508 toRns fastToRnsSkip31 wordSquareNZK2
set_option maxHeartbeats 500000

def highX3NZSelected (lam x1 : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (lamR x1R x2R : RnsVal) : Circuit K (Word 254 × RnsVal) := do
  let (x3, k2) ← witnessPair508 (weierX3SelectedIR508 lam x1 flags sign rows offset)
  let x3R ← toRns x3
  let k2R ← fastToRnsSkip31 k2
  wordSquareNZK2 lamR x1R x2R x3R k2R lam k2
  pure (x3, x3R)

private theorem count_add_assoc_nz (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero_nz (a : Count) : a + Count.zero = a := by cases a; rfl

theorem highX3NZSelected_cost (lam x1 : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (lamR x1R x2R : RnsVal) :
    CostIs (highX3NZSelected lam x1 flags sign rows offset lamR x1R x2R) highX3NZCost := by
  unfold highX3NZSelected
  refine costIs_eq (CostIs.bind (witnessPair508_cost _) fun p2 =>
    CostIs.bind (toRns_cost p2.1) fun x3R =>
    CostIs.bind (fastToRnsSkip31_cost p2.2) fun k2R =>
    CostIs.bind (wordSquareNZK2_cost lamR x1R x2R x3R k2R lam p2.2) fun _ =>
    CostIs.pure _) ?_
  dsimp only [highX3NZCost]
  simp only [count_add_assoc_nz, count_add_zero_nz]

theorem highX3NZSelected_elab (lam x1 : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (lamR x1R x2R : RnsVal) :
    ElabSpec (highX3NZSelected lam x1 flags sign rows offset lamR x1R x2R) highX3NZElab := by
  unfold highX3NZSelected
  refine ElabSpec.eq (ElabSpec.bind (witnessPair508_elab _) fun p2 =>
    ElabSpec.bind (toRns_elab p2.1) fun x3R =>
    ElabSpec.bind (fastToRnsSkip31_elab p2.2) fun k2R =>
    ElabSpec.bind (ElabSpec.eq (l₂ := wordSquareNZK2Elab)
      (wordSquareNZK2_elab lamR x1R x2R x3R k2R lam p2.2) rfl) fun _ =>
    ElabSpec.pure _) ?_
  dsimp only [highX3NZElab]; omega

theorem highX3NZSelected_checked {aff : Prop} (lam x1 : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (lamR x1R x2R : RnsVal)
    (hlam : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW lam)
    (hlamR : aff → RnsAffine lamR) (hx1R : aff → RnsAffine x1R) (hx2R : aff → RnsAffine x2R) :
    Checked aff (highX3NZSelected lam x1 flags sign rows offset lamR x1R x2R)
      (fun r => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW r.1 ∧ RnsAffine r.2) := by
  unfold highX3NZSelected
  exact Checked.bind (witnessPair508_checked _ (isIR_weierX3SelectedIR508 lam x1 flags sign rows offset)) fun p2 hp2 =>
    Checked.bind (toRns_checked (fun h => (hp2 h).1)) fun x3R hx3R =>
    Checked.bind (fastToRnsSkip31_checked (fun h => (hp2 h).2)) fun k2R hk2R =>
    Checked.bind (wordSquareNZK2_checked lamR x1R x2R x3R k2R lam p2.2 hlamR hx1R hx2R hx3R hk2R hlam (fun h => (hp2 h).2)) fun _ _ =>
    Checked.pure (p2.1, x3R) (fun h => ⟨(hp2 h).1, hx3R h⟩)

theorem highX3NZSelected_safe {m : ℕ} (lam x1 : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (lamR x1R x2R : RnsVal)
    (hlam : ReadsW m lam) (hx1 : ReadsW m x1) (hf : ReadsW m flags) (hs : Reads m sign)
    (hr : ∀ j (hj : j < 8), ReadsM m rows[j].1 ∧ ReadsM m rows[j].2)
    (hlamR : RnsReads m lamR) (hx1R : RnsReads m x1R) (hx2R : RnsReads m x2R) :
    Safe m (highX3NZSelected lam x1 flags sign rows offset lamR x1R x2R) (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) := by
  unfold highX3NZSelected
  refine Safe.bind (witnessPair508_safe (weierX3SelectedIR508 lam x1 flags sign rows offset) (fun k hk env env' hag =>
    eval_weierX3SelectedIR508_read_invariant lam x1 flags sign rows offset
      (readsW_mono hlam hk) (readsW_mono hx1 hk) (readsW_mono hf hk) (hs.mono hk)
      (fun j hj => ⟨readsM_mono (hr j hj).1 hk, readsM_mono (hr j hj).2 hk⟩) env env' hag)) fun _ hm1 p2 hp2 => ?_
  refine Safe.bind (toRns_safe hp2.1) fun _ hm2 x3R hx3R => ?_
  have h12 := le_trans hm1 hm2
  refine Safe.bind (fastToRnsSkip31_safe (readsW_mono hp2.2 hm2)) fun _ hm3 k2R hk2R => ?_
  have h13 := le_trans h12 hm3
  have h23 := le_trans hm2 hm3
  refine Safe.bind (wordSquareNZK2_safe lamR x1R x2R x3R k2R lam p2.2
    (rnsReads_mono h13 hlamR) (rnsReads_mono h13 hx1R) (rnsReads_mono h13 hx2R)
    (rnsReads_mono hm3 hx3R) hk2R (readsW_mono hlam h13) (readsW_mono hp2.2 h23)) fun _ hm4 _ _ => ?_
  exact Safe.pure (p2.1, x3R) (fun _ hk =>
    ⟨readsW_mono hp2.1 (le_trans (le_trans h23 hm4) hk),
     rnsReads_mono (le_trans (le_trans hm3 hm4) hk) hx3R⟩)

private theorem fq_of_Z_nz {lam x1 x2 x3 k2 : ℕ}
    (h : (lam : ℤ) * (lam : ℤ) - ((x1 : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) -
      (q : ℤ) * (k2 : ℤ) + 4 * (q : ℤ) = 0) :
    (x3 : Fq) = (lam : Fq) ^ 2 - (x1 : Fq) - (x2 : Fq) := by
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq0, zero_mul, sub_zero, mul_zero, add_zero] at hc
  linear_combination -hc

theorem highX3NZSelected_complete (env : ProverEnvironment K) (lam x1 x2 : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ) (lamR x1R x2R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx1 : wordVal env.toEnvironment x1 < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hoff : offset + 254 ≤ 508)
    (hpoint : ∀ i (hi : i < 254), ((shadow508IR flags sign rows).eval env)[offset+i]'(by omega) = x2[i].eval env.toEnvironment)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx1R : RnsRepresents env.toEnvironment x1R (wordVal env.toEnvironment x1))
    (hx2R : RnsRepresents env.toEnvironment x2R (wordVal env.toEnvironment x2)) :
    completeJudge env (highX3NZSelected lam x1 flags sign rows offset lamR x1R x2R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) ^ 2 - (wordVal env.toEnvironment x1 : Fq) - (wordVal env.toEnvironment x2 : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold highX3NZSelected
  have hspec := weierX3Raw_spec hlam hx1 hx2
  have hquot := weierX3Raw_quotient_lt254 hlam hx1 hx2
  have hagree := eval_weierX3SelectedIR508_agrees_pointwise lam x1 x2 flags sign rows offset env hoff hpoint
  have heval := eval_weierX3IR508 lam x1 x2 env
  rcases hraw : weierX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2) with ⟨vx3, vk2⟩
  rw [hraw] at hspec hquot
  dsimp only at hspec hquot
  have heval' : (weierX3SelectedIR508 lam x1 flags sign rows offset).eval env = pairBitsVec508 vx3 vk2 := by
    rw [hagree, heval]; unfold weierX3Value508; have hraw' := hraw; unfold weierX3Raw at hraw'; dsimp only at hraw'; rcases Prod.mk.inj hraw' with ⟨h1, h2⟩; rw [h1, h2]
  clear heval; rename' heval' => heval
  refine completeJudge.bind (witnessPair508_complete env _ (lt_trans hspec.1 q_lt_2_254) hquot heval) fun p2 hp2 => ?_
  have hx3lt : wordVal env.toEnvironment p2.1 < q := by rw [hp2.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q =
      wordVal env.toEnvironment p2.2 * q + wordVal env.toEnvironment p2.1 +
      wordVal env.toEnvironment x1 + wordVal env.toEnvironment x2 := by
    rw [hp2.1, hp2.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      ((wordVal env.toEnvironment x1 : ℤ) + ((wordVal env.toEnvironment x2 : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ))) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + 4 * (q : ℤ) = 0 := by
    have hgen : ∀ a b c d e f : ℕ, a * a + 4 * f = e * f + d + b + c →
        (a : ℤ) * a - (b + (c + d)) - f * e + 4 * f = 0 := by
      intro a b c d e f h; zify at h; linarith only [h]
    exact hgen _ _ _ _ _ _ hnat
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) p2.1) fun x3R hx3R => ?_
  refine completeJudge.bind (fastToRnsSkip31_complete env (by simp [pow2W]) p2.2) fun k2R hk2R => ?_
  refine completeJudge.bind (wordSquareNZK2_complete_skip env lamR x1R x2R x3R k2R lam x1 x2 p2.1 p2.2
    (rnsRepresents_skip 31 env.toEnvironment hlamR) (rnsRepresents_skip 31 env.toEnvironment hx1R)
    (rnsRepresents_skip 31 env.toEnvironment hx2R) (rnsRepresents_skip 31 env.toEnvironment hx3R)
    hk2R heqZ) fun _ _ => ?_
  refine completeJudge.pure (p2.1, x3R) ⟨hx3lt, ?_, hx3R⟩
  exact fq_of_Z_nz heqZ

theorem highX3NZSelected_semantic_sound (env : Environment K) (lam x1 : Word 254) (flags : Word 8) (sign : Wire) (rows : Vector (MontWire × MontWire) 8) (offset : ℕ)
    (lamR x1R x2R : RnsVal) (x2val : ℕ) (hx2bound : x2val < 2^254)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hx1R : RnsRepresents env x1R (wordVal env x1))
    (hx2R : RnsRepresents env x2R x2val) :
    soundJudge env (highX3NZSelected lam x1 flags sign rows offset lamR x1R x2R) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env lam : Fq)^2 - (wordVal env x1 : Fq) - x2val ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold highX3NZSelected
  refine soundJudge.bind (witnessPair508_sound env _) fun p2 _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) p2.1) fun x3R hx3R => ?_
  refine soundJudge.bind (fastToRnsSkip31_sound env (by simp [pow2W]) p2.2) fun k2R hk2R => ?_
  refine soundJudge.bind (wordSquareNZK2_semantic_sound_skip env lamR x1R x2R x3R k2R lam x1 p2.1 p2.2 x2val hx2bound
    (rnsRepresents_skip 31 env hlamR) (rnsRepresents_skip 31 env hx1R)
    (rnsRepresents_skip 31 env hx2R) (rnsRepresents_skip 31 env hx3R) hk2R) fun _ heq => ?_
  refine soundJudge.pure (p2.1, x3R) ⟨?_, hx3R⟩
  have hc := congrArg (Int.cast : ℤ → Fq) heq
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq0, zero_mul, sub_zero, mul_zero, add_zero] at hc
  linear_combination -hc








end GF2BatchTileTree.HighWindow
