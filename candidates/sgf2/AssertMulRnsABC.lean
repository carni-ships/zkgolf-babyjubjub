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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.MontToEdOpt
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace OptOther15

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem count_add_assoc_abc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change Count.mk _ _ = Count.mk _ _
  simp [Nat.add_assoc]

private theorem list_sum_one_abc (a : ℤ) : ([a] : List ℤ).sum = a := by
  rw [List.sum_cons, List.sum_nil, add_zero]

private theorem q_lt_49_248_Z_abc : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := by
  have : q < 49 * 2 ^ 248 := by decide
  exact_mod_cast this

set_option exponentiation.threshold 600 in
private theorem rnsLimitTrunc29_gt_100_abc : 100 * 2 ^ 502 < rnsLimitTrunc 29 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

set_option exponentiation.threshold 600 in
private theorem mulModEq_abs_bound29_abc {a b c k : ℕ}
    (ha : a < 2 ^ 254) (hb : b < q) (hc : c < 2 ^ 254) (hk : k < 2 ^ 254) :
    2 * |(a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)| < (rnsLimitTrunc 29 : ℤ) := by
  set E : ℤ := (a : ℤ) * (b : ℤ) - (c : ℤ) - (q : ℤ) * (k : ℤ)
  have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (q : ℤ) := by exact_mod_cast hb
  have hcZ : (c : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hc
  have hkZ : (k : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hk
  have hqZ : (q : ℤ) < 49 * (2 ^ 248 : ℤ) := q_lt_49_248_Z_abc
  have hab : (a : ℤ) * (b : ℤ) < (q : ℤ) * (2 ^ 254 : ℤ) := by
    calc (a : ℤ) * (b : ℤ) < (2 ^ 254 : ℤ) * (q : ℤ) :=
          mul_lt_mul'' haZ hbZ (by positivity) (by positivity)
      _ = (q : ℤ) * (2 ^ 254 : ℤ) := mul_comm _ _
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (show 0 < q by decide)
  have hqk : (q : ℤ) * (k : ℤ) < (q : ℤ) * (2 ^ 254 : ℤ) :=
    mul_lt_mul_of_pos_left hkZ hqpos
  have hc0 : 0 ≤ (c : ℤ) := by positivity
  have hqk0 : 0 ≤ (q : ℤ) * (k : ℤ) := by positivity
  have hab0 : 0 ≤ (a : ℤ) * (b : ℤ) := by positivity
  have hq254 : (q : ℤ) * (2 ^ 254 : ℤ) < 49 * (2 ^ 502 : ℤ) := by
    calc (q : ℤ) * (2 ^ 254 : ℤ) < (49 * (2 ^ 248 : ℤ)) * (2 ^ 254 : ℤ) :=
          mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 49 * (2 ^ 502 : ℤ) := by rw [mul_assoc, ← pow_add]
  have hupper : E < 49 * (2 ^ 502 : ℤ) := by
    dsimp [E]; linarith [hab, hc0, hqk0, hq254]
  have hlower : -E < 49 * (2 ^ 502 : ℤ) + (2 ^ 254 : ℤ) := by
    have h1 : -E ≤ (c : ℤ) + (q : ℤ) * (k : ℤ) := by dsimp [E]; linarith [hab0]
    linarith [hqk, hcZ, hq254]
  have hsmall : (2 : ℤ) ^ 254 < 2 ^ 502 := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide) (by decide)
  have habs : |E| < 50 * (2 ^ 502 : ℤ) := by
    rw [abs_lt]; constructor
    · linarith [hlower, hsmall]
    · linarith [hupper]
  have h2 : 2 * |E| < 100 * (2 ^ 502 : ℤ) := by linarith
  have hL : 100 * (2 ^ 502 : ℤ) < (rnsLimitTrunc 29 : ℤ) := by exact_mod_cast rnsLimitTrunc29_gt_100_abc
  linarith

def assertMulModEqRnsABC254 (aRns bRns cRns : RnsVal) (k : Word 254) : Circuit K Unit := do
  let kR ← toRns k
  rnsAssertQuadLinZeroP2 (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bRns) [] [cRns] kR q 0

def assertMulModEqRnsABC254Cost : Count :=
  toRnsCost 254 + rnsAssertQuadLinZeroP2Cost 29 .mul 0 1 q 0

def assertMulModEqRnsABC254Elab : ℕ :=
  toRnsElab 254 + rnsAssertQuadLinZeroP2Elab 29 .mul 0 1 q 0

theorem assertMulModEqRnsABC254_cost (aRns bRns cRns : RnsVal) (k : Word 254) :
    CostIs (assertMulModEqRnsABC254 aRns bRns cRns k) assertMulModEqRnsABC254Cost :=
  costIs_eq
    (CostIs.bind (toRns_cost k) fun kR =>
     costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 29 .mul 0 1 q 0)
       (rnsAssertQuadLinZeroP2_cost (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bRns) [] [cRns] kR q 0) rfl)
    (by simp only [assertMulModEqRnsABC254Cost, count_add_assoc_abc])

theorem assertMulModEqRnsABC254_elab (aRns bRns cRns : RnsVal) (k : Word 254) :
    ElabSpec (assertMulModEqRnsABC254 aRns bRns cRns k) assertMulModEqRnsABC254Elab :=
  ElabSpec.eq
    (ElabSpec.bind (toRns_elab k) fun kR =>
     ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 29 .mul 0 1 q 0)
       (rnsAssertQuadLinZeroP2_elab (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bRns) [] [cRns] kR q 0) rfl)
    (by simp only [assertMulModEqRnsABC254Elab, Nat.add_assoc])

theorem assertMulModEqRnsABC254_checked {aff : Prop} (aRns bRns cRns : RnsVal) (k : Word 254)
    (haR : aff → RnsAffine aRns) (hbR : aff → RnsAffine bRns)
    (hcR : aff → RnsAffine cRns) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertMulModEqRnsABC254 aRns bRns cRns k) (fun _ => True) :=
  Checked.bind (toRns_checked hk) fun kR hkR =>
  rnsAssertQuadLinZeroP2_checked (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bRns) [] [cRns] kR q 0
    (fun h => ⟨haR h, hbR h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp at hx; subst hx; exact hcR h) hkR

theorem assertMulModEqRnsABC254_safe {m : ℕ} (aRns bRns cRns : RnsVal) (k : Word 254)
    (haR : RnsReads m aRns) (hbR : RnsReads m bRns)
    (hcR : RnsReads m cRns) (hk : ReadsW m k) :
    Safe m (assertMulModEqRnsABC254 aRns bRns cRns k) (fun _ _ => True) :=
  Safe.bind (toRns_safe hk) fun _ hm1 kR hkR =>
  rnsAssertQuadLinZeroP2_safe (pw := 29) (by decide) (by simp [pow2W]) (.mul aRns bRns) [] [cRns] kR q 0
    ⟨rnsReads_mono hm1 haR, rnsReads_mono hm1 hbR⟩
    (fun _ hx => by simp at hx)
    (fun x hx => by simp at hx; subst hx; exact rnsReads_mono hm1 hcR) hkR

theorem assertMulModEqRnsABC254_sound (env : Environment K) (a b c : Word 254)
    (aRns bRns cRns : RnsVal) (k : Word 254)
    (haR : RnsRepresents env aRns (wordVal env a))
    (hbR : RnsRepresents env bRns (wordVal env b))
    (hcR : RnsRepresents env cRns (wordVal env c))
    (hb : wordVal env b < q) :
    soundJudge env (assertMulModEqRnsABC254 aRns bRns cRns k) (fun _ =>
      wordVal env a * wordVal env b = wordVal env k * q + wordVal env c) := by
  unfold assertMulModEqRnsABC254
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) k) fun kR hkR => ?_
  have habs : 2 * |((wordVal env a : ℤ) * (wordVal env b : ℤ)) + ([] : List ℤ).sum -
      ([(wordVal env c : ℤ)] : List ℤ).sum - (q : ℤ) * (wordVal env k : ℤ) + 0| < (rnsLimitTrunc 29 : ℤ) := by
    rw [List.sum_nil, add_zero, list_sum_one_abc, add_zero]
    exact mulModEq_abs_bound29_abc (wordVal_lt env a) hb (wordVal_lt env c) (wordVal_lt env k)
  refine soundJudge.weaken (rnsAssertQuadLinZeroP2_sound env (pw := 29) (by decide) (by simp [pow2W])
    (.mul aRns bRns) [] [cRns] kR q 0
    ((wordVal env a : ℤ) * (wordVal env b : ℤ)) (wordVal env k : ℤ) [] [(wordVal env c : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR habs)
    fun _ h => ?_
  rw [List.sum_nil, add_zero, list_sum_one_abc, add_zero] at h
  have hZ : (wordVal env a : ℤ) * (wordVal env b : ℤ) = (wordVal env k : ℤ) * (q : ℤ) + (wordVal env c : ℤ) := by
    linarith only [h]
  exact_mod_cast hZ

theorem assertMulModEqRnsABC254_complete (env : ProverEnvironment K) (a b c : Word 254)
    (aRns bRns cRns : RnsVal) (k : Word 254)
    (haR : RnsRepresents env.toEnvironment aRns (wordVal env.toEnvironment a))
    (hbR : RnsRepresents env.toEnvironment bRns (wordVal env.toEnvironment b))
    (hcR : RnsRepresents env.toEnvironment cRns (wordVal env.toEnvironment c))
    (heq : wordVal env.toEnvironment a * wordVal env.toEnvironment b =
      wordVal env.toEnvironment k * q + wordVal env.toEnvironment c) :
    completeJudge env (assertMulModEqRnsABC254 aRns bRns cRns k) (fun _ => True) := by
  unfold assertMulModEqRnsABC254
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) k) fun kR hkR => ?_
  have hZ : (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ) =
      (wordVal env.toEnvironment k : ℤ) * (q : ℤ) + (wordVal env.toEnvironment c : ℤ) := by
    exact_mod_cast heq
  exact rnsAssertQuadLinZeroP2_complete env (pw := 29) (by decide) (by simp [pow2W])
    (.mul aRns bRns) [] [cRns] kR q 0
    ((wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ))
    (wordVal env.toEnvironment k : ℤ) [] [(wordVal env.toEnvironment c : ℤ)]
    ⟨_, _, haR, hbR, rfl⟩ List.Forall₂.nil (List.Forall₂.cons hcR List.Forall₂.nil) hkR
    (by rw [List.sum_nil, add_zero, list_sum_one_abc, add_zero]; linarith only [hZ])


end OptOther15
