import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.TangentMul2Fast
import Solution.BabyJubJubScalarMulGF2.TangentSkipRep


section




namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

private theorem count_add_zero_m2 (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_add_assoc_m2 (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem readsW_mono_m2 {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') :
    ReadsW m' w := fun i hi => (hw i hi).mono h

/-! ## Selective pair doubling omitting one Fermat slot -/

def pairFermMul2OrSkip (skip w : ℕ) (af : Word (w + 1)) : Circuit K (Word (w + 1)) :=
  if w = skip then pure af else fermMul2StepFast af

def pairFermMul2OrSkipCost (skip w : ℕ) : Count :=
  if w = skip then Count.zero else ⟨w - 1, w - 1⟩

def pairFermMul2OrSkipElab (skip w : ℕ) : ℕ :=
  if w = skip then 0 else w - 1

theorem pairFermMul2OrSkip_cost (skip w : ℕ) (af : Word (w + 1)) :
    CostIs (pairFermMul2OrSkip skip w af) (pairFermMul2OrSkipCost skip w) := by
  unfold pairFermMul2OrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact costIs_eq (CostIs.pure af) (by simp [pairFermMul2OrSkipCost, if_pos h])
  · rw [if_neg h]
    exact costIs_eq (fermMul2StepFast_cost af) (by simp [pairFermMul2OrSkipCost, if_neg h])

theorem pairFermMul2OrSkip_elab (skip w : ℕ) (af : Word (w + 1)) :
    ElabSpec (pairFermMul2OrSkip skip w af) (pairFermMul2OrSkipElab skip w) := by
  unfold pairFermMul2OrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact ElabSpec.eq (ElabSpec.pure af) (by simp [pairFermMul2OrSkipElab, if_pos h])
  · rw [if_neg h]
    exact ElabSpec.eq (fermMul2StepFast_elab af) (by simp [pairFermMul2OrSkipElab, if_neg h])

theorem pairFermMul2OrSkip_checked {aff : Prop} (skip w : ℕ) (af : Word (w + 1))
    (haf : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW af) :
    Checked aff (pairFermMul2OrSkip skip w af) (fun f => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW f) := by
  unfold pairFermMul2OrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact Checked.pure af (p := fun f => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW f) (fun h' => haf h')
  · rw [if_neg h]
    exact fermMul2StepFast_checked af haf

theorem pairFermMul2OrSkip_safe {n : ℕ} (skip w : ℕ) (_hw : 1 ≤ w) (af : Word (w + 1))
    (haf : ReadsW n af) :
    Safe n (pairFermMul2OrSkip skip w af) (fun m f => ReadsW m f) := by
  unfold pairFermMul2OrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact Safe.pure af (p := fun m f => ReadsW m f) (fun k hk => readsW_mono_m2 haf hk)
  · rw [if_neg h]
    exact fermMul2StepFast_safe af haf

theorem pairFermMul2OrSkip_sound (env : Environment K) (skip w : ℕ) (hw : 1 ≤ w)
    (af : Word (w + 1)) (va : ℤ)
    (hin : w = skip ∨ (wordVal env af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge env (pairFermMul2OrSkip skip w af)
      (fun f => w = skip ∨ (wordVal env f : ℤ) ≡ 2 * va [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold pairFermMul2OrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact soundJudge.pure af (Or.inl h)
  · rw [if_neg h]
    have hin' : (wordVal env af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] := hin.resolve_left h
    refine soundJudge.weaken (fermMul2StepFast_sound env hw af) fun f hf => ?_
    exact Or.inr (hf.trans (hin'.mul_left 2))

theorem pairFermMul2OrSkip_complete (env : ProverEnvironment K) (skip w : ℕ) (hw : 1 ≤ w)
    (af : Word (w + 1)) (va : ℤ)
    (hin : w = skip ∨ (wordVal env.toEnvironment af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)]) :
    completeJudge env (pairFermMul2OrSkip skip w af)
      (fun f => w = skip ∨ (wordVal env.toEnvironment f : ℤ) ≡ 2 * va [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold pairFermMul2OrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact completeJudge.pure af (Or.inl h)
  · rw [if_neg h]
    have hin' : (wordVal env.toEnvironment af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] := hin.resolve_left h
    refine completeJudge.weaken (fermMul2StepFast_complete env hw af) fun f hf => ?_
    exact Or.inr (hf.trans (hin'.mul_left 2))

def pairMul2Skip (skip : ℕ) : {ws : List ℕ} → AllPos ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil => pure .nil
  | w :: ws, hws, .cons am af ar => do
    let f ← pairFermMul2OrSkip skip w af
    let rest ← pairMul2Skip skip (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar
    return .cons (rotl1 am) f rest

def pairMul2SkipCost (skip : ℕ) : List ℕ → Count
  | [] => Count.zero
  | w :: ws => pairFermMul2OrSkipCost skip w + pairMul2SkipCost skip ws

def pairMul2SkipElab (skip : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => pairFermMul2OrSkipElab skip w + pairMul2SkipElab skip ws

theorem pairMul2Skip_cost :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (a : PairVec ws),
      CostIs (pairMul2Skip skip hws a) (pairMul2SkipCost skip ws)
  | [], skip, _, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, skip, hws, .cons am af ar =>
    costIs_eq
      (CostIs.bind (pairFermMul2OrSkip_cost skip w af) fun _ =>
       CostIs.bind (pairMul2Skip_cost skip _ ar) fun _ => CostIs.pure _)
      (by simp [pairMul2SkipCost, count_add_zero_m2])

theorem pairMul2Skip_elab :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (a : PairVec ws),
      ElabSpec (pairMul2Skip skip hws a) (pairMul2SkipElab skip ws)
  | [], skip, _, .nil => ElabSpec.pure _
  | w :: ws, skip, hws, .cons am af ar =>
    ElabSpec.eq
      (ElabSpec.bind (pairFermMul2OrSkip_elab skip w af) fun _ =>
       ElabSpec.bind (pairMul2Skip_elab skip _ ar) fun _ => ElabSpec.pure _)
      (by simp [pairMul2SkipElab])

theorem pairMul2Skip_checked {aff : Prop} :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairMul2Skip skip hws a) PairAffine
  | [], skip, _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, skip, hws, .cons am af ar, ha =>
    Checked.bind (pairFermMul2OrSkip_checked skip w af (fun h => (ha h).2.1)) fun _ hf =>
    Checked.bind (pairMul2Skip_checked skip _ (fun h => (ha h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨affine_rotl1 (ha h).1, hf h, hrest h⟩

theorem pairMul2Skip_safe {n : ℕ} :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairMul2Skip skip hws a) (fun m v => PairReads m v)
  | [], skip, _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, skip, hws, .cons am af ar, ha =>
    Safe.bind (pairFermMul2OrSkip_safe skip w (hws w (List.mem_cons_self ..)) af ha.2.1) fun _ hm1 f hf =>
    Safe.bind (pairMul2Skip_safe skip _ (pairReads_mono hm1 ha.2.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨reads_rotl1 (fun i hi => (ha.1 i hi).mono (le_trans hm1 (le_trans hm2 hm3))),
       fun i hi => (hf i hi).mono (le_trans hm2 hm3),
       pairReads_mono hm3 hrest⟩

theorem pairMul2Skip_sound (env : Environment K) :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresentsSkip skip env a va →
      soundJudge env (pairMul2Skip skip hws a) (fun r => PairRepresentsSkip skip env r (2 * va))
  | [], skip, _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, skip, hws, .cons am af ar, va, ha =>
    soundJudge.bind (pairFermMul2OrSkip_sound env skip w (hws w (List.mem_cons_self ..)) af va ha.2.1) fun f hf =>
    soundJudge.bind (pairMul2Skip_sound env skip _ ha.2.2) fun rest hrest =>
    soundJudge.pure _ ⟨by
      have hrot := wordVal_carryShift_mod .mers env (hws w (List.mem_cons_self ..)) am
      simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hrot
      exact hrot.trans (ha.1.mul_left 2),
      hf, hrest⟩

theorem pairMul2Skip_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresentsSkip skip env.toEnvironment a va →
      completeJudge env (pairMul2Skip skip hws a) (fun r => PairRepresentsSkip skip env.toEnvironment r (2 * va))
  | [], skip, _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, skip, hws, .cons am af ar, va, ha =>
    completeJudge.bind (pairFermMul2OrSkip_complete env skip w (hws w (List.mem_cons_self ..)) af va ha.2.1) fun f hf =>
    completeJudge.bind (pairMul2Skip_complete env skip _ ha.2.2) fun rest hrest =>
    completeJudge.pure _ ⟨by
      have hrot := wordVal_carryShift_mod .mers env.toEnvironment (hws w (List.mem_cons_self ..)) am
      simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hrot
      exact hrot.trans (ha.1.mul_left 2),
      hf, hrest⟩

def fermMul2Fast : {ws : List ℕ} → AllPos ws → FermVec ws → Circuit K (FermVec ws)
  | [], _, .nil => pure .nil
  | _ :: ws, hws, .cons af ar => do
    let f ← fermMul2StepFast af
    let rest ← fermMul2Fast (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar
    return .cons f rest

def fermMul2FastCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => ⟨w - 1, w - 1⟩ + fermMul2FastCost ws

def fermMul2FastElab : List ℕ → ℕ
  | [] => 0
  | w :: ws => (w - 1) + fermMul2FastElab ws

theorem fermMul2Fast_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws),
    CostIs (fermMul2Fast hws a) (fermMul2FastCost ws)
  | [], _, .nil => costIs_eq (CostIs.pure _) rfl
  | _ :: _, hws, .cons af ar =>
    costIs_eq
      (CostIs.bind (fermMul2StepFast_cost af) fun _ =>
       CostIs.bind (fermMul2Fast_cost _ ar) fun _ => CostIs.pure _)
      (by simp [fermMul2FastCost, count_add_zero_m2])

theorem fermMul2Fast_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws),
    ElabSpec (fermMul2Fast hws a) (fermMul2FastElab ws)
  | [], _, .nil => ElabSpec.pure _
  | _ :: _, hws, .cons af ar =>
    ElabSpec.eq
      (ElabSpec.bind (fermMul2StepFast_elab af) fun _ =>
       ElabSpec.bind (fermMul2Fast_elab _ ar) fun _ => ElabSpec.pure _)
      (by simp [fermMul2FastElab])

theorem fermMul2Fast_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      (aff → FermAffine a) → Checked aff (fermMul2Fast hws a) FermAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | _ :: _, hws, .cons af ar, ha =>
    Checked.bind (fermMul2StepFast_checked af (fun h => (ha h).1)) fun _ hf =>
    Checked.bind (fermMul2Fast_checked _ (fun h => (ha h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermMul2Fast_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      FermReads n a → Safe n (fermMul2Fast hws a) (fun m v => FermReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, hws, .cons af ar, ha =>
    Safe.bind (fermMul2StepFast_safe af ha.1) fun _ hm1 f hf =>
    Safe.bind (fermMul2Fast_safe _ (fermReads_mono hm1 ha.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem fermMul2Fast_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env a va → soundJudge env (fermMul2Fast hws a) (fun r => FermRepresents env r (2 * va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons af ar, va, ha =>
    soundJudge.bind (fermMul2StepFast_sound env (hws w (List.mem_cons_self ..)) af) fun f hf =>
    soundJudge.bind (fermMul2Fast_sound env _ ha.2) fun rest hrest =>
    soundJudge.pure _ ⟨hf.trans (ha.1.mul_left 2), hrest⟩

theorem fermMul2Fast_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermMul2Fast hws a) (fun r => FermRepresents env.toEnvironment r (2 * va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons af ar, va, ha =>
    completeJudge.bind (fermMul2StepFast_complete env (hws w (List.mem_cons_self ..)) af) fun f hf =>
    completeJudge.bind (fermMul2Fast_complete env _ ha.2) fun rest hrest =>
    completeJudge.pure _ ⟨hf.trans (ha.1.mul_left 2), hrest⟩

/-! ## Selective `rnsMul2` for `RnsRepresentsSkip 31` -/

def rnsMul2Skip31 (a : RnsVal) : Circuit K RnsVal := do
  let pairs ← pairMul2Skip 31 pairWs_pos a.pairs
  let ferms ← fermMul2Fast fermWs_pos a.ferms
  return ⟨shl1Trunc a.p2, pairs, ferms⟩

def rnsMul2Skip31Cost : Count := pairMul2SkipCost 31 pairWs + fermMul2FastCost fermWs
def rnsMul2Skip31Elab : ℕ := pairMul2SkipElab 31 pairWs + fermMul2FastElab fermWs

theorem rnsMul2Skip31_cost (a : RnsVal) : CostIs (rnsMul2Skip31 a) rnsMul2Skip31Cost :=
  costIs_eq
    (CostIs.bind (pairMul2Skip_cost 31 pairWs_pos a.pairs) fun _ =>
     CostIs.bind (fermMul2Fast_cost fermWs_pos a.ferms) fun _ => CostIs.pure _)
    (by simp [rnsMul2Skip31Cost, count_add_zero_m2])

theorem rnsMul2Skip31_elab (a : RnsVal) : ElabSpec (rnsMul2Skip31 a) rnsMul2Skip31Elab :=
  ElabSpec.eq
    (ElabSpec.bind (pairMul2Skip_elab 31 pairWs_pos a.pairs) fun _ =>
     ElabSpec.bind (fermMul2Fast_elab fermWs_pos a.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsMul2Skip31Elab])

theorem rnsMul2Skip31_checked {aff : Prop} {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsMul2Skip31 a) RnsAffine :=
  Checked.bind (pairMul2Skip_checked 31 pairWs_pos (fun h => (ha h).2.1)) fun _ hpairs =>
  Checked.bind (fermMul2Fast_checked fermWs_pos (fun h => (ha h).2.2)) fun _ hferms =>
  Checked.pure _ fun h => ⟨affine_shl1Trunc (ha h).1, hpairs h, hferms h⟩

theorem rnsMul2Skip31_safe {n : ℕ} {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsMul2Skip31 a) (fun m v => RnsReads m v) :=
  Safe.bind (pairMul2Skip_safe 31 pairWs_pos ha.2.1) fun _ hm1 pairs hpairs =>
  Safe.bind (fermMul2Fast_safe fermWs_pos (fermReads_mono hm1 ha.2.2)) fun _ hm2 ferms hferms =>
  Safe.pure _ fun _ hm3 =>
    ⟨reads_shl1Trunc (fun i hi => (ha.1 i hi).mono (le_trans hm1 (le_trans hm2 hm3))),
     pairReads_mono (le_trans hm2 hm3) hpairs,
     fermReads_mono hm3 hferms⟩

theorem rnsMul2Skip31_sound (env : Environment K) {a : RnsVal} {va : ℤ}
    (ha : RnsRepresentsSkip 31 env a va) :
    soundJudge env (rnsMul2Skip31 a) (fun r => RnsRepresentsSkip 31 env r (2 * va)) :=
  soundJudge.bind (pairMul2Skip_sound env 31 pairWs_pos ha.2.1) fun pairs hpairs =>
  soundJudge.bind (fermMul2Fast_sound env fermWs_pos ha.2.2) fun ferms hferms =>
  soundJudge.pure _ ⟨by
    have hsh := wordVal_carryShift_mod .pow2 env pow2W_pos a.p2
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hsh
    exact hsh.trans (ha.1.mul_left 2),
    hpairs, hferms⟩

theorem rnsMul2Skip31_complete (env : ProverEnvironment K) {a : RnsVal} {va : ℤ}
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va) :
    completeJudge env (rnsMul2Skip31 a) (fun r => RnsRepresentsSkip 31 env.toEnvironment r (2 * va)) :=
  completeJudge.bind (pairMul2Skip_complete env 31 pairWs_pos ha.2.1) fun pairs hpairs =>
  completeJudge.bind (fermMul2Fast_complete env fermWs_pos ha.2.2) fun ferms hferms =>
  completeJudge.pure _ ⟨by
    have hsh := wordVal_carryShift_mod .pow2 env.toEnvironment pow2W_pos a.p2
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hsh
    exact hsh.trans (ha.1.mul_left 2),
    hpairs, hferms⟩


end GF2BatchTileTree.HighWindow

end

section



namespace Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open GF2BatchTileTree.HighWindow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem count_add_zero_m2f (c : Count) : c + Count.zero = c := by cases c; rfl

def pairMul2Fast : {ws : List ℕ} → AllPos ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil => pure .nil
  | _ :: _, hws, .cons am af ar => do
    let f ← fermMul2StepFast af
    let rest ← pairMul2Fast (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar
    return .cons (rotl1 am) f rest

def pairMul2FastCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => ⟨w - 1, w - 1⟩ + pairMul2FastCost ws

def pairMul2FastElab : List ℕ → ℕ
  | [] => 0
  | w :: ws => (w - 1) + pairMul2FastElab ws

theorem pairMul2Fast_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws),
    CostIs (pairMul2Fast hws a) (pairMul2FastCost ws)
  | [], _, .nil => costIs_eq (CostIs.pure _) rfl
  | _ :: _, hws, .cons _ af ar =>
    costIs_eq
      (CostIs.bind (fermMul2StepFast_cost af) fun _ =>
       CostIs.bind (pairMul2Fast_cost _ ar) fun _ => CostIs.pure _)
      (by simp [pairMul2FastCost, count_add_zero_m2f])

theorem pairMul2Fast_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws),
    ElabSpec (pairMul2Fast hws a) (pairMul2FastElab ws)
  | [], _, .nil => ElabSpec.pure _
  | _ :: _, hws, .cons _ af ar =>
    ElabSpec.eq
      (ElabSpec.bind (fermMul2StepFast_elab af) fun _ =>
       ElabSpec.bind (pairMul2Fast_elab _ ar) fun _ => ElabSpec.pure _)
      (by simp [pairMul2FastElab])

theorem pairMul2Fast_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairMul2Fast hws a) PairAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | _ :: _, hws, .cons am af ar, ha =>
    Checked.bind (fermMul2StepFast_checked af (fun h => (ha h).2.1)) fun _ hf =>
    Checked.bind (pairMul2Fast_checked _ (fun h => (ha h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨affine_rotl1 (ha h).1, hf h, hrest h⟩

theorem pairMul2Fast_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairMul2Fast hws a) (fun m v => PairReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, hws, .cons am af ar, ha =>
    Safe.bind (fermMul2StepFast_safe af ha.2.1) fun _ hm1 f hf =>
    Safe.bind (pairMul2Fast_safe _ (pairReads_mono hm1 ha.2.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨reads_rotl1 (fun i hi => (ha.1 i hi).mono (le_trans hm1 (le_trans hm2 hm3))),
       fun i hi => (hf i hi).mono (le_trans hm2 hm3),
       pairReads_mono hm3 hrest⟩

theorem pairMul2Fast_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env a va → soundJudge env (pairMul2Fast hws a) (fun r => PairRepresents env r (2 * va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, va, ha =>
    soundJudge.bind (fermMul2StepFast_sound env (hws w (List.mem_cons_self ..)) af) fun f hf =>
    soundJudge.bind (pairMul2Fast_sound env _ ha.2.2) fun rest hrest =>
    soundJudge.pure _ ⟨by
      have hrot := wordVal_carryShift_mod .mers env (hws w (List.mem_cons_self ..)) am
      simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hrot
      exact hrot.trans (ha.1.mul_left 2),
      hf.trans (ha.2.1.mul_left 2), hrest⟩

theorem pairMul2Fast_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairMul2Fast hws a) (fun r => PairRepresents env.toEnvironment r (2 * va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, va, ha =>
    completeJudge.bind (fermMul2StepFast_complete env (hws w (List.mem_cons_self ..)) af) fun f hf =>
    completeJudge.bind (pairMul2Fast_complete env _ ha.2.2) fun rest hrest =>
    completeJudge.pure _ ⟨by
      have hrot := wordVal_carryShift_mod .mers env.toEnvironment (hws w (List.mem_cons_self ..)) am
      simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hrot
      exact hrot.trans (ha.1.mul_left 2),
      hf.trans (ha.2.1.mul_left 2), hrest⟩


/-- `rnsMul2` using the low-zero Fermat adder from `TangentMul2Fast`. -/
def rnsMul2Fast (a : RnsVal) : Circuit K RnsVal := do
  let pairs ← pairMul2Fast pairWs_pos a.pairs
  let ferms ← fermMul2Fast fermWs_pos a.ferms
  return ⟨shl1Trunc a.p2, pairs, ferms⟩

def rnsMul2FastCost : Count := pairMul2FastCost pairWs + fermMul2FastCost fermWs
def rnsMul2FastElab : ℕ := pairMul2FastElab pairWs + fermMul2FastElab fermWs

theorem rnsMul2Fast_cost (a : RnsVal) : CostIs (rnsMul2Fast a) rnsMul2FastCost :=
  costIs_eq
    (CostIs.bind (pairMul2Fast_cost pairWs_pos a.pairs) fun _ =>
     CostIs.bind (fermMul2Fast_cost fermWs_pos a.ferms) fun _ => CostIs.pure _)
    (by simp [rnsMul2FastCost, count_add_zero_m2f])

theorem rnsMul2Fast_elab (a : RnsVal) : ElabSpec (rnsMul2Fast a) rnsMul2FastElab :=
  ElabSpec.eq
    (ElabSpec.bind (pairMul2Fast_elab pairWs_pos a.pairs) fun _ =>
     ElabSpec.bind (fermMul2Fast_elab fermWs_pos a.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsMul2FastElab])

theorem rnsMul2Fast_checked {aff : Prop} {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsMul2Fast a) RnsAffine :=
  Checked.bind (pairMul2Fast_checked pairWs_pos (fun h => (ha h).2.1)) fun _ hpairs =>
  Checked.bind (fermMul2Fast_checked fermWs_pos (fun h => (ha h).2.2)) fun _ hferms =>
  Checked.pure _ fun h => ⟨affine_shl1Trunc (ha h).1, hpairs h, hferms h⟩

theorem rnsMul2Fast_safe {n : ℕ} {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsMul2Fast a) (fun m v => RnsReads m v) :=
  Safe.bind (pairMul2Fast_safe pairWs_pos ha.2.1) fun _ hm1 pairs hpairs =>
  Safe.bind (fermMul2Fast_safe fermWs_pos (fermReads_mono hm1 ha.2.2)) fun _ hm2 ferms hferms =>
  Safe.pure _ fun _ hm3 =>
    ⟨reads_shl1Trunc (fun i hi => (ha.1 i hi).mono (le_trans hm1 (le_trans hm2 hm3))),
     pairReads_mono (le_trans hm2 hm3) hpairs,
     fermReads_mono hm3 hferms⟩

theorem rnsMul2Fast_sound (env : Environment K) {a : RnsVal} {va : ℤ} (ha : RnsRepresents env a va) :
    soundJudge env (rnsMul2Fast a) (fun r => RnsRepresents env r (2 * va)) :=
  soundJudge.bind (pairMul2Fast_sound env pairWs_pos ha.2.1) fun pairs hpairs =>
  soundJudge.bind (fermMul2Fast_sound env fermWs_pos ha.2.2) fun ferms hferms =>
  soundJudge.pure _ ⟨by
    have hsh := wordVal_carryShift_mod .pow2 env pow2W_pos a.p2
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hsh
    exact hsh.trans (ha.1.mul_left 2),
    hpairs, hferms⟩

theorem rnsMul2Fast_complete (env : ProverEnvironment K) {a : RnsVal} {va : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsMul2Fast a) (fun r => RnsRepresents env.toEnvironment r (2 * va)) :=
  completeJudge.bind (pairMul2Fast_complete env pairWs_pos ha.2.1) fun pairs hpairs =>
  completeJudge.bind (fermMul2Fast_complete env fermWs_pos ha.2.2) fun ferms hferms =>
  completeJudge.pure _ ⟨by
    have hsh := wordVal_carryShift_mod .pow2 env.toEnvironment pow2W_pos a.p2
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hsh
    exact hsh.trans (ha.1.mul_left 2),
    hpairs, hferms⟩

theorem rnsMul2FastCost_add : rnsMul2FastCost + ⟨17, 17⟩ = rnsMul2Cost := by decide
theorem rnsMul2FastElab_add : rnsMul2FastElab + 17 = rnsMul2Elab := by decide

end Solution.BabyJubJubScalarMulGF2.GF2RnsExtra

end
