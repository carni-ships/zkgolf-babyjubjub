import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FermC1Rows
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
import Solution.BabyJubJubScalarMulGF2.TangentRetained
import Solution.BabyJubJubScalarMulGF2.TangentSkipRep

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

/-! ## Pair assertion omitting one Fermat component -/

def pairModListSkip (skip : ℕ) : List ℕ → List ℕ
  | [] => []
  | w :: ws => (2 ^ w - 1) :: ((if w = skip then [] else [2 ^ w + 1]) ++ pairModListSkip skip ws)

def assertPairQuadLinNeg2CZeroSkip (skip : ℕ) : {ws : List ℕ} → AllPos ws → PairQuad ws →
    PairVec ws → PairVec ws → PairVec ws → ℕ → ℕ → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, q, k, x1, x2, qConst, c1, c2, cBias => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    assertMersQuadLinNeg2CZero hw q.headM (pairHeadM k) (pairHeadM x1) (pairHeadM x2) qConst c1 c2 cBias
    let _ ← if w = skip then pure () else
      assertFermQuadLinNeg2CZero hw q.headF (pairHeadF k) (pairHeadF x1) (pairHeadF x2) qConst c1 c2 cBias
    assertPairQuadLinNeg2CZeroSkip skip (fun u hu => hws u (List.mem_cons_of_mem w hu))
      q.tail (pairTail k) (pairTail x1) (pairTail x2) qConst c1 c2 cBias

def assertPairQuadLinNeg2CZeroSkipCost (skip : ℕ) : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → Count
  | [], _, _, _, _, _ => Count.zero
  | w :: ws, qk, qConst, c1, c2, cBias =>
    assertMersQuadLinNeg2CZeroCost w qk qConst c1 c2 cBias +
    (if w = skip then Count.zero else assertFermQuadLinNeg2CZeroCost w qk qConst c1 c2 cBias) +
    assertPairQuadLinNeg2CZeroSkipCost skip ws qk qConst c1 c2 cBias

def assertPairQuadLinNeg2CZeroSkipElab (skip : ℕ) : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → ℕ
  | [], _, _, _, _, _ => 0
  | w :: ws, qk, qConst, c1, c2, cBias =>
    assertMersQuadLinNeg2CZeroElab w qk qConst c1 c2 cBias +
    (if w = skip then 0 else assertFermQuadLinNeg2CZeroElab w qk qConst c1 c2 cBias) +
    assertPairQuadLinNeg2CZeroSkipElab skip ws qk qConst c1 c2 cBias

private theorem count_add_assoc' (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero' (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_zero_add' (c : Count) : Count.zero + c = c := by
  cases c
  change Count.mk (0 + _) (0 + _) = Count.mk _ _
  simp

private theorem mersKindHeadMSkip {w : ℕ} {ws : List ℕ} (q : PairQuad (w :: ws)) :
    mersQuadKind q.headM = q.kind := by cases q <;> rfl
private theorem mersKindHeadFSkip {w : ℕ} {ws : List ℕ} (q : PairQuad (w :: ws)) :
    mersQuadKind q.headF = q.kind := by cases q <;> rfl
private theorem pairQuadTailKindSkip {w : ℕ} {ws : List ℕ} (q : PairQuad (w :: ws)) :
    q.tail.kind = q.kind := by cases q <;> rfl

theorem assertPairQuadLinNeg2CZeroSkip_cost :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
      CostIs (assertPairQuadLinNeg2CZeroSkip skip hws q k x1 x2 qConst c1 c2 cBias)
        (assertPairQuadLinNeg2CZeroSkipCost skip ws q.kind qConst c1 c2 cBias)
  | [], skip, _, _, _, _, _, _, _, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, skip, hws, q, k, x1, x2, qConst, c1, c2, cBias => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    simp only [assertPairQuadLinNeg2CZeroSkip]
    by_cases h : w = skip
    · rw [if_pos h]
      refine costIs_eq
        (CostIs.bind (assertMersQuadLinNeg2CZero_cost hw q.headM (pairHeadM k) (pairHeadM x1) (pairHeadM x2) qConst c1 c2 cBias) fun _ =>
         CostIs.bind (CostIs.pure ()) fun _ =>
         assertPairQuadLinNeg2CZeroSkip_cost skip _ q.tail (pairTail k) (pairTail x1) (pairTail x2) qConst c1 c2 cBias)
        ?_
      simp [assertPairQuadLinNeg2CZeroSkipCost, if_pos h, mersKindHeadMSkip, pairQuadTailKindSkip, count_add_assoc', count_add_zero', count_zero_add']
    · rw [if_neg h]
      refine costIs_eq
        (CostIs.bind (assertMersQuadLinNeg2CZero_cost hw q.headM (pairHeadM k) (pairHeadM x1) (pairHeadM x2) qConst c1 c2 cBias) fun _ =>
         CostIs.bind (assertFermQuadLinNeg2CZero_cost hw q.headF (pairHeadF k) (pairHeadF x1) (pairHeadF x2) qConst c1 c2 cBias) fun _ =>
         assertPairQuadLinNeg2CZeroSkip_cost skip _ q.tail (pairTail k) (pairTail x1) (pairTail x2) qConst c1 c2 cBias)
        ?_
      simp [assertPairQuadLinNeg2CZeroSkipCost, if_neg h, mersKindHeadMSkip, mersKindHeadFSkip, pairQuadTailKindSkip, count_add_assoc', count_add_zero', count_zero_add']

theorem assertPairQuadLinNeg2CZeroSkip_elab :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
      ElabSpec (assertPairQuadLinNeg2CZeroSkip skip hws q k x1 x2 qConst c1 c2 cBias)
        (assertPairQuadLinNeg2CZeroSkipElab skip ws q.kind qConst c1 c2 cBias)
  | [], skip, _, _, _, _, _, _, _, _, _ => ElabSpec.pure _
  | w :: ws, skip, hws, q, k, x1, x2, qConst, c1, c2, cBias => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    simp only [assertPairQuadLinNeg2CZeroSkip]
    by_cases h : w = skip
    · rw [if_pos h]
      refine ElabSpec.eq
        (ElabSpec.bind (assertMersQuadLinNeg2CZero_elab hw q.headM (pairHeadM k) (pairHeadM x1) (pairHeadM x2) qConst c1 c2 cBias) fun _ =>
         ElabSpec.bind (ElabSpec.pure ()) fun _ =>
         assertPairQuadLinNeg2CZeroSkip_elab skip _ q.tail (pairTail k) (pairTail x1) (pairTail x2) qConst c1 c2 cBias)
        ?_
      simp [assertPairQuadLinNeg2CZeroSkipElab, if_pos h, mersKindHeadMSkip, pairQuadTailKindSkip, Nat.add_assoc]
    · rw [if_neg h]
      refine ElabSpec.eq
        (ElabSpec.bind (assertMersQuadLinNeg2CZero_elab hw q.headM (pairHeadM k) (pairHeadM x1) (pairHeadM x2) qConst c1 c2 cBias) fun _ =>
         ElabSpec.bind (assertFermQuadLinNeg2CZero_elab hw q.headF (pairHeadF k) (pairHeadF x1) (pairHeadF x2) qConst c1 c2 cBias) fun _ =>
         assertPairQuadLinNeg2CZeroSkip_elab skip _ q.tail (pairTail k) (pairTail x1) (pairTail x2) qConst c1 c2 cBias)
        ?_
      simp [assertPairQuadLinNeg2CZeroSkipElab, if_neg h, mersKindHeadMSkip, mersKindHeadFSkip, pairQuadTailKindSkip, Nat.add_assoc]

theorem assertPairQuadLinNeg2CZeroSkip_checked {aff : Prop} :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
      (aff → PairQuadAffine q) → (aff → PairAffine k) → (aff → PairAffine x1) → (aff → PairAffine x2) →
      Checked aff (assertPairQuadLinNeg2CZeroSkip skip hws q k x1 x2 qConst c1 c2 cBias) (fun _ => True)
  | [], skip, _, _, _, _, _, _, _, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, skip, hws, q, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, c1, c2, cBias, hq, hk, hx1, hx2 => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    simp only [assertPairQuadLinNeg2CZeroSkip]
    by_cases h : w = skip
    · rw [if_pos h]
      refine Checked.bind (assertMersQuadLinNeg2CZero_checked hw q.headM km x1m x2m qConst c1 c2 cBias
        (fun h' => by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨(hq h').1.1, (hq h').2.1⟩
          | sqr a => cases a; exact (hq h').1)
        (fun h' => (hk h').1) (fun h' => (hx1 h').1) (fun h' => (hx2 h').1)) fun _ _ => ?_
      exact assertPairQuadLinNeg2CZeroSkip_checked skip _ q.tail kr x1r x2r qConst c1 c2 cBias
        (fun h' => by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨(hq h').1.2.2, (hq h').2.2.2⟩
          | sqr a => cases a; exact (hq h').2.2)
        (fun h' => (hk h').2.2) (fun h' => (hx1 h').2.2) (fun h' => (hx2 h').2.2)
    · rw [if_neg h]
      refine Checked.bind (assertMersQuadLinNeg2CZero_checked hw q.headM km x1m x2m qConst c1 c2 cBias
        (fun h' => by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨(hq h').1.1, (hq h').2.1⟩
          | sqr a => cases a; exact (hq h').1)
        (fun h' => (hk h').1) (fun h' => (hx1 h').1) (fun h' => (hx2 h').1)) fun _ _ => ?_
      refine Checked.bind (assertFermQuadLinNeg2CZero_checked hw q.headF kf x1f x2f qConst c1 c2 cBias
        (fun h' => by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨(hq h').1.2.1, (hq h').2.2.1⟩
          | sqr a => cases a; exact (hq h').2.1)
        (fun h' => (hk h').2.1) (fun h' => (hx1 h').2.1) (fun h' => (hx2 h').2.1)) fun _ _ => ?_
      exact assertPairQuadLinNeg2CZeroSkip_checked skip _ q.tail kr x1r x2r qConst c1 c2 cBias
        (fun h' => by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨(hq h').1.2.2, (hq h').2.2.2⟩
          | sqr a => cases a; exact (hq h').2.2)
        (fun h' => (hk h').2.2) (fun h' => (hx1 h').2.2) (fun h' => (hx2 h').2.2)

theorem assertPairQuadLinNeg2CZeroSkip_safe {n : ℕ} :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
      PairQuadReads n q → PairReads n k → PairReads n x1 → PairReads n x2 →
      Safe n (assertPairQuadLinNeg2CZeroSkip skip hws q k x1 x2 qConst c1 c2 cBias) (fun _ _ => True)
  | [], skip, _, _, _, _, _, _, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, skip, hws, q, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, c1, c2, cBias, hq, hk, hx1, hx2 => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    simp only [assertPairQuadLinNeg2CZeroSkip]
    by_cases h : w = skip
    · rw [if_pos h]
      refine Safe.bind (assertMersQuadLinNeg2CZero_safe hw q.headM km x1m x2m qConst c1 c2 cBias
        (by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨hq.1.1, hq.2.1⟩
          | sqr a => cases a; exact hq.1)
        hk.1 hx1.1 hx2.1) fun _ hm1 _ _ => ?_
      have hm12 := hm1
      exact assertPairQuadLinNeg2CZeroSkip_safe skip _ q.tail kr x1r x2r qConst c1 c2 cBias
        (by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨pairReads_mono hm12 hq.1.2.2, pairReads_mono hm12 hq.2.2.2⟩
          | sqr a => cases a; exact pairReads_mono hm12 hq.2.2)
        (pairReads_mono hm12 hk.2.2) (pairReads_mono hm12 hx1.2.2) (pairReads_mono hm12 hx2.2.2)
    · rw [if_neg h]
      refine Safe.bind (assertMersQuadLinNeg2CZero_safe hw q.headM km x1m x2m qConst c1 c2 cBias
        (by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨hq.1.1, hq.2.1⟩
          | sqr a => cases a; exact hq.1)
        hk.1 hx1.1 hx2.1) fun _ hm1 _ _ => ?_
      refine Safe.bind (assertFermQuadLinNeg2CZero_safe hw q.headF kf x1f x2f qConst c1 c2 cBias
        (by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨fun i hi => (hq.1.2.1 i hi).mono hm1, fun i hi => (hq.2.2.1 i hi).mono hm1⟩
          | sqr a => cases a; exact fun i hi => (hq.2.1 i hi).mono hm1)
        (fun i hi => (hk.2.1 i hi).mono hm1) (fun i hi => (hx1.2.1 i hi).mono hm1) (fun i hi => (hx2.2.1 i hi).mono hm1)) fun _ hm2 _ _ => ?_
      have hm12 := le_trans hm1 hm2
      exact assertPairQuadLinNeg2CZeroSkip_safe skip _ q.tail kr x1r x2r qConst c1 c2 cBias
        (by cases q with
          | empty => trivial
          | mul a b => cases a; cases b; exact ⟨pairReads_mono hm12 hq.1.2.2, pairReads_mono hm12 hq.2.2.2⟩
          | sqr a => cases a; exact pairReads_mono hm12 hq.2.2)
        (pairReads_mono hm12 hk.2.2) (pairReads_mono hm12 hx1.2.2) (pairReads_mono hm12 hx2.2.2)

/-! ## Soundness and completeness of the selective pair assertion -/

theorem assertPairQuadLinNeg2CZeroSkip_sound (env : Environment K) :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ),
      PairQuadRepresentsSkip skip env q vq →
      PairRepresentsSkip skip env k vk → PairRepresentsSkip skip env x1 vx1 → PairRepresentsSkip skip env x2 vx2 →
      soundJudge env (assertPairQuadLinNeg2CZeroSkip skip hws q k x1 x2 qConst c1 c2 cBias)
        (fun _ => ∀ m ∈ pairModListSkip skip ws, (m : ℤ) ∣
          (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias))
  | [], skip, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, skip, hws, q, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r,
      qConst, c1, c2, cBias, vq, vk, vx1, vx2, hq, hk, hx1, hx2 => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    simp only [assertPairQuadLinNeg2CZeroSkip]
    by_cases h : w = skip
    · rw [if_pos h]
      refine soundJudge.bind (assertMersQuadLinNeg2CZero_sound env hw q.headM km x1m x2m qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
        hk.1 hx1.1 hx2.1) fun _ hm => ?_
      refine soundJudge.weaken (assertPairQuadLinNeg2CZeroSkip_sound env skip _ q.tail kr x1r x2r qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
        hk.2.2 hx1.2.2 hx2.2.2) fun _ hrest m hmem => ?_
      simp only [pairModListSkip, if_pos h, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | hf | hmem
      · simpa [modVal] using hm
      · cases hf
      · exact hrest m hmem
    · rw [if_neg h]
      refine soundJudge.bind (assertMersQuadLinNeg2CZero_sound env hw q.headM km x1m x2m qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
        hk.1 hx1.1 hx2.1) fun _ hm => ?_
      refine soundJudge.bind (assertFermQuadLinNeg2CZero_sound env hw q.headF kf x1f x2f qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, (ha.2.1.resolve_left h), (hb.2.1.resolve_left h), rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1.resolve_left h, rfl⟩)
        (Or.resolve_left hk.2.1 h) (Or.resolve_left hx1.2.1 h) (Or.resolve_left hx2.2.1 h)) fun _ hf => ?_
      refine soundJudge.weaken (assertPairQuadLinNeg2CZeroSkip_sound env skip _ q.tail kr x1r x2r qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
        hk.2.2 hx1.2.2 hx2.2.2) fun _ hrest m hmem => ?_
      simp only [pairModListSkip, if_neg h, List.mem_cons, List.mem_append, List.singleton_append] at hmem
      rcases hmem with rfl | rfl | hmem
      · simpa [modVal] using hm
      · simpa [modVal] using hf
      · exact hrest m hmem

theorem assertPairQuadLinNeg2CZeroSkip_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ),
      PairQuadRepresentsSkip skip env.toEnvironment q vq →
      PairRepresentsSkip skip env.toEnvironment k vk →
      PairRepresentsSkip skip env.toEnvironment x1 vx1 →
      PairRepresentsSkip skip env.toEnvironment x2 vx2 →
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0 →
      completeJudge env (assertPairQuadLinNeg2CZeroSkip skip hws q k x1 x2 qConst c1 c2 cBias) (fun _ => True)
  | [], skip, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, skip, hws, q, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r,
      qConst, c1, c2, cBias, vq, vk, vx1, vx2, hq, hk, hx1, hx2, hzero => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    simp only [assertPairQuadLinNeg2CZeroSkip]
    by_cases h : w = skip
    · rw [if_pos h]
      refine completeJudge.bind (assertMersQuadLinNeg2CZero_complete env hw q.headM km x1m x2m qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
        hk.1 hx1.1 hx2.1 hzero) fun _ _ => ?_
      exact assertPairQuadLinNeg2CZeroSkip_complete env skip _ q.tail kr x1r x2r qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
        hk.2.2 hx1.2.2 hx2.2.2 hzero
    · rw [if_neg h]
      refine completeJudge.bind (assertMersQuadLinNeg2CZero_complete env hw q.headM km x1m x2m qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
        hk.1 hx1.1 hx2.1 hzero) fun _ _ => ?_
      refine completeJudge.bind (assertFermQuadLinNeg2CZero_complete env hw q.headF kf x1f x2f qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, (ha.2.1.resolve_left h), (hb.2.1.resolve_left h), rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1.resolve_left h, rfl⟩)
        (Or.resolve_left hk.2.1 h) (Or.resolve_left hx1.2.1 h) (Or.resolve_left hx2.2.1 h) hzero) fun _ _ => ?_
      exact assertPairQuadLinNeg2CZeroSkip_complete env skip _ q.tail kr x1r x2r qConst c1 c2 cBias vq vk vx1 vx2
        (by cases q with
          | empty => exact hq
          | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
          | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
        hk.2.2 hx1.2.2 hx2.2.2 hzero

/-! ## Retained rns assertion (pow2, pair skip, ferm) -/

def rnsAssertQuadLinNeg2CZeroP2Skip (skip pw : ℕ) (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← quadPow2RowsP2 hle q
  let qNeg := negModConst .pow2 pw qConst
  let c1Neg := negModConst .pow2 pw c1
  let c2Neg := negModConst .pow2 pw c2
  let p2rows := qrows ++ nafPow2Rows qNeg (truncPow2 hle k.p2) ++
    nafPow2Rows c1Neg (truncPow2 hle x1.p2) ++ nafPow2Rows c2Neg (truncPow2 hle x2.p2)
  let p2bias := nafPow2Bias pw qNeg + nafPow2Bias pw c1Neg + nafPow2Bias pw c2Neg - cBias
  assertZeroModRows .pow2 hpw p2rows p2bias
  assertPairQuadLinNeg2CZeroSkip skip pairWs_pos q.toPair k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
  assertFermVecQuadLinNeg2CZero fermWs_pos q.toFerm k.ferms x1.ferms x2.ferms qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroP2SkipCost (skip pw : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 pw qConst
  let c1Neg := negModConst .pow2 pw c1
  let c2Neg := negModConst .pow2 pw c2
  let nP2 := quadPow2RowCountP2 pw qk + nafPow2RowCount pw qNeg +
    nafPow2RowCount pw c1Neg + nafPow2RowCount pw c2Neg
  let p2bias := nafPow2Bias pw qNeg + nafPow2Bias pw c1Neg + nafPow2Bias pw c2Neg - cBias
  ⟨quadPow2AndsP2 pw qk, quadPow2AndsP2 pw qk⟩ +
  assertZeroModRowsCost .pow2 pw nP2 p2bias +
  assertPairQuadLinNeg2CZeroSkipCost skip pairWs qk qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroCost fermWs qk qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroP2SkipElab (skip pw : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 pw qConst
  let c1Neg := negModConst .pow2 pw c1
  let c2Neg := negModConst .pow2 pw c2
  let nP2 := quadPow2RowCountP2 pw qk + nafPow2RowCount pw qNeg +
    nafPow2RowCount pw c1Neg + nafPow2RowCount pw c2Neg
  let p2bias := nafPow2Bias pw qNeg + nafPow2Bias pw c1Neg + nafPow2Bias pw c2Neg - cBias
  quadPow2AndsP2 pw qk +
  assertZeroModRowsElab .pow2 pw nP2 p2bias +
  assertPairQuadLinNeg2CZeroSkipElab skip pairWs qk qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroElab fermWs qk qConst c1 c2 cBias

private theorem rnsQuadToPairKindSkip (q : RnsQuad) : q.toPair.kind = q.kind := by cases q <;> rfl
private theorem rnsQuadToFermKindSkip (q : RnsQuad) : q.toFerm.kind = q.kind := by cases q <;> rfl

theorem rnsAssertQuadLinNeg2CZeroP2Skip_cost {skip pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinNeg2CZeroP2Skip skip pw hpw hle q k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipCost skip pw q.kind qConst c1 c2 cBias) :=
  costIs_eq
    (costIs_bind_pred (quadPow2RowsP2_cost hle q) (quadPow2RowsP2_output_len hle q) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 pw
       (quadPow2RowCountP2 pw q.kind + nafPow2RowCount pw (negModConst .pow2 pw qConst) +
         nafPow2RowCount pw (negModConst .pow2 pw c1) + nafPow2RowCount pw (negModConst .pow2 pw c2))
       (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw c1) +
         nafPow2Bias pw (negModConst .pow2 pw c2) - cBias))
       (assertZeroModRows_cost .pow2 hpw _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc])) fun _ =>
     CostIs.bind (assertPairQuadLinNeg2CZeroSkip_cost skip pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_cost fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipCost, rnsQuadToPairKindSkip, rnsQuadToFermKindSkip, count_add_assoc', add_assoc])

theorem rnsAssertQuadLinNeg2CZeroP2Skip_elab {skip pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinNeg2CZeroP2Skip skip pw hpw hle q k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipElab skip pw q.kind qConst c1 c2 cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (quadPow2RowsP2_elab hle q) (quadPow2RowsP2_output_len hle q) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 pw
       (quadPow2RowCountP2 pw q.kind + nafPow2RowCount pw (negModConst .pow2 pw qConst) +
         nafPow2RowCount pw (negModConst .pow2 pw c1) + nafPow2RowCount pw (negModConst .pow2 pw c2))
       (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw c1) +
         nafPow2Bias pw (negModConst .pow2 pw c2) - cBias))
       (assertZeroModRows_elab .pow2 hpw _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc, RnsQuad.kind])) fun _ =>
     ElabSpec.bind (assertPairQuadLinNeg2CZeroSkip_elab skip pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_elab fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipElab, rnsQuadToPairKindSkip, rnsQuadToFermKindSkip, add_assoc])

theorem rnsAssertQuadLinNeg2CZeroP2Skip_checked {aff : Prop} {skip pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : aff → RnsQuadAffine q) (hk : aff → RnsAffine k) (hx1 : aff → RnsAffine x1) (hx2 : aff → RnsAffine x2) :
    Checked aff (rnsAssertQuadLinNeg2CZeroP2Skip skip pw hpw hle q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  refine Checked.bind (quadPow2RowsP2_checked hle q hq) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 hpw _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr h x hqmem
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hk h).1) x hknaf
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hx1 h).1) x hx1naf
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hx2 h).1) x hx2naf
  · refine Checked.bind (assertPairQuadLinNeg2CZeroSkip_checked skip pairWs_pos q.toPair k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.1, (hq h).2.2.1⟩ | sqr a => exact (hq h).2.1)
      (fun h => (hk h).2.1) (fun h => (hx1 h).2.1) (fun h => (hx2 h).2.1)) fun _ _ => ?_
    exact assertFermVecQuadLinNeg2CZero_checked fermWs_pos q.toFerm k.ferms x1.ferms x2.ferms qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.2, (hq h).2.2.2⟩ | sqr a => exact (hq h).2.2)
      (fun h => (hk h).2.2) (fun h => (hx1 h).2.2) (fun h => (hx2 h).2.2)

theorem rnsAssertQuadLinNeg2CZeroP2Skip_safe {n : ℕ} {skip pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : RnsQuadReads n q) (hk : RnsReads n k) (hx1 : RnsReads n x1) (hx2 : RnsReads n x2) :
    Safe n (rnsAssertQuadLinNeg2CZeroP2Skip skip pw hpw hle q k x1 x2 qConst c1 c2 cBias) (fun _ _ => True) := by
  refine Safe.bind (quadPow2RowsP2_safe hle q hq) fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 hpw _ _ fun x hx => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr x hqmem
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hk.1 i hi).mono hm1) x hknaf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hx1.1 i hi).mono hm1) x hx1naf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hx2.1 i hi).mono hm1) x hx2naf
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairQuadLinNeg2CZeroSkip_safe skip pairWs_pos q.toPair k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨pairReads_mono hm12 hq.1.2.1, pairReads_mono hm12 hq.2.2.1⟩ | sqr a => exact pairReads_mono hm12 hq.2.1)
      (pairReads_mono hm12 hk.2.1) (pairReads_mono hm12 hx1.2.1) (pairReads_mono hm12 hx2.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermVecQuadLinNeg2CZero_safe fermWs_pos q.toFerm k.ferms x1.ferms x2.ferms qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨fermReads_mono hm123 hq.1.2.2, fermReads_mono hm123 hq.2.2.2⟩ | sqr a => exact fermReads_mono hm123 hq.2.2)
      (fermReads_mono hm123 hk.2.2) (fermReads_mono hm123 hx1.2.2) (fermReads_mono hm123 hx2.2.2)

private theorem pow2_quad_lin_neg2c_congr_trunc_skip (env : Environment K) {pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    {qrows : List (Word pw)} {k x1 x2 : Word pow2W}
    {qConst c1 c2 : ℕ} {cBias vq vk vx1 vx2 : ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hx1 : (wordVal env x1 : ℤ) ≡ vx1 [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hx2 : (wordVal env x2 : ℤ) ≡ vx2 [ZMOD (modVal .pow2 pow2W : ℤ)]) :
    listWordSum env (qrows ++ nafPow2Rows (negModConst .pow2 pw qConst) (truncPow2 hle k) ++
        nafPow2Rows (negModConst .pow2 pw c1) (truncPow2 hle x1) ++
        nafPow2Rows (negModConst .pow2 pw c2) (truncPow2 hle x2)) -
      (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw c1) +
        nafPow2Bias pw (negModConst .pow2 pw c2) - cBias) ≡
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias [ZMOD (modVal .pow2 pw : ℤ)] := by
  simp only [listWordSum_append]
  have hcm0 := (listWordSum_nafPow2Rows env (negModConst .pow2 pw qConst) (truncPow2 hle k)).trans
    ((negModConst_mod .pow2 hpw qConst).mul (wordVal_truncPow2_mod env hle k hk))
  have hcm1 := (listWordSum_nafPow2Rows env (negModConst .pow2 pw c1) (truncPow2 hle x1)).trans
    ((negModConst_mod .pow2 hpw c1).mul (wordVal_truncPow2_mod env hle x1 hx1))
  have hcm2 := (listWordSum_nafPow2Rows env (negModConst .pow2 pw c2) (truncPow2 hle x2)).trans
    ((negModConst_mod .pow2 hpw c2).mul (wordVal_truncPow2_mod env hle x2 hx2))
  have h1 := (((hq.add hcm0).add hcm1).add hcm2).sub_right (-cBias)
  convert h1 using 1 <;> ring

theorem rnsAssertQuadLinNeg2CZeroP2Skip_sound (env : Environment K) {skip pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal)
    (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : RnsQuadRepresentsSkip skip env q vq)
    (hk : RnsRepresentsSkip skip env k vk)
    (hx1 : RnsRepresentsSkip skip env x1 vx1)
    (hx2 : RnsRepresentsSkip skip env x2 vx2) :
    soundJudge env (rnsAssertQuadLinNeg2CZeroP2Skip skip pw hpw hle q k x1 x2 qConst c1 c2 cBias)
      (fun _ => ∀ m ∈ (2 ^ pw :: (pairModListSkip skip pairWs ++ fermModList fermWs)),
        (m : ℤ) ∣ (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias)) := by
  have hqP2 : soundJudge env (quadPow2RowsP2 hle q)
      (fun qrows => listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)]) := by
    cases q with
    | empty => rcases hq with rfl; exact soundJudge.pure [] (by simp [listWordSum])
    | mul a b =>
        rcases hq with ⟨va, vb, ha, hb, rfl⟩
        exact soundJudge.weaken (xorMulPow2Rows_sound env _ _) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod env hle a.p2 ha.1).mul (wordVal_truncPow2_mod env hle b.p2 hb.1))
    | sqr a =>
        rcases hq with ⟨va, ha, rfl⟩
        exact soundJudge.weaken (xorSqrPow2Rows_sound env (truncPow2 hle a.p2)) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod env hle a.p2 ha.1).mul (wordVal_truncPow2_mod env hle a.p2 ha.1))
  refine soundJudge.bind hqP2 fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env hpw _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairQuadLinNeg2CZeroSkip_sound env skip pairWs_pos q.toPair k.pairs x1.pairs x2.pairs
    qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    hk.2.1 hx1.2.1 hx2.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinNeg2CZero_sound env fermWs_pos q.toFerm k.ferms x1.ferms x2.ferms
    qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    hk.2.2 hx1.2.2 hx2.2.2) fun _ hferm => ?_
  intro m hmem
  simp only [List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | hmem | hmem
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp
      ((pow2_quad_lin_neg2c_congr_trunc_skip env hpw hle hqr hk.1 hx1.1 hx2.1).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertQuadLinNeg2CZeroP2Skip_complete (env : ProverEnvironment K) {skip pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal)
    (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : RnsQuadRepresentsSkip skip env.toEnvironment q vq)
    (hk : RnsRepresentsSkip skip env.toEnvironment k vk)
    (hx1 : RnsRepresentsSkip skip env.toEnvironment x1 vx1)
    (hx2 : RnsRepresentsSkip skip env.toEnvironment x2 vx2)
    (hzero : vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) :
    completeJudge env (rnsAssertQuadLinNeg2CZeroP2Skip skip pw hpw hle q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  let E := env.toEnvironment
  have hqP2 : completeJudge env (quadPow2RowsP2 hle q)
      (fun qrows => listWordSum E qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)]) := by
    cases q with
    | empty => rcases hq with rfl; exact completeJudge.pure [] (by simp [listWordSum])
    | mul a b =>
        rcases hq with ⟨va, vb, ha, hb, rfl⟩
        exact completeJudge.weaken (xorMulPow2Rows_complete env _ _) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod E hle a.p2 ha.1).mul (wordVal_truncPow2_mod E hle b.p2 hb.1))
    | sqr a =>
        rcases hq with ⟨va, ha, rfl⟩
        exact completeJudge.weaken (xorSqrPow2Rows_complete env (truncPow2 hle a.p2)) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod E hle a.p2 ha.1).mul (wordVal_truncPow2_mod E hle a.p2 ha.1))
  refine completeJudge.bind hqP2 fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env hpw _ _ (by
    have hcon := pow2_quad_lin_neg2c_congr_trunc_skip E hpw hle (qConst := qConst) (c1 := c1) (c2 := c2)
      (cBias := cBias) hqr hk.1 hx1.1 hx2.1
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairQuadLinNeg2CZeroSkip_complete env skip pairWs_pos q.toPair k.pairs x1.pairs x2.pairs
    qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    hk.2.1 hx1.2.1 hx2.2.1 hzero) fun _ _ => ?_
  exact assertFermVecQuadLinNeg2CZero_complete env fermWs_pos q.toFerm k.ferms x1.ferms x2.ferms
    qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    hk.2.2 hx1.2.2 hx2.2.2 hzero

theorem pairModListSkip31_eq : pairModListSkip 31 pairWs = (pairModList pairWs).erase (2^31 + 1) := by
  decide

theorem retainedModList_eq_skip : retainedModList = 2^32 :: (pairModListSkip 31 pairWs ++ fermModList fermWs) := by
  rw [pairModListSkip31_eq]
  decide


/-! ## Specialized two-row Fermat linear-term assertion (c1 = slopeD * 3, c2 = 0) -/

theorem pairModListSkip_eq_C1 (skip : ℕ) : ∀ ws : List ℕ,
    pairModListSkip skip ws = pairModListSkipC1 skip ws
  | [] => rfl
  | w :: ws => by
    simp only [pairModListSkip, pairModListSkipC1, pairModListSkip_eq_C1 skip ws]

def rnsAssertQuadLinNeg2CZeroP2SkipC1 (skip pw : ℕ) (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← quadPow2RowsP2 hle (.mul a b)
  let qNeg := negModConst .pow2 pw qConst
  let c1Neg := negModConst .pow2 pw (slopeD * 3)
  let c2Neg := negModConst .pow2 pw 0
  let p2rows := qrows ++ nafPow2Rows qNeg (truncPow2 hle k.p2) ++
    nafPow2Rows c1Neg (truncPow2 hle x1.p2) ++ nafPow2Rows c2Neg (truncPow2 hle x2.p2)
  let p2bias := nafPow2Bias pw qNeg + nafPow2Bias pw c1Neg + nafPow2Bias pw c2Neg - cBias
  assertZeroModRows .pow2 hpw p2rows p2bias
  assertPairMulQuadLinNeg2CZeroSkipC1 skip pairWs_pos pairWs_allC1 a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias
  assertFermMulQuadLinNeg2CZeroC1List fermWs_pos fermWs_allC1 a.ferms b.ferms k.ferms x1.ferms qConst cBias

def rnsAssertQuadLinNeg2CZeroP2SkipC1Cost (skip pw : ℕ) (qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 pw qConst
  let c1Neg := negModConst .pow2 pw (slopeD * 3)
  let c2Neg := negModConst .pow2 pw 0
  let nP2 := quadPow2RowCountP2 pw .mul + nafPow2RowCount pw qNeg +
    nafPow2RowCount pw c1Neg + nafPow2RowCount pw c2Neg
  let p2bias := nafPow2Bias pw qNeg + nafPow2Bias pw c1Neg + nafPow2Bias pw c2Neg - cBias
  ⟨quadPow2AndsP2 pw .mul, quadPow2AndsP2 pw .mul⟩ +
  assertZeroModRowsCost .pow2 pw nP2 p2bias +
  assertPairMulQuadLinNeg2CZeroSkipC1Cost skip pairWs qConst cBias +
  assertFermMulQuadLinNeg2CZeroC1ListCost fermWs qConst cBias

def rnsAssertQuadLinNeg2CZeroP2SkipC1Elab (skip pw : ℕ) (qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 pw qConst
  let c1Neg := negModConst .pow2 pw (slopeD * 3)
  let c2Neg := negModConst .pow2 pw 0
  let nP2 := quadPow2RowCountP2 pw .mul + nafPow2RowCount pw qNeg +
    nafPow2RowCount pw c1Neg + nafPow2RowCount pw c2Neg
  let p2bias := nafPow2Bias pw qNeg + nafPow2Bias pw c1Neg + nafPow2Bias pw c2Neg - cBias
  quadPow2AndsP2 pw .mul +
  assertZeroModRowsElab .pow2 pw nP2 p2bias +
  assertPairMulQuadLinNeg2CZeroSkipC1Elab skip pairWs qConst cBias +
  assertFermMulQuadLinNeg2CZeroC1ListElab fermWs qConst cBias

theorem rnsAssertQuadLinNeg2CZeroP2SkipC1_cost {skip pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinNeg2CZeroP2SkipC1 skip pw hpw hle a b k x1 x2 qConst cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipC1Cost skip pw qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (quadPow2RowsP2_cost hle (.mul a b)) (quadPow2RowsP2_output_len hle (.mul a b)) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 pw
       (quadPow2RowCountP2 pw .mul + nafPow2RowCount pw (negModConst .pow2 pw qConst) +
         nafPow2RowCount pw (negModConst .pow2 pw (slopeD * 3)) + nafPow2RowCount pw (negModConst .pow2 pw 0))
       (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw (slopeD * 3)) +
         nafPow2Bias pw (negModConst .pow2 pw 0) - cBias))
       (assertZeroModRows_cost .pow2 hpw _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc, RnsQuad.kind])) fun _ =>
     CostIs.bind (assertPairMulQuadLinNeg2CZeroSkipC1_cost skip pairWs_pos pairWs_allC1 a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias) fun _ =>
     assertFermMulQuadLinNeg2CZeroC1List_cost fermWs_pos fermWs_allC1 a.ferms b.ferms k.ferms x1.ferms qConst cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipC1Cost, quadPow2RowCountP2, quadPow2AndsP2,
      RnsQuad.kind, count_add_assoc', add_assoc])

theorem rnsAssertQuadLinNeg2CZeroP2SkipC1_elab {skip pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinNeg2CZeroP2SkipC1 skip pw hpw hle a b k x1 x2 qConst cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipC1Elab skip pw qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (quadPow2RowsP2_elab hle (.mul a b)) (quadPow2RowsP2_output_len hle (.mul a b)) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 pw
       (quadPow2RowCountP2 pw .mul + nafPow2RowCount pw (negModConst .pow2 pw qConst) +
         nafPow2RowCount pw (negModConst .pow2 pw (slopeD * 3)) + nafPow2RowCount pw (negModConst .pow2 pw 0))
       (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw (slopeD * 3)) +
         nafPow2Bias pw (negModConst .pow2 pw 0) - cBias))
       (assertZeroModRows_elab .pow2 hpw _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc, RnsQuad.kind])) fun _ =>
     ElabSpec.bind (assertPairMulQuadLinNeg2CZeroSkipC1_elab skip pairWs_pos pairWs_allC1 a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias) fun _ =>
     assertFermMulQuadLinNeg2CZeroC1List_elab fermWs_pos fermWs_allC1 a.ferms b.ferms k.ferms x1.ferms qConst cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipC1Elab, quadPow2RowCountP2, quadPow2AndsP2, RnsQuad.kind, add_assoc])

theorem rnsAssertQuadLinNeg2CZeroP2SkipC1_checked {aff : Prop} {skip pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b) (hk : aff → RnsAffine k)
    (hx1 : aff → RnsAffine x1) (hx2 : aff → RnsAffine x2) :
    Checked aff (rnsAssertQuadLinNeg2CZeroP2SkipC1 skip pw hpw hle a b k x1 x2 qConst cBias) (fun _ => True) := by
  refine Checked.bind (quadPow2RowsP2_checked hle (.mul a b)
    (fun h => ⟨ha h, hb h⟩)) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 hpw _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr h x hqmem
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hk h).1) x hknaf
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hx1 h).1) x hx1naf
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hx2 h).1) x hx2naf
  · refine Checked.bind (assertPairMulQuadLinNeg2CZeroSkipC1_checked skip pairWs_pos pairWs_allC1
      a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias
      (fun h => (ha h).2.1) (fun h => (hb h).2.1) (fun h => (hk h).2.1)
      (fun h => (hx1 h).2.1) (fun h => (hx2 h).2.1)) fun _ _ => ?_
    exact assertFermMulQuadLinNeg2CZeroC1List_checked fermWs_pos fermWs_allC1
      a.ferms b.ferms k.ferms x1.ferms qConst cBias
      (fun h => (ha h).2.2) (fun h => (hb h).2.2) (fun h => (hk h).2.2) (fun h => (hx1 h).2.2)

theorem rnsAssertQuadLinNeg2CZeroP2SkipC1_safe {n : ℕ} {skip pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (ha : RnsReads n a) (hb : RnsReads n b) (hk : RnsReads n k)
    (hx1 : RnsReads n x1) (hx2 : RnsReads n x2) :
    Safe n (rnsAssertQuadLinNeg2CZeroP2SkipC1 skip pw hpw hle a b k x1 x2 qConst cBias) (fun _ _ => True) := by
  refine Safe.bind (quadPow2RowsP2_safe hle (.mul a b) ⟨ha, hb⟩) fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 hpw _ _ fun x hx => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr x hqmem
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hk.1 i hi).mono hm1) x hknaf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hx1.1 i hi).mono hm1) x hx1naf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hx2.1 i hi).mono hm1) x hx2naf
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairMulQuadLinNeg2CZeroSkipC1_safe skip pairWs_pos pairWs_allC1
      a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias
      (pairReads_mono hm12 ha.2.1) (pairReads_mono hm12 hb.2.1) (pairReads_mono hm12 hk.2.1)
      (pairReads_mono hm12 hx1.2.1) (pairReads_mono hm12 hx2.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermMulQuadLinNeg2CZeroC1List_safe fermWs_pos fermWs_allC1
      a.ferms b.ferms k.ferms x1.ferms qConst cBias
      (fermReads_mono hm123 ha.2.2) (fermReads_mono hm123 hb.2.2)
      (fermReads_mono hm123 hk.2.2) (fermReads_mono hm123 hx1.2.2)

theorem rnsAssertQuadLinNeg2CZeroP2SkipC1_sound (env : Environment K) {skip pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias va vb vk vx1 vx2 : ℤ)
    (ha : RnsRepresentsSkip skip env a va) (hb : RnsRepresentsSkip skip env b vb)
    (hk : RnsRepresentsSkip skip env k vk) (hx1 : RnsRepresentsSkip skip env x1 vx1)
    (hx2 : RnsRepresentsSkip skip env x2 vx2) :
    soundJudge env (rnsAssertQuadLinNeg2CZeroP2SkipC1 skip pw hpw hle a b k x1 x2 qConst cBias)
      (fun _ => ∀ m ∈ (2 ^ pw :: (pairModListSkip skip pairWs ++ fermModList fermWs)),
        (m : ℤ) ∣ (va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias)) := by
  have hqP2 : soundJudge env (quadPow2RowsP2 hle (.mul a b))
      (fun qrows => listWordSum env qrows ≡ va * vb [ZMOD (modVal .pow2 pw : ℤ)]) := by
    refine soundJudge.weaken (xorMulPow2Rows_sound env _ _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env hle a.p2 ha.1).mul (wordVal_truncPow2_mod env hle b.p2 hb.1))
  refine soundJudge.bind hqP2 fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env hpw _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairMulQuadLinNeg2CZeroSkipC1_sound env skip pairWs_pos pairWs_allC1
    a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias va vb vk vx1 vx2
    ha.2.1 hb.2.1 hk.2.1 hx1.2.1 hx2.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermMulQuadLinNeg2CZeroC1List_sound env fermWs_pos fermWs_allC1
    a.ferms b.ferms k.ferms x1.ferms qConst cBias va vb vk vx1
    ha.2.2 hb.2.2 hk.2.2 hx1.2.2) fun _ hferm => ?_
  intro m hmem
  simp only [List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | hmem | hmem
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hcon := pow2_quad_lin_neg2c_congr_trunc_skip env hpw hle
      (qConst := qConst) (c1 := slopeD * 3) (c2 := 0) (cBias := cBias) hqr hk.1 hx1.1 hx2.1
    have hcon' : listWordSum env (qrows ++ nafPow2Rows (negModConst .pow2 pw qConst) (truncPow2 hle k.p2) ++
        nafPow2Rows (negModConst .pow2 pw (slopeD * 3)) (truncPow2 hle x1.p2) ++
        nafPow2Rows (negModConst .pow2 pw 0) (truncPow2 hle x2.p2)) -
        (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw (slopeD * 3)) +
          nafPow2Bias pw (negModConst .pow2 pw 0) - cBias) ≡
        va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias [ZMOD (modVal .pow2 pw : ℤ)] := by
      simpa [Nat.cast_zero, zero_mul, sub_zero] using hcon
    have hd := Int.modEq_zero_iff_dvd.mp (hcon'.symm.trans h0)
    simpa [modVal] using hd
  · rw [pairModListSkip_eq_C1 skip pairWs] at hmem
    exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertQuadLinNeg2CZeroP2SkipC1_complete (env : ProverEnvironment K) {skip pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias va vb vk vx1 vx2 : ℤ)
    (ha : RnsRepresentsSkip skip env.toEnvironment a va) (hb : RnsRepresentsSkip skip env.toEnvironment b vb)
    (hk : RnsRepresentsSkip skip env.toEnvironment k vk) (hx1 : RnsRepresentsSkip skip env.toEnvironment x1 vx1)
    (hx2 : RnsRepresentsSkip skip env.toEnvironment x2 vx2)
    (hzero : va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias = 0) :
    completeJudge env (rnsAssertQuadLinNeg2CZeroP2SkipC1 skip pw hpw hle a b k x1 x2 qConst cBias) (fun _ => True) := by
  let E := env.toEnvironment
  have hqP2 : completeJudge env (quadPow2RowsP2 hle (.mul a b))
      (fun qrows => listWordSum E qrows ≡ va * vb [ZMOD (modVal .pow2 pw : ℤ)]) := by
    refine completeJudge.weaken (xorMulPow2Rows_complete env _ _) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod E hle a.p2 ha.1).mul (wordVal_truncPow2_mod E hle b.p2 hb.1))
  refine completeJudge.bind hqP2 fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env hpw _ _ (by
    have hcon := pow2_quad_lin_neg2c_congr_trunc_skip E hpw hle
      (qConst := qConst) (c1 := slopeD * 3) (c2 := 0) (cBias := cBias) hqr hk.1 hx1.1 hx2.1
    have hcon' : listWordSum E (qrows ++ nafPow2Rows (negModConst .pow2 pw qConst) (truncPow2 hle k.p2) ++
        nafPow2Rows (negModConst .pow2 pw (slopeD * 3)) (truncPow2 hle x1.p2) ++
        nafPow2Rows (negModConst .pow2 pw 0) (truncPow2 hle x2.p2)) -
        (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw (slopeD * 3)) +
          nafPow2Bias pw (negModConst .pow2 pw 0) - cBias) ≡
        va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias [ZMOD (modVal .pow2 pw : ℤ)] := by
      simpa [Nat.cast_zero, zero_mul, sub_zero] using hcon
    rw [hzero] at hcon'
    exact Int.modEq_zero_iff_dvd.mp hcon')) fun _ _ => ?_
  refine completeJudge.bind (assertPairMulQuadLinNeg2CZeroSkipC1_complete env skip pairWs_pos pairWs_allC1
    a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias va vb vk vx1 vx2
    ha.2.1 hb.2.1 hk.2.1 hx1.2.1 hx2.2.1 hzero) fun _ _ => ?_
  exact assertFermMulQuadLinNeg2CZeroC1List_complete env fermWs_pos fermWs_allC1
    a.ferms b.ferms k.ferms x1.ferms qConst cBias va vb vk vx1
    ha.2.2 hb.2.2 hk.2.2 hx1.2.2 hzero

end GF2BatchTileTree.HighWindow
