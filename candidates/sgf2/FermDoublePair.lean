import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.FermDoubleVec
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace Solution.BabyJubJubScalarMulGF2.FermDouble
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsNaf GF2RnsVec GF2RnsExtra LowWordTarget
set_option maxHeartbeats 1500000

private theorem count_assoc (a b c : Count) : a + (b + c) = (a + b) + c := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

def pairs : {ws : List ℕ} → AllPos ws → PairVec ws → PairVec ws → PairVec ws → PairVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons dm df dr, .cons km kf kr, qc, cb => do
    let hw := hws w (List.mem_cons_self ..)
    assertMersQuadLinZero hw (some (am, some bm)) [] [rotl1 dm] km qc cb
    assertion hw af bf df kf qc cb
    pairs (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar br dr kr qc cb

def pairsCost : List ℕ → ℕ → ℤ → Count
  | [], _, _ => Count.zero
  | w :: ws, qc, cb => assertMersQuadLinZeroCost w .mul 0 1 qc cb +
      assertionCost w qc cb + pairsCost ws qc cb

def pairsElab : List ℕ → ℕ → ℤ → ℕ
  | [], _, _ => 0
  | w :: ws, qc, cb => assertMersQuadLinZeroElab w .mul 0 1 qc cb +
      assertionElab w qc + pairsElab ws qc cb

theorem pairs_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : PairVec ws) (qc : ℕ) (cb : ℤ),
    CostIs (pairs hws a b d k qc cb) (pairsCost ws qc cb)
  | [], _, .nil, .nil, .nil, .nil, _, _ => CostIs.pure _
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons dm df dr, .cons km kf kr, qc, cb => by
    refine costIs_eq (CostIs.bind (assertMersQuadLinZero_cost (hws w (List.mem_cons_self ..)) (some (am, some bm)) [] [rotl1 dm] km qc cb) fun _ =>
      CostIs.bind (assertion_cost (hws w (List.mem_cons_self ..)) af bf df kf qc cb) fun _ => pairs_cost _ ar br dr kr qc cb) ?_
    simp [pairsCost, mersQuadKind, count_assoc]

theorem pairs_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : PairVec ws) (qc : ℕ) (cb : ℤ),
    ElabSpec (pairs hws a b d k qc cb) (pairsElab ws qc cb)
  | [], _, .nil, .nil, .nil, .nil, _, _ => ElabSpec.pure _
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons dm df dr, .cons km kf kr, qc, cb => by
    refine ElabSpec.eq (ElabSpec.bind (assertMersQuadLinZero_elab (hws w (List.mem_cons_self ..)) (some (am, some bm)) [] [rotl1 dm] km qc cb) fun _ =>
      ElabSpec.bind (assertion_elab (hws w (List.mem_cons_self ..)) af bf df kf qc cb) fun _ => pairs_elab _ ar br dr kr qc cb) ?_
    simp [pairsElab, mersQuadKind, Nat.add_assoc]

theorem pairs_checked {aff : Prop} : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : PairVec ws) (qc : ℕ) (cb : ℤ),
    (aff → PairAffine a) → (aff → PairAffine b) → (aff → PairAffine d) → (aff → PairAffine k) →
    Checked aff (pairs hws a b d k qc cb) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons dm df dr, .cons km kf kr, qc, cb, ha, hb, hd, hk => by
    refine Checked.bind (assertMersQuadLinZero_checked (hws w (List.mem_cons_self ..)) (some (am, some bm)) [] [rotl1 dm] km qc cb
      (fun h => ⟨(ha h).1, (hb h).1⟩) (fun _ _ hx => by simp at hx)
      (fun h x hx => by simp only [List.mem_singleton] at hx; subst x; exact affine_rotl1 (hd h).1) (fun h => (hk h).1)) fun _ _ => ?_
    refine Checked.bind (assertion_checked (hws w (List.mem_cons_self ..)) af bf df kf qc cb
      (fun h => (ha h).2.1) (fun h => (hb h).2.1) (fun h => (hd h).2.1) (fun h => (hk h).2.1)) fun _ _ => ?_
    exact pairs_checked _ ar br dr kr qc cb (fun h => (ha h).2.2) (fun h => (hb h).2.2) (fun h => (hd h).2.2) (fun h => (hk h).2.2)

theorem pairs_safe {n : ℕ} : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : PairVec ws) (qc : ℕ) (cb : ℤ),
    PairReads n a → PairReads n b → PairReads n d → PairReads n k →
    Safe n (pairs hws a b d k qc cb) (fun _ _ => True)
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons dm df dr, .cons km kf kr, qc, cb, ha, hb, hd, hk => by
    refine Safe.bind (assertMersQuadLinZero_safe (hws w (List.mem_cons_self ..)) (some (am, some bm)) [] [rotl1 dm] km qc cb
      ⟨ha.1, hb.1⟩ (fun _ hx => by simp at hx)
      (fun x hx => by simp only [List.mem_singleton] at hx; subst x; exact reads_rotl1 hd.1) hk.1) fun _ hm1 _ _ => ?_
    refine Safe.bind (assertion_safe (hws w (List.mem_cons_self ..)) af bf df kf qc cb
      (fun i hi => (ha.2.1 i hi).mono hm1) (fun i hi => (hb.2.1 i hi).mono hm1)
      (fun i hi => (hd.2.1 i hi).mono hm1) (fun i hi => (hk.2.1 i hi).mono hm1)) fun _ hm2 _ _ => ?_
    have hm := le_trans hm1 hm2
    exact pairs_safe _ ar br dr kr qc cb (pairReads_mono hm ha.2.2) (pairReads_mono hm hb.2.2) (pairReads_mono hm hd.2.2) (pairReads_mono hm hk.2.2)

private theorem rot_mod (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (d : Word w) (vd : ℤ)
    (hd : (wordVal e d : ℤ) ≡ vd [ZMOD (modVal .mers w : ℤ)]) :
    (wordVal e (rotl1 d) : ℤ) ≡ 2*vd [ZMOD (modVal .mers w : ℤ)] := by
  have h := wordVal_carryShift_mod .mers e hw d
  simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at h
  exact h.trans (hd.mul_left 2)

theorem pairs_sound (e : Environment K) : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : PairVec ws) (qc : ℕ) (cb va vb vd vk : ℤ),
    PairRepresents e a va → PairRepresents e b vb → PairRepresents e d vd → PairRepresents e k vk →
    soundJudge e (pairs hws a b d k qc cb)
      (fun _ => ∀ m ∈ pairModList ws, (m : ℤ) ∣ (va*vb - 2*vd - qc*vk + cb))
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _ => soundJudge.pure _ fun _ h => by cases h
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons dm df dr, .cons km kf kr, qc, cb, va, vb, vd, vk, ha, hb, hd, hk => by
    have hm := assertMersQuadLinZero_sound e (hws w (List.mem_cons_self ..)) (some (am, some bm)) [] [rotl1 dm] km qc cb (va*vb) vk [] [2*vd]
      ⟨va, vb, ha.1, hb.1, rfl⟩ List.Forall₂.nil (List.Forall₂.cons (rot_mod e (hws w (List.mem_cons_self ..)) dm vd hd.1) List.Forall₂.nil) hk.1
    refine soundJudge.bind hm fun _ hmers => ?_
    refine soundJudge.bind (assertion_sound e (hws w (List.mem_cons_self ..)) af bf df kf qc cb va vb vd vk ha.2.1 hb.2.1 hd.2.1 hk.2.1) fun _ hferm => ?_
    refine soundJudge.weaken (pairs_sound e _ ar br dr kr qc cb va vb vd vk ha.2.2 hb.2.2 hd.2.2 hk.2.2) fun _ hr m hmem => ?_
    simp only [pairModList, List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hmem
    · simpa [modVal] using hmers
    · simpa [modVal] using hferm
    · exact hr m hmem

theorem pairs_complete (e : ProverEnvironment K) : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : PairVec ws) (qc : ℕ) (cb va vb vd vk : ℤ),
    PairRepresents e.toEnvironment a va → PairRepresents e.toEnvironment b vb → PairRepresents e.toEnvironment d vd → PairRepresents e.toEnvironment k vk →
    va*vb - 2*vd - qc*vk + cb = 0 → completeJudge e (pairs hws a b d k qc cb) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons dm df dr, .cons km kf kr, qc, cb, va, vb, vd, vk, ha, hb, hd, hk, hz => by
    refine completeJudge.bind (assertMersQuadLinZero_complete e (hws w (List.mem_cons_self ..)) (some (am, some bm)) [] [rotl1 dm] km qc cb (va*vb) vk [] [2*vd]
      ⟨va, vb, ha.1, hb.1, rfl⟩ List.Forall₂.nil (List.Forall₂.cons (rot_mod e.toEnvironment (hws w (List.mem_cons_self ..)) dm vd hd.1) List.Forall₂.nil) hk.1 (by simpa using hz)) fun _ _ => ?_
    refine completeJudge.bind (assertion_complete e (hws w (List.mem_cons_self ..)) af bf df kf qc cb va vb vd vk ha.2.1 hb.2.1 hd.2.1 hk.2.1 (by simp [hz])) fun _ _ => ?_
    exact pairs_complete e _ ar br dr kr qc cb va vb vd vk ha.2.2 hb.2.2 hd.2.2 hk.2.2 hz
end Solution.BabyJubJubScalarMulGF2.FermDouble
