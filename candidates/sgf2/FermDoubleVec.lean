import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.FermDoubleCore
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace Solution.BabyJubJubScalarMulGF2.FermDouble
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsNaf GF2RnsVec LowWordTarget
set_option maxHeartbeats 1500000

def ferms : {ws : List ℕ} → AllPos ws → FermVec ws → FermVec ws → FermVec ws → FermVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, .cons a ar, .cons b br, .cons d dr, .cons k kr, qc, cb => do
    assertion (hws w (List.mem_cons_self ..)) a b d k qc cb
    ferms (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar br dr kr qc cb

def fermsCost : List ℕ → ℕ → ℤ → Count
  | [], _, _ => Count.zero
  | w :: ws, qc, cb => assertionCost w qc cb + fermsCost ws qc cb

def fermsElab : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, qc => assertionElab w qc + fermsElab ws qc

theorem ferms_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : FermVec ws) (qc : ℕ) (cb : ℤ),
    CostIs (ferms hws a b d k qc cb) (fermsCost ws qc cb)
  | [], _, .nil, .nil, .nil, .nil, _, _ => CostIs.pure _
  | w :: ws, hws, .cons a ar, .cons b br, .cons d dr, .cons k kr, qc, cb =>
    CostIs.bind (assertion_cost (hws w (List.mem_cons_self ..)) a b d k qc cb) fun _ =>
      ferms_cost _ ar br dr kr qc cb

theorem ferms_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : FermVec ws) (qc : ℕ) (cb : ℤ),
    ElabSpec (ferms hws a b d k qc cb) (fermsElab ws qc)
  | [], _, .nil, .nil, .nil, .nil, _, _ => ElabSpec.pure _
  | w :: ws, hws, .cons a ar, .cons b br, .cons d dr, .cons k kr, qc, cb =>
    ElabSpec.bind (assertion_elab (hws w (List.mem_cons_self ..)) a b d k qc cb) fun _ =>
      ferms_elab _ ar br dr kr qc cb

theorem ferms_checked {aff : Prop} : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : FermVec ws) (qc : ℕ) (cb : ℤ),
    (aff → FermAffine a) → (aff → FermAffine b) → (aff → FermAffine d) → (aff → FermAffine k) →
    Checked aff (ferms hws a b d k qc cb) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons a ar, .cons b br, .cons d dr, .cons k kr, qc, cb, ha, hb, hd, hk =>
    Checked.bind (assertion_checked (hws w (List.mem_cons_self ..)) a b d k qc cb
      (fun h => (ha h).1) (fun h => (hb h).1) (fun h => (hd h).1) (fun h => (hk h).1)) fun _ _ =>
      ferms_checked _ ar br dr kr qc cb (fun h => (ha h).2) (fun h => (hb h).2) (fun h => (hd h).2) (fun h => (hk h).2)

theorem ferms_safe {n : ℕ} : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : FermVec ws) (qc : ℕ) (cb : ℤ),
    FermReads n a → FermReads n b → FermReads n d → FermReads n k →
    Safe n (ferms hws a b d k qc cb) (fun _ _ => True)
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons a ar, .cons b br, .cons d dr, .cons k kr, qc, cb, ha, hb, hd, hk =>
    Safe.bind (assertion_safe (hws w (List.mem_cons_self ..)) a b d k qc cb ha.1 hb.1 hd.1 hk.1) fun _ hm _ _ =>
      ferms_safe _ ar br dr kr qc cb (fermReads_mono hm ha.2) (fermReads_mono hm hb.2) (fermReads_mono hm hd.2) (fermReads_mono hm hk.2)

theorem ferms_sound (e : Environment K) : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : FermVec ws) (qc : ℕ) (cb va vb vd vk : ℤ),
    FermRepresents e a va → FermRepresents e b vb → FermRepresents e d vd → FermRepresents e k vk →
    soundJudge e (ferms hws a b d k qc cb)
      (fun _ => ∀ m ∈ fermModList ws, (m : ℤ) ∣ (va*vb - 2*vd - qc*vk + cb))
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _ => soundJudge.pure _ fun _ h => by cases h
  | w :: ws, hws, .cons a ar, .cons b br, .cons d dr, .cons k kr, qc, cb, va, vb, vd, vk, ha, hb, hd, hk => by
    refine soundJudge.bind (assertion_sound e (hws w (List.mem_cons_self ..)) a b d k qc cb va vb vd vk ha.1 hb.1 hd.1 hk.1) fun _ hf => ?_
    refine soundJudge.weaken (ferms_sound e _ ar br dr kr qc cb va vb vd vk ha.2 hb.2 hd.2 hk.2) fun _ hr m hm => ?_
    simp only [fermModList, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simpa [modVal] using hf
    · exact hr m hm

theorem ferms_complete (e : ProverEnvironment K) : ∀ {ws : List ℕ} (hws : AllPos ws) (a b d k : FermVec ws) (qc : ℕ) (cb va vb vd vk : ℤ),
    FermRepresents e.toEnvironment a va → FermRepresents e.toEnvironment b vb → FermRepresents e.toEnvironment d vd → FermRepresents e.toEnvironment k vk →
    va*vb - 2*vd - qc*vk + cb = 0 → completeJudge e (ferms hws a b d k qc cb) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons a ar, .cons b br, .cons d dr, .cons k kr, qc, cb, va, vb, vd, vk, ha, hb, hd, hk, hz => by
    refine completeJudge.bind (assertion_complete e (hws w (List.mem_cons_self ..)) a b d k qc cb va vb vd vk ha.1 hb.1 hd.1 hk.1 (by simp [hz])) fun _ _ => ?_
    exact ferms_complete e _ ar br dr kr qc cb va vb vd vk ha.2 hb.2 hd.2 hk.2 hz
end Solution.BabyJubJubScalarMulGF2.FermDouble
