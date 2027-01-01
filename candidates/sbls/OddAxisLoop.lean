import Solution.BabyJubJubScalarMulBLS12381.OddAxisHead
import Solution.BabyJubJubScalarMulBLS12381.GreedyTaggedLoop
import Solution.BabyJubJubScalarMulBLS12381.GreedyTaggedLoopComplete
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
open Solution.BabyJubJubScalarMulBLS12381.Folding.SevenJoint
open Specs.BLS12381Fr Specs.BabyJubJub
open Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core Crt4MontComplete GroupLaw JumboMont Short MontCurve MontComplete
open Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

def oddLoop (pick : ℕ → Circuit Host (SevenSelected × SevenSelected)) (acc : DState) : Circuit Host DState := do
  let r ← pick 30
  let a ← oddHead acc (Wheel.sevenUnpack r.1.1) (Wheel.sevenUnpack r.2.1)
    r.1.2.1 r.1.2.2.1 r.2.2.1 r.2.2.2.1 r.1.2.2.2 r.2.2.2.2
  tripleLoop pick 10 a

theorem oddLoop_cost (pick : ℕ → Circuit Host (SevenSelected × SevenSelected))
    (cp : ℕ) [∀ j, Cost.HasCost (pick j) ⟨cp,cp⟩] (acc : DState) :
    Cost.HasCost (oddLoop pick acc)
      ⟨cp+2373+(3*cp+7007)*10,cp+2378+(3*cp+7020)*10⟩ := by
  unfold oddLoop
  letI (s : DState) : Cost.HasCost (tripleLoop pick 10 s)
      ⟨(3*cp+7007)*10,(3*cp+7020)*10⟩ := tripleLoop_cost pick cp (fun _ => inferInstance) 10 s
  have hc : Cost.HasCost (do
    let r ← pick 30
    let a ← oddHead acc (Wheel.sevenUnpack r.1.1) (Wheel.sevenUnpack r.2.1)
      r.1.2.1 r.1.2.2.1 r.2.2.1 r.2.2.2.1 r.1.2.2.2 r.2.2.2.2
    tripleLoop pick 10 a)
      ⟨cp+(2373+(3*cp+7007)*10),cp+(2378+(3*cp+7020)*10)⟩ := inferInstance
  simpa only [Nat.add_assoc] using hc

theorem oddLoop_sound (env : Environment Host) (pick : ℕ → Circuit Host (SevenSelected × SevenSelected))
    (zs ds as_ ss : ℕ → Point) (ann : TagAnn)
    (hz : ∀ j, j < 62 → OnCurve (zs (j+1))) (hd : ∀ j, j < 62 → OnCurve (ds j))
    (hs : ∀ j, j < 62 → Tagged (ds j) (ss j))
    (hzt : ∀ j, j < 62 → zs j = add (smul 4 (zs (j+1))) (ds j))
    (hat : ∀ j, j < 62 → as_ j = add (smul 4 (as_ (j+1))) (ss j))
    (hp : ∀ j, j < 31 → soundJudge env (pick j) (fun r =>
      ProjectedGrid.GaussianV.SevenInputValid env r.1.1 r.1.2.1 r.1.2.2.2 (ss (2*j+1)) ∧
      ProjectedGrid.GaussianV.SevenInputValid env r.2.1 r.2.2.1 r.2.2.2.2 (ss (2*j))))
    (acc : DState) (ha : Tagged (zs 62) (as_ 62)) (hacc : GreedyLoopValid env acc (as_ 62)) :
    soundJudge env (oddLoop pick acc) (fun out => Tagged (zs 0) (as_ 0) ∧ GreedyLoopValid env out (as_ 0)) := by
  unfold oddLoop
  apply soundJudge.bind (hp 30 (by omega))
  intro r hr
  have hmid : OnCurve (add (smul 4 (zs 62)) (ds 61)) := by rw [← hzt 61 (by omega)]; exact hz 60 (by omega)
  apply soundJudge.bind (oddHead_sound env acc r.1.1 r.2.1 r.1.2.1 r.1.2.2.1 r.2.2.1 r.2.2.2.1 r.1.2.2.2 r.2.2.2.2
    (zs 62) (ds 61) (ds 60) (as_ 62) (ss 61) (ss 60)
    (hz 61 (by omega)) (hd 61 (by omega)) (hd 60 (by omega)) hmid ha
    (hs 61 (by omega)) (hs 60 (by omega)) ann hacc hr.1 hr.2)
  intro a h
  rw [← hzt 61 (by omega), ← hzt 60 (by omega), ← hat 61 (by omega), ← hat 60 (by omega)] at h
  exact greedyTaggedLoop_sound env pick zs ds as_ ss ann hz hd hs hzt hat hp a h.1 h.2

theorem oddLoop_complete (env : ProverEnvironment Host) (pick : ℕ → Circuit Host (SevenSelected × SevenSelected))
    (zs ds as_ ss : ℕ → Point) (ann : TagAnn)
    (hz : ∀ j, j < 62 → OnCurve (zs (j+1))) (hd : ∀ j, j < 62 → OnCurve (ds j))
    (hs : ∀ j, j < 62 → Tagged (ds j) (ss j))
    (hzt : ∀ j, j < 62 → zs j = add (smul 4 (zs (j+1))) (ds j))
    (hat : ∀ j, j < 62 → as_ j = add (smul 4 (as_ (j+1))) (ss j))
    (hp : ∀ j, j < 31 → completeJudge env (pick j) (fun r =>
      ProjectedGrid.GaussianV.SevenInputHonest env.toEnvironment r.1.1 r.1.2.1 r.1.2.2.2 r.1.2.2.1 (ss (2*j+1)) ∧
      ProjectedGrid.GaussianV.SevenInputHonest env.toEnvironment r.2.1 r.2.2.1 r.2.2.2.2 r.2.2.2.1 (ss (2*j))))
    (acc : DState) (ha : Tagged (zs 62) (as_ 62)) (hacc : GreedyCanonical env.toEnvironment acc (as_ 62)) :
    completeJudge env (oddLoop pick acc) (fun out => Tagged (zs 0) (as_ 0) ∧ GreedyCanonical env.toEnvironment out (as_ 0)) := by
  unfold oddLoop
  apply completeJudge.bind (hp 30 (by omega))
  intro r hr
  have hmid : OnCurve (add (smul 4 (zs 62)) (ds 61)) := by rw [← hzt 61 (by omega)]; exact hz 60 (by omega)
  apply completeJudge.bind (oddHead_complete env acc r.1.1 r.2.1 r.1.2.1 r.1.2.2.1 r.2.2.1 r.2.2.2.1 r.1.2.2.2 r.2.2.2.2
    (zs 62) (ds 61) (ds 60) (as_ 62) (ss 61) (ss 60)
    (hz 61 (by omega)) (hd 61 (by omega)) (hd 60 (by omega)) hmid ha
    (hs 61 (by omega)) (hs 60 (by omega)) ann hacc hr.1 hr.2)
  intro a h
  rw [← hzt 61 (by omega), ← hzt 60 (by omega), ← hat 61 (by omega), ← hat 60 (by omega)] at h
  exact greedyTaggedLoop_complete env pick zs ds as_ ss ann hz hd hs hzt hat hp a h.1 h.2
end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
