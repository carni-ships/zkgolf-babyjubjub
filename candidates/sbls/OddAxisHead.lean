import Solution.BabyJubJubScalarMulBLS12381.HeadGuard
import Solution.BabyJubJubScalarMulBLS12381.GreedyThreeSound
import Solution.BabyJubJubScalarMulBLS12381.GreedyThreeComplete
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTriple
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
open Solution.BabyJubJubScalarMulBLS12381.Folding.SevenJoint
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTangentPair
open Specs.BLS12381Fr Specs.BabyJubJub
open Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core Crt4MontComplete GroupLaw JumboMont Short MontCurve MontComplete
open Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

def oddHead (acc : DState) (u1 u2 : XDig) (x1 y1 x2 y2 : Baseline.Wire) (v1 v2 : H2) : Circuit Host DState := do
  let b ← greedyDigitPair acc u1 u2 x1 y1 x2 y2 v1 v2
  let _ ← HeadGuard.checkPairs b.2.1.1 b.2.2.1
  let _ ← HeadGuard.checkPairs b.2.1.2 b.2.2.2
  pure b.1

instance (acc : DState) (u1 u2 : XDig) (x1 y1 x2 y2 : Baseline.Wire) (v1 v2 : H2) :
    Cost.HasCost (oddHead acc u1 u2 x1 y1 x2 y2 v1 v2) ⟨2373,2378⟩ := by
  unfold oddHead
  infer_instance

theorem oddHead_sound (env : Environment Host) (acc : DState)
    (q1 q2 : Fin 7 → Baseline.Wire) (x1 y1 x2 y2 : Baseline.Wire) (v1 v2 : H2)
    (Z D1 D2 A S1 S2 : Point) (hz : OnCurve Z) (hd1 : OnCurve D1) (hd2 : OnCurve D2)
    (hz1 : OnCurve (add (smul 4 Z) D1)) (ha : Tagged Z A) (hs1 : Tagged D1 S1) (hs2 : Tagged D2 S2) (ann : TagAnn)
    (hacc : GreedyLoopValid env acc A)
    (hr1 : ProjectedGrid.GaussianV.SevenInputValid env q1 x1 v1 S1) (hr2 : ProjectedGrid.GaussianV.SevenInputValid env q2 x2 v2 S2) :
    soundJudge env (oddHead acc (Wheel.sevenUnpack q1) (Wheel.sevenUnpack q2) x1 y1 x2 y2 v1 v2)
      (fun out => Tagged (add (smul 4 (add (smul 4 Z) D1)) D2) (add (smul 4 (add (smul 4 A) S1)) S2) ∧
        GreedyLoopValid env out (add (smul 4 (add (smul 4 A) S1)) S2)) := by
  obtain ⟨X,Y,hx,he,hy,hA⟩ := hacc
  obtain ⟨U1,V1,hu1,he1,_,hv1,hS1⟩ := hr1
  obtain ⟨U2,V2,hu2,he2,_,hv2,hS2⟩ := hr2
  have hu1' := hu1.mono (by norm_num : (2680743481853:ℤ) ≤ 6153138835111)
  have hu2' := hu2.mono (by norm_num : (2680743481853:ℤ) ≤ 6153138835111)
  unfold oddHead
  apply soundJudge.bind (greedyDigitPair_deferred_sound env acc (Wheel.sevenUnpack q1) (Wheel.sevenUnpack q2) x1 y1 x2 y2 v1 v2 X U1 U2 Y V1 V2 hx he hy hu1' he1 hv1 hu2' he2 hv2)
  intro b ⟨Xb,Yb,F1,G1,F2,G2,hxb,heb,hyb,hf1,hg1,hf2,hg2,finishb⟩
  apply soundJudge.bind (HeadGuard.checkPairs_sound env b.2.1.1 b.2.2.1 F1 F2 hf1 hf2)
  intro _ ⟨f1,f2⟩
  apply soundJudge.bind (HeadGuard.checkPairs_sound env b.2.1.2 b.2.2.2 G1 G2 hg1 hg2)
  intro _ ⟨g1,g2⟩
  with_reducible obtain ⟨ht,hr⟩ := finishb Z D1 D2 A S1 S2 hz hd1 hd2 hz1 ha hs1 hs2 ann hA hS1 hS2 f1 g1 f2 g2
  apply soundJudge.pure
  exact ⟨ht, Xb,Yb,hxb,heb,hyb,hr⟩

theorem oddHead_complete (env : ProverEnvironment Host) (acc : DState)
    (q1 q2 : Fin 7 → Baseline.Wire) (x1 y1 x2 y2 : Baseline.Wire) (v1 v2 : H2)
    (Z D1 D2 A S1 S2 : Point) (hz : OnCurve Z) (hd1 : OnCurve D1) (hd2 : OnCurve D2)
    (hz1 : OnCurve (add (smul 4 Z) D1)) (ha : Tagged Z A) (hs1 : Tagged D1 S1) (hs2 : Tagged D2 S2) (ann : TagAnn)
    (hacc : GreedyCanonical env.toEnvironment acc A)
    (hr1 : ProjectedGrid.GaussianV.SevenInputHonest env.toEnvironment q1 x1 v1 y1 S1) (hr2 : ProjectedGrid.GaussianV.SevenInputHonest env.toEnvironment q2 x2 v2 y2 S2) :
    completeJudge env (oddHead acc (Wheel.sevenUnpack q1) (Wheel.sevenUnpack q2) x1 y1 x2 y2 v1 v2)
      (fun out => Tagged (add (smul 4 (add (smul 4 Z) D1)) D2) (add (smul 4 (add (smul 4 A) S1)) S2) ∧
        GreedyCanonical env.toEnvironment out (add (smul 4 (add (smul 4 A) S1)) S2)) := by
  unfold oddHead
  apply completeJudge.bind (greedyDigitPair_tagged_complete env acc q1 q2 x1 y1 x2 y2 v1 v2 Z D1 D2 A S1 S2 hz hd1 hd2 hz1 ha hs1 hs2 ann hacc hr1 hr2)
  intro b ⟨ht,hc,hf1,hg1,hf2,hg2⟩
  apply completeJudge.bind (HeadGuard.checkPairs_complete env _ _ 0 0 hf1 hf2 rfl rfl)
  intro _ _
  apply completeJudge.bind (HeadGuard.checkPairs_complete env _ _ 0 0 hg1 hg2 rfl rfl)
  intro _ _
  exact completeJudge.pure _ ⟨ht,hc⟩
end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
