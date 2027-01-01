import Solution.BabyJubJubScalarMulBLS12381.GreedySixSound
import Solution.BabyJubJubScalarMulBLS12381.GreedySixComplete
import Solution.BabyJubJubScalarMulBLS12381.GreedySixCost
import Solution.BabyJubJubScalarMulBLS12381.GaussianVPairLoop
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
open Solution.BabyJubJubScalarMulBLS12381.Folding.SevenJoint
open Specs.BLS12381Fr
open Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core JumboMont
open Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

def sixStep (acc : DState) (a b c : SevenSelected × SevenSelected) : Circuit Host DState :=
  let r : Fin 6 → SevenSelected := ![a.1, a.2, b.1, b.2, c.1, c.2]
  greedySix acc (fun i => Wheel.sevenUnpack (r i).1) (fun i => (r i).2.1)
    (fun i => (r i).2.2.1) (fun i => (r i).2.2.2)

instance (acc : DState) (a b c : SevenSelected × SevenSelected) :
    Cost.HasCost (sixStep acc a b c) ⟨7007,7020⟩ := by
  unfold sixStep
  infer_instance

def tripleLoop (pick : ℕ → Circuit Host (SevenSelected × SevenSelected)) : ℕ → DState → Circuit Host DState
  | 0, acc => pure acc
  | j+1, acc => do
      let a ← pick (3*j+2)
      let b ← pick (3*j+1)
      let c ← pick (3*j)
      let next ← sixStep acc a b c
      tripleLoop pick j next

theorem tripleLoop_sound (env : Environment Host)
    (pick : ℕ → Circuit Host (SevenSelected × SevenSelected))
    (inv : ℕ → DState → Prop) (read : ℕ → SevenSelected → Prop)
    (hp : ∀ j, j < 31 → soundJudge env (pick j) (fun r => read (2*j+1) r.1 ∧ read (2*j) r.2))
    (hs : ∀ j, j < 10 → ∀ acc a b c, inv (6*j+6) acc →
      read (6*j+5) a.1 → read (6*j+4) a.2 → read (6*j+3) b.1 →
      read (6*j+2) b.2 → read (6*j+1) c.1 → read (6*j) c.2 →
      soundJudge env (sixStep acc a b c) (inv (6*j)))
    (j : ℕ) (hj : j ≤ 10) (acc : DState) (ha : inv (6*j) acc) :
    soundJudge env (tripleLoop pick j acc) (inv 0) := by
  induction j generalizing acc with
  | zero => exact soundJudge.pure _ ha
  | succ j ih =>
    unfold tripleLoop
    apply soundJudge.bind (hp (3*j+2) (by omega))
    intro a ha1
    apply soundJudge.bind (hp (3*j+1) (by omega))
    intro b hb1
    apply soundJudge.bind (hp (3*j) (by omega))
    intro c hc1
    have ha' : inv (6*j+6) acc := by convert ha using 1 <;> omega
    apply soundJudge.bind (hs j (by omega) acc a b c ha' (by simpa only [show 2*(3*j+2)+1 = 6*j+5 by omega] using ha1.1)
      (by simpa only [show 2*(3*j+2) = 6*j+4 by omega] using ha1.2)
      (by simpa only [show 2*(3*j+1)+1 = 6*j+3 by omega] using hb1.1)
      (by simpa only [show 2*(3*j+1) = 6*j+2 by omega] using hb1.2)
      (by simpa only [show 2*(3*j)+1 = 6*j+1 by omega] using hc1.1)
      (by simpa only [show 2*(3*j) = 6*j by omega] using hc1.2))
    intro next hn
    exact ih (by omega) next hn

theorem tripleLoop_complete (env : ProverEnvironment Host)
    (pick : ℕ → Circuit Host (SevenSelected × SevenSelected))
    (inv : ℕ → DState → Prop) (read : ℕ → SevenSelected → Prop)
    (hp : ∀ j, j < 31 → completeJudge env (pick j) (fun r => read (2*j+1) r.1 ∧ read (2*j) r.2))
    (hs : ∀ j, j < 10 → ∀ acc a b c, inv (6*j+6) acc →
      read (6*j+5) a.1 → read (6*j+4) a.2 → read (6*j+3) b.1 →
      read (6*j+2) b.2 → read (6*j+1) c.1 → read (6*j) c.2 →
      completeJudge env (sixStep acc a b c) (inv (6*j)))
    (j : ℕ) (hj : j ≤ 10) (acc : DState) (ha : inv (6*j) acc) :
    completeJudge env (tripleLoop pick j acc) (inv 0) := by
  induction j generalizing acc with
  | zero => exact completeJudge.pure _ ha
  | succ j ih =>
    unfold tripleLoop
    apply completeJudge.bind (hp (3*j+2) (by omega))
    intro a ha1
    apply completeJudge.bind (hp (3*j+1) (by omega))
    intro b hb1
    apply completeJudge.bind (hp (3*j) (by omega))
    intro c hc1
    have ha' : inv (6*j+6) acc := by convert ha using 1 <;> omega
    apply completeJudge.bind (hs j (by omega) acc a b c ha' (by simpa only [show 2*(3*j+2)+1 = 6*j+5 by omega] using ha1.1)
      (by simpa only [show 2*(3*j+2) = 6*j+4 by omega] using ha1.2)
      (by simpa only [show 2*(3*j+1)+1 = 6*j+3 by omega] using hb1.1)
      (by simpa only [show 2*(3*j+1) = 6*j+2 by omega] using hb1.2)
      (by simpa only [show 2*(3*j)+1 = 6*j+1 by omega] using hc1.1)
      (by simpa only [show 2*(3*j) = 6*j by omega] using hc1.2))
    intro next hn
    exact ih (by omega) next hn

theorem tripleLoop_cost (pick : ℕ → Circuit Host (SevenSelected × SevenSelected))
    (c : ℕ) (hp : ∀ j, Cost.HasCost (pick j) ⟨c,c⟩) (j : ℕ) (acc : DState) :
    Cost.HasCost (tripleLoop pick j acc) ⟨(3*c+7007)*j,(3*c+7020)*j⟩ := by
  induction j generalizing acc with
  | zero => unfold tripleLoop; simp; infer_instance
  | succ j ih =>
    unfold tripleLoop
    have := hp (3*j+2)
    have := hp (3*j+1)
    have := hp (3*j)
    have := ih
    have hc : Cost.HasCost (do
      let a ← pick (3*j+2)
      let b ← pick (3*j+1)
      let c' ← pick (3*j)
      let next ← sixStep acc a b c'
      tripleLoop pick j next)
      ⟨c+(c+(c+(7007+(3*c+7007)*j))),c+(c+(c+(7020+(3*c+7020)*j)))⟩ := inferInstance
    have h1 : c+(c+(c+(7007+(3*c+7007)*j))) = (3*c+7007)*(j+1) := by ring
    have h2 : c+(c+(c+(7020+(3*c+7020)*j))) = (3*c+7020)*(j+1) := by ring
    rwa [h1,h2] at hc
end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
