import Solution.BabyJubJubScalarMulBLS12381.SevenStandaloneSeed
import Solution.BabyJubJubScalarMulBLS12381.GreedyThreeCore
import Solution.BabyJubJubScalarMulBLS12381.GreedyLoop
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
open Specs.BLS12381Fr Specs.BabyJubJub
open Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core Crt4MontComplete GroupLaw JumboMont Short MontCurve MontComplete
open Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

def greedyLeading (acc : DState) (a : SevenSelected) (b : SevenSelected × SevenSelected) : Circuit Host DState :=
  let r : Fin 3 → SevenSelected := ![a,b.1,b.2]
  greedyThree acc (fun i => Wheel.sevenUnpack (r i).1) (fun i => (r i).2.1)
    (fun i => (r i).2.2.1) (fun i => (r i).2.2.2)

def greedyFullLoop (bp bq : Baseline.Wire) (g : Vector SevenRead 10)
    (top : Circuit Host SevenSelected) (pick : ℕ → Circuit Host (SevenSelected × SevenSelected)) : Circuit Host DState := do
  let acc ← sevenStandaloneSeed bp bq g
  let a ← top
  let b ← pick 30
  let acc ← greedyLeading acc a b
  tripleLoop pick 10 acc

instance (acc : DState) (a : SevenSelected) (b : SevenSelected × SevenSelected) :
    Cost.HasCost (greedyLeading acc a b) ⟨3618,3626⟩ := by
  unfold greedyLeading
  infer_instance

theorem greedyFullLoop_cost (bp bq : Baseline.Wire) (g : Vector SevenRead 10)
    (top : Circuit Host SevenSelected) (pick : ℕ → Circuit Host (SevenSelected × SevenSelected))
    (ct cp : ℕ) [Cost.HasCost top ⟨ct,ct⟩] [∀ j, Cost.HasCost (pick j) ⟨cp,cp⟩] :
    Cost.HasCost (greedyFullLoop bp bq g top pick)
      ⟨96+ct+cp+3618+(3*cp+7007)*10,96+ct+cp+3626+(3*cp+7020)*10⟩ := by
  unfold greedyFullLoop
  letI (s : DState) : Cost.HasCost (tripleLoop pick 10 s)
      ⟨(3*cp+7007)*10,(3*cp+7020)*10⟩ := tripleLoop_cost pick cp (fun j => inferInstance) 10 s
  haveI : Cost.HasCost (sevenStandaloneSeed bp bq g) ⟨96,96⟩ := inferInstance
  have hc : Cost.HasCost (do
    let acc ← sevenStandaloneSeed bp bq g
    let a ← top
    let b ← pick 30
    let acc ← greedyLeading acc a b
    tripleLoop pick 10 acc)
      ⟨96+(ct+(cp+(3618+(3*cp+7007)*10))),96+(ct+(cp+(3626+(3*cp+7020)*10)))⟩ := inferInstance
  have h1 : 96+(ct+(cp+(3618+(3*cp+7007)*10))) = 96+ct+cp+3618+(3*cp+7007)*10 := by simp only [Nat.add_assoc]
  have h2 : 96+(ct+(cp+(3626+(3*cp+7020)*10))) = 96+ct+cp+3626+(3*cp+7020)*10 := by simp only [Nat.add_assoc]
  rw [h1,h2] at hc
  exact hc

end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
