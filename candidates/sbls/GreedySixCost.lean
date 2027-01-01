import Solution.BabyJubJubScalarMulBLS12381.GreedySix
import Solution.BabyJubJubScalarMulBLS12381.GreedyCircuitCost
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTriple
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightAfter
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightTangent
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTangentPair
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
open Specs.BLS12381Fr Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core JumboMont
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
instance (acc : DState) : Cost.HasCost (greedyTangentStep acc) ⟨318,318⟩ := by
  unfold greedyTangentStep
  infer_instance
instance (b : DState) (u : XDig) (x y : Wire) (vp : H2) : Cost.HasCost (greedyAfterTangent b u x y vp) ⟨590,588⟩ := by
  unfold greedyAfterTangent
  infer_instance
instance (acc : DState) (u : XDig) (x y : Wire) (vp : H2) : Cost.HasCost (greedyProjectedDigit acc u x y vp) ⟨908,906⟩ := by
  unfold greedyProjectedDigit
  infer_instance
instance (acc : DState) (u1 u2 : XDig) (x1 y1 x2 y2 : Wire) (v1 v2 : H2) : Cost.HasCost (greedyDigitPair acc u1 u2 x1 y1 x2 y2 v1 v2) ⟨2045,2044⟩ := by
  unfold greedyDigitPair
  infer_instance
instance (acc : DState) (u : Fin 6 → XDig) (x y : Fin 6 → Wire) (v : Fin 6 → H2) : Cost.HasCost (greedySix acc u x y v) ⟨7007,7020⟩ := by
  unfold greedySix
  infer_instance
end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
