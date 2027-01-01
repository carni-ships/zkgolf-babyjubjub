import Solution.BabyJubJubScalarMulBLS12381.GreedySingleDeferred
import Solution.BabyJubJubScalarMulBLS12381.GreedyDigitPairComplete
import Solution.BabyJubJubScalarMulBLS12381.GreedySixCost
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

def greedyThree (acc : DState) (u : Fin 3 → XDig) (x y : Fin 3 → Baseline.Wire) (v : Fin 3 → H2) : Circuit Host DState := do
  let a ← (do
    let a ← greedyProjectedDigit acc (u 0) (x 0) (y 0) (v 0)
    let _ ← tangentPairCheck a.1.2 a.1.2
    pure a)
  let b ← greedyDigitPair a.1.1 (u 1) (u 2) (x 1) (y 1) (x 2) (y 2) (v 1) (v 2)
  let _ ← checkPairs a.2.1 b.2.1.1 b.2.2.1
  let _ ← checkPairs a.2.2 b.2.1.2 b.2.2.2
  pure b.1

instance (acc : DState) (u : Fin 3 → XDig) (x y : Fin 3 → Baseline.Wire) (v : Fin 3 → H2) : Cost.HasCost (greedyThree acc u x y v) ⟨3618,3626⟩ := by
  unfold greedyThree
  infer_instance


end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
