import Solution.BabyJubJubScalarMulBLS12381.GridTripleViewStageCircuit
import Solution.BabyJubJubScalarMulBLS12381.GridTripleSwapped
import Solution.BabyJubJubScalarMulBLS12381.RetainedLitePrefixShape
namespace Solution.BabyJubJubScalarMulBLS12381.Short.GaussianV
open Specs.BLS12381Fr Challenge.CostR1CS Challenge.WitgenIR
open Baseline Folding Folding.SevenJoint Folding.GaussianV Crt4Core Crt4MontComplete MontCurve JumboMont Crt16X3
open Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid
open Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
instance gridTripleViewStage_directOutputStateCost (r : OddRetainedInputs) (p2 : MontWire4 × Rich) (py qy : Rich) : Cost.HasCost (gridTripleViewStage_directOutputState r p2 py qy) ⟨85778,85937⟩ := by
  unfold gridTripleViewStage_directOutputState
  infer_instance
instance gridTripleViewStage_directOutputScalarCost (k x y : Wire) : Cost.HasCost (gridTripleViewStage_directOutputScalarMul k x y) ⟨91421,91614⟩ := by
  unfold gridTripleViewStage_directOutputScalarMul
  infer_instance
end Solution.BabyJubJubScalarMulBLS12381.Short.GaussianV
