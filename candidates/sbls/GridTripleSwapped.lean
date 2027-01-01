import Solution.BabyJubJubScalarMulBLS12381.OddAxisSwapViewProof
import Solution.BabyJubJubScalarMulBLS12381.OddAxisSwappedCost
import Solution.BabyJubJubScalarMulBLS12381.GridTripleStage
namespace Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
open Specs.BLS12381Fr Specs.BabyJubJub Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core Crt4MontComplete Crt16X3 Folding JumboMont MontCurve MontComplete GroupLaw Short
open Short.MuxCore Short.Mux12 Short.BatchMux Folding.GreedyDigit Folding.SevenJoint Short.SignedCurve
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

def gridTripleSwappedCheck (p qpt tag : MontWire4) (pb qb py qy : Rich) (w : Packed) (b : Digits) : Circuit Host Unit := do
  let r ← chooseOdd w b
  let v ← oddSwapView b.1[0] p qpt pb qb py qy
  gridTripleCheck (oddViewPoint v.1.1 v.2.1.1) (oddViewPoint v.1.2 v.2.1.2) tag
    v.2.2.1.1 v.2.2.1.2 v.2.2.2.1 v.2.2.2.2 r.2

instance gridTripleSwappedCheckCost (p qpt tag : MontWire4) (pb qb py qy : Rich) (w : Packed) (b : Digits) :
    Cost.HasCost (gridTripleSwappedCheck p qpt tag pb qb py qy w b) ⟨82353,82507⟩ := by
  unfold gridTripleSwappedCheck gridTripleCheck
  infer_instance
end Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
