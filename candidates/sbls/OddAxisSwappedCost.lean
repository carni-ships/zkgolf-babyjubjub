import Solution.BabyJubJubScalarMulBLS12381.OddAxisGridStageCost
import Solution.BabyJubJubScalarMulBLS12381.OddAxisSwapDigits
import Solution.BabyJubJubScalarMulBLS12381.OddAxisSwapIncProof

namespace Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
open Specs.BLS12381Fr Specs.BabyJubJub Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core Crt4MontComplete Crt16X3 Folding JumboMont MontCurve MontComplete GroupLaw Short
open Short.MuxCore Short.Mux12 Short.BatchMux Folding.GreedyDigit Folding.SevenJoint Short.SignedCurve
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

def oddSwappedCheck (p qpt tag : MontWire4) (pb qb py qy : Rich) (w : Packed) (b : Digits) : Circuit Host Unit := do
  let r ← chooseOdd w b
  let v ← oddSwapInc b.1[0] p qpt pb qb py qy
  oddGridCheck v.1.1 v.2.1 tag v.1.2.1 v.2.2.1 v.1.2.2 v.2.2.2 r.2

instance oddSwappedCheckCost (p qpt tag : MontWire4) (pb qb py qy : Rich) (w : Packed) (b : Digits) :
    Cost.HasCost (oddSwappedCheck p qpt tag pb qb py qy w b) ⟨83303,83469⟩ := by
  unfold oddSwappedCheck
  infer_instance


end Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
