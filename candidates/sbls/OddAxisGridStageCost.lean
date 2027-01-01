import Solution.BabyJubJubScalarMulBLS12381.OddAxisGridStage

namespace Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
open Specs.BLS12381Fr Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core Crt4MontComplete Crt16X3 Folding JumboMont MontCurve MontComplete
open Short Short.MuxCore Short.Mux12 Short.BatchMux ProjectedGrid.Grouped Short.OddAxisCircuit
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

instance packedOddFullCost (b : Digits) (carry : Baseline.Wire) (g : Vector SevenRead 8) (c : Vec 70) :
    Cost.HasCost (packedOddFull b carry g c) ⟨76213,76349⟩ := by
  unfold packedOddFull
  have hl : (oddWires b).length = 62 := by simp [oddWires, oddInputs_length]
  have h := oddFullZeroCost (oddWires b) b.1[125] b.2[124] b.2[125] g c
  rw [hl] at h
  simpa using h

instance packedOddCheckCost (b : Digits) (g : Vector SevenRead 8) :
    Cost.HasCost (packedOddCheck b g) ⟨76386,76524⟩ := by
  unfold packedOddCheck
  infer_instance

instance oddGridCheckCost (p q t : MontWire4) (pb qb py qy : Rich) (b : Digits) :
    Cost.HasCost (oddGridCheck p q t pb qb py qy b) ⟨82621,82786⟩ := by
  unfold oddGridCheck
  infer_instance
end Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
