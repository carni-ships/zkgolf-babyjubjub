import Solution.BabyJubJubScalarMulBLS12381.OddAxisIdealLoop
import Solution.BabyJubJubScalarMulBLS12381.OddAxisGreedySeed

namespace Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
open Specs.BLS12381Fr Specs.BabyJubJub Challenge.CostR1CS Challenge.WitgenIR
open Baseline Crt4Core Crt4MontComplete Crt16X3 Folding JumboMont MontCurve MontComplete GroupLaw Short
open Short.MuxCore Short.Mux12 Short.BatchMux ProjectedGrid.Grouped Folding.GreedyDigit Short.OddAxisCircuit Short.SignedCurve
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

/-- The high seed is selected only after the low digits reveal the final carry. -/
def oddFull (xs : List FourWire) (carry a p q : Baseline.Wire)
    (g : Vector SevenRead 8) (cache : Vec 70) : Circuit Host DState := do
  let r ← run xs carry
  let acc ← oddSeedWithTop a p q r.2 g
  if hd : r.1.length = 62 then
    oddLoop (oddPick g cache (outKey r.1 hd) (outNeg r.1 hd)) acc
  else
    oddLoop (oddPick g cache (fun _ _ => constWire 0) (fun _ => constWire 0)) acc

instance oddFullCost (xs : List FourWire) (carry a p q : Baseline.Wire)
    (g : Vector SevenRead 8) (cache : Vec 70) :
    Cost.HasCost (oddFull xs carry a p q g cache) ⟨xs.length*11+75533,xs.length*11+75669⟩ := by
  unfold oddFull
  have loopcost (acc : DState) (k : ℕ → Vec 8) (n : ℕ → Baseline.Wire) :
      Cost.HasCost (oddLoop (oddPick g cache k n) acc) ⟨75357,75492⟩ := by
    simpa using (oddLoop_cost (oddPick g cache k n) 94 acc)
  letI (acc : DState) (k : ℕ → Vec 8) (n : ℕ → Baseline.Wire) := loopcost acc k n
  letI (r : List DigitOut × Baseline.Wire) (acc : DState) : Cost.HasCost
      (if hd : r.1.length = 62 then
        oddLoop (oddPick g cache (outKey r.1 hd) (outNeg r.1 hd)) acc
       else
        oddLoop (oddPick g cache (fun _ _ => constWire 0) (fun _ => constWire 0)) acc)
      ⟨75357,75492⟩ := by
    split <;> infer_instance
  infer_instance

def oddFullZero (xs : List FourWire) (a p q : Baseline.Wire)
    (g : Vector SevenRead 8) (cache : Vec 70) : Circuit Host DState := do
  let r ← runZero xs
  let acc ← oddSeedWithTop a p q r.2 g
  if hd : r.1.length = 62 then
    oddLoop (oddPick g cache (outKey r.1 hd) (outNeg r.1 hd)) acc
  else
    oddLoop (oddPick g cache (fun _ _ => constWire 0) (fun _ => constWire 0)) acc

instance oddFullZeroCost (xs : List FourWire) (a p q : Baseline.Wire)
    (g : Vector SevenRead 8) (cache : Vec 70) :
    Cost.HasCost (oddFullZero xs a p q g cache) ⟨xs.length*11 - 2 + 75533, xs.length*11 - 2 + 75669⟩ := by
  unfold oddFullZero
  have loopcost (acc : DState) (k : ℕ → Vec 8) (n : ℕ → Baseline.Wire) :
      Cost.HasCost (oddLoop (oddPick g cache k n) acc) ⟨75357,75492⟩ := by
    simpa using (oddLoop_cost (oddPick g cache k n) 94 acc)
  letI (acc : DState) (k : ℕ → Vec 8) (n : ℕ → Baseline.Wire) := loopcost acc k n
  letI (r : List DigitOut × Baseline.Wire) (acc : DState) : Cost.HasCost
      (if hd : r.1.length = 62 then
        oddLoop (oddPick g cache (outKey r.1 hd) (outNeg r.1 hd)) acc
       else
        oddLoop (oddPick g cache (fun _ _ => constWire 0) (fun _ => constWire 0)) acc)
      ⟨75357,75492⟩ := by
    split <;> infer_instance
  have h : Cost.HasCost (do
      let r ← runZero xs
      let acc ← oddSeedWithTop a p q r.2 g
      if hd : r.1.length = 62 then
        oddLoop (oddPick g cache (outKey r.1 hd) (outNeg r.1 hd)) acc
      else
        oddLoop (oddPick g cache (fun _ _ => constWire 0) (fun _ => constWire 0)) acc)
      ⟨xs.length*11 - 2 + 176 + 75357, xs.length*11 - 2 + 177 + 75492⟩ := by
    infer_instance
  convert h using 1 <;> omega

end Solution.BabyJubJubScalarMulBLS12381.ProjectedGrid.OddSelect.Unsigned
