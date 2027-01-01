import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ThreeHConcreteResult


section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem isIR_sealedReduceProgramThreeH (k : Word 254) :
    IsIR (sealIR (reduceProgramThreeH k)) := isIR_sealIR _

theorem eval_sealedReduceProgramThreeH (k : Word 254) (e : ProverEnvironment K) :
    (sealIR (reduceProgramThreeH k)).eval e = reduceBitsThreeH (reduceValue k e) :=
  evalSealedReduceProgramThreeH k e



end Solution.BabyJubJubScalarMulGF2.Short

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] reduceProgramThreeH reduceBitsThreeH

theorem sealedReduceProgramThreeH_reads {n : ℕ} (k : Word 254) (hk : ReadsW n k)
    (m : ℕ) (hnm : n ≤ m) (e e' : ProverEnvironment K) (ha : e.AgreesBelow m e') :
    (sealIR (reduceProgramThreeH k)).eval e = (sealIR (reduceProgramThreeH k)).eval e' := by
  rw [evalSealedReduceProgramThreeH, evalSealedReduceProgramThreeH]
  apply congrArg reduceBitsThreeH
  exact wordVal_congr k (fun i hi => (hk i hi).mono hnm e e' ha)

theorem allocReduceProgramThreeH_checked {aff : Prop} (k : Word 254) :
    Checked aff (allocWord 380 (sealIR (reduceProgramThreeH k))) GF2Core.AffineW :=
  allocWord_checked 380 _ (isIR_sealedReduceProgramThreeH k)

theorem allocReduceProgramThreeH_safe {n : ℕ} (k : Word 254) (hk : ReadsW n k) :
    Safe n (allocWord 380 (sealIR (reduceProgramThreeH k))) (fun m w => ReadsW m w) :=
  allocWord_safe _ (sealedReduceProgramThreeH_reads k hk)

theorem allocReduceProgramThreeH_elab (k : Word 254) :
    ElabSpec (allocWord 380 (sealIR (reduceProgramThreeH k))) 380 :=
  allocWord_elab 380 _





end Solution.BabyJubJubScalarMulGF2.Short

end

section

namespace Solution.BabyJubJubScalarMulGF2.Short
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem allocReduceProgramThreeH_output (k : Word 254) (offset i : ℕ) (hi : i < 380) :
    ((allocWord 380 (sealIR (reduceProgramThreeH k))).output offset)[i] = .var ⟨offset + i⟩ := by
  unfold allocWord witnessIR
  simp only [Circuit.output, varFromOffset, fromElements, size, Vector.getElem_mapRange]


end Solution.BabyJubJubScalarMulGF2.Short

end
