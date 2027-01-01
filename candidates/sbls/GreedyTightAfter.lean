import Solution.BabyJubJubScalarMulBLS12381.GreedyWire
import Solution.BabyJubJubScalarMulBLS12381.GreedyAdjustedCircuit
import Solution.BabyJubJubScalarMulBLS12381.GreedyTripleCore
import Solution.BabyJubJubScalarMulBLS12381.GaussianVCore
import Solution.BabyJubJubScalarMulBLS12381.SevenGaussianTangent
import Solution.BabyJubJubScalarMulBLS12381.SevenJointDigit
import Solution.BabyJubJubScalarMulBLS12381.GreedyTightTangent
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightAfter
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTriple
open Solution.BabyJubJubScalarMulBLS12381.Folding.SevenJoint
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Baseline BigIntShape CrtCore Crt4Core Crt4Arith Crt16X3 JumboMont
open Solution.BabyJubJubScalarMulBLS12381.Crt4Witgen
open Solution.BabyJubJubScalarMulBLS12381.Crt4CompleteWitgen
open Solution.BabyJubJubScalarMulBLS12381.Crt4MontComplete
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def greedyAfterTangent (b : DState) (u : XDig) (xShadow shadow : Wire) (vp : H2) : Circuit Host (DState × (Wire × Wire) × (Wire × Wire)) := do
  let ml ← GreedyTightTangent.greedyAdjustedBitsIR (LimbFusion.afterSlopeMAdjustedIR b.1.2 b.2.1.2 xShadow shadow)
  let nl ← GreedyTightTangent.greedyAdjustedBitsIR (LimbFusion.afterSlopeNAdjustedIR b.1.2 b.2.1.2 xShadow shadow)
  let out ← collectCore b.1.1 u (Dual.greedyWireLift ml) (Dual.greedyWireLift nl) b.2.1.1 vp
  let dxy ← witnessIR (fields 2) (LimbFusion.afterNextXYIR b.1.2 b.2.1.2 xShadow shadow)
  return (((out.1.1,dxy[0]),(out.1.2,dxy[1]),constWire 0),out.2.1,out.2.2)

theorem greedyAfterTangent_sound (env : Environment Host) (b : DState)
    (u : XDig) (xShadow shadow : Wire) (vp : H2) (X U Z V : Fq)
    (hxE : Dual.YEnergy env b.1.1 22317685840922 X)
    (hz : YExpanded env b.2.1.1 166606673607566009480 Z)
    (hu : YExpanded env u 6153138835111 U)
    (huE : Dual.YEnergy env u 6153138835111 U)
    (hv : VProjection env vp 300000000000000 V) :
    soundJudge env (greedyAfterTangent b u xShadow shadow vp) (fun out => ∃ M N : Fq,
      PairBound env out.2.1 (jointGamma*(2*((U-X)*M)+Z-2*V)) ∧
      PairBound env out.2.2 (jointGamma*((X-(M*M-X-U-168698))*(M+N)-Z)) ∧
      YExpanded env out.1.1.1 (2*500570400100+6153138835111) (N*N-M*M+U) ∧
      Dual.YEnergy env out.1.1.1 10157702035912 (N*N-M*M+U) ∧
      YExpanded env out.1.2.1.1 120653350254088362800
        (2*((X-(N*N-M*M+U))*N)-(X-(M*M-X-U-168698))*(M+N)) ∧
      out.1.2.2.eval env = 0) := by
  unfold greedyAfterTangent
  apply soundJudge.bind (GreedyTightTangent.greedyAdjustedBitsIR_sound env _); intro ml hml
  apply soundJudge.bind (GreedyTightTangent.greedyAdjustedBitsIR_sound env _); intro nl hnl
  obtain ⟨M, _, ⟨vm, hvm, hem, hvalm⟩⟩ := Dual.greedyWireLift_spec hml
  obtain ⟨N, _, ⟨vn, hvn, hen, hvaln⟩⟩ := Dual.greedyWireLift_spec hnl
  have hmE : ∃ v : Fin 16 → ℤ, (∀ i, (Dual.greedyWireLift ml i).eval env = (v i : Host)) ∧
      Dual.energy v ≤ 500570400100 ∧ M = Wheel.value v :=
    ⟨vm, hvm, le_trans hem (by norm_num), hvalm⟩
  have hnE : ∃ v : Fin 16 → ℤ, (∀ i, (Dual.greedyWireLift nl i).eval env = (v i : Host)) ∧
      Dual.energy v ≤ 500570400100 ∧ N = Wheel.value v :=
    ⟨vn, hvn, le_trans hen (by norm_num), hvaln⟩
  apply soundJudge.bind (collectCore_sound env _ _ _ _ _ vp _ (U:Fq) M N _ V
    hmE hnE hu huE hxE hz hv)
  intro out hout
  apply soundJudge.bind (witnessIRN_sound env _); intro dxy _
  exact soundJudge.pure _ ⟨M,N,hout.1,hout.2.1,hout.2.2.1,hout.2.2.2.1,hout.2.2.2.2,by simp [constWire,circuit_norm]⟩


end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightAfter
