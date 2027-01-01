import Solution.BabyJubJubScalarMulBLS12381.EnergyExtra
import Solution.BabyJubJubScalarMulBLS12381.GreedyHonestLift
import Solution.BabyJubJubScalarMulBLS12381.GreedyTightTangent
import Solution.BabyJubJubScalarMulBLS12381.GreedyWire
import Solution.BabyJubJubScalarMulBLS12381.GreedyAdjustedCircuit
import Solution.BabyJubJubScalarMulBLS12381.GaussianTangentStep
import Solution.BabyJubJubScalarMulBLS12381.TangentPairCheck
import Solution.BabyJubJubScalarMulBLS12381.GaussianCoreStep
import Solution.BabyJubJubScalarMulBLS12381.SevenTangent
import Solution.BabyJubJubScalarMulBLS12381.ScaledCoreProof
import Solution.BabyJubJubScalarMulBLS12381.ScaledFused

namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightTangent
open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulBLS12381.Baseline
open Solution.BabyJubJubScalarMulBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulBLS12381.CrtCore
open Solution.BabyJubJubScalarMulBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulBLS12381.Crt4Arith
open Solution.BabyJubJubScalarMulBLS12381.Crt16X3
open Solution.BabyJubJubScalarMulBLS12381.JumboMont
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

open Solution.BabyJubJubScalarMulBLS12381.Crt4Witgen
open Solution.BabyJubJubScalarMulBLS12381.Crt4CompleteWitgen
open Solution.BabyJubJubScalarMulBLS12381.Crt4MontComplete
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

theorem greedyDouble_spin_gram_complete (env : ProverEnvironment Host) (a x : XDig) (A X : Fq)
    (lo hi : ℤ) (ha : ∃ v : Fin 16 → ℤ, (∀ i, (a i).eval env.toEnvironment = (v i : Host)) ∧ Dual.energy v ≤ 500570400100 ∧ A = Wheel.value v) (hx : YExpanded env.toEnvironment x lo X)
    (hb : 2*lo + 500570400100 + 168698 ≤ hi) :
    completeJudge env (spin a) (fun z => YExpanded env.toEnvironment (deltaX z x) hi (A*A-X-X-168698)) := by
  obtain ⟨v,hva,hv,rfl⟩ := ha
  apply completeJudge.weaken (Wheel.rows_complete env a a v v hva hva)
  intro z hz; exact greedyDeltaX_gram_wide hv hx hz hb

theorem greedyTangentStep_complete_of_slope (env : ProverEnvironment Host) (acc : DState) (X L : ℕ) (Z : Fq)
    (hx : YExpanded env.toEnvironment acc.1.1 7154279635311 (X:Fq))
    (hxE : Dual.YEnergy env.toEnvironment acc.1.1 10157702035912 (X:Fq))
    (hz : YExpanded env.toEnvironment acc.2.1.1 120653350254088362800 Z)
    (hL : L < Dual.greedyQ)
    (hgen : (crt4DblSlopeRaw ((acc.1.2.eval env.toEnvironment).val % 2 ^ 256)
      ((acc.2.1.2.eval env.toEnvironment).val % 2 ^ 256) 1).1 = L) :
    completeJudge env (greedyTangentStep acc) (fun t =>
      YExpanded env.toEnvironment t.2 650990542731360645410289985 (Z*(L:Fq)-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1) ∧
      YExpanded env.toEnvironment t.1.1.1 14809129839420 ((L:Fq)*(L:Fq)-(X:Fq)-(X:Fq)-168698) ∧
      Dual.YEnergy env.toEnvironment t.1.1.1 22317685840922 ((L:Fq)*(L:Fq)-(X:Fq)-(X:Fq)-168698) ∧
      YExpanded env.toEnvironment t.1.2.1.1 166606673607566009480
        (2*(((X:Fq)-((L:Fq)*(L:Fq)-(X:Fq)-(X:Fq)-168698))*(L:Fq))-Z) ∧ t.1.2.2.eval env.toEnvironment = 0) := by
  unfold greedyTangentStep
  have hteq : (LimbFusion.tangentAdjustedIR acc.1.2 acc.2.1.2 (constWire 1)).eval env =
      (Dual.greedyAdjustedIR (constWire L)).eval env := by
    rw [LimbFusion.eval_tangentAdjustedIR, LimbFusion.tangentAdjustedValue]
    have h1 : ((constWire 1 : Wire).eval env.toEnvironment).val % 2 ^ 32 = 1 := by
      simp only [constWire, circuit_norm, ZMod.val_one]; norm_num
    rw [h1, hgen, Dual.eval_greedyAdjustedIR, LimbFusion.greedyAdjustedNatValue_eq env L hL]
  apply completeJudge.bind (greedyAdjustedBitsIR_complete_of_eq env _ (constWire L) hteq); intro tl htl
  have hcm : ((constWire L : Wire).eval env.toEnvironment).val = L := by
    simp only [constWire, circuit_norm]
    exact ZMod.val_natCast_of_lt (lt_trans (lt_trans hL (by norm_num [Dual.greedyQ] : Dual.greedyQ < 2^254)) two_pow_254_lt_p)
  have hle := Dual.greedyAdjustedLift_complete (constWire L) env tl (by rw [hcm]; exact hL) htl
  rw [hcm] at hle
  have hlE : ∃ v : Fin 16 → ℤ, (∀ i, (Dual.greedyWireLift tl i).eval env.toEnvironment = (v i : Host)) ∧
      Dual.energy v ≤ 500570400100 ∧ (L:Fq) = Wheel.value v := by
    obtain ⟨v,hv,he,hw⟩ := hle.2
    exact ⟨v,hv,le_trans he (by norm_num),hw⟩
  let Lf : Fq := (L:Fq)
  have hxEcopy := hxE
  have hzcopy := hz
  obtain ⟨v,hv,hvb,hvval⟩ := hz
  have hlEcopy := hlE
  obtain ⟨w,hw,hwe,hwval⟩ := hlEcopy
  have hvE : Dual.energy v ≤ (4*120653350254088362800)^2 := by
    have h := Dual.energy_from_coords v 120653350254088362800 (by norm_num) (fun i => le_of_lt (hvb i))
    nlinarith
  obtain ⟨u,hu,hue,huval⟩ := hxE
  apply completeJudge.bind (Wheel.rows_complete env acc.2.1.1 (Dual.greedyWireLift tl) v w hv hw); intro tp hp
  have hp' : YExpanded env tp (4*120653350254088362800*707510+1) (Z*L) :=
    ⟨Wheel.wheelZ v w, hp, fun i => Int.lt_add_one_of_le (Dual.wheel_mul_energy_pair v w (4*120653350254088362800) 707510 (by norm_num) (by norm_num) hvE (by simpa [pow_two] using hwe) i),
      by change Wheel.value (Wheel.wheelZ v w) = Z*L
         rw [← hvval,hwval]; exact wheel_sum v w⟩
  apply completeJudge.bind (Wheel.rows_complete env acc.1.1 acc.1.1 u u hu hu); intro ts hs
  have hs' : YExpanded env ts (10157702035912*10157702035912+1) ((X:Fq)*(X:Fq)) :=
    ⟨Wheel.wheelZ u u, hs, fun i => Int.lt_add_one_of_le (Dual.wheel_mul_energy_pair u u 10157702035912 10157702035912 (by norm_num) (by norm_num) (by simpa [pow_two] using hue) (by simpa [pow_two] using hue) i),
      by rw [huval]; exact wheel_sum u u⟩
  have hr := gaussianTangentResidual_spec hp' hs' hx
  have hr' : YExpanded env (fun i => tp i-constWire 3*ts i-constWire 337396*acc.1.1 i-(if i = 0 then 1 else 0))
      650990542731360645410289985 (Z*L-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1) := by
    obtain ⟨v,hv,hb,hval⟩ := hr
    refine ⟨v,hv,fun i => lt_of_lt_of_le (hb i) (by norm_num),?_⟩
    simpa [mul_assoc] using hval
  apply completeJudge.bind (judge_and_complete
    (greedyDouble_spin_gram_complete env _ _ Lf (X:Fq) 7154279635311 14809129839420 hlE hx (by norm_num))
    (Dual.double_spin_energy_complete env _ _ Lf (X:Fq) 500570400100 10157702035912 (by norm_num) (by norm_num) hlE hxEcopy))
  intro sq ⟨hbx,hbxE⟩
  have hdiff := Dual.energy_diff (by norm_num : (0:ℤ) ≤ 10157702035912)
    (by norm_num : (0:ℤ) ≤ 22317685840922) hxEcopy hbxE
  have hsl : Dual.YEnergy env (Dual.greedyWireLift tl) 707510 Lf := by
    obtain ⟨v,hv,he,hval⟩ := hlE
    exact ⟨v,hv,le_trans he (by norm_num),hval⟩
  obtain ⟨v,hv,he,hval⟩ := hdiff
  obtain ⟨w,hw,hwE,hwval⟩ := hsl
  apply completeJudge.bind (Wheel.rows_complete env _ _ v w hv hw); intro yr hyr
  have hy := scaledOrdinate_bound (by norm_num : (0:ℤ) ≤ 10157702035912+22317685840922)
    (by norm_num : (0:ℤ) ≤ 707510) (by simpa [pow_two] using he) (by simpa [pow_two] using hwE)
    hzcopy hyr (by norm_num : (120653350254088362800:ℤ)+2*(10157702035912+22317685840922)*707510 ≤ 166606673607566009480)
  apply completeJudge.pure
  refine ⟨hr',hbx,hbxE,?_,by simp [constWire,circuit_norm]⟩
  rw [← hval, ← hwval] at hy
  exact hy
end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightTangent
