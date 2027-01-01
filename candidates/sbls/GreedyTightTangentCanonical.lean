import Solution.BabyJubJubScalarMulBLS12381.EnergyExtra
import Solution.BabyJubJubScalarMulBLS12381.GreedyHonestLift
import Solution.BabyJubJubScalarMulBLS12381.GreedyTightTangentComplete
import Solution.BabyJubJubScalarMulBLS12381.GreedyShadowWitness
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

theorem greedyTangentStep_canonical (env : ProverEnvironment Host) (acc : DState) (X Y : ℕ)
    (hx : YExpanded env.toEnvironment acc.1.1 7154279635311 (X:Fq))
    (hxE : Dual.YEnergy env.toEnvironment acc.1.1 10157702035912 (X:Fq))
    (hz : YExpanded env.toEnvironment acc.2.1.1 120653350254088362800 (2*(Y:Fq)))
    (hxsh : acc.1.2.eval env.toEnvironment = (X:Host)) (hxq : X < q)
    (hysh : acc.2.1.2.eval env.toEnvironment = (Y:Host)) (hyq : Y ≤ q)
    (hyn : (Y:Fq) ≠ 0) :
    completeJudge env (greedyTangentStep acc) (fun t =>
      let b := t.1
      ∃ L X3 Y3 : ℕ,
      X3 < q ∧ Y3 < q ∧
      YExpanded env.toEnvironment t.2 650990542731360645410289985 0 ∧
      (2*(Y:Fq))*(L:Fq)-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1=0 ∧
      (X3:Fq) = (L:Fq)*(L:Fq)-(X:Fq)-(X:Fq)-168698 ∧
      (Y3:Fq) = (L:Fq)*((X:Fq)-(X3:Fq))-(Y:Fq) ∧
      b.1.2.eval env.toEnvironment = (X:Host) ∧
      b.2.1.2.eval env.toEnvironment = (Y:Host) ∧
      YExpanded env.toEnvironment b.1.1 14809129839420 (X3:Fq) ∧
      Dual.YEnergy env.toEnvironment b.1.1 22317685840922 (X3:Fq) ∧
      YExpanded env.toEnvironment b.2.1.1 166606673607566009480 (2*(Y3:Fq))) := by
  obtain ⟨L,hL,hgen,heq⟩ := scaledTangentSlope_witness env acc X Y hxsh hxq hysh hyq hyn
  unfold greedyTangentStep
  have hLval : (crt4DblSlopeRaw ((acc.1.2.eval env.toEnvironment).val % 2 ^ 256)
      ((acc.2.1.2.eval env.toEnvironment).val % 2 ^ 256) (((constWire 1 : Wire).eval env.toEnvironment).val % 2 ^ 32)).1 = L := by
    have haxv : (acc.1.2.eval env.toEnvironment).val % 2 ^ 256 = X := by
      rw [hxsh, ZMod.val_natCast_of_lt (lt_trans (lt_trans hxq q_lt_254) two_pow_254_lt_p)]
      exact Nat.mod_eq_of_lt (lt_trans hxq (lt_trans q_lt_254 (by norm_num)))
    have hayv : (acc.2.1.2.eval env.toEnvironment).val % 2 ^ 256 = Y := by
      have hY254 : Y < 2 ^ 254 := lt_of_le_of_lt hyq q_lt_254
      rw [hysh, ZMod.val_natCast_of_lt (lt_trans hY254 two_pow_254_lt_p)]
      exact Nat.mod_eq_of_lt (lt_trans hY254 (by norm_num))
    have h1v : ((constWire 1 : Wire).eval env.toEnvironment).val % 2 ^ 32 = 1 := by
      simp only [constWire, circuit_norm, ZMod.val_one]; norm_num
    rw [haxv, hayv, h1v]
    have hsp := congrArg Prod.fst (crt4DblSlopeRaw_spec hxq hyq (le_refl 1))
    rw [hsp]
    have hfq : (((((3 * X * X + 337396 * X + 1 : ℕ) : Fq) * ((2 * Y : ℕ) : Fq)⁻¹).val : ℕ) : Fq) = (L : Fq) := by
      rw [ZMod.natCast_zmod_val]
      have h2ne : (2 : Fq) ≠ 0 := by decide
      have hd : (2 * (Y : Fq)) ≠ 0 := mul_ne_zero h2ne hyn
      have hheq : (2 * (Y : Fq)) * (L : Fq) = ((3 * X * X + 337396 * X + 1 : ℕ) : Fq) := by
        push_cast; linear_combination heq
      push_cast; rw [mul_inv_eq_iff_eq_mul₀ hd]; linear_combination -heq
    have hv := congrArg ZMod.val hfq
    rw [ZMod.val_natCast_of_lt (ZMod.val_lt _), ZMod.val_natCast_of_lt (by simpa [Dual.greedyQ] using hL)] at hv
    exact hv
  have hbits_eq : (LimbFusion.tangentAdjustedIR acc.1.2 acc.2.1.2 (constWire 1)).eval env =
      (Dual.greedyAdjustedIR (constWire L)).eval env := by
    rw [LimbFusion.eval_tangentAdjustedIR, LimbFusion.tangentAdjustedValue, hLval,
        Dual.eval_greedyAdjustedIR, LimbFusion.greedyAdjustedNatValue_eq env L hL]
  apply completeJudge.bind (greedyAdjustedBitsIR_complete_of_eq env _ (constWire L) hbits_eq); intro tl htl
  have hcw : (constWire L : Wire).eval env.toEnvironment = (L : Host) := by simp [constWire, circuit_norm]
  have hcwv : ((constWire L : Wire).eval env.toEnvironment).val = L := by
    rw [hcw, ZMod.val_natCast_of_lt (lt_trans (lt_trans hL (by norm_num [Dual.greedyQ] : Dual.greedyQ < 2^254)) two_pow_254_lt_p)]
  have hslq : ((constWire L : Wire).eval env.toEnvironment).val < Dual.greedyQ := by rw [hcwv]; exact hL
  have hle := Dual.greedyAdjustedLift_complete (constWire L) env tl hslq htl
  rw [hcwv] at hle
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
  have hp' : YExpanded env tp (4*120653350254088362800*707510+1) ((2*(Y:Fq))*L) :=
    ⟨Wheel.wheelZ v w, hp, fun i => Int.lt_add_one_of_le (Dual.wheel_mul_energy_pair v w (4*120653350254088362800) 707510 (by norm_num) (by norm_num) hvE (by simpa [pow_two] using hwe) i),
      by change Wheel.value (Wheel.wheelZ v w) = (2*(Y:Fq))*L
         rw [← hvval,hwval]; exact wheel_sum v w⟩
  apply completeJudge.bind (Wheel.rows_complete env acc.1.1 acc.1.1 u u hu hu); intro ts hs
  have hs' : YExpanded env ts (10157702035912*10157702035912+1) ((X:Fq)*(X:Fq)) :=
    ⟨Wheel.wheelZ u u, hs, fun i => Int.lt_add_one_of_le (Dual.wheel_mul_energy_pair u u 10157702035912 10157702035912 (by norm_num) (by norm_num) (by simpa [pow_two] using hue) (by simpa [pow_two] using hue) i),
      by rw [huval]; exact wheel_sum u u⟩
  have hr := gaussianTangentResidual_spec hp' hs' hx
  have hr' : YExpanded env (fun i => tp i-constWire 3*ts i-constWire 337396*acc.1.1 i-(if i = 0 then 1 else 0))
      650990542731360645410289985 ((2*(Y:Fq))*L-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1) := by
    obtain ⟨v,hv,hb,hval⟩ := hr
    refine ⟨v,hv,fun i => lt_of_lt_of_le (hb i) (by norm_num),?_⟩
    simpa [mul_assoc] using hval
  obtain ⟨X3,hX3,hxgen,hX3val⟩ := greedyXShadow_witness env (constWire L) acc.1.2 acc.1.2 L X X hcw hL hxsh hxq hxsh hxq
  apply completeJudge.bind (judge_and_complete
    (greedyDouble_spin_gram_complete env _ _ Lf (X:Fq) 7154279635311 14809129839420 hlE hx (by norm_num))
    (Dual.double_spin_energy_complete env _ _ Lf (X:Fq) 500570400100 10157702035912 (by norm_num) (by norm_num) hlE hxEcopy))
  intro sq ⟨hbx,hbxE⟩
  obtain ⟨Y3,hY3,hygen,hY3val⟩ := greedyYShadow_witness env (constWire L) acc.1.2 (constWire X3) acc.2.1.2 L X X3 Y hcw hL hxsh hxq (by simp [constWire, circuit_norm]) hX3 hysh hyq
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
  rw [← hval, ← hwval] at hy
  have hyval : 2*(((X:Fq)-((L:Fq)*(L:Fq)-(X:Fq)-(X:Fq)-168698))*(L:Fq))-2*(Y:Fq) = 2*(Y3:Fq) := by
    rw [hY3val,hX3val]; ring
  rw [hyval] at hy
  rw [← hX3val] at hbx hbxE
  rw [heq] at hr'
  exact ⟨L,X3,Y3,hX3,hY3,hr',heq,hX3val,hY3val,hxsh,hysh,hbx,hbxE,hy⟩

end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightTangent
