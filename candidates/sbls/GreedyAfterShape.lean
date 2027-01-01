import Solution.BabyJubJubScalarMulBLS12381.TripleCoreShape
import Solution.BabyJubJubScalarMulBLS12381.GreedyTightAfter
import Solution.BabyJubJubScalarMulBLS12381.GreedyCircuitShape
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
open Solution.BabyJubJubScalarMulBLS12381.Folding.SevenJoint
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightAfter
open Solution.BabyJubJubScalarMulBLS12381.Folding.Triple
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
open Specs.BLS12381Fr Challenge.CostR1CS Challenge.WitgenIR
open Baseline BigIntShape CrtCore Crt4Core Crt4Arith Crt16X3 JumboMont Crt4Witgen Crt4CompleteWitgen Crt4MontComplete
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false

theorem greedyAfterTangent_checked {aff : Prop} (acc : DState) (u : XDig) (xShadow shadow : Wire) (vp : H2)
    (ha : aff → DStateAffine acc) (hx : aff → ∀ i, Affine (u i)) (hxs : aff → Affine xShadow) (hs : aff → Affine shadow)
    (hv : aff → H2Affine vp) : Shape.Checked aff (greedyAfterTangent acc u xShadow shadow vp) (fun out => DStateAffine out.1 ∧ H2Affine out.2.1 ∧ H2Affine out.2.2) := by
  unfold greedyAfterTangent
  let b := acc
  have hb := ha
  apply Shape.Checked.bind (GreedyTightTangent.greedyAdjustedBitsIR_checked _ (LimbFusion.isIR_afterSlopeMAdjustedIR _ _ _ _)); intro ml hml
  apply Shape.Checked.bind (GreedyTightTangent.greedyAdjustedBitsIR_checked _ (LimbFusion.isIR_afterSlopeNAdjustedIR _ _ _ _)); intro nl hnl
  apply Shape.Checked.bind (collectCore_checked _ _ _ _ _ _
    (fun h => (hb h).1.1) hx
    (fun h => Wheel.lift_affine _ _ (hml h)) (fun h => Wheel.lift_affine _ _ (hnl h))
    (fun h => (hb h).2.1.1) hv); intro out hout
  apply Shape.Checked.bind (witnessIRN_checked _ (LimbFusion.isIR_afterNextXYIR _ _ _ _)); intro dxy hdxy
  exact Shape.Checked.pure _ (fun h => ⟨⟨⟨(hout h).1, hdxy h 0⟩,⟨(hout h).2.1, hdxy h 1⟩,Affine.const _⟩, (hout h).2.2.1, (hout h).2.2.2⟩)

theorem greedyAfterTangent_safe {k : ℕ} {acc : DState} {u : XDig} {xShadow shadow : Wire} {vp : H2}
    (ha : DStateReads k acc) (hq : ∀ i, Access.Reads k (u i)) (hxs : Access.Reads k xShadow) (hs : Access.Reads k shadow) (hv : H2Reads k vp) :
    Access.Safe k (greedyAfterTangent acc u xShadow shadow vp) (fun l out => DStateReads l out.1 ∧ H2Reads l out.2.1 ∧ H2Reads l out.2.2) := by
  unfold greedyAfterTangent
  apply Access.Safe.bind (GreedyTightTangent.greedyAdjustedBitsIR_safe (fun l hl env1 env2 h =>
    LimbFusion.eval_afterSlopeMAdjustedIR_congr _ _ _ _
      (Access.readsLater ha.1.2 hl env1 env2 h)
      (Access.readsLater ha.2.1.2 hl env1 env2 h)
      (Access.readsLater hxs hl env1 env2 h)
      (Access.readsLater hs hl env1 env2 h)))
  intro k3 h3 ml hml
  have ha3 := pairedStateReads_later ha h3
  have hxs3 := Access.readsLater hxs h3
  have hs3 := Access.readsLater hs h3
  apply Access.Safe.bind (GreedyTightTangent.greedyAdjustedBitsIR_safe (fun l hl env1 env2 h =>
    LimbFusion.eval_afterSlopeNAdjustedIR_congr _ _ _ _
      (Access.readsLater ha3.1.2 hl env1 env2 h)
      (Access.readsLater ha3.2.1.2 hl env1 env2 h)
      (Access.readsLater hxs3 hl env1 env2 h)
      (Access.readsLater hs3 hl env1 env2 h)))
  intro k7 h7 nl hnl
  have h37 := h3.trans h7
  have ha7 := pairedStateReads_later ha3 h7
  have hq7 := fun i => Access.readsLater (hq i) h37
  have hml7 := fun i : Fin 254 => Access.readsLater (hml i) h7
  apply Access.Safe.bind (collectCore_safe ha7.1.1 hq7 (Wheel.lift_reads _ _ hml7) (Wheel.lift_reads _ _ hnl) ha7.2.1.1 (H2Reads_later hv h37))
  intro k8 h8 out hout
  have ha8 := pairedStateReads_later ha7 h8
  have hxs8 := Access.readsLater hxs3 (h7.trans h8)
  have hs8 := Access.readsLater hs3 (h7.trans h8)
  apply Access.Safe.bind (witnessIRN_safe _ (fun l hl env1 env2 h =>
    LimbFusion.eval_afterNextXYIR_congr _ _ _ _
      (Access.readsLater ha8.1.2 hl env1 env2 h)
      (Access.readsLater ha8.2.1.2 hl env1 env2 h)
      (Access.readsLater hxs8 hl env1 env2 h)
      (Access.readsLater hs8 hl env1 env2 h)))
  intro k9 h9 dxy hdxy
  apply Access.Safe.pure; intro k11 h11
  have h911 := h9.trans h11
  exact ⟨⟨⟨fun i => Access.readsLater (hout.1 i) h911,
    Access.readsLater (hdxy 0) h11⟩,
    ⟨fun i => Access.readsLater (hout.2.1 i) h911,
      Access.readsLater (hdxy 1) h11⟩, Access.constReads k11 _⟩,
    H2Reads_later hout.2.2.1 h911, H2Reads_later hout.2.2.2 h911⟩

end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
