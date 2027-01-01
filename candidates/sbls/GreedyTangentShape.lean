import Solution.BabyJubJubScalarMulBLS12381.SevenJointDigitShape
import Solution.BabyJubJubScalarMulBLS12381.GreedyTightTangent
import Solution.BabyJubJubScalarMulBLS12381.GreedyCircuitShape
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
open Solution.BabyJubJubScalarMulBLS12381.Folding.SevenJoint
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightTangent
open Specs.BLS12381Fr Challenge.CostR1CS Challenge.WitgenIR
open Baseline BigIntShape CrtCore Crt4Core Crt4Arith Crt16X3 JumboMont Crt4Witgen Crt4CompleteWitgen Crt4MontComplete
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

theorem greedyTangentStep_checked {aff : Prop} (acc : DState) (ha : aff → DStateAffine acc) :
    Shape.Checked aff (greedyTangentStep acc) (fun t => DStateAffine t.1 ∧ ∀ i, Affine (t.2 i)) := by
  unfold greedyTangentStep
  apply Shape.Checked.bind (greedyAdjustedBitsIR_checked _ (LimbFusion.isIR_tangentAdjustedIR _ _ _)); intro tl htl
  apply Shape.Checked.bind (Wheel.rows_checked _ _ (fun h => (ha h).2.1.1) (fun h => Wheel.lift_affine _ _ (htl h))); intro tp htp
  apply Shape.Checked.bind (Wheel.rows_checked _ _ (fun h => (ha h).1.1) (fun h => (ha h).1.1)); intro ts hts
  have hr : aff → ∀ i, Affine (tp i-constWire 3*ts i-constWire 337396*acc.1.1 i-(if i=0 then 1 else 0)) := by
    intro h i
    apply Affine.sub (((htp h i).sub (Affine.fconst_mul _ (hts h i))).sub (Affine.fconst_mul _ ((ha h).1.1 i)))
    split <;> exact Affine.const _
  apply Shape.Checked.bind (spin_checked _ (fun h => Wheel.lift_affine _ _ (htl h))); intro sq hsq
  have hx : aff → ∀ i, Affine (deltaX sq acc.1.1 i) := by
    intro h i; unfold deltaX; exact (((hsq h i).sub ((ha h).1.1 i)).sub ((ha h).1.1 i)).sub (Affine.const _)
  apply Shape.Checked.bind (Wheel.rows_checked _ _ (fun h i => ((ha h).1.1 i).sub (hx h i)) (fun h => Wheel.lift_affine _ _ (htl h))); intro yr hyr
  exact Shape.Checked.pure _ (fun h => ⟨⟨⟨hx h,(ha h).1.2⟩,⟨fun i => (Affine.fconst_mul _ (hyr h i)).sub ((ha h).2.1.1 i),(ha h).2.1.2⟩,Affine.const _⟩,hr h⟩)

theorem greedyTangentStep_safe {k : ℕ} {acc : DState} (ha : DStateReads k acc) :
    Access.Safe k (greedyTangentStep acc) (fun n t => DStateReads n t.1 ∧ ∀ i, Access.Reads n (t.2 i)) := by
  unfold greedyTangentStep
  apply Access.Safe.bind (greedyAdjustedBitsIR_safe (fun l hl e1 e2 h =>
    LimbFusion.eval_tangentAdjustedIR_congr _ _ _
      (Access.readsLater ha.1.2 hl e1 e2 h)
      (Access.readsLater ha.2.1.2 hl e1 e2 h)
      (Access.constReads l _ e1 e2 h)))
  intro k2 h2 tl htl
  have ha2 := pairedStateReads_later ha h2
  apply Access.Safe.bind (Wheel.rows_safe ha2.2.1.1 (Wheel.lift_reads _ _ htl)); intro k3 h3 tp htp
  have ha3 := pairedStateReads_later ha2 h3
  apply Access.Safe.bind (Wheel.rows_safe ha3.1.1 ha3.1.1); intro k4 h4 ts hts
  have ha4 := pairedStateReads_later ha3 h4
  have hr : ∀ i, Access.Reads k4 (tp i-constWire 3*ts i-constWire 337396*acc.1.1 i-(if i=0 then 1 else 0)) := by
    intro i
    apply Access.minus (Access.minus (Access.minus (Access.readsLater (htp i) h4) (Access.times (Access.constReads _ _) (hts i))) (Access.times (Access.constReads _ _) (ha4.1.1 i)))
    split <;> exact Access.constReads _ _
  have htl4 : ∀ i : Fin 254, Access.Reads k4 tl[i] := fun i => Access.readsLater (htl i) (h3.trans h4)
  apply Access.Safe.bind (spin_safe (Wheel.lift_reads _ _ htl4)); intro k6 h6 sq hsq
  have ha6 := pairedStateReads_later ha4 h6
  have htl6 : ∀ i : Fin 254, Access.Reads k6 tl[i] := fun i => Access.readsLater (htl4 i) h6
  have hx : ∀ i, Access.Reads k6 (deltaX sq acc.1.1 i) := fun i =>
    Access.minus (Access.minus (Access.minus (hsq i) (ha6.1.1 i)) (ha6.1.1 i)) (Access.constReads _ _)
  apply Access.Safe.bind (Wheel.rows_safe (fun i => Access.minus (ha6.1.1 i) (hx i))
    (Wheel.lift_reads _ _ htl6)); intro k8 h8 yr hyr
  apply Access.Safe.pure; intro k9 h9
  have h69 := h8.trans h9
  exact ⟨⟨⟨fun i => Access.readsLater (hx i) h69, Access.readsLater ha6.1.2 h69⟩,
    ⟨fun i => Access.minus (Access.times (Access.constReads _ _) (Access.readsLater (hyr i) h9)) (Access.readsLater (ha6.2.1.1 i) h69),
      Access.readsLater ha6.2.1.2 h69⟩, Access.constReads _ _⟩,
    fun i => Access.readsLater (hr i) (h6.trans h69)⟩
end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
