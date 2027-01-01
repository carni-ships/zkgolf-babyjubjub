import Solution.BabyJubJubScalarMulBLS12381.EnergyExtra
import Solution.BabyJubJubScalarMulBLS12381.GreedyWire
import Solution.BabyJubJubScalarMulBLS12381.GreedyAdjustedCircuit
import Solution.BabyJubJubScalarMulBLS12381.GaussianTangentStep
import Solution.BabyJubJubScalarMulBLS12381.TangentPairCheck
import Solution.BabyJubJubScalarMulBLS12381.GaussianCoreStep
import Solution.BabyJubJubScalarMulBLS12381.SevenTangent
import Solution.BabyJubJubScalarMulBLS12381.ScaledCoreProof
import Solution.BabyJubJubScalarMulBLS12381.ScaledFused
import Solution.BabyJubJubScalarMulBLS12381.LimbFusion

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

theorem greedyDeltaX_gram_wide {env : Environment Host} {z x : XDig} {v : Fin 16 → ℤ}
    {a b : ℤ} {X : Fq} (hv : Dual.energy v ≤ 500570400100)
    (hx : YExpanded env x a X) (hz : ∀ i, (z i).eval env = (Wheel.wheelZ v v i : Host))
    (hb : 2*a + 500570400100 + 168698 ≤ b) :
    YExpanded env (deltaX z x) b (Wheel.value v * Wheel.value v - X - X - 168698) := by
  obtain ⟨u,hu,hbu,rfl⟩ := hx
  refine ⟨fun i => Wheel.wheelZ v v i - u i - u i - (offsetX i:ℤ), ?_, ?_, ?_⟩
  · intro i; simp [deltaX, circuit_norm, constWire, hz, hu]
  · intro i; have ha := (Dual.wheel_square_energy v i).trans hv; have hc := hbu i
    dsimp only; rw [abs_le] at ha; rw [abs_lt] at hc ⊢
    unfold offsetX; split <;> omega
  · have ho : ∑ i : Fin 16, (Wheel.tw i : ℤ) * (offsetX i:ℤ) = 168698 := by
      simp [offsetX, mul_ite, tw_zero]
    simp only [mul_sub, Finset.sum_sub_distrib, Int.cast_sub, wheel_sum, ho]
    unfold Wheel.value; norm_num

theorem greedyDouble_spin_gram_sound (env : Environment Host) (a x : XDig) (A X : Fq)
    (lo hi : ℤ) (ha : ∃ v : Fin 16 → ℤ, (∀ i, (a i).eval env = (v i : Host)) ∧ Dual.energy v ≤ 500570400100 ∧ A = Wheel.value v) (hx : YExpanded env x lo X)
    (hb : 2*lo + 500570400100 + 168698 ≤ hi) :
    soundJudge env (spin a) (fun z => YExpanded env (deltaX z x) hi (A*A-X-X-168698)) := by
  obtain ⟨v,hva,hv,rfl⟩ := ha
  apply soundJudge.weaken (Wheel.rows_sound env a a v v hva hva)
  intro z hz; exact greedyDeltaX_gram_wide hv hx hz hb


def greedyAdjustedBitsIR (ir : Witgen.WitgenIR Host 254) : Circuit Host (Vector Wire 254) := do
  let b ← witnessIR (fields 254) ir
  Circuit.forEach b (fun a => assertZero (a * (a - 1)))
  return b

instance greedyAdjustedBitsIRCost (ir : Witgen.WitgenIR Host 254) :
    Cost.HasCost (greedyAdjustedBitsIR ir) ⟨254,254⟩ := by
  constructor
  unfold greedyAdjustedBitsIR
  have hc : (⟨254, 0⟩ + (⟨254 * 0, 254 * 1⟩ + Count.zero) : Count) = ⟨254,254⟩ := by decide
  rw [← hc]
  refine CostIs.bind (CostIs.witnessIR (fields 254) _) fun bits => ?_
  refine CostIs.bind (CostIs.forEach (fun a m => CostIs.assertZero _ m)) fun _ => CostIs.pure _

private theorem booleanRowsIRMeta (b : Vector Wire 254) :
    Metadata.Facts (Circuit.forEach b (fun a => assertZero (a * (a - 1)))) := by
  constructor <;> intro k <;> simp only [circuit_norm, seval]
  all_goals apply (Circuit.forEach.forAll ..).mpr; intro i; trivial

instance greedyAdjustedBitsIRMeta (ir : Witgen.WitgenIR Host 254) :
    Metadata.Facts (greedyAdjustedBitsIR ir) := by
  unfold greedyAdjustedBitsIR
  refine @Metadata.bindMetadata _ _ _ _ (witnessIRNMeta 254 _) (fun b => ?_)
  exact @Metadata.bindMetadata _ _ _ _ (booleanRowsIRMeta b) (fun _ => inferInstance)

theorem greedyAdjustedBitsIR_sound (env : Environment Host) (ir : Witgen.WitgenIR Host 254) :
    soundJudge env (greedyAdjustedBitsIR ir) (fun b => ∀ i : Fin 254, b[i].eval env = 0 ∨ b[i].eval env = 1) := by
  intro k h
  simp only [greedyAdjustedBitsIR, circuit_norm] at h ⊢
  intro i
  rcases mul_eq_zero.mp (h i) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

theorem greedyAdjustedBitsIR_checked {aff : Prop} (ir : Witgen.WitgenIR Host 254)
    (hir : Challenge.WitgenIR.IsIR ir) :
    Shape.Checked aff (greedyAdjustedBitsIR ir) (fun b => ∀ i : Fin 254, Affine b[i]) := by
  unfold greedyAdjustedBitsIR
  apply Shape.Checked.bind (witnessIRN_checked _ hir); intro b hb
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    refine IsR1CSCirc.bind ?_ fun _ => IsR1CSCirc.pure _
    refine BigIntShape.IsR1CSCirc.forEach_mem (α := Wire) fun i k => ?_
    refine IsR1CSCirc.assertZero ?_ k
    have hi := hb ha i
    exact isR1CSRow_mul hi (hi.sub (Affine.const 1))
  · refine UsesIRCirc.bind (UsesIRCirc.forEach (fun _ _ => UsesIRCirc.assertZero _ _)) fun _ => UsesIRCirc.pure _
  · intro k ha i
    exact hb ha i

private theorem booleanRowsIR_safe {j : Nat} (b : Vector Wire 254)
    (hb : ∀ i : Fin 254, Access.Reads j b[i]) :
    Access.Safe j (do
      Circuit.forEach b (fun a => assertZero (a * (a - 1)))
      pure b) (fun k v => ∀ i : Fin 254, Access.Reads k v[i]) := by
  intro k hk
  constructor
  · intro e e'
    unfold Operations.ComputableWitnesses Operations.forAllFlat
    simp only [circuit_norm]
  · intro i
    exact Access.readsLater (hb i) (Nat.le_trans hk (Nat.le_add_right _ _))

theorem greedyAdjustedBitsIR_safe {k : ℕ} {ir : Witgen.WitgenIR Host 254}
    (hcongr : ∀ l, k ≤ l → ∀ e1 e2 : ProverEnvironment Host,
      (∀ i < l, e1.get i = e2.get i) → ir.eval e1 = ir.eval e2) :
    Access.Safe k (greedyAdjustedBitsIR ir) (fun n b => ∀ i : Fin 254, Access.Reads n b[i]) := by
  unfold greedyAdjustedBitsIR
  apply Access.Safe.bind (witnessIRN_safe ir hcongr); intro k1 h1 b hb
  exact booleanRowsIR_safe b hb


theorem greedyAdjustedBitsIR_complete_of_eq (env : ProverEnvironment Host)
    (ir : Witgen.WitgenIR Host 254) (x : Wire)
    (heq : ir.eval env = (Dual.greedyAdjustedIR x).eval env) :
    completeJudge env (greedyAdjustedBitsIR ir) (fun b => ∀ i : Fin 254,
      b[i].eval env.toEnvironment = (Dual.greedyAdjustedValue x env)[i]) := by
  intro k h
  simp only [greedyAdjustedBitsIR, circuit_norm] at h ⊢
  constructor
  · intro i
    rw [← Dual.eval_greedyAdjustedIR, ← heq]
    exact h i
  · intro i
    have hi := h i
    rw [heq, Dual.eval_greedyAdjustedIR] at hi
    have hb := Dual.greedyAdjustedValue_boolean x env i
    rw [← hi] at hb
    exact mul_eq_zero.mpr (hb.imp_right sub_eq_zero.mpr)

def greedyTangentStep (acc : DState) : Circuit Host (DState × XDig) := do
  let tl ← greedyAdjustedBitsIR (LimbFusion.tangentAdjustedIR acc.1.2 acc.2.1.2 (constWire 1))
  let tp ← Wheel.rows acc.2.1.1 (Dual.greedyWireLift tl)
  let ts ← Wheel.rows acc.1.1 acc.1.1
  let residual : XDig := fun i => tp i-constWire 3*ts i-constWire 337396*acc.1.1 i-(if i = 0 then 1 else 0)
  let sq ← spin (Dual.greedyWireLift tl)
  let xb := deltaX sq acc.1.1
  let yr ← Wheel.rows (fun i => acc.1.1 i-xb i) (Dual.greedyWireLift tl)
  let zb : XDig := fun i => 2*yr i-acc.2.1.1 i
  return (((xb,acc.1.2),(zb,acc.2.1.2),constWire 0), residual)

theorem greedyTangentStep_sound (env : Environment Host) (acc : DState) (X : ℕ) (Z : Fq)
    (hx : YExpanded env acc.1.1 7154279635311 (X:Fq))
    (hxE : Dual.YEnergy env acc.1.1 10157702035912 (X:Fq))
    (hz : YExpanded env acc.2.1.1 120653350254088362800 Z) :
    soundJudge env (greedyTangentStep acc) (fun t => ∃ L : Fq,
      let b := t.1
      YExpanded env t.2 650990542731360645410289985 (Z*L-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1) ∧
      YExpanded env b.1.1 14809129839420 (L*L-(X:Fq)-(X:Fq)-168698) ∧
      Dual.YEnergy env b.1.1 22317685840922 (L*L-(X:Fq)-(X:Fq)-168698) ∧
      YExpanded env b.2.1.1 166606673607566009480
        (2*(((X:Fq)-(L*L-(X:Fq)-(X:Fq)-168698))*L)-Z) ∧ b.2.2.eval env = 0) := by
  unfold greedyTangentStep
  apply soundJudge.bind (greedyAdjustedBitsIR_sound env _); intro tl htl
  obtain ⟨L, ⟨w, hw, hwb, hwval⟩, ⟨we, hwe, he, heval⟩⟩ := Dual.greedyWireLift_spec htl
  have hl : YExpanded env (Dual.greedyWireLift tl) 1598785 L :=
    ⟨w, hw, fun i => lt_trans (hwb i) (by norm_num), hwval⟩
  have hlE : ∃ v : Fin 16 → ℤ, (∀ i, (Dual.greedyWireLift tl i).eval env = (v i : Host)) ∧
      Dual.energy v ≤ 500570400100 ∧ L = Wheel.value v :=
    ⟨we, hwe, le_trans he (by norm_num), heval⟩
  have hxEcopy := hxE
  have hzcopy := hz
  obtain ⟨v,hv,hvb,hvval⟩ := hz
  have hlEcopy := hlE
  obtain ⟨w,hw,hwe,hwval⟩ := hlEcopy
  have hvE : Dual.energy v ≤ (4*120653350254088362800)^2 := by
    have h := Dual.energy_from_coords v 120653350254088362800 (by norm_num) (fun i => le_of_lt (hvb i))
    nlinarith
  obtain ⟨u,hu,hue,huval⟩ := hxE
  apply soundJudge.bind (Wheel.rows_sound env acc.2.1.1 (Dual.greedyWireLift tl) v w hv hw); intro tp hp
  have hp' : YExpanded env tp (4*120653350254088362800*707510+1) (Z*L) :=
    ⟨Wheel.wheelZ v w, hp, fun i => Int.lt_add_one_of_le (Dual.wheel_mul_energy_pair v w (4*120653350254088362800) 707510 (by norm_num) (by norm_num) hvE (by simpa [pow_two] using hwe) i),
      by change Wheel.value (Wheel.wheelZ v w) = Z*L
         rw [← hvval,hwval]; exact wheel_sum v w⟩
  apply soundJudge.bind (Wheel.rows_sound env acc.1.1 acc.1.1 u u hu hu); intro ts hs
  have hs' : YExpanded env ts (10157702035912*10157702035912+1) ((X:Fq)*(X:Fq)) :=
    ⟨Wheel.wheelZ u u, hs, fun i => Int.lt_add_one_of_le (Dual.wheel_mul_energy_pair u u 10157702035912 10157702035912 (by norm_num) (by norm_num) (by simpa [pow_two] using hue) (by simpa [pow_two] using hue) i),
      by rw [huval]; exact wheel_sum u u⟩
  have hr := gaussianTangentResidual_spec hp' hs' hx
  have hr' : YExpanded env (fun i => tp i-constWire 3*ts i-constWire 337396*acc.1.1 i-(if i = 0 then 1 else 0))
      650990542731360645410289985 (Z*L-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1) := by
    obtain ⟨v,hv,hb,hval⟩ := hr
    refine ⟨v,hv,fun i => lt_of_lt_of_le (hb i) (by norm_num),?_⟩
    simpa [mul_assoc] using hval
  apply soundJudge.bind (judge_and
    (greedyDouble_spin_gram_sound env _ _ L (X:Fq) 7154279635311 14809129839420 hlE hx (by norm_num))
    (Dual.double_spin_energy_sound env _ _ L (X:Fq) 500570400100 10157702035912 (by norm_num) (by norm_num) hlE hxEcopy))
  intro sq ⟨hbx,hbxE⟩
  have hdiff := Dual.energy_diff (by norm_num : (0:ℤ) ≤ 10157702035912)
    (by norm_num : (0:ℤ) ≤ 22317685840922) hxEcopy hbxE
  have hsl : Dual.YEnergy env (Dual.greedyWireLift tl) 707510 L := by
    obtain ⟨v,hv,he,hval⟩ := hlE
    exact ⟨v,hv,le_trans he (by norm_num),hval⟩
  obtain ⟨v,hv,he,hval⟩ := hdiff
  obtain ⟨w,hw,hwE,hwval⟩ := hsl
  apply soundJudge.bind (Wheel.rows_sound env _ _ v w hv hw); intro yr hyr
  have hy := scaledOrdinate_bound (by norm_num : (0:ℤ) ≤ 10157702035912+22317685840922)
    (by norm_num : (0:ℤ) ≤ 707510) (by simpa [pow_two] using he) (by simpa [pow_two] using hwE)
    hzcopy hyr (by norm_num : (120653350254088362800:ℤ)+2*(10157702035912+22317685840922)*707510 ≤ 166606673607566009480)
  apply soundJudge.pure
  refine ⟨L,hr',hbx,hbxE,?_,by simp [constWire,circuit_norm]⟩
  rw [← hval, ← hwval] at hy
  exact hy


end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightTangent
