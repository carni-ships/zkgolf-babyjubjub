import Solution.BabyJubJubScalarMulBLS12381.GreedyShadowWitness
import Solution.BabyJubJubScalarMulBLS12381.HeadIR
import Solution.BabyJubJubScalarMulBLS12381.GreedyTightAfter
import Solution.BabyJubJubScalarMulBLS12381.GreedyTightTangent
import Solution.BabyJubJubScalarMulBLS12381.GreedyShadows
import Solution.BabyJubJubScalarMulBLS12381.GreedyHonestLift
import Solution.BabyJubJubScalarMulBLS12381.SevenGaussianTangent
import Solution.BabyJubJubScalarMulBLS12381.SevenJointDigit
namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightAfter
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTriple
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyShadows
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightTangent
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
open Solution.BabyJubJubScalarMulBLS12381.Folding.SevenJoint
open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Baseline BigIntShape CrtCore Crt4Core Crt4Arith Crt16X3 JumboMont
open Solution.BabyJubJubScalarMulBLS12381.Crt4Witgen
open Solution.BabyJubJubScalarMulBLS12381.Crt4CompleteWitgen
open Solution.BabyJubJubScalarMulBLS12381.Crt4MontComplete
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem greedyAfterTangent_complete (env : ProverEnvironment Host) (b : DState)
    (u : XDig) (xShadow shadow : Wire) (vp : H2) (X Y XB YB U V : ℕ)
    (hxE : Dual.YEnergy env.toEnvironment b.1.1 22317685840922 (XB:Fq))
    (hz : YExpanded env.toEnvironment b.2.1.1 166606673607566009480 (2*(YB:Fq)))
    (hxsh : b.1.2.eval env.toEnvironment = (X:Host)) (hxq : X < q)
    (hysh : b.2.1.2.eval env.toEnvironment = (Y:Host)) (hyq : Y ≤ q)
    (hXB : XB < q) (hYB : YB < q)
    (ht : ∀ L : ℕ, (2*(Y:Fq))*(L:Fq)-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1=0 →
      (XB:Fq)=(L:Fq)*(L:Fq)-(X:Fq)-(X:Fq)-168698 →
      (YB:Fq)=(L:Fq)*((X:Fq)-(XB:Fq))-(Y:Fq) → True)
    (hu : YExpanded env.toEnvironment u 6153138835111 (U:Fq))
    (huE : Dual.YEnergy env.toEnvironment u 6153138835111 (U:Fq))
    (hux : xShadow.eval env.toEnvironment = (U:Host)) (huq : U < q)
    (hv : VProjection env.toEnvironment vp 300000000000000 (V:Fq))
    (hvq : V ≤ q) (hshadow : shadow.eval env.toEnvironment = (V:Host))
    (hfirstne : (XB:Fq) ≠ (U:Fq))
    (hsecondne : ∀ M : Fq, ((U:Fq)-(XB:Fq))*M+(YB:Fq)-(V:Fq)=0 →
      (XB:Fq) ≠ M*M-(XB:Fq)-(U:Fq)-168698)
    (hraw_tw : let tw := (crt4DblSlopeRaw ((b.1.2.eval env.toEnvironment).val % 2^256)
                ((b.2.1.2.eval env.toEnvironment).val % 2^256) 1).1
               (crt4X3Raw tw ((b.1.2.eval env.toEnvironment).val % 2^256)
                 ((b.1.2.eval env.toEnvironment).val % 2^256)).1 = XB ∧
               (crt4V3Raw tw ((b.1.2.eval env.toEnvironment).val % 2^256) XB
                 ((b.2.1.2.eval env.toEnvironment).val % 2^256)).1 = YB) :
    completeJudge env (greedyAfterTangent b u xShadow shadow vp) (fun out => ∃ (DX DY : ℕ) (M N : Fq),
      DX < q ∧ DY < q ∧
      ((U:Fq)-(XB:Fq))*M+(YB:Fq)-(V:Fq)=0 ∧
      ((XB:Fq)-(M*M-(XB:Fq)-(U:Fq)-168698))*(M+N)-2*(YB:Fq)=0 ∧
      (DX:Fq)=N*N-M*M+(U:Fq) ∧ (DY:Fq)=((XB:Fq)-(DX:Fq))*N-(YB:Fq) ∧
      out.1.1.2.eval env.toEnvironment = (DX:Host) ∧
      out.1.2.1.2.eval env.toEnvironment = (DY:Host) ∧
      YExpanded env.toEnvironment out.1.1.1 (2*500570400100+6153138835111) (DX:Fq) ∧
      Dual.YEnergy env.toEnvironment out.1.1.1 10157702035912 (DX:Fq) ∧
      YExpanded env.toEnvironment out.1.2.1.1 120653350254088362800 (2*(DY:Fq)) ∧
      out.1.2.2.eval env.toEnvironment = 0 ∧
      PairBound env.toEnvironment out.2.1 (jointGamma*(2*(((U:Fq)-(XB:Fq))*M)+2*(YB:Fq)-2*(V:Fq))) ∧
      PairBound env.toEnvironment out.2.2 (jointGamma*(((XB:Fq)-(M*M-(XB:Fq)-(U:Fq)-168698))*(M+N)-2*(YB:Fq)))) := by
  unfold greedyAfterTangent
  let ax := (b.1.2.eval env.toEnvironment).val % 2 ^ 256
  let ay := (b.2.1.2.eval env.toEnvironment).val % 2 ^ 256
  let xs := (xShadow.eval env.toEnvironment).val % 2 ^ 256
  let ys := (shadow.eval env.toEnvironment).val % 2 ^ 256
  let tw := (crt4DblSlopeRaw ax ay 1).1
  have hbx_eq : (crt4X3Raw tw ax ax).1 = XB := hraw_tw.1
  have hby_eq : (crt4V3Raw tw ax XB ay).1 = YB := hraw_tw.2
  let bxW : Wire := constWire XB
  let byW : Wire := constWire YB
  have hbxsh : bxW.eval env.toEnvironment = (XB : Host) := by simp [bxW, constWire, circuit_norm]
  have hbysh : byW.eval env.toEnvironment = (YB : Host) := by simp [byW, constWire, circuit_norm]
  have hxs_eq : xs = U := by
    dsimp only [xs]
    rw [hux, ZMod.val_natCast_of_lt (lt_trans (lt_trans huq q_lt_254) two_pow_254_lt_p)]
    exact Nat.mod_eq_of_lt (lt_trans huq (lt_trans q_lt_254 (by norm_num)))
  have hys_eq : ys = V := by
    dsimp only [ys]
    have hV254 : V < 2 ^ 254 := lt_of_le_of_lt hvq q_lt_254
    rw [hshadow, ZMod.val_natCast_of_lt (lt_trans hV254 two_pow_254_lt_p)]
    exact Nat.mod_eq_of_lt (lt_trans hV254 (by norm_num))
  let M := (((V:Fq)-(YB:Fq))*((U:Fq)-(XB:Fq))⁻¹).val
  have ⟨hmval, hmq⟩ := pairedRawSlope_witness env bxW byW xShadow shadow XB YB U V hbxsh hXB hbysh (le_of_lt hYB) hux huq hshadow hvq
  have hm_raw : (crt4AddSlopeRaw XB YB xs ys 0 1).1 = M := by
    have hsp := crt4AddSlopeRaw_spec (vcd := 0) (vca := 1) hXB (le_of_lt hYB) huq hvq (by norm_num) (by norm_num) (by norm_num)
    simpa [M, hxs_eq, hys_eq] using congrArg Prod.fst hsp
  have hmres : ((U:Fq)-(XB:Fq))*(M:Fq)+(YB:Fq)-(V:Fq)=0 := by
    have hd : (U:Fq)-(XB:Fq) ≠ 0 := sub_ne_zero.mpr (Ne.symm hfirstne)
    dsimp only [M]; rw [ZMod.natCast_zmod_val]; field_simp; ring
  have hm_eq : (LimbFusion.afterSlopeMAdjustedIR b.1.2 b.2.1.2 xShadow shadow).eval env =
      (Dual.greedyAdjustedIR (constWire M)).eval env := by
    rw [LimbFusion.eval_afterSlopeMAdjustedIR, LimbFusion.afterSlopeMAdjustedValue]
    dsimp only [ax, ay, tw, xs, ys] at hbx_eq hby_eq hm_raw ⊢
    rw [hbx_eq, hby_eq, hm_raw, Dual.eval_greedyAdjustedIR,
        LimbFusion.greedyAdjustedNatValue_eq env M (by simpa [Dual.greedyQ] using hmq)]
  apply completeJudge.bind (GreedyTightTangent.greedyAdjustedBitsIR_complete_of_eq env _ (constWire M) hm_eq)
  intro ml hml
  have hcm : ((constWire M : Wire).eval env.toEnvironment).val = M := by
    simp only [constWire, circuit_norm]
    exact ZMod.val_natCast_of_lt (lt_trans (lt_trans hmq q_lt_254) two_pow_254_lt_p)
  have hm := Dual.greedyAdjustedLift_complete (constWire M) env ml (by rw [hcm]; simpa [Dual.greedyQ] using hmq) hml
  rw [hcm] at hm
  obtain ⟨CX, hcxq, hcxgen, hcxf⟩ := greedyXShadow_witness env (constWire M) bxW xShadow M XB U (by simp [constWire, circuit_norm]) (by simpa [Dual.greedyQ] using hmq) hbxsh hXB hux huq
  obtain ⟨CY, hcyq, hcygen, hcyf⟩ := greedyYShadow_witness env (constWire M) bxW (constWire CX) byW M XB CX YB (by simp [constWire, circuit_norm]) (by simpa [Dual.greedyQ] using hmq) hbxsh hXB (by simp [constWire, circuit_norm]) hcxq hbysh (le_of_lt hYB)
  have hcx_raw : (crt4X3Raw M XB xs).1 = CX := by
    rw [hxs_eq]
    have hsp := congrArg Prod.fst (crt4X3Raw_spec (Nat.lt_of_lt_of_le hmq (by rfl : Dual.greedyQ ≤ q))
      (lt_trans hXB q_lt_254) (lt_trans huq q_lt_254))
    rw [hsp]
    have hfq : (((M * M + (4 * q - 168698) - (XB + U)) % q : ℕ) : Fq) = (CX : Fq) := by
      rw [hcxf]
      have hle : XB + U ≤ M * M + (4 * q - 168698) := by
        calc XB + U ≤ q + q := Nat.add_le_add (le_of_lt hXB) (le_of_lt huq)
          _ ≤ 4 * q - 168698 := by
              have : 168698 ≤ 2 * q := by norm_num [q]
              exact Nat.le_sub_of_add_le (calc q + q + 168698 = 2 * q + 168698 := by ring
                _ ≤ 2 * q + 2 * q := Nat.add_le_add_left this _
                _ = 4 * q := by ring)
          _ ≤ M * M + (4 * q - 168698) := Nat.le_add_left _ _
      simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]
      have h4q : ((4 * q - 168698 : ℕ) : Fq) = -(168698 : Fq) := by
        have : 168698 ≤ 4 * q := by norm_num [q]
        rw [Nat.cast_sub this, Nat.cast_mul, ZMod.natCast_self]
        ring
      rw [h4q]; ring
    have hv := congrArg ZMod.val hfq
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num [q])), ZMod.val_natCast_of_lt hcxq] at hv
    exact hv
  have hcy_raw : (crt4V3Raw M XB CX YB).1 = CY := by
    have hsp := congrArg Prod.fst (crt4V3Raw_spec (Nat.lt_of_lt_of_le hmq (le_of_lt q_lt_254))
      (lt_trans hXB q_lt_254) (lt_trans hcxq q_lt_254) (lt_trans hYB q_lt_254))
    rw [hsp]
    have hfq : (((M * XB + 2 ^ 255 * q - (M * CX + YB)) % q : ℕ) : Fq) = (CY : Fq) := by
      rw [hcyf]
      have hle : M * CX + YB ≤ M * XB + 2 ^ 255 * q := by
        have hM' : M ≤ 2 ^ 254 := le_of_lt (Nat.lt_of_lt_of_le hmq (le_of_lt q_lt_254))
        have h1 : M * CX ≤ 2 ^ 254 * q := Nat.mul_le_mul hM' (le_of_lt hcxq)
        have h2 : YB ≤ q := le_of_lt hYB
        calc M * CX + YB ≤ 2 ^ 254 * q + q := Nat.add_le_add h1 h2
          _ ≤ 2 ^ 255 * q := by
              rw [show 2 ^ 255 * q = 2 ^ 254 * q + 2 ^ 254 * q by ring]
              exact Nat.add_le_add_left (Nat.le_mul_of_pos_left q (by norm_num)) _
          _ ≤ M * XB + 2 ^ 255 * q := Nat.le_add_left _ _
      simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      ring
    have hv := congrArg ZMod.val hfq
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num [q])), ZMod.val_natCast_of_lt hcyq] at hv
    exact hv
  let N := (((CY:Fq)-(YB:Fq))*((CX:Fq)-(XB:Fq))⁻¹).val
  have ⟨hnval, hnq⟩ := pairedRawSlope_witness env bxW byW (constWire CX) (constWire CY) XB YB CX CY hbxsh hXB hbysh (le_of_lt hYB) (by simp [constWire, circuit_norm]) hcxq (by simp [constWire, circuit_norm]) (le_of_lt hcyq)
  have hn_raw : (crt4AddSlopeRaw XB YB CX CY 0 1).1 = N := by
    have h := congrArg (fun v => (v[0]).val) hnval
    have hbv : (bxW.eval env.toEnvironment).val % 2^256 = XB := by
      rw [hbxsh, ZMod.val_natCast_of_lt (lt_trans (lt_trans hXB q_lt_254) two_pow_254_lt_p)]
      exact Nat.mod_eq_of_lt (lt_trans hXB (lt_trans q_lt_254 (by norm_num)))
    have hbyv : (byW.eval env.toEnvironment).val % 2^256 = YB := by
      rw [hbysh, ZMod.val_natCast_of_lt (lt_trans (lt_trans hYB q_lt_254) two_pow_254_lt_p)]
      exact Nat.mod_eq_of_lt (lt_trans hYB (lt_trans q_lt_254 (by norm_num)))
    have hcv : ((constWire CX : Wire).eval env.toEnvironment).val % 2^256 = CX := by
      simp only [constWire, circuit_norm]
      rw [ZMod.val_natCast_of_lt (lt_trans (lt_trans hcxq q_lt_254) two_pow_254_lt_p)]
      exact Nat.mod_eq_of_lt (lt_trans hcxq (lt_trans q_lt_254 (by norm_num)))
    have hcyv : ((constWire CY : Wire).eval env.toEnvironment).val % 2^256 = CY := by
      simp only [constWire, circuit_norm]
      rw [ZMod.val_natCast_of_lt (lt_trans (lt_trans hcyq q_lt_254) two_pow_254_lt_p)]
      exact Nat.mod_eq_of_lt (lt_trans hcyq (lt_trans q_lt_254 (by norm_num)))
    have hsp := crt4AddSlopeRaw_spec (vcd := 0) (vca := 1) hXB (le_of_lt hYB) hcxq (le_of_lt hcyq) (by norm_num) (by norm_num) (by norm_num)
    simpa [N] using congrArg Prod.fst hsp
  have hnx : (XB:Fq) ≠ (CX:Fq) := by rw [hcxf]; exact hsecondne _ hmres
  have hnres : ((CX:Fq)-(XB:Fq))*(N:Fq)+(YB:Fq)-(CY:Fq)=0 := by
    have hd : (CX:Fq)-(XB:Fq) ≠ 0 := sub_ne_zero.mpr (Ne.symm hnx)
    dsimp only [N]; rw [ZMod.natCast_zmod_val]; field_simp; ring
  have hfused : ((XB:Fq)-((M:Fq)*(M:Fq)-(XB:Fq)-(U:Fq)-168698))*((M:Fq)+(N:Fq))-2*(YB:Fq)=0 := by
    rw [hcyf, hcxf] at hnres; linear_combination -hnres
  have hn_eq : (LimbFusion.afterSlopeNAdjustedIR b.1.2 b.2.1.2 xShadow shadow).eval env =
      (Dual.greedyAdjustedIR (constWire N)).eval env := by
    rw [LimbFusion.eval_afterSlopeNAdjustedIR, LimbFusion.afterSlopeNAdjustedValue]
    dsimp only [ax, ay, tw, xs, ys] at hbx_eq hby_eq hm_raw hcx_raw hcy_raw hn_raw ⊢
    rw [hbx_eq, hby_eq, hm_raw, hcx_raw, hcy_raw, hn_raw, Dual.eval_greedyAdjustedIR,
        LimbFusion.greedyAdjustedNatValue_eq env N (by simpa [Dual.greedyQ] using hnq)]
  apply completeJudge.bind (GreedyTightTangent.greedyAdjustedBitsIR_complete_of_eq env _ (constWire N) hn_eq)
  intro nl hnl
  have hcn : ((constWire N : Wire).eval env.toEnvironment).val = N := by
    simp only [constWire, circuit_norm]
    exact ZMod.val_natCast_of_lt (lt_trans (lt_trans hnq q_lt_254) two_pow_254_lt_p)
  have hn := Dual.greedyAdjustedLift_complete (constWire N) env nl (by rw [hcn]; simpa [Dual.greedyQ] using hnq) hnl
  rw [hcn] at hn
  have hmE : ∃ v : Fin 16 → ℤ, (∀ i, (Dual.greedyWireLift ml i).eval env.toEnvironment = (v i : Host)) ∧ Dual.energy v ≤ 500570400100 ∧ (M:Fq) = Wheel.value v := by
    obtain ⟨v,hv,he,hval⟩ := hm.2; exact ⟨v,hv,le_trans he (by norm_num),hval⟩
  have hnE : ∃ v : Fin 16 → ℤ, (∀ i, (Dual.greedyWireLift nl i).eval env.toEnvironment = (v i : Host)) ∧ Dual.energy v ≤ 500570400100 ∧ (N:Fq) = Wheel.value v := by
    obtain ⟨v,hv,he,hval⟩ := hn.2; exact ⟨v,hv,le_trans he (by norm_num),hval⟩
  apply completeJudge.bind (collectCore_complete env _ _ _ _ _ vp (XB:Fq) (U:Fq) (M:Fq) (N:Fq) (2*(YB:Fq)) (V:Fq)
    hmE hnE hu huE hxE hz hv)
  intro out hout
  obtain ⟨DX, hdxq, hdxgen, hdxf⟩ := greedyXShadow_witness env (constWire N) bxW (constWire CX) N XB CX (by simp [constWire, circuit_norm]) (by simpa [Dual.greedyQ] using hnq) hbxsh hXB (by simp [constWire, circuit_norm]) hcxq
  obtain ⟨DY, hdyq, hdygen, hdyf⟩ := greedyYShadow_witness env (constWire N) bxW (constWire DX) byW N XB DX YB (by simp [constWire, circuit_norm]) (by simpa [Dual.greedyQ] using hnq) hbxsh hXB (by simp [constWire, circuit_norm]) hdxq hbysh (le_of_lt hYB)
  have hdx_raw : (crt4X3Raw N XB CX).1 = DX := by
    have hsp := congrArg Prod.fst (crt4X3Raw_spec (Nat.lt_of_lt_of_le hnq (by rfl : Dual.greedyQ ≤ q))
      (lt_trans hXB q_lt_254) (lt_trans hcxq q_lt_254))
    rw [hsp]
    have hfq : (((N * N + (4 * q - 168698) - (XB + CX)) % q : ℕ) : Fq) = (DX : Fq) := by
      rw [hdxf]
      have hle : XB + CX ≤ N * N + (4 * q - 168698) := by
        calc XB + CX ≤ q + q := Nat.add_le_add (le_of_lt hXB) (le_of_lt hcxq)
          _ ≤ 4 * q - 168698 := by
              have : 168698 ≤ 2 * q := by norm_num [q]
              exact Nat.le_sub_of_add_le (calc q + q + 168698 = 2 * q + 168698 := by ring
                _ ≤ 2 * q + 2 * q := Nat.add_le_add_left this _
                _ = 4 * q := by ring)
          _ ≤ N * N + (4 * q - 168698) := Nat.le_add_left _ _
      simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]
      have h4q : ((4 * q - 168698 : ℕ) : Fq) = -(168698 : Fq) := by
        have : 168698 ≤ 4 * q := by norm_num [q]
        rw [Nat.cast_sub this, Nat.cast_mul, ZMod.natCast_self]
        ring
      rw [h4q]; ring
    have hv := congrArg ZMod.val hfq
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num [q])), ZMod.val_natCast_of_lt hdxq] at hv
    exact hv
  have hdy_raw : (crt4V3Raw N XB DX YB).1 = DY := by
    have hsp := congrArg Prod.fst (crt4V3Raw_spec (Nat.lt_of_lt_of_le hnq (le_of_lt q_lt_254))
      (lt_trans hXB q_lt_254) (lt_trans hdxq q_lt_254) (lt_trans hYB q_lt_254))
    rw [hsp]
    have hfq : (((N * XB + 2 ^ 255 * q - (N * DX + YB)) % q : ℕ) : Fq) = (DY : Fq) := by
      rw [hdyf]
      have hle : N * DX + YB ≤ N * XB + 2 ^ 255 * q := by
        have hN' : N ≤ 2 ^ 254 := le_of_lt (Nat.lt_of_lt_of_le hnq (le_of_lt q_lt_254))
        have hD' : DX ≤ q := le_of_lt hdxq
        have hY' : YB ≤ q := le_of_lt hYB
        calc N * DX + YB ≤ 2 ^ 254 * q + q := Nat.add_le_add (Nat.mul_le_mul hN' hD') hY'
          _ ≤ 2 ^ 255 * q := by
              rw [show 2 ^ 255 * q = 2 ^ 254 * q + 2 ^ 254 * q by ring]
              exact Nat.add_le_add_left (Nat.le_mul_of_pos_left q (by norm_num)) _
          _ ≤ N * XB + 2 ^ 255 * q := Nat.le_add_left _ _
      have hq0 : ((2 ^ 255 * q : ℕ) : Fq) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_mul_left q _
      rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, hq0]; push_cast; ring
    have hv := congrArg ZMod.val hfq
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num [q])), ZMod.val_natCast_of_lt hdyq] at hv
    exact hv
  apply completeJudge.bind (witnessIRN_complete env _); intro dxy hdxy
  have hdx_mod : DX % 2^254 = DX := Nat.mod_eq_of_lt (lt_trans hdxq q_lt_254)
  have hdy_mod : DY % 2^254 = DY := Nat.mod_eq_of_lt (lt_trans hdyq q_lt_254)
  have hafter_eq : LimbFusion.afterNextXYValue b.1.2 b.2.1.2 xShadow shadow env =
      #v[(DX : Host), (DY : Host)] := by
    have hstep : ∀ (dx dy : ℕ), dx = DX → dy = DY →
        #v[((dx % 2 ^ 254 : ℕ) : Host), ((dy % 2 ^ 254 : ℕ) : Host)] = #v[(DX : Host), (DY : Host)] := by
      rintro _ _ rfl rfl
      rw [hdx_mod, hdy_mod]
    unfold LimbFusion.afterNextXYValue
    refine hstep _ _ ?_ ?_
    · change (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1
          (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1 xs).1
          (crt4V3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1
            (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1 xs).1
            (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1).1 0 1).1
        (crt4X3Raw tw ax ax).1
        (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1 xs).1).1 = DX
      rw [hbx_eq, hby_eq, hm_raw, hcx_raw, hcy_raw, hn_raw, hdx_raw]
    · change (crt4V3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1
          (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1 xs).1
          (crt4V3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1
            (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1 xs).1
            (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1).1 0 1).1
        (crt4X3Raw tw ax ax).1
        (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1
          (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1 xs).1
          (crt4V3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1
            (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1 xs).1
            (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1).1 0 1).1
        (crt4X3Raw tw ax ax).1
        (crt4X3Raw (crt4AddSlopeRaw (crt4X3Raw tw ax ax).1 (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1 xs ys 0 1).1 (crt4X3Raw tw ax ax).1 xs).1).1
        (crt4V3Raw tw ax (crt4X3Raw tw ax ax).1 ay).1).1 = DY
      rw [hbx_eq, hby_eq, hm_raw, hcx_raw, hcy_raw, hn_raw, hdx_raw, hdy_raw]
  have hdx_eval : dxy[0].eval env.toEnvironment = (DX:Host) := by
    have h := hdxy 0
    rw [LimbFusion.eval_afterNextXYIR, hafter_eq] at h
    exact h
  have hdy_eval : dxy[1].eval env.toEnvironment = (DY:Host) := by
    have h := hdxy 1
    rw [LimbFusion.eval_afterNextXYIR, hafter_eq] at h
    exact h
  have hdxf' : (DX:Fq) = (N:Fq)*(N:Fq)-(M:Fq)*(M:Fq)+(U:Fq) := by rw [hdxf, hcxf]; ring
  have hdyf' : 2*(DY:Fq) = 2*(((XB:Fq)-((N:Fq)*(N:Fq)-(M:Fq)*(M:Fq)+(U:Fq)))*(N:Fq))-((XB:Fq)-((M:Fq)*(M:Fq)-(XB:Fq)-(U:Fq)-168698))*((M:Fq)+(N:Fq)) := by
    rw [hdyf, hdxf']; linear_combination hfused
  have houtx := hout.2.2.1
  have houte := hout.2.2.2.1
  have houty := hout.2.2.2.2
  rw [← hdyf'] at houty
  rw [← hdxf'] at houtx houte
  have hdyf'' : (DY:Fq)=((XB:Fq)-(DX:Fq))*(N:Fq)-(YB:Fq) := by rw [hdyf]; ring
  exact completeJudge.pure _ ⟨DX,DY,(M:Fq),(N:Fq),hdxq,hdyq,hmres,hfused,hdxf',hdyf'',hdx_eval,hdy_eval,houtx,houte,houty,by simp [constWire,circuit_norm],hout.1,hout.2.1⟩

end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightAfter
