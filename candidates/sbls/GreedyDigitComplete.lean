import Solution.BabyJubJubScalarMulBLS12381.GreedyTightAfterComplete
import Solution.BabyJubJubScalarMulBLS12381.GreedyTightTangentCanonical
import Solution.BabyJubJubScalarMulBLS12381.GreedyDigit

namespace Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTriple
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightAfter
open Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyTightTangent
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
open Solution.BabyJubJubScalarMulBLS12381.Folding.SevenJoint
open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulBLS12381.Baseline
open Solution.BabyJubJubScalarMulBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulBLS12381.Crt4Arith
open Solution.BabyJubJubScalarMulBLS12381.Crt16X3
open Solution.BabyJubJubScalarMulBLS12381.JumboMont
open Solution.BabyJubJubScalarMulBLS12381.Crt4Witgen
open Solution.BabyJubJubScalarMulBLS12381.Crt4CompleteWitgen
open Solution.BabyJubJubScalarMulBLS12381.Crt4MontComplete
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

set_option maxHeartbeats 300000 in
theorem greedyProjectedDigit_complete (env : ProverEnvironment Host) (acc : DState)
    (u : XDig) (xShadow shadow : Wire) (vp : H2) (X Y U V : ℕ)
    (hx : YExpanded env.toEnvironment acc.1.1 7154279635311 (X:Fq))
    (hxE : Dual.YEnergy env.toEnvironment acc.1.1 10157702035912 (X:Fq))
    (hz : YExpanded env.toEnvironment acc.2.1.1 120653350254088362800 (2*(Y:Fq)))
    (hxsh : acc.1.2.eval env.toEnvironment = (X:Host)) (hxq : X < q)
    (hysh : acc.2.1.2.eval env.toEnvironment = (Y:Host)) (hyq : Y ≤ q)
    (hyn : (Y:Fq) ≠ 0)
    (hu : YExpanded env.toEnvironment u 6153138835111 (U:Fq)) (huE : Dual.YEnergy env.toEnvironment u 6153138835111 (U:Fq)) (hux : xShadow.eval env.toEnvironment = (U:Host)) (huq : U < q)
    (hv : VProjection env.toEnvironment vp 300000000000000 (V:Fq))
    (hvq : V ≤ q) (hshadow : shadow.eval env.toEnvironment = (V:Host))
    (hfirstne : ∀ L XB YB : ℕ,
      (2*(Y:Fq))*(L:Fq)-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1=0 →
      (XB:Fq)=(L:Fq)*(L:Fq)-(X:Fq)-(X:Fq)-168698 →
      (YB:Fq)=(L:Fq)*((X:Fq)-(XB:Fq))-(Y:Fq) → (XB:Fq) ≠ (U:Fq))
    (hsecondne : ∀ (L XB YB : ℕ) (M : Fq),
      (2*(Y:Fq))*(L:Fq)-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1=0 →
      (XB:Fq)=(L:Fq)*(L:Fq)-(X:Fq)-(X:Fq)-168698 →
      (YB:Fq)=(L:Fq)*((X:Fq)-(XB:Fq))-(Y:Fq) →
      ((U:Fq)-(XB:Fq))*M+(YB:Fq)-(V:Fq)=0 →
      (XB:Fq) ≠ M*M-(XB:Fq)-(U:Fq)-168698) :
    completeJudge env (greedyProjectedDigit acc u xShadow shadow vp) (fun t =>
      let out := t.1.1
      ∃ (L XB YB DX DY : ℕ) (M N : Fq),
      YExpanded env.toEnvironment t.1.2 650990542731360645410289985 0 ∧
      (2*(Y:Fq))*(L:Fq)-3*(X:Fq)*(X:Fq)-337396*(X:Fq)-1=0 ∧
      (XB:Fq)=(L:Fq)*(L:Fq)-(X:Fq)-(X:Fq)-168698 ∧
      (YB:Fq)=(L:Fq)*((X:Fq)-(XB:Fq))-(Y:Fq) ∧
      ((U:Fq)-(XB:Fq))*M+(YB:Fq)-(V:Fq)=0 ∧
      ((XB:Fq)-(M*M-(XB:Fq)-(U:Fq)-168698))*(M+N)-2*(YB:Fq)=0 ∧
      (DX:Fq)=N*N-M*M+(U:Fq) ∧ (DY:Fq)=((XB:Fq)-(DX:Fq))*N-(YB:Fq) ∧
      DX < q ∧ DY < q ∧ out.1.2.eval env.toEnvironment = (DX:Host) ∧
      out.2.1.2.eval env.toEnvironment = (DY:Host) ∧
      YExpanded env.toEnvironment out.1.1 (2*500570400100+6153138835111) (DX:Fq) ∧
      Dual.YEnergy env.toEnvironment out.1.1 10157702035912 (DX:Fq) ∧
      YExpanded env.toEnvironment out.2.1.1 120653350254088362800 (2*(DY:Fq)) ∧
      out.2.2.eval env.toEnvironment = 0 ∧
      PairBound env.toEnvironment t.2.1 (jointGamma*(2*(((U:Fq)-(XB:Fq))*M)+2*(YB:Fq)-2*(V:Fq))) ∧
      PairBound env.toEnvironment t.2.2 (jointGamma*(((XB:Fq)-(M*M-(XB:Fq)-(U:Fq)-168698))*(M+N)-2*(YB:Fq)))) := by
  change completeJudge env (greedyTangentStep acc >>= fun t => do
    let out ← greedyAfterTangent t.1 u xShadow shadow vp
    pure ((out.1,t.2),out.2.1,out.2.2)) _
  apply completeJudge.bind (greedyTangentStep_canonical env acc X Y hx hxE hz hxsh hxq hysh hyq hyn)
  intro t ht
  obtain ⟨L,XB,YB,hXB,hYB,hr,ht,hbx,hby,hbxsh,hbysh,_,hbE,hbz⟩ := ht
  have hraw_tw : let tw := (crt4DblSlopeRaw ((t.1.1.2.eval env.toEnvironment).val % 2^256)
                ((t.1.2.1.2.eval env.toEnvironment).val % 2^256) 1).1
               (crt4X3Raw tw ((t.1.1.2.eval env.toEnvironment).val % 2^256)
                 ((t.1.1.2.eval env.toEnvironment).val % 2^256)).1 = XB ∧
               (crt4V3Raw tw ((t.1.1.2.eval env.toEnvironment).val % 2^256) XB
                 ((t.1.2.1.2.eval env.toEnvironment).val % 2^256)).1 = YB := by
    let L' := L % q
    have hL'q : L' < q := Nat.mod_lt _ (by norm_num [q])
    have hL'f : (L' : Fq) = (L : Fq) := ZMod.natCast_mod L q
    have haxv : (t.1.1.2.eval env.toEnvironment).val % 2 ^ 256 = X := by
      rw [hbxsh, ZMod.val_natCast_of_lt (lt_trans (lt_trans hxq q_lt_254) two_pow_254_lt_p)]
      exact Nat.mod_eq_of_lt (lt_trans hxq (lt_trans q_lt_254 (by norm_num)))
    have hayv : (t.1.2.1.2.eval env.toEnvironment).val % 2 ^ 256 = Y := by
      have hY254 : Y < 2 ^ 254 := lt_of_le_of_lt hyq q_lt_254
      rw [hbysh, ZMod.val_natCast_of_lt (lt_trans hY254 two_pow_254_lt_p)]
      exact Nat.mod_eq_of_lt (lt_trans hY254 (by norm_num))
    dsimp only
    rw [haxv, hayv]
    have htw_eq : (crt4DblSlopeRaw X Y 1).1 = L' := by
      have hsp := congrArg Prod.fst (crt4DblSlopeRaw_spec hxq hyq (le_refl 1))
      rw [hsp]
      have hfq : (((((3 * X * X + 337396 * X + 1 : ℕ) : Fq) * ((2 * Y : ℕ) : Fq)⁻¹).val : ℕ) : Fq) = (L' : Fq) := by
        rw [ZMod.natCast_zmod_val, hL'f]
        have h2ne : (2 : Fq) ≠ 0 := by decide
        have hd : (2 * (Y : Fq)) ≠ 0 := mul_ne_zero h2ne hyn
        push_cast; rw [mul_inv_eq_iff_eq_mul₀ hd]; linear_combination -ht
      have hv := congrArg ZMod.val hfq
      rw [ZMod.val_natCast_of_lt (ZMod.val_lt _), ZMod.val_natCast_of_lt hL'q] at hv
      exact hv
    rw [htw_eq]
    constructor
    · have hsp := congrArg Prod.fst (crt4X3Raw_spec hL'q (lt_trans hxq q_lt_254) (lt_trans hxq q_lt_254))
      rw [hsp]
      have hfq : (((L' * L' + (4 * q - 168698) - (X + X)) % q : ℕ) : Fq) = (XB : Fq) := by
        rw [hbx, ← hL'f]
        have hle : X + X ≤ L' * L' + (4 * q - 168698) := by
          calc X + X ≤ q + q := Nat.add_le_add (le_of_lt hxq) (le_of_lt hxq)
            _ ≤ 4 * q - 168698 := by
                have : 168698 ≤ 2 * q := by norm_num [q]
                exact Nat.le_sub_of_add_le (calc q + q + 168698 = 2 * q + 168698 := by ring
                  _ ≤ 2 * q + 2 * q := Nat.add_le_add_left this _
                  _ = 4 * q := by ring)
            _ ≤ L' * L' + (4 * q - 168698) := Nat.le_add_left _ _
        simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul]
        have h4q : ((4 * q - 168698 : ℕ) : Fq) = -(168698 : Fq) := by
          have : 168698 ≤ 4 * q := by norm_num [q]
          rw [Nat.cast_sub this, Nat.cast_mul, ZMod.natCast_self]; ring
        rw [h4q]; ring
      have hv := congrArg ZMod.val hfq
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num [q])), ZMod.val_natCast_of_lt hXB] at hv
      exact hv
    · have hsp := congrArg Prod.fst (crt4V3Raw_spec (lt_trans hL'q q_lt_254) (lt_trans hxq q_lt_254) (lt_trans hXB q_lt_254) (lt_of_le_of_lt hyq q_lt_254))
      rw [hsp]
      have hfq : (((L' * X + 2 ^ 255 * q - (L' * XB + Y)) % q : ℕ) : Fq) = (YB : Fq) := by
        rw [hby, ← hL'f]
        have hle : L' * XB + Y ≤ L' * X + 2 ^ 255 * q := by
          have h1 : L' * XB ≤ 2 ^ 254 * q := Nat.mul_le_mul (le_of_lt (lt_trans hL'q q_lt_254)) (le_of_lt hXB)
          have h2 : Y ≤ q := hyq
          calc L' * XB + Y ≤ 2 ^ 254 * q + q := Nat.add_le_add h1 h2
            _ ≤ 2 ^ 255 * q := by
                rw [show 2 ^ 255 * q = 2 ^ 254 * q + 2 ^ 254 * q by ring]
                exact Nat.add_le_add_left (Nat.le_mul_of_pos_left q (by norm_num)) _
            _ ≤ L' * X + 2 ^ 255 * q := Nat.le_add_left _ _
        have hq0 : ((2 ^ 255 * q : ℕ) : Fq) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_mul_left q _
        rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, hq0]; push_cast; ring
      have hv := congrArg ZMod.val hfq
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num [q])), ZMod.val_natCast_of_lt hYB] at hv
      exact hv
  apply completeJudge.bind (greedyAfterTangent_complete env t.1 u xShadow shadow vp X Y XB YB U V hbE hbz hbxsh hxq hbysh hyq hXB hYB (fun _ _ _ _ => trivial) hu huE hux huq hv hvq hshadow (hfirstne L XB YB ht hbx hby) (fun M hm => hsecondne L XB YB M ht hbx hby hm) hraw_tw)
  intro out hout
  obtain ⟨DX,DY,M,N,hDX,hDY,hm,hn,hdx,hdy,hxs,hys,hxe,hxen,hze,hflag,hp1,hp2⟩ := hout
  exact completeJudge.pure _ ⟨L,XB,YB,DX,DY,M,N,hr,ht,hbx,hby,hm,hn,hdx,hdy,hDX,hDY,hxs,hys,hxe,hxen,hze,hflag,hp1,hp2⟩

end Solution.BabyJubJubScalarMulBLS12381.Folding.GreedyDigit
open Solution.BabyJubJubScalarMulBLS12381.Folding.GaussianV
