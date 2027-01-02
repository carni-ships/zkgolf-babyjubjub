/- SOURCE-ONLY DRAFT: prospective imports and every proof below are unelaborated.
   These modules must be mapped to the cited source drafts before any checking. -/
import Solution.BabyJubJubScalarMulFixedBaseGF2.FixedRnsLow30Draft
import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Shape
import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Semantic

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.FixedRnsReady

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2P2Left30AssertionDraft
open Solution.BabyJubJubScalarMulFixedBaseGF2.FixedRnsLow30Draft

/-- Shape for the existing three-operation draft; the padding wire is included. -/
theorem subtractNegX4Low30_checked {aff : Prop} {a : RnsVal}
    (ha : aff → RnsAffine a) :
    Checked aff (subtractNegX4Low30 a) RnsAffine :=
  Checked.bind (P2Shape.subtractLow30_checked a.p2 (fun h => (ha h).1)) fun _ hp2 =>
  Checked.bind (pairSubConst_checked pairWs_pos negX4Nat (fun h => (ha h).2.1)) fun _ hp =>
  Checked.bind (fermSubListConst_checked fermWs_pos negX4Nat (fun h => (ha h).2.2)) fun _ hf =>
  Checked.pure _ fun h => ⟨hp2 h, hp h, hf h⟩

theorem subtractNegX4Low30_safe {n : ℕ} {a : RnsVal} (ha : RnsReads n a) :
    Safe n (subtractNegX4Low30 a) (fun m v => RnsReads m v) :=
  Safe.bind (P2Shape.subtractLow30_safe a.p2 ha.1) fun _ hm1 p2 hp2 =>
  Safe.bind (pairSubConst_safe pairWs_pos negX4Nat (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hp =>
  Safe.bind (fermSubListConst_safe fermWs_pos negX4Nat
    (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hf =>
  Safe.pure _ fun _ hm4 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
     pairReads_mono (le_trans hm3 hm4) hp, fermReads_mono hm4 hf⟩

/-- Conditional on the explicit constant decomposition, not an unconditional producer. -/
theorem subtractNegX4Low30_sound (env : Environment K) (hle : 30 ≤ pow2W)
    {a : RnsVal} {va : ℤ}
    (hp_pos : ∀ w ∈ pairWs, 1 ≤ negX4Nat % (2 ^ w + 1))
    (hf_pos : ∀ w ∈ fermWs, 1 ≤ negX4Nat % (2 ^ w + 1))
    (ha : RnsRepresents env a va)
    (hconstant : P2Semantic.ConstantDecomposition env) :
    soundJudge env (subtractNegX4Low30 a)
      (fun out => Left30Represents env hle out (va - (negX4Nat : ℤ))) :=
  FixedRnsLow30Draft.subtractNegX4Low30_sound env hle hp_pos hf_pos ha
    (P2Semantic.subtractLow30_sound_conditional env a.p2 hconstant)
    (low30Bridge_of_full env hle ha)

theorem subtractNegX4Low30_complete (env : ProverEnvironment K) (hle : 30 ≤ pow2W)
    {a : RnsVal} {va : ℤ}
    (hp_pos : ∀ w ∈ pairWs, 1 ≤ negX4Nat % (2 ^ w + 1))
    (hf_pos : ∀ w ∈ fermWs, 1 ≤ negX4Nat % (2 ^ w + 1))
    (ha : RnsRepresents env.toEnvironment a va)
    (hconstant : P2Semantic.ConstantDecomposition env.toEnvironment) :
    completeJudge env (subtractNegX4Low30 a)
      (fun out => Left30Represents env.toEnvironment hle out (va - (negX4Nat : ℤ))) :=
  FixedRnsLow30Draft.subtractNegX4Low30_complete env hle hp_pos hf_pos ha
    (P2Semantic.subtractLow30_complete_conditional env a.p2 hconstant)
    (low30Bridge_of_full env.toEnvironment hle ha)

end Solution.BabyJubJubScalarMulFixedBaseGF2.FixedRnsReady
