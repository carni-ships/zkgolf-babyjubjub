/- SOURCE-ONLY DRAFT: all imports below are prospective and unverified.
   No claim that these module paths resolve to the cited data files. -/
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer
import Solution.BabyJubJubScalarMulFixedBaseGF2.P2Left30AssertionDraft

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.FixedRnsLow30Draft

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
open Solution.BabyJubJubScalarMulFixedBaseGF2.P2Producer
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2P2Left30AssertionDraft

-- Fixed constant only. The P2 output is padded, not a full RNS limb.
def subtractNegX4Low30 (a : RnsVal) : Circuit K RnsVal := do
  let p2 ← subtractLow30 a.p2
  let pairs ← pairSubConst pairWs_pos a.pairs negX4Nat
  let ferms ← fermSubListConst fermWs_pos a.ferms negX4Nat
  return ⟨p2, pairs, ferms⟩

def subtractNegX4Low30Cost : Count :=
  (⟨27, 27⟩ : Count) + pairSubConstCost pairWs + fermSubListConstCost fermWs

def subtractNegX4Low30Elab : ℕ :=
  27 + pairSubConstElab pairWs + fermSubListConstElab fermWs

-- Symbolic proof attempts only; neither these nor their imported premises were checked.
theorem subtractNegX4Low30_cost (a : RnsVal) :
    CostIs (subtractNegX4Low30 a) subtractNegX4Low30Cost :=
  costIs_eq
    (CostIs.bind (subtractLow30_cost a.p2) fun _ =>
     CostIs.bind (pairSubConst_cost pairWs_pos a.pairs negX4Nat) fun _ =>
     CostIs.bind (fermSubListConst_cost fermWs_pos a.ferms negX4Nat) fun _ => CostIs.pure _)
    (by
      rw [Count.add_zero]
      exact (Count.add_assoc _ _ _).symm)

theorem subtractNegX4Low30_elab (a : RnsVal) :
    ElabSpec (subtractNegX4Low30 a) subtractNegX4Low30Elab :=
  ElabSpec.eq
    (ElabSpec.bind (subtractLow30_elab a.p2) fun _ =>
     ElabSpec.bind (pairSubConst_elab pairWs_pos a.pairs negX4Nat) fun _ =>
     ElabSpec.bind (fermSubListConst_elab fermWs_pos a.ferms negX4Nat) fun _ => ElabSpec.pure _)
    (by simp [subtractNegX4Low30Elab, Nat.add_assoc])

-- This conversion is an explicit additional obligation, not an established lemma:
-- producer slice versus truncPow2, and full input word versus its shared integer.
def Low30Bridge (env : Environment K) (hle : 30 ≤ pow2W) (a : RnsVal) (va : ℤ) : Prop :=
  ∀ out, Low30Represents env a.p2 out →
    (wordVal env (truncPow2 hle out) : ℤ) ≡ va - (negX4Nat : ℤ)
      [ZMOD (modVal .pow2 30 : ℤ)]

-- Unelaborated draft: a full input representation supplies the conversion.
theorem low30Bridge_of_full (env : Environment K) (hle : 30 ≤ pow2W)
    {a : RnsVal} {va : ℤ} (ha : RnsRepresents env a va) :
    Low30Bridge env hle a va := by
  intro out hout
  have hdvd : (2 ^ 30 : ℤ) ∣ (2 ^ pow2W : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 2 hle
  have hfull : (wordVal env a.p2 : ℤ) ≡ va [ZMOD (2 ^ pow2W : ℤ)] := by
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using ha.1
  have hinput : (wordVal env a.p2 : ℤ) ≡ va [ZMOD (2 ^ 30 : ℤ)] :=
    Int.ModEq.of_dvd hdvd hfull
  change (wordVal env (sliceWord 0 30 out) : ℤ) ≡
    (wordVal env a.p2 : ℤ) - (negX4Nat : ℤ) [ZMOD (2 ^ 30 : ℤ)] at hout
  have hresult := hout.trans (hinput.sub_right (negX4Nat : ℤ))
  have hmod : (modVal .pow2 30 : ℤ) = (2 ^ 30 : ℤ) := by norm_num [modVal]
  rw [hmod]
  change (wordVal env (truncPow2 hle out) : ℤ) ≡
    va - (negX4Nat : ℤ) [ZMOD (2 ^ 30 : ℤ)]
  exact hresult

-- The producer judgment is a required hypothesis, not inferred from middle_sound.
theorem subtractNegX4Low30_sound (env : Environment K) (hle : 30 ≤ pow2W)
    {a : RnsVal} {va : ℤ}
    (hp_pos : ∀ w ∈ pairWs, 1 ≤ negX4Nat % (2 ^ w + 1))
    (hf_pos : ∀ w ∈ fermWs, 1 ≤ negX4Nat % (2 ^ w + 1))
    (ha : RnsRepresents env a va)
    (hp2 : soundJudge env (subtractLow30 a.p2) (Low30Represents env a.p2))
    (hbridge : Low30Bridge env hle a va) :
    soundJudge env (subtractNegX4Low30 a)
      (fun out => Left30Represents env hle out (va - (negX4Nat : ℤ))) :=
  soundJudge.bind hp2 fun p2 hp2out =>
  soundJudge.bind (pairSubConst_sound env pairWs_pos negX4Nat hp_pos ha.2.1) fun pairs hp =>
  soundJudge.bind (fermSubListConst_sound env fermWs_pos negX4Nat hf_pos ha.2.2) fun ferms hf =>
  soundJudge.pure _ ⟨hbridge p2 hp2out, hp, hf⟩

theorem subtractNegX4Low30_complete (env : ProverEnvironment K) (hle : 30 ≤ pow2W)
    {a : RnsVal} {va : ℤ}
    (hp_pos : ∀ w ∈ pairWs, 1 ≤ negX4Nat % (2 ^ w + 1))
    (hf_pos : ∀ w ∈ fermWs, 1 ≤ negX4Nat % (2 ^ w + 1))
    (ha : RnsRepresents env.toEnvironment a va)
    (hp2 : completeJudge env (subtractLow30 a.p2) (Low30Represents env.toEnvironment a.p2))
    (hbridge : Low30Bridge env.toEnvironment hle a va) :
    completeJudge env (subtractNegX4Low30 a)
      (fun out => Left30Represents env.toEnvironment hle out (va - (negX4Nat : ℤ))) :=
  completeJudge.bind hp2 fun p2 hp2out =>
  completeJudge.bind (pairSubConst_complete env pairWs_pos negX4Nat hp_pos ha.2.1) fun pairs hp =>
  completeJudge.bind (fermSubListConst_complete env fermWs_pos negX4Nat hf_pos ha.2.2) fun ferms hf =>
  completeJudge.pure _ ⟨hbridge p2 hp2out, hp, hf⟩

end Solution.BabyJubJubScalarMulFixedBaseGF2.FixedRnsLow30Draft
