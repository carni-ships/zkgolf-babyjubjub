import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.NineRowOffset

namespace Solution.BabyJubJubScalarMulGF2.NineRow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec GF2WitgenRns
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def receiver (a b p d k : RnsVal) : Circuit K Unit :=
  rnsAssertQuadLinZeroP2 (pw := 31) (by decide) (by simp [pow2W]) (.mul a b) [p] [d] k q ((dblBiasQ : ℤ) + (offset : ℤ))

def receiverCost : Count := rnsAssertQuadLinZeroP2Cost 31 .mul 1 1 q ((dblBiasQ : ℤ) + (offset : ℤ))
def receiverElab : ℕ := rnsAssertQuadLinZeroP2Elab 31 .mul 1 1 q ((dblBiasQ : ℤ) + (offset : ℤ))

theorem receiver_cost (a b p d k : RnsVal) : CostIs (receiver a b p d k) receiverCost := by
  simpa [receiver, receiverCost, RnsQuad.kind] using rnsAssertQuadLinZeroP2_cost (pw := 31) (by decide) (by simp [pow2W]) (.mul a b) [p] [d] k q ((dblBiasQ : ℤ) + (offset : ℤ))

theorem receiver_elab (a b p d k : RnsVal) : ElabSpec (receiver a b p d k) receiverElab := by
  simpa [receiver, receiverElab, RnsQuad.kind] using rnsAssertQuadLinZeroP2_elab (pw := 31) (by decide) (by simp [pow2W]) (.mul a b) [p] [d] k q ((dblBiasQ : ℤ) + (offset : ℤ))

theorem receiver_checked {aff : Prop} (a b p d k : RnsVal)
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b) (hp : aff → RnsAffine p)
    (hd : aff → RnsAffine d) (hk : aff → RnsAffine k) :
    Checked aff (receiver a b p d k) (fun _ => True) := by
  exact rnsAssertQuadLinZeroP2_checked (pw := 31) (by decide) (by simp [pow2W]) (.mul a b) [p] [d] k q _
    (fun h => ⟨ha h, hb h⟩)
    (fun h x hx => by simp only [List.mem_singleton] at hx; subst x; exact hp h)
    (fun h x hx => by simp only [List.mem_singleton] at hx; subst x; exact hd h) hk

theorem receiver_safe {n : ℕ} (a b p d k : RnsVal)
    (ha : RnsReads n a) (hb : RnsReads n b) (hp : RnsReads n p)
    (hd : RnsReads n d) (hk : RnsReads n k) :
    Safe n (receiver a b p d k) (fun _ _ => True) := by
  exact rnsAssertQuadLinZeroP2_safe (pw := 31) (by decide) (by simp [pow2W]) (.mul a b) [p] [d] k q _
    ⟨ha, hb⟩ (fun x hx => by simp only [List.mem_singleton] at hx; subst x; exact hp)
    (fun x hx => by simp only [List.mem_singleton] at hx; subst x; exact hd) hk

theorem receiver_sound (env : Environment K) (a b p d k : RnsVal) (va vb vp vd vk : ℤ)
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb) (hp : RnsRepresents env p vp)
    (hd : RnsRepresents env d (vd + (offset : ℤ))) (hk : RnsRepresents env k vk)
    (habs : 2 * |va * vb + vp - vd - (q : ℤ) * vk + (dblBiasQ : ℤ)| < (rnsLimitTrunc 31 : ℤ)) :
    soundJudge env (receiver a b p d k) (fun _ => va * vb + vp - vd - (q : ℤ) * vk + (dblBiasQ : ℤ) = 0) := by
  have h : va * vb + [vp].sum - [vd + (offset : ℤ)].sum - (q : ℤ) * vk + ((dblBiasQ : ℤ) + (offset : ℤ)) =
      va * vb + vp - vd - (q : ℤ) * vk + (dblBiasQ : ℤ) := by simp; ring
  apply soundJudge.weaken (rnsAssertQuadLinZeroP2_sound env (pw := 31) (by decide) (by simp [pow2W]) (.mul a b) [p] [d] k q _ (va * vb) vk [vp] [vd + (offset : ℤ)]
    ⟨va, vb, ha, hb, rfl⟩ (.cons hp .nil) (.cons hd .nil) hk (by rw [h]; exact habs))
  intro _ hz
  rw [h] at hz
  exact hz

theorem receiver_complete (env : ProverEnvironment K) (a b p d k : RnsVal) (va vb vp vd vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb) (hp : RnsRepresents env.toEnvironment p vp)
    (hd : RnsRepresents env.toEnvironment d (vd + (offset : ℤ))) (hk : RnsRepresents env.toEnvironment k vk)
    (hz : va * vb + vp - vd - (q : ℤ) * vk + (dblBiasQ : ℤ) = 0) :
    completeJudge env (receiver a b p d k) (fun _ => True) := by
  apply rnsAssertQuadLinZeroP2_complete env (pw := 31) (by decide) (by simp [pow2W]) (.mul a b) [p] [d] k q _ (va * vb) vk [vp] [vd + (offset : ℤ)]
    ⟨va, vb, ha, hb, rfl⟩ (.cons hp .nil) (.cons hd .nil) hk
  simp only [List.sum_cons, List.sum_nil, add_zero]
  linarith


end Solution.BabyJubJubScalarMulGF2.NineRow
