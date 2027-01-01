import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FusedPrefix
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring


section

namespace Solution.BabyJubJubScalarMulGF2.FusedKPrefix
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Witgen GF2WitgenRns WeierWitgen WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def kqr (xp xd yp : Word 254) (yd : List (U64Expr K)) (n : L8 K) : M K (List (U64Expr K) × List (U64Expr K)) := do
  let nxP ← mulP n.toList (wordDigits xp)
  let kl0 ← addP (nxP.take 16) yd (uc 0)
  let kl ← addP kl0 (constDigits dblBiasQ 16) (uc 0)
  let nxD ← mulP n.toList (wordDigits xd)
  let kr ← addP (nxD.take 16) (padDigits (wordDigits yp) 8) (uc 0)
  let diff ← subP kl kr (uc 0)
  divmodP qDigits diff.1 16 9 512

def kValue (xp xd yp : Word 254) (Y : ProverEnvironment K → List ℕ)
    (N : ProverEnvironment K → Limbs8) (env : ProverEnvironment K) : List ℕ × List ℕ :=
  let xP := ofNat (wordVal env.toEnvironment xp) 8
  let xD := ofNat (wordVal env.toEnvironment xd) 8
  let yP := ofNat (wordVal env.toEnvironment yp) 8
  let nd := digitsOfLimbs (N env)
  let kl := addc (addc ((WitgenNat.mul nd xP).take 16) (Y env) 0) (ofNat dblBiasQ 16) 0
  let kr := addc ((WitgenNat.mul nd xD).take 16) (padNat yP 8) 0
  divmod (ofNat q 8) (subb kl kr 0) 16 9 512

open FusedSlopePrefix

theorem computes_kqr (S : Array (Step K)) (xp xd yp : Word 254)
    (yd : List (U64Expr K)) (Y : ProverEnvironment K → List ℕ)
    (n : L8 K) (N : ProverEnvironment K → Limbs8)
    (hy : EvalsBig S yd Y) (hn : EvalsL8 S n N) (hb : ∀ env, (N env).Bounded) :
    ComputesPair S (kqr xp xd yp yd n) (kValue xp xd yp Y N) := by
  unfold kqr kValue
  have hxp := evalsBig_wordDigits (S := S) xp
  have hxd := evalsBig_wordDigits (S := S) xd
  have hyp := evalsBig_wordDigits (S := S) yp
  have hnD := evalsBig_toList hn hb
  refine Computes.bind (computesBig_mulP _ _ hnD hxp) fun S1 nxp hS1 hnxp => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_take hnxp 16) (hy.mono hS1)
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S2 kl0 hS2 hkl0 => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hkl0 (evalsBig_constDigits dblBiasQ 16)
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S3 kl hS3 hkl => ?_
  have hS13 := hS1.trans (hS2.trans hS3)
  refine Computes.bind (computesBig_mulP _ _ (hnD.mono hS13) (hxd.mono hS13)) fun S4 nxd hS4 hnxd => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) (evalsBig_take hnxd 16)
    (evalsBig_padDigits (hyp.mono (hS13.trans hS4)) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S5 kr hS5 hkr => ?_
  refine Computes.bind (computesBigU_subP _ _ (uc 0) (hkl.mono (hS4.trans hS5)) hkr
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S6 diff hS6 hdiff => ?_
  exact computesPair_divmodP qDigits diff.1 16 9 512 (evalsBig_constDigits q 8) hdiff.1
end Solution.BabyJubJubScalarMulGF2.FusedKPrefix

end

section

namespace Solution.BabyJubJubScalarMulGF2.FusedBind
open Challenge.F2Bits Challenge.WitgenIR Witgen
open GF2Core GF2Witgen GF2WitgenRns WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def stages (m xp xd yp : Word 254) := do
  let y ← FusedPrefix.y3 m xp xd yp
  let n ← FusedSlopePrefix.slope xp xd yp (y.2.take 8)
  let k ← FusedKPrefix.kqr xp xd yp (y.2.take 8) n
  return (y, n, k)

def prefixValue (m xp xd yp : Word 254) (env : ProverEnvironment K) :=
  let y := FusedPrefix.y3Value m xp xd yp env
  let Y := fun e => (FusedPrefix.y3Value m xp xd yp e).2.take 8
  let N := FusedSlopePrefix.slopeValue xp xd yp Y
  (y, N env, FusedKPrefix.kValue xp xd yp Y N env)

def PrefixEvals (S : Array (Step K))
    (v : (List (U64Expr K) × List (U64Expr K)) × L8 K × (List (U64Expr K) × List (U64Expr K)))
    (V : ProverEnvironment K → (List ℕ × List ℕ) × Limbs8 × (List ℕ × List ℕ)) : Prop :=
  EvalsBig S v.1.1 (fun e => (V e).1.1) ∧
  EvalsBig S v.1.2 (fun e => (V e).1.2) ∧
  EvalsL8 S v.2.1 (fun e => (V e).2.1) ∧
  (∀ e, ((V e).2.1).Bounded) ∧
  EvalsBig S v.2.2.1 (fun e => (V e).2.2.1) ∧
  EvalsBig S v.2.2.2 (fun e => (V e).2.2.2)

private def dummyEnv : ProverEnvironment K :=
  ProverEnvironment.mk ⟨fun _ => 0, fun _ _ => #[]⟩ (ProverHint.empty K)

theorem computes_prefix (S : Array (Step K)) (m xp xd yp : Word 254)
    (hlen : ∀ env, ((FusedPrefix.y3Value m xp xd yp env).2.take 8).length = 8) :
    Computes PrefixEvals S (stages m xp xd yp) (prefixValue m xp xd yp) := by
  unfold stages
  refine Computes.bind (FusedPrefix.computes_y3 S m xp xd yp) fun S1 y hS1 hy => ?_
  have hy8 := FusedSlopePrefix.evalsBig_take hy.2 8
  have hylen : (y.2.take 8).length = 8 := by
    rw [← hy8.length_eq dummyEnv]; exact hlen dummyEnv
  refine Computes.bind (FusedSlopePrefix.computes_slope S1 xp xd yp _ _ hy8 hylen)
    fun S2 n hS2 hn => ?_
  refine Computes.bind (FusedKPrefix.computes_kqr S2 xp xd yp _ _ n _
    (hy8.mono hS2) hn.1 hn.2) fun S3 k hS3 hk => ?_
  apply Computes.pure
  exact ⟨hy.1.mono (hS2.trans hS3), hy.2.mono (hS2.trans hS3),
    hn.1.mono hS3, hn.2, hk.1, hk.2⟩
end Solution.BabyJubJubScalarMulGF2.FusedBind

end
