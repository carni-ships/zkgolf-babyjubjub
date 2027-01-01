import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.CombinedWitness
import Solution.BabyJubJubScalarMulGF2.FusedKPrefix
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
namespace Solution.BabyJubJubScalarMulGF2.FusedSuffix
open Challenge.F2Bits Challenge.WitgenIR Witgen
open GF2Core GF2Arith GF2Witgen GF2WitgenRns WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def suffix (y k : List (U64Expr K) × List (U64Expr K)) (n : L8 K) : M K (VExpr K 510) := do
  let sum ← addP (y.1.take 8) (k.1.take 8) (uc 0)
  let biased ← addP sum (constDigits (5 * 2^254 - dblBiasK) 8) (uc 0)
  return pairBitsOut510 n.toList biased

def suffixValue (Y Q : ProverEnvironment K → List ℕ × List ℕ)
    (N : ProverEnvironment K → Limbs8) (env : ProverEnvironment K) : Vector K 510 :=
  let s := addc ((Y env).1.take 8) ((Q env).1.take 8) 0
  let b := addc s (ofNat (5 * 2^254 - dblBiasK) 8) 0
  pairBitsVec510 (lval (digitsOfLimbs (N env))) (lval b)

theorem computes_suffix (S : Array (Step K))
    (y k : List (U64Expr K) × List (U64Expr K)) (n : L8 K)
    (Y Q : ProverEnvironment K → List ℕ × List ℕ) (N : ProverEnvironment K → Limbs8)
    (hy : EvalsPair S y Y) (hk : EvalsPair S k Q)
    (hn : EvalsL8 S n N) (hb : ∀ e, (N e).Bounded) :
    ComputesV S (suffix y k n) (suffixValue Y Q N) := by
  unfold suffix suffixValue
  have hy8 := FusedSlopePrefix.evalsBig_take hy.1 8
  have hk8 := FusedSlopePrefix.evalsBig_take hk.1 8
  refine Computes.bind (computesBig_addP _ _ (uc 0) hy8 hk8
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S1 sum hS1 hsum => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hsum
    (evalsBig_constDigits (5 * 2^254 - dblBiasK) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S2 biased hS2 hbiased => ?_
  exact Computes.pure (evalsV_pairBitsOut510 (evalsBig_toList (hn.mono (hS1.trans hS2)) hb) hbiased)

/-! ## Combined fused slope + `slopeIR` output (`Word 254 × Word 257`) -/

def suffixSlope (y k : List (U64Expr K) × List (U64Expr K)) (n : L8 K)
    (helper : Word 255) : M K (VExpr K 511) := do
  let sum ← addP (y.1.take 8) (k.1.take 8) (uc 0)
  let biased ← addP sum (constDigits (5 * 2^254 - dblBiasK) 8) (uc 0)
  let oldD := biased.take 8
  let s ← addP oldD (constDigits (12 * 2^254) 9) (uc 0)
  let h2 ← subP s (CombinedWitness.digits (shlWord 1 helper)) (uc 0)
  return pairBitsOut511 n.toList h2.1

def suffixSlopeValue (Y Q : ProverEnvironment K → List ℕ × List ℕ)
    (N : ProverEnvironment K → Limbs8) (helper : Word 255) (env : ProverEnvironment K) : Vector K 511 :=
  let s := addc ((Y env).1.take 8) ((Q env).1.take 8) 0
  let b := addc s (ofNat (5 * 2^254 - dblBiasK) 8) 0
  let old := b.take 8
  let s2 := addc old (ofNat (12 * 2^254) 9) 0
  let h2 := ofNat (wordVal env.toEnvironment (shlWord 1 helper)) 8
  pairBitsVec511 (lval (digitsOfLimbs (N env))) (lval (subb s2 h2 0))

theorem computes_suffixSlope (S : Array (Step K))
    (y k : List (U64Expr K) × List (U64Expr K)) (n : L8 K) (helper : Word 255)
    (Y Q : ProverEnvironment K → List ℕ × List ℕ) (N : ProverEnvironment K → Limbs8)
    (hy : EvalsPair S y Y) (hk : EvalsPair S k Q)
    (hn : EvalsL8 S n N) (hb : ∀ e, (N e).Bounded) :
    ComputesV S (suffixSlope y k n helper) (suffixSlopeValue Y Q N helper) := by
  unfold suffixSlope suffixSlopeValue
  have hy8 := FusedSlopePrefix.evalsBig_take hy.1 8
  have hk8 := FusedSlopePrefix.evalsBig_take hk.1 8
  refine Computes.bind (computesBig_addP _ _ (uc 0) hy8 hk8
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S1 sum hS1 hsum => ?_
  refine Computes.bind (computesBig_addP _ _ (uc 0) hsum
    (evalsBig_constDigits (5 * 2^254 - dblBiasK) 8)
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S2 biased hS2 hbiased => ?_
  have hold := FusedSlopePrefix.evalsBig_take hbiased 8
  refine Computes.bind (computesBig_addP _ _ (uc 0) hold
    (evalsBig_constDigits (12 * 2^254) 9)
    (EvalsU.uc 0 (by norm_num)) (fun _ => WitgenNat.base_pos)) fun S3 s hS3 hs => ?_
  have hh : EvalsBig S3 (CombinedWitness.digits (shlWord 1 helper))
      (fun env => ofNat (wordVal env.toEnvironment (shlWord 1 helper)) 8) :=
    CombinedWitness.evalsBig_digits (shlWord 1 helper)
  refine Computes.bind (computesBigU_subP _ _ (uc 0) hs hh
    (EvalsU.uc 0 (by norm_num)) (fun _ => by norm_num)) fun S4 d hS4 hd => ?_
  exact Computes.pure (evalsV_pairBitsOut511
    (evalsBig_toList (hn.mono (hS1.trans (hS2.trans (hS3.trans hS4)))) hb) hd.1)
end Solution.BabyJubJubScalarMulGF2.FusedSuffix
