import Challenge.Utils.WitgenIR
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Host
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenLimbs
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.RecodeNat

/-! Generate one recoded 254-bit scalar in the prover. The circuit below
checks the inverse independently from the unconstrained witness. -/
namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13

open Specs.BLS12381Fr
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Witgen Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenNat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenBigNat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.IRLimbs

theorem recDigit_cast (k off n : Nat) :
    (2 ^ n + (-1 : Host) + -1 * ((k / 2 ^ off % 2 ^ n : Nat) : Host)) +
      ((k / 2 ^ (off + n) % 2 ^ 1 : Nat) : Host) *
        (2 * ((k / 2 ^ off % 2 ^ n : Nat) : Host) + 1) =
      (recDigit k off n : Host) := by
  have hbit : k / 2 ^ (off + n) % 2 ^ 1 = if k.testBit (off + n) then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_one]
    split <;> simp_all only [decide_eq_true_eq, not_false_eq_true] <;> omega
  have hlow : k / 2 ^ off % 2 ^ n + 1 ≤ 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [hbit]
  unfold recDigit
  dsimp only
  split
  · push_cast; ring
  · rw [Nat.cast_sub hlow]; push_cast; ring

def sliceExpr (x : Wire) (off n : Nat) : FExpr Host :=
  limbF (readBitsAt x 0 256) off n

theorem sliceExpr_eval (x : Wire) (off n : Nat) :
    EvalsF #[] (sliceExpr x off n)
      (fun env => (((x.eval env.toEnvironment).val / 2 ^ off % 2 ^ n : Nat) : Host)) := by
  refine (evalsF_limbF (evalsBig_readBitsAt_F x 0 256) off n).congr fun env => ?_
  have hx : (x.eval env.toEnvironment).val < 2 ^ 256 := lt_trans (ZMod.val_lt _) (by decide)
  have hb : (x.eval env.toEnvironment).val < base ^ numChunks (0 + 256) := by
    rw [base_pow]; exact hx
  rw [pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hx, lval_ofNat_of_lt hb]

def digitExpr (x : Wire) (off n : Nat) : FExpr Host :=
  let low := sliceExpr x off n
  .add (.add (.const (2 ^ n + -1)) (.mul (.const (-1)) low))
       (.mul (sliceExpr x (off + n) 1) (.add (.mul (.const 2) low) (.const 1)))

theorem digitExpr_eval (x : Wire) (off n : Nat) :
    EvalsF #[] (digitExpr x off n)
      (fun env => (recDigit (x.eval env.toEnvironment).val off n : Host)) := by
  have hl := sliceExpr_eval x off n
  have hs := sliceExpr_eval x (off + n) 1
  exact ((EvalsF.add (EvalsF.const (2 ^ n + -1)) (EvalsF.mul (EvalsF.const (-1)) hl)).add
    (hs.mul (((EvalsF.const 2).mul hl).add (EvalsF.const 1)))).congr fun _ => recDigit_cast _ _ _

def packedExpr (x : Wire) : Nat → FExpr Host
  | 0 => sliceExpr x 0 11
  | m + 1 => .add (.mul (.const (2 ^ winOff m)) (digitExpr x (winOff m) (winWid m - 1))) (packedExpr x m)

theorem packedExpr_eval (x : Wire) (m : Nat) :
    EvalsF #[] (packedExpr x m) (fun env => (recPacked (x.eval env.toEnvironment).val m : Host)) := by
  induction m with
  | zero => exact (sliceExpr_eval x 0 11).congr fun env => by simp [recPacked]
  | succ m ih =>
    refine (((EvalsF.const (2 ^ winOff m)).mul
      (digitExpr_eval x (winOff m) (winWid m - 1))).add ih).congr fun env => ?_
    rw [recPacked]; push_cast; rfl

def recProgram (x : Wire) : M Host (VExpr Host 1) := Pure.pure (.lit #v[packedExpr x 20])

def recValue (x : Wire) (env : ProverEnvironment Host) : Vector Host 1 :=
  #v[(recode (x.eval env.toEnvironment).val : Host)]

theorem computesV_recProgram (x : Wire) : ComputesV #[] (recProgram x) (recValue x) := by
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hi0 : i = 0 := by omega
  subst hi0
  exact packedExpr_eval x 20

def recIR (x : Wire) : Witgen.WitgenIR Host 1 := .ir [] (.lit #v[packedExpr x 20])

theorem recIR_eq (x : Wire) : recIR x = (recProgram x).toIR := by
  rw [IRLimbs.toIR_eq]; rfl

theorem isIR_recIR (x : Wire) : Challenge.WitgenIR.IsIR (recIR x) := trivial

theorem recIR_eval (x : Wire) (env : ProverEnvironment Host) :
    (recIR x).eval env = recValue x env :=
  eval_ir_of_eq_toIR (recIR_eq x) (computesV_recProgram x) env

attribute [irreducible] recProgram recIR
end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13
