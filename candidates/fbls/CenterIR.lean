import Solution.BabyJubJubScalarMulFixedBaseBLS12381.RecodeIR
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve

/-! A small unsigned quotient suffices to center a representative of the
scalar around 2^253. Only the top six input bits affect the chosen quotient.
The seventh read keeps the witness expression total on the whole host field. -/
namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13
open Specs.BLS12381Fr
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve
open Witgen Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenNat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenBigNat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.IRLimbs

def quotient (k : Nat) := (k / 2^248 + 13) / 6

def center (k : Nat) := k + 7 * l_order - quotient k * l_order

theorem center_bounds (k : Nat) (hk : k < 2^254) :
    quotient k < 2^4 ∧
    center k + quotient k * l_order = k + 7 * l_order ∧
    2^253 - 2^250 ≤ center k ∧ center k < 2^253 + 2^250 := by
  unfold center quotient l_order
  omega

def quotientExpr (x : Wire) : FExpr Host :=
  let top := bitsToDigit (fun i => .ite (.bit (.expr x) i) (uc 1) (uc 0)) 248 7
  .ofU64 (.div (.add top (uc 13)) (uc 6))

theorem quotientExpr_eval (x : Wire) :
    EvalsF #[] (quotientExpr x) (fun env => (quotient (x.eval env.toEnvironment).val : Host)) := by
  have h := evalsU_bitsToDigit (S := #[])
    (f := fun i => .ite (.bit (.expr x) i) (uc 1) (uc 0))
    (g := fun env i => (x.eval env.toEnvironment).val / 2 ^ i % 2)
    (fun j => EvalsU.bit x j) (fun env j => Nat.mod_lt _ (by decide)) 7 248 (by decide)
  have hu := h.congr (val' := fun env => (x.eval env.toEnvironment).val / 2 ^ 248) (fun env => by
    rw [bitWindow_bits, Nat.mod_eq_of_lt]
    have hx : (x.eval env.toEnvironment).val < 2^255 := lt_trans (ZMod.val_lt _) (by decide)
    omega)
  have ha := hu.add (EvalsU.uc 13 (by decide)) (fun env => by
    have hx : (x.eval env.toEnvironment).val < 2^255 := lt_trans (ZMod.val_lt _) (by decide)
    omega)
  exact EvalsF.ofU64 (ha.div (EvalsU.uc 6 (by decide)))

def quotientProgram (x : Wire) : M Host (VExpr Host 1) := Pure.pure (.lit #v[quotientExpr x])

def quotientValue (x : Wire) (env : ProverEnvironment Host) : Vector Host 1 :=
  #v[(quotient (x.eval env.toEnvironment).val : Host)]

theorem computesV_quotientProgram (x : Wire) : ComputesV #[] (quotientProgram x) (quotientValue x) := by
  refine Computes.pure (EvalsV.lit fun i hi => ?_)
  have hi0 : i = 0 := by omega
  subst hi0
  exact quotientExpr_eval x

def quotientIR (x : Wire) : Witgen.WitgenIR Host 1 := .ir [] (.lit #v[quotientExpr x])

theorem quotientIR_eq (x : Wire) : quotientIR x = (quotientProgram x).toIR := by
  rw [IRLimbs.toIR_eq]; rfl

theorem isIR_quotientIR (x : Wire) : Challenge.WitgenIR.IsIR (quotientIR x) := trivial

theorem quotientIR_eval (x : Wire) (env : ProverEnvironment Host) :
    (quotientIR x).eval env = quotientValue x env :=
  eval_ir_of_eq_toIR (quotientIR_eq x) (computesV_quotientProgram x) env

attribute [irreducible] quotientProgram quotientIR
end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13
