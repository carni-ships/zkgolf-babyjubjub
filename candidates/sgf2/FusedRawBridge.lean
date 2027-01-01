import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FusedWholeCircuit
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

namespace Solution.BabyJubJubScalarMulGF2.FusedRawBridge
open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q)
open GF2Core GF2Witgen GF2WitgenRns WeierWitgen WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] WitgenNat.divmod

theorem slope_raw (m xp xd yp : Word 254) (env : ProverEnvironment K) :
    lval (digitsOfLimbs (FusedSlopePrefix.slopeValue xp xd yp
      (fun e => (FusedPrefix.y3Value m xp xd yp e).2.take 8) env)) =
    (weierAddLamRaw (wordVal env.toEnvironment xd)
      (montY3SubRaw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
        (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).1
      (wordVal env.toEnvironment xp) (wordVal env.toEnvironment yp) 0 0).1 := by
  simp only [FusedSlopePrefix.slopeValue, weierAddLamRaw, ↓reduceIte, FusedDigits.y3_digits]

theorem k_raw (m xp xd yp : Word 254) (env : ProverEnvironment K) :
    lval (FusedKPrefix.kValue xp xd yp
      (fun e => (FusedPrefix.y3Value m xp xd yp e).2.take 8)
      (FusedSlopePrefix.slopeValue xp xd yp
        (fun e => (FusedPrefix.y3Value m xp xd yp e).2.take 8)) env).1 =
    (weierAddLamRaw (wordVal env.toEnvironment xd)
      (montY3SubRaw (wordVal env.toEnvironment m) (wordVal env.toEnvironment xp)
        (wordVal env.toEnvironment xd) (wordVal env.toEnvironment yp)).1
      (wordVal env.toEnvironment xp) (wordVal env.toEnvironment yp) 0 0).2 := by
  simp only [FusedKPrefix.kValue, FusedSlopePrefix.slopeValue, weierAddLamRaw, ↓reduceIte,
    FusedDigits.y3_digits]
end Solution.BabyJubJubScalarMulGF2.FusedRawBridge

end

section

namespace Solution.BabyJubJubScalarMulGF2.FusedSum
open Challenge.F2Bits Challenge.WitgenIR Witgen
open GF2Core GF2Witgen GF2WitgenRns WeierWitgen WitgenNat WitgenBigNat MontIR MontFermat
open Montgomery.Native64x8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
attribute [local irreducible] WitgenNat.divmod

theorem low_lval (xs : List ℕ) (hb : Bounded xs) (hl : 8 ≤ xs.length) :
    lval (xs.take 8) = lval xs % 2^256 := by
  rw [← FusedDigits.ofNat_lval_take xs hb 8 hl, lval_ofNat]
  norm_num [base, W]

theorem sum_mod (ys ks : List ℕ) (bias : ℕ)
    (hy : Bounded ys) (hk : Bounded ks) (hyl : 8 ≤ ys.length) (hkl : 8 ≤ ks.length) :
    lval (addc (addc (ys.take 8) (ks.take 8) 0) (ofNat bias 8) 0) % 2^256 =
      (lval ys + lval ks + bias) % 2^256 := by
  simp only [lval_addc, Nat.add_zero, low_lval ys hy hyl, low_lval ks hk hkl, lval_ofNat]
  have hb : base ^ 8 = 2^256 := by norm_num [base, W]
  rw [hb]
  simp only [Nat.add_mod, Nat.mod_mod]
end Solution.BabyJubJubScalarMulGF2.FusedSum

end
