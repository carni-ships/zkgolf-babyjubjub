import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.QuotientRowsSemantics
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.TangentSkipRep
import Solution.BabyJubJubScalarMulGF2.TangentSquareSkip
import Solution.BabyJubJubScalarMulGF2.TangentSquareWindowNZ
import Solution.BabyJubJubScalarMulGF2.WindowBridge
import Solution.BabyJubJubScalarMulGF2.WindowZero


section



namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

theorem quotientColumn_append_zero_wireSum (env : Environment K) (bits : List Wire)
    (h d k : ℕ) (positive : Bool) :
    wireSum env (quotientColumn (bits ++ [(0 : Wire)]) h d k positive) =
      wireSum env (quotientColumn bits h d k positive) := by
  rw [quotientColumn_value, quotientColumn_value]
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  have hget : (bits ++ [(0 : Wire)]).getD bits.length 0 = (0 : Wire) := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have hlast : ((certDigits h d).map fun (j,s) =>
      if bits.length + j = h + k ∧ ((s > 0) == positive) then
        ((bits ++ [(0 : Wire)]).getD bits.length 0).eval env |>.val else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨⟨j,s⟩, hjs, rfl⟩
    rw [hget]
    split_ifs <;> simp [Expression.eval]
  rw [hlast, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hgetlt : (bits ++ [(0 : Wire)]).getD i 0 = bits.getD i 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi']
    simp [List.getElem_append_left, hi']
  rw [hgetlt]

theorem quotientBuckets_append_zero_bucketValue (env : Environment K) (bits : List Wire)
    (h d width : ℕ) (positive : Bool) :
    bucketValue env (quotientBuckets (bits ++ [(0 : Wire)]) h d width positive) =
      bucketValue env (quotientBuckets bits h d width positive) := by
  rw [quotientBuckets_diagonal, quotientBuckets_diagonal]
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  have hget : (bits ++ [(0 : Wire)]).getD bits.length 0 = (0 : Wire) := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  have hlast : ((certDigits h d).map fun (j,s) =>
      if h ≤ bits.length + j ∧ bits.length + j < h + width ∧ ((s > 0) == positive) then
        2^(bits.length + j - h) * (((bits ++ [(0 : Wire)]).getD bits.length 0).eval env).val else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨⟨j,s⟩, hjs, rfl⟩
    rw [hget]
    split_ifs <;> simp [Expression.eval]
  rw [hlast, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hgetlt : (bits ++ [(0 : Wire)]).getD i 0 = bits.getD i 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi']
    simp [List.getElem_append_left, hi']
  rw [hgetlt]

theorem quotientBuckets_append_two_zeros_bucketValue (env : Environment K) (bits : List Wire)
    (h d width : ℕ) (positive : Bool) :
    bucketValue env (quotientBuckets (bits ++ [(0 : Wire), (0 : Wire)]) h d width positive) =
      bucketValue env (quotientBuckets bits h d width positive) := by
  rw [show bits ++ [(0 : Wire), (0 : Wire)] = (bits ++ [(0 : Wire)]) ++ [(0 : Wire)] by
    simp [List.append_assoc]]
  rw [quotientBuckets_append_zero_bucketValue, quotientBuckets_append_zero_bucketValue]

theorem quotientBuckets_append_two_zeros_weight (bits : List Wire) (hlen : bits.length = 33) :
    bucketWeight (quotientBuckets (bits ++ [(0 : Wire), (0 : Wire)]) 33 1 42 true) =
      bucketWeight (quotientBuckets bits 33 1 42 true) + 25977916512 := by
  have h1 : bucketWeight (quotientBuckets (bits ++ [(0 : Wire), (0 : Wire)]) 33 1 42 true) =
      bucketWeight (quotientBuckets (List.replicate 35 (0 : Wire)) 33 1 42 true) := by
    apply bucketWeight_shapes
    apply quotientBuckets_shape
    simp [hlen]
  have h2 : bucketWeight (quotientBuckets bits 33 1 42 true) =
      bucketWeight (quotientBuckets (List.replicate 33 (0 : Wire)) 33 1 42 true) := by
    apply bucketWeight_shapes
    apply quotientBuckets_shape
    simp [hlen]
  rw [h1, h2]; decide

theorem squareK33_bucketValue_eq_old (env : Environment K) (x : Word 33) (k : Word 33) :
    bucketValue env (signedWindowBuckets
        (squareWindowPositive x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
        (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
        squareBiasNZBuckets)
      = bucketValue env (signedWindowBuckets
        (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42)
        squareBiasK33Buckets) := by
  let k35 := k.toList ++ [(0 : Wire), (0 : Wire)]
  have hpos : bucketValue env (squareWindowPositive x.toList k35 33 42) =
      bucketValue env (squareWindowPositive x.toList k.toList 33 42) := by
    unfold squareWindowPositive
    rw [bucketValue_merge, bucketValue_merge, quotientBuckets_append_two_zeros_bucketValue]
  have hneg : bucketValue env (squareWindowNegative x.toList k35 33 42) =
      bucketValue env (squareWindowNegative x.toList k.toList 33 42) := by
    unfold squareWindowNegative
    rw [bucketValue_merge, bucketValue_merge, quotientBuckets_append_two_zeros_bucketValue]
  have hneg_old_len : k35.length = 35 := by simp [k35]
  have hw : bucketWeight (squareWindowNegative x.toList k35 33 42) =
      bucketWeight (squareWindowNegative x.toList k.toList 33 42) + 25977916512 := by
    unfold squareWindowNegative
    rw [bucketWeight_merge, bucketWeight_merge]
    have hwq := quotientBuckets_append_two_zeros_weight k.toList (by simp)
    rw [hwq]; ring
  have hcomp : bucketValue env (complementBuckets (squareWindowNegative x.toList k35 33 42)) =
      bucketValue env (complementBuckets (squareWindowNegative x.toList k.toList 33 42)) + 25977916512 := by
    have h1 := bucketValue_complement env (squareWindowNegative x.toList k35 33 42)
    have h2 := bucketValue_complement env (squareWindowNegative x.toList k.toList 33 42)
    have hsum : bucketValue env (complementBuckets (squareWindowNegative x.toList k35 33 42)) +
        bucketValue env (squareWindowNegative x.toList k.toList 33 42) =
        (bucketValue env (complementBuckets (squareWindowNegative x.toList k.toList 33 42)) +
          25977916512) + bucketValue env (squareWindowNegative x.toList k.toList 33 42) := by
      calc bucketValue env (complementBuckets (squareWindowNegative x.toList k35 33 42)) +
            bucketValue env (squareWindowNegative x.toList k.toList 33 42)
          = (bucketValue env (complementBuckets (squareWindowNegative x.toList k35 33 42)) +
              bucketValue env (squareWindowNegative x.toList k35 33 42)) := by rw [hneg]
        _ = bucketWeight (squareWindowNegative x.toList k35 33 42) := h1
        _ = bucketWeight (squareWindowNegative x.toList k.toList 33 42) + 25977916512 := hw
        _ = (bucketValue env (complementBuckets (squareWindowNegative x.toList k.toList 33 42)) +
              bucketValue env (squareWindowNegative x.toList k.toList 33 42)) + 25977916512 := by rw [h2]
        _ = (bucketValue env (complementBuckets (squareWindowNegative x.toList k.toList 33 42)) +
              25977916512) + bucketValue env (squareWindowNegative x.toList k.toList 33 42) := by ring
    exact Nat.add_right_cancel hsum
  have hbias := squareBiasK33_bucketValue_nat env
  unfold signedWindowBuckets
  rw [bucketValue_merge, bucketValue_merge, bucketValue_merge, bucketValue_merge]
  rw [hpos, hcomp, hbias]
  ring

def squareKHigh33 (x : Word 254) : Word 33 :=
  Solution.BabyJubJubScalarMulGF2.GF2RnsOps.sliceWord 221 33 x

theorem squareKHigh_zext (kw : Word 254) :
    squareKHigh (zextWord kw 1) = squareKHigh33 kw ++ zeroWord 2 := by
  ext i hi
  unfold squareKHigh squareKHigh33 Solution.BabyJubJubScalarMulGF2.GF2RnsOps.sliceWord
  by_cases h : i < 33
  · have h1 : 221 + i < 255 := by omega
    have h2 : 221 + i < 254 := by omega
    rw [Vector.getElem_append_left h]
    simp only [Vector.getElem_ofFn]
    rw [dif_pos h1, dif_pos h2]
    have hleft : (zextWord kw 1)[221 + i]'h1 = kw[221 + i]'h2 := by
      simp [zextWord, Vector.getElem_append_left h2]
    exact hleft
  · have hi35 : i < 35 := hi
    have hle : 33 ≤ i := by omega
    rw [Vector.getElem_append_right hi hle]
    have h34 : i = 33 ∨ i = 34 := by omega
    rcases h34 with rfl | rfl
    · simp only [Vector.getElem_ofFn]
      have h1 : 221 + 33 < 255 := by norm_num
      rw [dif_pos h1]
      have hleft : (zextWord kw 1)[221 + 33]'h1 = (0 : Wire) := by
        rw [zextWord, Vector.getElem_append_right (by norm_num) (by norm_num)]
        simp [zeroWord]
      rw [hleft]
      simp [zeroWord]
    · simp only [Vector.getElem_ofFn]
      have h1 : ¬ 221 + 34 < 255 := by norm_num
      rw [dif_neg h1]
      simp [zeroWord]

theorem squareKHigh_zext_toList (kw : Word 254) :
    (squareKHigh (zextWord kw 1)).toList =
      (squareKHigh33 kw).toList ++ [(0 : Wire), (0 : Wire)] := by
  rw [squareKHigh_zext, Vector.toList_append]
  simp [zeroWord, Vector.toList_ofFn]

theorem wordVal_squareKHigh_zext (env : Environment K) (kw : Word 254) :
    wordVal env (squareKHigh (zextWord kw 1)) = wordVal env (squareKHigh33 kw) := by
  rw [squareKHigh_zext, wordVal_append, wordVal_zeroWord, Nat.mul_zero, Nat.add_zero]

end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

private theorem squareBiasNZ_bucketValue_pub (env : Environment K) :
    bucketValue env squareBiasNZBuckets =
      bucketValue env (wordBuckets squarePublicBias.toList 0 42) := by
  simpa [squarePublicBias] using squareBiasNZ_bucketValue env

private theorem khi_toList (k : Word 33) :
    (k ++ zeroWord 2).toList = k.toList ++ [(0 : Wire), (0 : Wire)] := by
  rw [Vector.toList_append]
  simp [zeroWord, Vector.toList_ofFn]

theorem squareWindowNZ1K33_sound_old (env : Environment K) (x k : Word 33) :
    soundJudge env (squareWindowNZ1K33 x.toList k.toList 33) (fun out =>
      bucketValue env (signedWindowBuckets
        (squareWindowPositive x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
        (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
        squareBiasNZBuckets) =
        lowValue env out.1 + 2^42 * wireSum env out.2 ∧
      out.1.length = 5 ∧ out.2 = [(1 : Wire)]) := by
  refine soundJudge.weaken (squareWindowNZ1K33_sound env x k) fun out hs => ?_
  refine ⟨?_, hs.2.1, hs.2.2⟩
  rw [squareK33_bucketValue_eq_old env x k]
  exact hs.1

theorem squareWindowNZ1K33_interval_wrapped (env : Environment K)
    (x : Word 33) (k : Word 33) (j a wrap : ℤ)
    (hlen : (signedWindowBuckets
      (squareWindowPositive x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      squareBiasNZBuckets).length = 42)
    (hvalue : j-a = (bucketValue env (squareWindowPositive x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) : ℤ) -
      bucketValue env (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) +
      bucketValue env squareBiasNZBuckets +
      bucketWeight (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) - (2:ℤ)^42 * wrap)
    (hjlo : -(2^41 : ℤ) < j) (hjhi : j < (2^41 : ℤ))
    (halo : -256 ≤ a) (hahi : a ≤ 0) :
    soundJudge env (squareWindowNZ1K33 x.toList k.toList 33) (fun _ =>
      a ≤ j ∧ j < a + (2 : ℤ)^5) := by
  refine soundJudge.weaken (squareWindowNZ1K33_sound_old env x k) fun out hs => ?_
  have hout : out.1.length = 5 := hs.2.1
  have hsum1 : wireSum env out.2 = 1 := by rw [hs.2.2, wireSum_oneWire]
  have hl := lowValue_lt env out.1
  rw [hout] at hl
  have hli : (lowValue env out.1 : ℤ) < (2 : ℤ)^5 := by exact_mod_cast hl
  have hli0 : (0 : ℤ) ≤ lowValue env out.1 := by exact_mod_cast Nat.zero_le (lowValue env out.1)
  have hb := hs.1
  have heq := signedWindowBuckets_squareNZ_eq env
    (squareWindowPositive x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
    (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
  have hcong : j-a = (lowValue env out.1 : ℤ) + (2:ℤ)^42 * ((wireSum env out.2 : ℤ) - wrap) := by
    have hcast : ((bucketValue env (signedWindowBuckets
        (squareWindowPositive x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
        (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
        squareBiasNZBuckets) : ℤ)) =
        (lowValue env out.1 : ℤ) + (2:ℤ)^42 * (wireSum env out.2 : ℤ) := by
      rw [hb]
      push_cast
      ring
    linarith
  have hsmall : (lowValue env out.1 : ℤ) < (2:ℤ)^42 := by norm_num; linarith
  have hmod : (j-a) % (2:ℤ)^42 = lowValue env out.1 := by
    rw [hcong]
    simp only [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hli0 hsmall
  apply signed_42bit_window j a ((2:ℤ)^5) hjlo hjhi halo hahi (by norm_num) (by norm_num)
  rw [hmod]
  exact hli

theorem squareWindowNZ1K33_wrapped_implies_zero (env : Environment K)
    (x : Word 33) (k : Word 33)
    (j a wrap e L d D α β : ℤ)
    (hlen : (signedWindowBuckets
      (squareWindowPositive x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      squareBiasNZBuckets).length = 42)
    (hvalue : j-a = (bucketValue env (squareWindowPositive x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) : ℤ) -
      bucketValue env (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) +
      bucketValue env squareBiasNZBuckets +
      bucketWeight (squareWindowNegative x.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) - (2:ℤ)^42 * wrap)
    (hjlo : -(2^41 : ℤ) < j) (hjhi : j < (2^41 : ℤ))
    (halo : -256 ≤ a) (hahi : a ≤ 0)
    (hL : 0 < L) (hD : 0 < D) (hd : 0 < d) (hdiv : L ∣ e)
    (hlo : α*D ≤ j*D-d*e) (hhi : j*D-d*e ≤ β*D)
    (gap1 : (a + (2:ℤ)^5 - 1 - α)*D < d*L)
    (gap2 : (β-a)*D < d*L) :
    soundJudge env (squareWindowNZ1K33 x.toList k.toList 33) (fun _ => e=0) := by
  refine soundJudge.weaken (squareWindowNZ1K33_interval_wrapped env x k j a wrap hlen hvalue
    hjlo hjhi halo hahi) fun _ hj => ?_
  exact window_zero e L d D j α β a (a+(2:ℤ)^5-1) hL hD hd hdiv hlo hhi hj.1 (by omega) gap1 gap2

theorem squareWindowNZ1K33_sound_concrete (env : Environment K)
    (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (k : Word 33)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT)
    (hw : 0 ≤ w ∧ w < certT)
    (hdiv : squareRetainedModulus ∣ squareResidual env (xlo ++ xhi) (klo ++ (k ++ zeroWord 2)) u v w) :
    soundJudge env (squareWindowNZ1K33 xhi.toList k.toList 33)
      (fun _ => squareResidual env (xlo ++ xhi) (klo ++ (k ++ zeroWord 2)) u v w = 0) := by
  let khi : Word 35 := k ++ zeroWord 2
  have hkhi : khi.toList = k.toList ++ [(0 : Wire), (0 : Wire)] := khi_toList k
  have hi := square_caller_interval env xlo xhi klo khi u v w hu hv hw
  have hn := square_caller_no_wrap env xlo xhi klo khi u v w hu hv hw
  dsimp only at hi hn
  change -8*squareScale ≤ squareApprox env xhi khi*squareScale -
    squareResidual env (xlo ++ xhi) (klo ++ khi) u v w ∧
    squareApprox env xhi khi*squareScale - squareResidual env (xlo ++ xhi) (klo ++ khi) u v w ≤ 23*squareScale at hi
  change -(2:ℤ)^41 < squareApprox env xhi khi ∧ squareApprox env xhi khi < (2:ℤ)^41 at hn
  have hlen : (signedWindowBuckets
      (squareWindowPositive xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      squareBiasNZBuckets).length = 42 := by
    simpa [hkhi] using squareNZ_bucket_length xhi.toList khi.toList 33
  have hvalue : squareApprox env xhi khi - (-8) =
      (bucketValue env (squareWindowPositive xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) : ℤ) -
      bucketValue env (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) +
      bucketValue env squareBiasNZBuckets +
      bucketWeight (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) - (2:ℤ)^42 * 1 := by
    have h := square_concrete_value env xhi khi
    have hb := squareBiasNZ_bucketValue_pub env
    have hbZ : (bucketValue env squareBiasNZBuckets : ℤ) =
        (bucketValue env (wordBuckets squarePublicBias.toList 0 42) : ℤ) := by exact_mod_cast hb
    rw [hbZ] at *
    rw [← hkhi]
    linarith
  exact squareWindowNZ1K33_wrapped_implies_zero env xhi k
    (squareApprox env xhi khi) (-8) 1
    (squareResidual env (xlo ++ xhi) (klo ++ khi) u v w) squareRetainedModulus 1 squareScale (-8) 23
    hlen hvalue hn.1 hn.2 (by norm_num) (by norm_num)
    (by norm_num [squareRetainedModulus]) (by norm_num [squareScale]) (by norm_num)
    (by simpa [khi] using hdiv)
    (by simpa using hi.1) (by simpa using hi.2)
    (by norm_num [squareScale, squareRetainedModulus])
    (by norm_num [squareScale, squareRetainedModulus])

theorem squareWindowNZ1K33_complete_concrete_true (env : ProverEnvironment K)
    (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (k : Word 33)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT)
    (hw : 0 ≤ w ∧ w < certT)
    (he : squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ (k ++ zeroWord 2)) u v w = 0) :
    completeJudge env (squareWindowNZ1K33 xhi.toList k.toList 33) (fun _ => True) := by
  let khi : Word 35 := k ++ zeroWord 2
  have hkhi : khi.toList = k.toList ++ [(0 : Wire), (0 : Wire)] := khi_toList k
  have hi := square_caller_interval env.toEnvironment xlo xhi klo khi u v w hu hv hw
  change -8*squareScale ≤ squareApprox env.toEnvironment xhi khi*squareScale -
    squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ khi) u v w ∧
    squareApprox env.toEnvironment xhi khi*squareScale -
      squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ khi) u v w ≤ 23*squareScale at hi
  rw [he, sub_zero] at hi
  have hp : 0 < squareScale := by norm_num [squareScale]
  have hlo : -8 ≤ squareApprox env.toEnvironment xhi khi := by nlinarith [hi.1]
  have hhi : squareApprox env.toEnvironment xhi khi < -8 + (2:ℤ)^5 := by norm_num; nlinarith [hi.2]
  have hvalue : squareApprox env.toEnvironment xhi khi - (-8) =
      (bucketValue env.toEnvironment (squareWindowPositive xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) : ℤ) -
      bucketValue env.toEnvironment (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) +
      bucketValue env.toEnvironment squareBiasNZBuckets +
      bucketWeight (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42) - (2:ℤ)^42 * 1 := by
    have h := square_concrete_value env.toEnvironment xhi khi
    have hb := squareBiasNZ_bucketValue_pub env.toEnvironment
    have hbZ : (bucketValue env.toEnvironment squareBiasNZBuckets : ℤ) =
        (bucketValue env.toEnvironment (wordBuckets squarePublicBias.toList 0 42) : ℤ) := by exact_mod_cast hb
    rw [hbZ] at *
    rw [← hkhi]
    linarith
  have hlen : (signedWindowBuckets
      (squareWindowPositive xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      squareBiasNZBuckets).length = 42 := by
    simpa [hkhi] using squareNZ_bucket_length xhi.toList khi.toList 33
  have hnon : 0 ≤ squareApprox env.toEnvironment xhi khi - (-8) := by omega
  have hupper : squareApprox env.toEnvironment xhi khi - (-8) < (2:ℤ)^42 := by
    norm_num; omega
  have hsw := signedWindowBuckets_squareNZ_eq env.toEnvironment
    (squareWindowPositive xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
    (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
  have hv : (bucketValue env.toEnvironment (signedWindowBuckets
      (squareWindowPositive xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      squareBiasNZBuckets) : ℤ) =
      (squareApprox env.toEnvironment xhi khi - (-8)) + (2:ℤ)^42 * 1 := by
    rw [hsw]
    linarith
  have hwin_old : bucketValue env.toEnvironment (signedWindowBuckets
      (squareWindowPositive xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
      squareBiasNZBuckets) % (2^42) < 2^5 := by
    have hi' : (bucketValue env.toEnvironment (signedWindowBuckets
        (squareWindowPositive xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
        (squareWindowNegative xhi.toList (k.toList ++ [(0 : Wire), (0 : Wire)]) 33 42)
        squareBiasNZBuckets) : ℤ) % (2:ℤ)^42 < (2:ℤ)^5 := by
      rw [hv]
      simp only [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
      rw [Int.emod_eq_of_lt hnon hupper]
      omega
    exact_mod_cast hi'
  have hwin_new : bucketValue env.toEnvironment (signedWindowBuckets
      (squareWindowPositive xhi.toList k.toList 33 42)
      (squareWindowNegative xhi.toList k.toList 33 42)
      squareBiasK33Buckets) % (2^42) < 2^5 := by
    rw [← squareK33_bucketValue_eq_old env.toEnvironment xhi k]
    exact hwin_old
  refine completeJudge.weaken (squareWindowNZ1K33_complete_of_window env xhi k hwin_new) fun _ _ => trivial

theorem affineBuckets_squareBiasK33_pub : AffineBuckets squareBiasK33Buckets :=
  affineBuckets_squareBiasK33

theorem readsBuckets_squareBiasK33_pub {n : ℕ} : ReadsBuckets n squareBiasK33Buckets :=
  readsBuckets_squareBiasK33

theorem squareWindowNZ1K33_checked {aff : Prop} (x k : List Wire) (h : ℕ)
    (hx : aff → AffineList x) (hk : aff → AffineList k) :
    Checked aff (squareWindowNZ1K33 x k h) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold squareWindowNZ1K33
  refine emitSquareWindowK33_checked _ fun h' => ?_
  exact affineBuckets_mergeBuckets (affineBuckets_mergeBuckets
    (affineBuckets_squareWindowPositive x k h (hx h') (hk h'))
    (affineBuckets_complementBuckets
      (affineBuckets_squareWindowNegative x k h (hx h') (hk h'))))
    affineBuckets_squareBiasK33

theorem squareWindowNZ1K33_safe {n : ℕ} (x k : List Wire) (h : ℕ)
    (hx : ReadsList n x) (hk : ReadsList n k) :
    Safe n (squareWindowNZ1K33 x k h) (fun m out => ReadsList m out.1 ∧ ReadsList m out.2) := by
  unfold squareWindowNZ1K33
  refine emitSquareWindowK33_safe _ ?_
  exact readsBuckets_mergeBuckets (readsBuckets_mergeBuckets
    (readsBuckets_squareWindowPositive x k h hx hk)
    (readsBuckets_complementBuckets (readsBuckets_squareWindowNegative x k h hx hk)))
    readsBuckets_squareBiasK33

private theorem list_of_word_k33 {n : ℕ} (P : Wire → Prop) (v : Word n) (hv : ∀ i : Fin n, P v[i]) :
    ∀ x ∈ v.toList, P x := by
  intro x hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  have hin : i < n := by simpa using hi
  rw [← he, Vector.getElem_toList]
  exact hv ⟨i, hin⟩

private theorem affine_list_k33 {n : ℕ} (v : Word n) (hv : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW v) : AffineList v.toList := by
  apply list_of_word_k33
  intro i
  exact hv i.val i.isLt

private theorem reads_list_k33 {m n : ℕ} (v : Word n) (hv : ReadsW m v) : ReadsList m v.toList := by
  apply list_of_word_k33
  intro i
  exact hv i.val i.isLt

private theorem seqCostK33 {α : Type} (c : Circuit K Unit) (d : Circuit K α) (cc cd : Count)
    (hc : CostIs c cc) (hd : CostIs d cd) :
    CostIs (do c; let _ ← d; pure ()) (cc + cd) := by
  refine costIs_eq (CostIs.bind hc fun _ => CostIs.bind hd fun _ => CostIs.pure ()) ?_
  cases cc; cases cd; rfl

private theorem seqElabK33 {α : Type} (c : Circuit K Unit) (d : Circuit K α) (cc cd : ℕ)
    (hc : ElabSpec c cc) (hd : ElabSpec d cd) :
    ElabSpec (do c; let _ ← d; pure ()) (cc + cd) := by
  exact ElabSpec.eq (ElabSpec.bind hc fun _ => ElabSpec.bind hd fun _ => ElabSpec.pure ()) (by omega)

private theorem seqCheckedK33 {α : Type} {aff : Prop} (c : Circuit K Unit) (d : Circuit K α)
    (hc : Checked aff c (fun _ => True)) (hd : Checked aff d (fun _ => True)) :
    Checked aff (do c; let _ ← d; pure ()) (fun _ => True) := by
  exact Checked.bind hc fun _ _ => Checked.bind hd fun _ _ => Checked.pure () (fun _ => trivial)

private theorem seqSafeK33 {α : Type} {n : ℕ} (c : Circuit K Unit) (d : Circuit K α)
    (hc : Safe n c (fun _ _ => True)) (hd : ∀ m, n ≤ m → Safe m d (fun _ _ => True)) :
    Safe n (do c; let _ ← d; pure ()) (fun _ _ => True) := by
  exact Safe.bind hc fun m hm _ _ => Safe.bind (hd m hm) fun _ _ _ _ => Safe.pure () (fun _ _ => trivial)

def integratedSquareNZK33 (a d e f k : RnsVal) (x : Word 33) (k33 : Word 33) : Circuit K Unit := do
  retainedSquare a d e f k
  let _ ← squareWindowNZ1K33 x.toList k33.toList 33
  pure ()

def wordSquareNZK2Cost : Count := retainedSquareCost + squareWindowNZ1K33CostConst
def wordSquareNZK2Elab : ℕ := retainedSquareElab + squareWindowNZ1K33ElabConst

theorem integratedSquareNZK33_cost (a d e f k : RnsVal) (x : Word 33) (k33 : Word 33) :
    CostIs (integratedSquareNZK33 a d e f k x k33) wordSquareNZK2Cost := by
  unfold integratedSquareNZK33 wordSquareNZK2Cost
  exact seqCostK33 _ _ _ _ (retainedSquare_cost a d e f k)
    (squareWindowNZ1K33_cost_const x k33)

theorem integratedSquareNZK33_elab (a d e f k : RnsVal) (x : Word 33) (k33 : Word 33) :
    ElabSpec (integratedSquareNZK33 a d e f k x k33) wordSquareNZK2Elab := by
  unfold integratedSquareNZK33 wordSquareNZK2Elab
  exact seqElabK33 _ _ _ _ (retainedSquare_elab a d e f k)
    (squareWindowNZ1K33_elab_eq x k33)

theorem integratedSquareNZK33_checked {aff : Prop} (a d e f k : RnsVal) (x : Word 33) (k33 : Word 33)
    (ha : aff → RnsAffine a) (hd : aff → RnsAffine d) (he : aff → RnsAffine e)
    (hf : aff → RnsAffine f) (hk : aff → RnsAffine k)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x) (hk33 : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW k33) :
    Checked aff (integratedSquareNZK33 a d e f k x k33) (fun _ => True) := by
  unfold integratedSquareNZK33
  refine seqCheckedK33 _ _ (retainedSquare_checked a d e f k ha hd he hf hk) ?_
  exact Checked.weaken (squareWindowNZ1K33_checked x.toList k33.toList 33
    (fun h => affine_list_k33 x (hx h)) (fun h => affine_list_k33 k33 (hk33 h)))
    (fun _ _ => trivial)

theorem integratedSquareNZK33_safe {n : ℕ} (a d e f k : RnsVal) (x : Word 33) (k33 : Word 33)
    (ha : RnsReads n a) (hd : RnsReads n d) (he : RnsReads n e)
    (hf : RnsReads n f) (hk : RnsReads n k)
    (hx : ReadsW n x) (hk33 : ReadsW n k33) :
    Safe n (integratedSquareNZK33 a d e f k x k33) (fun _ _ => True) := by
  unfold integratedSquareNZK33
  refine seqSafeK33 _ _ (retainedSquare_safe a d e f k ha hd he hf hk) ?_
  intro m hm
  exact Safe.weaken (squareWindowNZ1K33_safe x.toList k33.toList 33
    (reads_list_k33 x (fun i hi => (hx i hi).mono hm))
    (reads_list_k33 k33 (fun i hi => (hk33 i hi).mono hm)))
    (fun _ _ _ => trivial)

theorem integratedSquareNZK33_sound_skip (env : Environment K)
    (a d e f k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 33)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT)
    (ha : RnsRepresentsSkip 31 env a (wordVal env (xlo ++ xhi)))
    (hd : RnsRepresentsSkip 31 env d u) (he : RnsRepresentsSkip 31 env e v) (hf : RnsRepresentsSkip 31 env f w)
    (hk : RnsRepresentsSkip 31 env k (wordVal env (klo ++ (khi ++ zeroWord 2)))) :
    soundJudge env (integratedSquareNZK33 a d e f k xhi khi)
      (fun _ => squareResidual env (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) u v w = 0) := by
  unfold integratedSquareNZK33
  refine soundJudge.bind (retainedSquare_sound_skip env a d e f k _ u v w _ ha hd he hf hk) fun _ hdv => ?_
  have hdv' : squareRetainedModulus ∣ squareResidual env (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) u v w := by
    have hq : (q : ℤ) = certQ := by rfl
    convert hdv using 1 <;> dsimp only [squareResidual] <;> rw [← hq] <;> ring
  refine soundJudge.bind (squareWindowNZ1K33_sound_concrete env xlo xhi klo khi u v w hu hv hw hdv') fun _ hz => ?_
  exact soundJudge.pure () hz

theorem integratedSquareNZK33_complete_skip (env : ProverEnvironment K)
    (a d e f k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 33)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment (xlo ++ xhi)))
    (hd : RnsRepresentsSkip 31 env.toEnvironment d u)
    (he : RnsRepresentsSkip 31 env.toEnvironment e v)
    (hf : RnsRepresentsSkip 31 env.toEnvironment f w)
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment (klo ++ (khi ++ zeroWord 2))))
    (hz : squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) u v w = 0) :
    completeJudge env (integratedSquareNZK33 a d e f k xhi khi) (fun _ => True) := by
  unfold integratedSquareNZK33
  have hz' : (wordVal env.toEnvironment (xlo ++ xhi) : ℤ) * wordVal env.toEnvironment (xlo ++ xhi) -
      (u + v + w) - (q : ℤ) * wordVal env.toEnvironment (klo ++ (khi ++ zeroWord 2)) + 4 * (q : ℤ) = 0 := by
    have hq : (q : ℤ) = certQ := by rfl
    dsimp only [squareResidual] at hz
    rw [← hq] at hz
    linarith
  refine completeJudge.bind (retainedSquare_complete_skip env a d e f k
    (wordVal env.toEnvironment (xlo ++ xhi)) u v w
    (wordVal env.toEnvironment (klo ++ (khi ++ zeroWord 2))) ha hd he hf hk hz') fun _ _ => ?_
  refine completeJudge.bind (squareWindowNZ1K33_complete_concrete_true env xlo xhi klo khi
    u v w hu hv hw hz) fun _ _ => ?_
  exact completeJudge.pure () trivial

def wordSquareNZK2 (a d e f k : RnsVal) (x : Word 254) (kw : Word 254) : Circuit K Unit :=
  integratedSquareNZK33 a d e f k (squareXHigh x) (squareKHigh33 kw)

theorem wordSquareNZK2_cost (a d e f k : RnsVal) (x kw : Word 254) :
    CostIs (wordSquareNZK2 a d e f k x kw) wordSquareNZK2Cost :=
  integratedSquareNZK33_cost a d e f k (squareXHigh x) (squareKHigh33 kw)

theorem wordSquareNZK2_elab (a d e f k : RnsVal) (x kw : Word 254) :
    ElabSpec (wordSquareNZK2 a d e f k x kw) wordSquareNZK2Elab :=
  integratedSquareNZK33_elab a d e f k (squareXHigh x) (squareKHigh33 kw)

theorem wordSquareNZK2_checked {aff : Prop} (a d e f k : RnsVal) (x kw : Word 254)
    (ha : aff → RnsAffine a) (hd : aff → RnsAffine d) (he : aff → RnsAffine e)
    (hf : aff → RnsAffine f) (hk : aff → RnsAffine k)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x) (hkw : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW kw) :
    Checked aff (wordSquareNZK2 a d e f k x kw) (fun _ => True) :=
  integratedSquareNZK33_checked a d e f k (squareXHigh x) (squareKHigh33 kw) ha hd he hf hk
    (fun h => Solution.BabyJubJubScalarMulGF2.GF2RnsOps.affine_sliceWord 221 33 (hx h))
    (fun h => Solution.BabyJubJubScalarMulGF2.GF2RnsOps.affine_sliceWord 221 33 (hkw h))

theorem wordSquareNZK2_safe {n : ℕ} (a d e f k : RnsVal) (x kw : Word 254)
    (ha : RnsReads n a) (hd : RnsReads n d) (he : RnsReads n e)
    (hf : RnsReads n f) (hk : RnsReads n k)
    (hx : ReadsW n x) (hkw : ReadsW n kw) :
    Safe n (wordSquareNZK2 a d e f k x kw) (fun _ _ => True) :=
  integratedSquareNZK33_safe a d e f k (squareXHigh x) (squareKHigh33 kw) ha hd he hf hk
    (Solution.BabyJubJubScalarMulGF2.GF2RnsOps.reads_sliceWord 221 33 hx)
    (Solution.BabyJubJubScalarMulGF2.GF2RnsOps.reads_sliceWord 221 33 hkw)

private theorem word254_bound_k33 (env : Environment K) (x : Word 254) :
    0 ≤ (wordVal env x : ℤ) ∧ (wordVal env x : ℤ) < certT := by
  constructor
  · exact Nat.cast_nonneg _
  · have h := wordVal_lt env x
    change (wordVal env x : ℤ) < (2 : ℤ)^254
    exact_mod_cast h

theorem wordSquareNZK2_sound_skip (env : Environment K)
    (a d e f k : RnsVal) (x u v w : Word 254) (kw : Word 254)
    (ha : RnsRepresentsSkip 31 env a (wordVal env x))
    (hd : RnsRepresentsSkip 31 env d (wordVal env u))
    (he : RnsRepresentsSkip 31 env e (wordVal env v))
    (hf : RnsRepresentsSkip 31 env f (wordVal env w))
    (hk : RnsRepresentsSkip 31 env k (wordVal env kw)) :
    soundJudge env (wordSquareNZK2 a d e f k x kw)
      (fun _ => (wordVal env x : ℤ) * wordVal env x -
        (wordVal env u + (wordVal env v + wordVal env w) : ℤ) -
        (q : ℤ) * wordVal env kw + 4 * (q : ℤ) = 0) := by
  let kw255 : Word 255 := zextWord kw 1
  have hkhi : squareKHigh kw255 = squareKHigh33 kw ++ zeroWord 2 := squareKHigh_zext kw
  have hkval : wordVal env (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2)) = wordVal env kw := by
    rw [← hkhi, squareK_val, wordVal_zextWord]
  have ha' : RnsRepresentsSkip 31 env a (wordVal env (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env k (wordVal env (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2))) := by
    rw [hkval]; exact hk
  have hs := integratedSquareNZK33_sound_skip env a d e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw255) (squareKHigh33 kw) (wordVal env u) (wordVal env v) (wordVal env w)
    (word254_bound_k33 env u) (word254_bound_k33 env v) (word254_bound_k33 env w) ha' hd he hf hk'
  have hq : (q : ℤ) = certQ := by rfl
  change soundJudge env (integratedSquareNZK33 a d e f k (squareXHigh x) (squareKHigh33 kw)) _
  convert hs using 1
  funext z
  apply propext
  simp only [squareResidual, squareX_split, ← hq]
  rw [hkval]
  constructor <;> intro h <;> linarith

theorem wordSquareNZK2_complete_skip (env : ProverEnvironment K)
    (a d e f k : RnsVal) (x u v w : Word 254) (kw : Word 254)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment x))
    (hd : RnsRepresentsSkip 31 env.toEnvironment d (wordVal env.toEnvironment u))
    (he : RnsRepresentsSkip 31 env.toEnvironment e (wordVal env.toEnvironment v))
    (hf : RnsRepresentsSkip 31 env.toEnvironment f (wordVal env.toEnvironment w))
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment kw))
    (hz : (wordVal env.toEnvironment x : ℤ) * wordVal env.toEnvironment x -
        (wordVal env.toEnvironment u + (wordVal env.toEnvironment v + wordVal env.toEnvironment w) : ℤ) -
        (q : ℤ) * wordVal env.toEnvironment kw + 4 * (q : ℤ) = 0) :
    completeJudge env (wordSquareNZK2 a d e f k x kw) (fun _ => True) := by
  let kw255 : Word 255 := zextWord kw 1
  have hkhi : squareKHigh kw255 = squareKHigh33 kw ++ zeroWord 2 := squareKHigh_zext kw
  have hkval : wordVal env.toEnvironment (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2)) =
      wordVal env.toEnvironment kw := by
    rw [← hkhi, squareK_val, wordVal_zextWord]
  have ha' : RnsRepresentsSkip 31 env.toEnvironment a
      (wordVal env.toEnvironment (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env.toEnvironment k
      (wordVal env.toEnvironment (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2))) := by
    rw [hkval]; exact hk
  have hz' : squareResidual env.toEnvironment (squareXLow x ++ squareXHigh x)
      (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2))
      (wordVal env.toEnvironment u) (wordVal env.toEnvironment v) (wordVal env.toEnvironment w) = 0 := by
    dsimp only [squareResidual]
    rw [squareX_split, hkval]
    have hq : (q : ℤ) = certQ := by rfl
    rw [← hq]
    linarith
  exact integratedSquareNZK33_complete_skip env a d e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw255) (squareKHigh33 kw)
    (wordVal env.toEnvironment u) (wordVal env.toEnvironment v) (wordVal env.toEnvironment w)
    (word254_bound_k33 env.toEnvironment u) (word254_bound_k33 env.toEnvironment v)
    (word254_bound_k33 env.toEnvironment w) ha' hd he hf hk' hz'

theorem wordSquareNZK2_semantic_sound_skip (env : Environment K)
    (a d e f k : RnsVal) (x u w : Word 254) (kw : Word 254) (v : ℕ) (hv : v < 2^254)
    (ha : RnsRepresentsSkip 31 env a (wordVal env x))
    (hd : RnsRepresentsSkip 31 env d (wordVal env u))
    (he : RnsRepresentsSkip 31 env e v)
    (hf : RnsRepresentsSkip 31 env f (wordVal env w))
    (hk : RnsRepresentsSkip 31 env k (wordVal env kw)) :
    soundJudge env (wordSquareNZK2 a d e f k x kw) (fun _ =>
      (wordVal env x : ℤ) * wordVal env x - ((wordVal env u : ℤ) + (v + wordVal env w)) -
      (q : ℤ) * wordVal env kw + 4 * (q : ℤ) = 0) := by
  let kw255 : Word 255 := zextWord kw 1
  have hkhi : squareKHigh kw255 = squareKHigh33 kw ++ zeroWord 2 := squareKHigh_zext kw
  have hkval : wordVal env (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2)) = wordVal env kw := by
    rw [← hkhi, squareK_val, wordVal_zextWord]
  have ha' : RnsRepresentsSkip 31 env a (wordVal env (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env k (wordVal env (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2))) := by
    rw [hkval]; exact hk
  have hv' : 0 ≤ (v : ℤ) ∧ (v : ℤ) < certT := by
    constructor
    · exact Nat.cast_nonneg _
    · change (v : ℤ) < (2 : ℤ)^254
      exact_mod_cast hv
  have hs := integratedSquareNZK33_sound_skip env a d e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw255) (squareKHigh33 kw) (wordVal env u) v (wordVal env w)
    (word254_bound_k33 env u) hv' (word254_bound_k33 env w) ha' hd he hf hk'
  have hq : (q : ℤ) = certQ := by rfl
  change soundJudge env (integratedSquareNZK33 a d e f k (squareXHigh x) (squareKHigh33 kw)) _
  convert hs using 1
  funext z
  apply propext
  simp only [squareResidual, squareX_split, ← hq]
  rw [hkval]
  constructor <;> intro h <;> linarith

end GF2BatchTileTree.HighWindow

end
