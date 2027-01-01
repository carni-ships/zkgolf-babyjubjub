import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortSign

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 120000
set_option maxRecDepth 4096

def lowPair (k : Word 254) : Word 2 := Vector.ofFn fun i => k[i.val+1]'(by omega)
def lowBit (k : Word 254) : Word 2 := Vector.ofFn fun i => if i.val = 0 then k[0] else 0

theorem lowPair_ok {W : Wire → Prop} {k : Word 254} (hk : ∀ i (hi : i < 254), W k[i]) :
    ∀ j (hj : j < 2), W (lowPair k)[j] := by
  intro j hj
  simp only [lowPair, Vector.getElem_ofFn]
  exact hk _ _

theorem lowBit_ok {W : Wire → Prop} {k : Word 254} (hk : ∀ i (hi : i < 254), W k[i]) (h0 : W 0) :
    ∀ j (hj : j < 2), W (lowBit k)[j] := by
  intro j hj
  simp only [lowBit, Vector.getElem_ofFn]
  split
  · exact hk _ _
  · exact h0

theorem low_val (e : Environment K) (k : Word 254) :
    2 * wordVal e (lowPair k) + wordVal e (lowBit k) = wordVal e k % 8 := by
  rw [two_bits, two_bits]
  simp only [lowPair, lowBit, Vector.getElem_ofFn, if_true,
    if_neg (by decide : (1:ℕ) ≠ 0), show (0 : Wire).eval e = 0 by rfl, ZMod.val_zero]
  rw [← GF2Signed5Recode.wordVal_bit_at', ← GF2Signed5Recode.wordVal_bit_at',
      ← GF2Signed5Recode.wordVal_bit_at']
  omega

def shr3 (k : Word 254) : Word 251 := Vector.ofFn fun i => k[i.val+3]'(by omega)

def upper (k : Word 254) : Word 254 := shr3 k ++ constWord 3 0

theorem upper_ok {W : Wire → Prop} {k : Word 254} (hk : ∀ i (hi : i < 254), W k[i])
    (hc : ∀ i (hi : i < 3), W (constWord 3 0)[i]) :
    ∀ j (hj : j < 254), W (upper k)[j] := by
  intro j hj
  by_cases h : j < 251
  · simp only [upper, Vector.getElem_append_left h, shr3, Vector.getElem_ofFn]
    exact hk _ _
  · simp only [upper, Vector.getElem_append_right (show j < 251 + 3 from hj) (by omega : 251 ≤ j)]
    exact hc _ _

theorem upper_val (e : Environment K) (k : Word 254) :
    wordVal e (upper k) = wordVal e k / 8 := by
  let low : Word 3 := Vector.ofFn fun i => k[i.val]'(by omega)
  have he : low ++ shr3 k = k := by
    ext i hi
    by_cases h : i < 3
    · simp only [Vector.getElem_append_left h, low, Vector.getElem_ofFn]
    · simp only [Vector.getElem_append_right (show i < 3 + 251 from hi) (by omega : 3 ≤ i), shr3,
        Vector.getElem_ofFn, Nat.sub_add_cancel (by omega : 3 ≤ i)]
  have h := wordVal_append e low (shr3 k)
  rw [he] at h
  have hl := wordVal_lt e low
  rw [upper, wordVal_append, wordVal_constWord, Nat.zero_mod]
  omega

theorem upper_lt (e : Environment K) (k : Word 254) : wordVal e (upper k) < 2^251 := by
  rw [upper_val]
  have := wordVal_lt e k
  omega

end Solution.BabyJubJubScalarMulGF2.Short

