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
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.KaratsubaMul8
import Solution.BabyJubJubScalarMulGF2.KaratsubaPair
import Solution.BabyJubJubScalarMulGF2.KaratsubaPairZ
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncBase
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ReverseTargets
import Solution.BabyJubJubScalarMulGF2.TightRecombine126

namespace OptTightRecombine126
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba254
open OptOrderWindow7BTrunc
open OptKaratsuba8

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Two 128-bit products with a 248-gate truncated recombination adder; the
    recombination carry is provably zero because the high product plus the
    low-product high limb is below `2^249`.  A zero top bit keeps the 378-bit
    output interface.  Exactness requires the first operand below `2^251`. -/
def mul256x126NarrowTrunc (a : Word 256) (b : Word 126) : Circuit K (Word 378) := do
  let (lo, hi) ← karatsubaMul8PairZ 4 (sliceWord 0 128 a) (sliceWord 128 128 a) (zextWord b 2)
  let upper ← addWordTrunc (zextWord (sliceWord 128 128 lo) 121) (sliceWord 0 249 hi)
  pure (sliceWord 0 128 lo ++ (upper.push 0))

/-- Exact cost: the zero-aware rightmost-path paired Karatsuba tree (`32,234`)
    plus the 248-gate truncated recombination adder. -/
def mul256x126NarrowTruncCost : ℕ := 32482

theorem mul256x126NarrowTruncCost_eq :
    mul256x126NarrowTruncCost = karatsubaMul8PairZCost 4 + 248 := by decide

theorem mul256x126NarrowTrunc_cost (a : Word 256) (b : Word 126) :
    CostIs (mul256x126NarrowTrunc a b)
      ⟨mul256x126NarrowTruncCost, mul256x126NarrowTruncCost⟩ := by
  apply costIs_eq
    (CostIs.bind (karatsubaMul8PairZ_cost 4 _ _ _) fun p =>
     CostIs.bind (addWordTrunc_cost _ _) fun upper => CostIs.pure _)
  simp only [mul256x126NarrowTruncCost]
  decide

theorem mul256x126NarrowTrunc_elab (a : Word 256) (b : Word 126) :
    ElabSpec (mul256x126NarrowTrunc a b) mul256x126NarrowTruncCost := by
  apply ElabSpec.eq
    (ElabSpec.bind (karatsubaMul8PairZ_elab 4 _ _ _) fun p =>
     ElabSpec.bind (addWordTrunc_elab _ _) fun upper => ElabSpec.pure _)
  simp only [mul256x126NarrowTruncCost]
  decide

theorem mul256x126NarrowTrunc_checked {aff : Prop} (a : Word 256) (b : Word 126)
    (ha : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW a)
    (hb : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW b) :
    Checked aff (mul256x126NarrowTrunc a b)
      (fun out => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW out) := by
  apply Checked.bind (karatsubaMul8PairZ_checked 4
    (sliceWord 0 128 a) (sliceWord 128 128 a) (zextWord b 2)
    (fun h => affine_sliceWord 0 128 (ha h))
    (fun h => affine_sliceWord 128 128 (ha h))
    (fun h => affine_zextWord (hb h) 2)); intro p hp
  apply Checked.bind (addWordTrunc_checked _ _
    (fun h => affine_zextWord (affine_sliceWord 128 128 (hp h).1) 121)
    (fun h => affine_sliceWord 0 249 (hp h).2)); intro upper hupper
  apply Checked.pure
  intro h i hi
  by_cases h128 : i < 128
  · rw [Vector.getElem_append_left h128]
    exact affine_sliceWord 0 128 (hp h).1 i h128
  · rw [Vector.getElem_append_right hi (by omega)]
    by_cases hlt : i - 128 < 249
    · rw [Vector.getElem_push_lt hlt]
      exact hupper h (i - 128) hlt
    · have heq : i = 377 := by omega
      subst heq
      rw [Vector.getElem_push_eq]
      exact affine_const 0

theorem mul256x126NarrowTrunc_safe {m : ℕ} (a : Word 256) (b : Word 126)
    (ha : ReadsW m a) (hb : ReadsW m b) :
    Safe m (mul256x126NarrowTrunc a b) (fun m' out => ReadsW m' out) := by
  apply Safe.bind (karatsubaMul8PairZ_safe 4
    (sliceWord 0 128 a) (sliceWord 128 128 a) (zextWord b 2)
    (reads_sliceWord 0 128 ha) (reads_sliceWord 128 128 ha)
    (reads_zextWord hb 2)); intro m1 hm1 p hp
  apply Safe.bind (addWordTrunc_safe _ _
    (reads_zextWord (reads_sliceWord 128 128 hp.1) 121)
    (reads_sliceWord 0 249 hp.2)); intro m2 hm2 upper hupper
  apply Safe.pure
  intro m' hm' i hi'
  by_cases h128 : i < 128
  · rw [Vector.getElem_append_left h128]
    exact reads_sliceWord 0 128 (hp.1.mono (le_trans hm2 hm')) i h128
  · rw [Vector.getElem_append_right hi' (by omega)]
    by_cases hlt : i - 128 < 249
    · rw [Vector.getElem_push_lt hlt]
      exact readsW_mono hupper hm' (i - 128) hlt
    · have heq : i = 377 := by omega
      subst heq
      rw [Vector.getElem_push_eq]
      exact Reads.const _ 0

private theorem high_limb_bound (env : Environment K) (a : Word 256)
    (ha : wordVal env a < 2^251) :
    wordVal env (sliceWord 128 128 a) < 2^123 := by
  have hs := wordVal_split2w env (w := 128) a
  have hlow := Nat.zero_le (wordVal env (sliceWord 0 128 a))
  by_contra hge
  have hge' : 2^123 ≤ wordVal env (sliceWord 128 128 a) := by omega
  have hmul := Nat.mul_le_mul_left (2^128) hge'
  norm_num at hmul
  omega

private theorem zext_b_lt (env : Environment K) (b : Word 126) :
    wordVal env (zextWord b 2) < 2^126 := by
  rw [wordVal_zextWord]
  exact wordVal_lt env b

private theorem lo_high_bound (env : Environment K) (a : Word 256) (b : Word 126) (lo : Word 256)
    (hlo : wordVal env lo = wordVal env (sliceWord 0 128 a) * wordVal env (zextWord b 2)) :
    wordVal env (sliceWord 128 128 lo) < 2^126 := by
  have hsplit := wordVal_split2w env (w := 128) lo
  have ha := wordVal_lt env (sliceWord 0 128 a)
  have hb := wordVal_lt env b
  have hbval : wordVal env (zextWord b 2) = wordVal env b := wordVal_zextWord env b 2
  have hlt : wordVal env lo < 2^254 := by
    rw [hlo, hbval]
    have hp := Nat.mul_le_mul (show wordVal env (sliceWord 0 128 a) ≤ 2^128 - 1 by omega)
      (show wordVal env b ≤ 2^126 - 1 by omega)
    norm_num at hp ⊢
    omega
  have hlow := wordVal_lt env (sliceWord 0 128 lo)
  by_contra hge
  have hge' : 2^126 ≤ wordVal env (sliceWord 128 128 lo) := by omega
  have hmul : 2^128 * 2^126 ≤ 2^128 * wordVal env (sliceWord 128 128 lo) :=
    Nat.mul_le_mul_left _ hge'
  have hpow : 2^128 * 2^126 = 2^254 := by norm_num
  omega

private theorem hi_bound_sharp (env : Environment K) (a : Word 256) (b : Word 126) (hi : Word 256)
    (ha : wordVal env a < 2^251)
    (hhi : wordVal env hi = wordVal env (sliceWord 128 128 a) * wordVal env (zextWord b 2)) :
    wordVal env hi + 2^126 ≤ 2^249 := by
  have hs := wordVal_split2w env (w := 128) a
  have hb := wordVal_lt env b
  have hbval : wordVal env (zextWord b 2) = wordVal env b := wordVal_zextWord env b 2
  have hhigh : wordVal env (sliceWord 128 128 a) < 2^123 := by
    norm_num at ha hs ⊢
    omega
  rw [hhi, hbval]
  have hp := Nat.mul_le_mul (show wordVal env (sliceWord 128 128 a) ≤ 2^123 - 1 by omega)
    (show wordVal env b ≤ 2^126 - 1 by omega)
  norm_num at hp ⊢
  omega

private theorem slice_hi_eq (env : Environment K) (hi : Word 256)
    (hbound : wordVal env hi < 2^249) :
    wordVal env (sliceWord 0 249 hi) = wordVal env hi := by
  have hm : wordVal env (sliceWord 0 249 hi) ≡ wordVal env hi [MOD 2^249] := by
    exact_mod_cast wordVal_sliceWord_zero env 249 hi (by omega)
  exact Nat.ModEq.eq_of_lt_of_lt hm (wordVal_lt env _) hbound

private theorem upper_sum_bound (env : Environment K) (a : Word 256) (b : Word 126)
    (lo hi : Word 256)
    (ha : wordVal env a < 2^251)
    (hlo : wordVal env lo = wordVal env (sliceWord 0 128 a) * wordVal env (zextWord b 2))
    (hhi : wordVal env hi = wordVal env (sliceWord 128 128 a) * wordVal env (zextWord b 2)) :
    wordVal env (zextWord (sliceWord 128 128 lo) 121) +
        wordVal env (sliceWord 0 249 hi) < 2^249 := by
  have hlow := lo_high_bound env a b lo hlo
  have hhi_lt := high_product_bound env a b hi ha hhi
  have hhi_sharp := hi_bound_sharp env a b hi ha hhi
  have hslice := slice_hi_eq env hi hhi_lt
  rw [wordVal_zextWord, hslice]
  omega

private theorem push_zero_val (env : Environment K) {n : ℕ} (w : Word n) :
    wordVal env (w.push (0 : Wire)) = wordVal env w := by
  rw [wordVal_push]
  have h0 : ((0 : Wire).eval env).val = 0 := by
    simp only [Expression.eval, ZMod.val_zero]
  rw [h0, Nat.mul_zero, Nat.add_zero]

theorem mul256x126NarrowTrunc_sound (env : Environment K) (a : Word 256) (b : Word 126)
    (ha : wordVal env a < 2^251) :
    soundJudge env (mul256x126NarrowTrunc a b)
      (fun out => wordVal env out = wordVal env a * wordVal env b) :=
  soundJudge.bind (karatsubaMul8PairZ_sound env 4 _ _ _
    (high_limb_bound env a ha) (zext_b_lt env b)) fun p hp =>
  soundJudge.bind (addWordTrunc_sound env _ _
    (upper_sum_bound env a b p.1 p.2 ha hp.1 hp.2)) fun upper hu =>
  soundJudge.pure _ (by
    have hhi_lt := high_product_bound env a b p.2 ha hp.2
    have hval := recombine_value env a b p.1 p.2 (upper.push 0) hp.1 hp.2 hhi_lt
      (by rw [push_zero_val]; exact hu)
    exact hval)

theorem mul256x126NarrowTrunc_complete (env : ProverEnvironment K) (a : Word 256) (b : Word 126)
    (ha : wordVal env.toEnvironment a < 2^251) :
    completeJudge env (mul256x126NarrowTrunc a b)
      (fun out => wordVal env.toEnvironment out =
        wordVal env.toEnvironment a * wordVal env.toEnvironment b) :=
  completeJudge.bind (karatsubaMul8PairZ_complete env 4 _ _ _
    (high_limb_bound env.toEnvironment a ha) (zext_b_lt env.toEnvironment b)) fun p hp =>
  completeJudge.bind (addWordTrunc_complete env _ _
    (upper_sum_bound env.toEnvironment a b p.1 p.2 ha hp.1 hp.2)) fun upper hu =>
  completeJudge.pure _ (by
    have hhi_lt := high_product_bound env.toEnvironment a b p.2 ha hp.2
    have hval := recombine_value env.toEnvironment a b p.1 p.2 (upper.push 0) hp.1 hp.2 hhi_lt
      (by rw [push_zero_val]; exact hu)
    exact hval)

end OptTightRecombine126
