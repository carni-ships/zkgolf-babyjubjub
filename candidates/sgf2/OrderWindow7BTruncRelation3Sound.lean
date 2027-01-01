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
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncRelation3WordArith
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace OptOrderWindow7BTruncRelation3
open OptOrderWindow7BTrunc
open OptTightRecombine126
open Solution.BabyJubJubScalarMulGF2.Short
open Solution.BabyJubJubScalarMulGF2

set_option maxRecDepth 32768
set_option exponentiation.threshold 512
set_option maxHeartbeats 2000000
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.MontCurve

private theorem bit_add_one_val (env : Environment K) (x : Wire) :
    ((1 + x).eval env).val = 1 - (x.eval env).val := by
  simpa only [Expression.eval] using f2_not_val (x.eval env)

theorem checkRelation_sound (env : Environment K) (k : Word 254) (n d : Word 126) (c : Word 127) (s : Wire)
    (hk : wordVal env k < 2^251) :
    soundJudge env (checkRelation k n d c s) (fun _ => CheckedRelationLocal env k n d c s) :=
  soundJudge.bind (assertNonZeroWord_sound env d) fun _ hne =>
  soundJudge.bind (mul256x126NarrowTrunc_sound env (zextWord k 2) d (by simpa only [wordVal_zextWord] using hk)) fun kd hkd =>
  soundJudge.bind (window7bTruncOrderMul_sound env c) fun oc hoc =>
  soundJudge.bind (maskWord_sound env s n) fun ns hns =>
  soundJudge.bind (subWord_sound env n ((shlWord 1 ns : Word 127)).pop) fun r hr =>
  soundJudge.bind (subWord_sound env kd.pop oc.pop) fun r2 hr2 =>
  soundJudge.weaken
    (assertEqWord_sound env (r2.1.push (lhsTop oc r2.2))
      (r.1 ++ repWire 252 (rhsTop ns r.2))) fun _ heq => by
    have hkdv : wordVal env kd = wordVal env k * wordVal env d := by
      simpa only [wordVal_zextWord] using hkd
    have hkd_lt : wordVal env kd < 2^377 := by
      rw [hkdv]; exact product_lt_377 _ _ hk (wordVal_lt env d)
    have haLow : wordVal env kd.pop = wordVal env kd := pop_eq_of_lt env kd hkd_lt
    have hr_first := rhs_word_value_first env n ns s r hns hr
    have hr_second := rhs_word_value_second env n ns s r hns hr
    have hlhs := lhs_word_value env kd oc r2 haLow hr2
    have hrel := arith_sound
      (wordVal env k) (wordVal env d) (wordVal env n) (wordVal env c) (s.eval env).val
      (wordVal env kd) (wordVal env oc) (wordVal env ns)
      (wordVal env r.1 + 2^126 * ((rhsTop ns r.2).eval env).val)
      (1 - ((rhsTop ns r.2).eval env).val)
      (wordVal env (r2.1.push (lhsTop oc r2.2)))
      (if (((top378 oc).eval env).val = 0 ∧ (r2.2.eval env).val = 1) then 1 else 0)
      (wordVal env (r.1 ++ repWire 252 (rhsTop ns r.2)))
      hk (wordVal_lt env d) (f2_val_lt _) (wordVal_lt env n) (wordVal_lt env c)
      (by
        have hlt := f2_val_lt ((rhsTop ns r.2).eval env)
        omega)
      (by split_ifs <;> omega)
      hkdv hoc hns
      hr_first
      (by
        rw [hr_second]
        have hlt := f2_val_lt ((rhsTop ns r.2).eval env)
        have hco : 1 - (1 - ((rhsTop ns r.2).eval env).val) =
            ((rhsTop ns r.2).eval env).val := by omega
        rw [hco])
      hlhs
      heq
    have hdpos : 0 < wordVal env d := Nat.pos_of_ne_zero hne
    refine ⟨hdpos, ?_⟩
    have hone : ((1 + s).eval env).val = 1 - (s.eval env).val := bit_add_one_val env s
    rw [hone]
    exact hrel

end OptOrderWindow7BTruncRelation3
