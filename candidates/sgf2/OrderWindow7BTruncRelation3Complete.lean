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

theorem checkRelation_complete (env : ProverEnvironment K) (k : Word 254) (n d : Word 126) (c : Word 127) (s : Wire)
    (hk : wordVal env.toEnvironment k < 2^251)
    (h : CheckedRelationLocal env.toEnvironment k n d c s) :
    completeJudge env (checkRelation k n d c s) (fun _ => True) :=
  completeJudge.bind (assertNonZeroWord_complete env d (by unfold CheckedRelationLocal at h; omega)) fun _ _ =>
      completeJudge.bind (mul256x126NarrowTrunc_complete env (zextWord k 2) d (by simpa only [wordVal_zextWord] using hk)) fun kd hkd =>
      completeJudge.bind (window7bTruncOrderMul_complete env c) fun oc hoc =>
      completeJudge.bind (maskWord_complete env s n) fun ns hns =>
      completeJudge.bind (subWord_complete env n ((shlWord 1 ns : Word 127)).pop) fun r hr =>
      completeJudge.bind (subWord_complete env kd.pop oc.pop) fun r2 hr2 => by
        have hkdv : wordVal env.toEnvironment kd =
            wordVal env.toEnvironment k * wordVal env.toEnvironment d := by
          simpa only [wordVal_zextWord] using hkd
        have hkd_lt : wordVal env.toEnvironment kd < 2^377 := by
          rw [hkdv]; exact product_lt_377 _ _ hk (wordVal_lt env.toEnvironment d)
        have haLow : wordVal env.toEnvironment kd.pop = wordVal env.toEnvironment kd :=
          pop_eq_of_lt env.toEnvironment kd hkd_lt
        have hr_first := rhs_word_value_first env.toEnvironment n ns s r hns hr
        have hr_second := rhs_word_value_second env.toEnvironment n ns s r hns hr
        have hlhs := lhs_word_value env.toEnvironment kd oc r2 haLow hr2
        have hrel := h
        unfold CheckedRelationLocal at hrel
        have hone : ((1 + s).eval env.toEnvironment).val =
            1 - (s.eval env.toEnvironment).val := bit_add_one_val env.toEnvironment s
        rw [hone] at hrel
        have heq := arith_complete
          (wordVal env.toEnvironment k) (wordVal env.toEnvironment d)
          (wordVal env.toEnvironment n) (wordVal env.toEnvironment c)
          (s.eval env.toEnvironment).val
          (wordVal env.toEnvironment kd) (wordVal env.toEnvironment oc)
          (wordVal env.toEnvironment ns)
          (wordVal env.toEnvironment r.1 + 2^126 * ((rhsTop ns r.2).eval env.toEnvironment).val)
          (1 - ((rhsTop ns r.2).eval env.toEnvironment).val)
          (wordVal env.toEnvironment (r2.1.push (lhsTop oc r2.2)))
          (if (((top378 oc).eval env.toEnvironment).val = 0 ∧
            (r2.2.eval env.toEnvironment).val = 1) then 1 else 0)
          (wordVal env.toEnvironment (r.1 ++ repWire 252 (rhsTop ns r.2)))
          hk (wordVal_lt env.toEnvironment d) (f2_val_lt _)
          (wordVal_lt env.toEnvironment n) (wordVal_lt env.toEnvironment c)
          (by
            have hlt := f2_val_lt ((rhsTop ns r.2).eval env.toEnvironment)
            omega)
          (by split_ifs <;> omega)
          hkdv hoc hns hrel.2
          (wordVal_lt env.toEnvironment (r2.1.push (lhsTop oc r2.2)))
          (wordVal_lt env.toEnvironment (r.1 ++ repWire 252 (rhsTop ns r.2)))
          hr_first
          (by
            rw [hr_second]
            have hlt := f2_val_lt ((rhsTop ns r.2).eval env.toEnvironment)
            have hco : 1 - (1 - ((rhsTop ns r.2).eval env.toEnvironment).val) =
                ((rhsTop ns r.2).eval env.toEnvironment).val := by omega
            rw [hco])
          hlhs
        exact assertEqWord_complete env (r2.1.push (lhsTop oc r2.2))
          (r.1 ++ repWire 252 (rhsTop ns r.2)) heq

end OptOrderWindow7BTruncRelation3
