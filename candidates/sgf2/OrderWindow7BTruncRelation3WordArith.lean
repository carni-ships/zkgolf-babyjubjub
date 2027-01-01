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
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncRelation3Base
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

namespace OptOrderWindow7BTruncRelation3
open OptOrderWindow7BTrunc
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

/-- Top bit of a 378-bit word. -/
def top378 (w : Word 378) : Wire := w[377]

/-- Top bit of a 127-bit word. -/
def top127 (w : Word 127) : Wire := w[126]

/-- Pop decomposition of a 378-bit word with the top bit named `top378`. -/
theorem wordVal_pop_top378 (env : Environment K) (w : Word 378) :
    wordVal env w = wordVal env w.pop + 2^377 * ((top378 w).eval env).val :=
  wordVal_pop env w

/-- Pop decomposition of a 127-bit word with the top bit named `top127`. -/
theorem wordVal_pop_top127 (env : Environment K) (w : Word 127) :
    wordVal env w = wordVal env w.pop + 2^126 * ((top127 w).eval env).val :=
  wordVal_pop env w

/-- Free affine top bit of the 378-bit left-hand difference. -/
def lhsTop (oc : Word 378) (c : Wire) : Wire := (1 : Wire) + c + top378 oc

/-- Free affine top bit of the 127-bit right-hand difference. -/
def rhsTop (ns : Word 126) (c : Wire) : Wire :=
  (1 : Wire) + c + top127 (shlWord 1 ns : Word 127)

/-- A 378-bit word below `2^377` has zero top bit. -/
theorem top_bit_val_zero (env : Environment K) (kd : Word 378)
    (h : wordVal env kd < 2^377) :
    ((top378 kd).eval env).val = 0 := by
  have hkdp := wordVal_pop_top378 env kd
  have hpop := wordVal_lt env kd.pop
  have hb := f2_val_lt ((top378 kd).eval env)
  rcases (by omega : ((top378 kd).eval env).val = 0 ∨ ((top378 kd).eval env).val = 1) with h0 | h1
  · exact h0
  · exfalso
    rw [h1, Nat.mul_one] at hkdp
    omega

/-- A 378-bit word below `2^377` has the same value as its pop. -/
theorem pop_eq_of_lt (env : Environment K) (kd : Word 378)
    (h : wordVal env kd < 2^377) :
    wordVal env kd.pop = wordVal env kd := by
  have hkdp := wordVal_pop_top378 env kd
  have htop := top_bit_val_zero env kd h
  rw [htop, Nat.mul_zero, Nat.add_zero] at hkdp
  exact hkdp.symm

/-- Arithmetic value of the reconstructed 378-bit left-hand difference. -/
theorem lhs_word_value (env : Environment K) (kd oc : Word 378) (r2 : Word 377 × Wire)
    (hkdpop : wordVal env kd.pop = wordVal env kd)
    (hr2 : wordVal env kd.pop + 2^377 =
      wordVal env r2.1 + wordVal env oc.pop + 2^377 * (r2.2.eval env).val) :
    wordVal env kd + 2^378 =
      wordVal env (r2.1.push (lhsTop oc r2.2)) + wordVal env oc +
        2^378 * (if (((top378 oc).eval env).val = 0 ∧ (r2.2.eval env).val = 1) then 1 else 0) := by
  have hhL : ((lhsTop oc r2.2).eval env).val =
      if (r2.2.eval env).val = ((top378 oc).eval env).val then 1 else 0 :=
    expr_three_val env r2.2 (top378 oc)
  have hLpush : wordVal env (r2.1.push (lhsTop oc r2.2)) =
      wordVal env r2.1 + 2^377 * ((lhsTop oc r2.2).eval env).val := by
    rw [wordVal_push]
  have hocPop := wordVal_pop_top378 env oc
  have hLtop := lhs_top_arith
    (wordVal env kd.pop) (wordVal env oc.pop) (wordVal env r2.1)
    (r2.2.eval env).val (((top378 oc).eval env).val)
    (((lhsTop oc r2.2).eval env).val)
    (wordVal_lt env kd.pop) (wordVal_lt env oc.pop) (wordVal_lt env r2.1)
    (f2_val_lt _) (f2_val_lt _) hhL hr2
  rw [hkdpop] at hLtop
  rw [hLpush, hocPop]
  exact hLtop

/-- Arithmetic value of the reconstructed 127-bit right-hand difference. -/
theorem rhs_word_value_first (env : Environment K) (n ns : Word 126) (s : Wire)
    (r : Word 126 × Wire)
    (hns : wordVal env ns = (s.eval env).val * wordVal env n)
    (hr : wordVal env n + 2^126 =
      wordVal env r.1 + wordVal env ((shlWord 1 ns : Word 127)).pop +
        2^126 * (r.2.eval env).val) :
    wordVal env n + 2^127 =
      (wordVal env r.1 + 2^126 * ((rhsTop ns r.2).eval env).val) +
        2 * wordVal env ns + 2^127 * (1 - ((rhsTop ns r.2).eval env).val) := by
  have hbs := wordVal_pop_top127 env (shlWord 1 ns : Word 127)
  have hbsval : wordVal env (shlWord 1 ns : Word 127) = 2 * wordVal env ns := by
    rw [wordVal_shlWord]; norm_num
  have hB : wordVal env ((shlWord 1 ns : Word 127)).pop +
      2^126 * ((top127 (shlWord 1 ns : Word 127)).eval env).val =
      2 * wordVal env ns := by
    rw [← hbs, hbsval]
  have hhR : ((rhsTop ns r.2).eval env).val =
      if (r.2.eval env).val = ((top127 (shlWord 1 ns : Word 127)).eval env).val then 1 else 0 :=
    expr_three_val env r.2 (top127 (shlWord 1 ns : Word 127))
  have hr_top := rhs_top_arith
    (wordVal env n) (wordVal env ((shlWord 1 ns : Word 127)).pop) (wordVal env r.1)
    (r.2.eval env).val (((top127 (shlWord 1 ns : Word 127)).eval env).val)
    (((rhsTop ns r.2).eval env).val)
    (wordVal_lt env n) (wordVal_lt env _) (wordVal_lt env r.1)
    (f2_val_lt _) (f2_val_lt _) hhR
    (fun hb1 => rhs_top_reach env n ns s r hns hr hb1) hr
  have h1 := hr_top.1
  rw [hB] at h1
  exact h1

/-- Arithmetic value of the replicated 378-bit right-hand word. -/
theorem rhs_word_value_second (env : Environment K) (n ns : Word 126) (s : Wire)
    (r : Word 126 × Wire)
    (hns : wordVal env ns = (s.eval env).val * wordVal env n)
    (hr : wordVal env n + 2^126 =
      wordVal env r.1 + wordVal env ((shlWord 1 ns : Word 127)).pop +
        2^126 * (r.2.eval env).val) :
    wordVal env (r.1 ++ repWire 252 (rhsTop ns r.2)) =
      (wordVal env r.1 + 2^126 * ((rhsTop ns r.2).eval env).val) +
        2^127 * (((rhsTop ns r.2).eval env).val * (2^251 - 1)) := by
  have hbs := wordVal_pop_top127 env (shlWord 1 ns : Word 127)
  have hbsval : wordVal env (shlWord 1 ns : Word 127) = 2 * wordVal env ns := by
    rw [wordVal_shlWord]; norm_num
  have hhR : ((rhsTop ns r.2).eval env).val =
      if (r.2.eval env).val = ((top127 (shlWord 1 ns : Word 127)).eval env).val then 1 else 0 :=
    expr_three_val env r.2 (top127 (shlWord 1 ns : Word 127))
  have hRrhs : wordVal env (r.1 ++ repWire 252 (rhsTop ns r.2)) =
      wordVal env r.1 + 2^126 * (((rhsTop ns r.2).eval env).val * (2^252 - 1)) := by
    rw [wordVal_append, wordVal_repWire]
  have hr_top := rhs_top_arith
    (wordVal env n) (wordVal env ((shlWord 1 ns : Word 127)).pop) (wordVal env r.1)
    (r.2.eval env).val (((top127 (shlWord 1 ns : Word 127)).eval env).val)
    (((rhsTop ns r.2).eval env).val)
    (wordVal_lt env n) (wordVal_lt env _) (wordVal_lt env r.1)
    (f2_val_lt _) (f2_val_lt _) hhR
    (fun hb1 => rhs_top_reach env n ns s r hns hr hb1) hr
  rw [hRrhs]
  have h2 := hr_top.2
  have hassoc : 2^126 * (((rhsTop ns r.2).eval env).val * (2^252 - 1)) =
      2^126 * ((rhsTop ns r.2).eval env).val * (2^252 - 1) := by
    rw [Nat.mul_assoc]
  rw [hassoc]
  exact h2

end OptOrderWindow7BTruncRelation3
