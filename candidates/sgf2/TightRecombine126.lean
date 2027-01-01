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
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

namespace OptTightRecombine126
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba254

set_option maxRecDepth 8192













theorem recombine_value (env : Environment K) (a : Word 256) (b : Word 126)
    (lo hi : Word 256) (upper : Word 250)
    (hlo : wordVal env lo = wordVal env (sliceWord 0 128 a) * wordVal env (zextWord b 2))
    (hhi : wordVal env hi = wordVal env (sliceWord 128 128 a) * wordVal env (zextWord b 2))
    (hbound : wordVal env hi < 2^249)
    (hu : wordVal env upper = wordVal env (zextWord (sliceWord 128 128 lo) 121) + wordVal env (sliceWord 0 249 hi)) :
    wordVal env (sliceWord 0 128 lo ++ upper) = wordVal env a * wordVal env b := by
  have hs : wordVal env (sliceWord 0 249 hi) = wordVal env hi := by
    have hm : wordVal env (sliceWord 0 249 hi) ≡ wordVal env hi [MOD 2^249] := by
      exact_mod_cast wordVal_sliceWord_zero env 249 hi (by omega)
    exact Nat.ModEq.eq_of_lt_of_lt hm (wordVal_lt env _) hbound
  rw [wordVal_append, hu, wordVal_zextWord, hs, hhi, wordVal_zextWord]
  have hslo := wordVal_split2w env (w := 128) lo
  have hsa := wordVal_split2w env (w := 128) a
  rw [hlo, wordVal_zextWord] at hslo
  nlinarith


theorem high_product_bound (env : Environment K) (a : Word 256) (b : Word 126)
    (hi : Word 256) (ha : wordVal env a < 2^251)
    (hhi : wordVal env hi = wordVal env (sliceWord 128 128 a) * wordVal env (zextWord b 2)) :
    wordVal env hi < 2^249 := by
  have hs := wordVal_split2w env (w := 128) a
  have hb := wordVal_lt env b
  have hhigh : wordVal env (sliceWord 128 128 a) < 2^123 := by
    norm_num at ha hs ⊢
    omega
  rw [hhi, wordVal_zextWord]
  have hp := Nat.mul_le_mul (show wordVal env (sliceWord 128 128 a) ≤ 2^123-1 by omega)
    (show wordVal env b ≤ 2^126-1 by omega)
  norm_num at hp ⊢
  omega











end OptTightRecombine126
