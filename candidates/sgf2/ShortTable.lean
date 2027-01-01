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
import Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortLookup


section


namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 1600000

/- The nonzero axis entries cost two doubles and two additions.
   A third double supplies the (2,2) entry from (1,1). -/

def project (m : MontRnsWire) : MontWire := (m.1, m.2.1, m.2.2.1)

theorem project_affine {m : MontRnsWire} (hm : AffineMR m) : AffineM (project m) :=
  ⟨hm.1, hm.2.1, hm.2.2.1⟩

theorem project_reads {k : ℕ} {m : MontRnsWire} (hm : ReadsMR k m) : ReadsM k (project m) :=
  ⟨hm.1, hm.2.1, hm.2.2.1⟩

theorem project_valid {env : Environment K} {P : Point} {m : MontRnsWire}
    (hm : WeierRnsWireValid env P m) : WeierWireValid env P (project m) :=
  ⟨hm.1, hm.2.1, hm.2.2.1⟩

theorem countParts (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl

end Solution.BabyJubJubScalarMulGF2.Short

end

section



namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- The same two wires address the cached table and supply a radix-four digit. -/
def digit (n : Word 126) (i : ℕ) (hi : i < 63) : Word 2 :=
  Vector.ofFn fun j => n[2*i+j.val]'(by omega)

theorem digit_ok {W : Wire → Prop} {n : Word 126} (i : ℕ) (hi : i < 63)
    (hn : ∀ j (hj : j < 126), W n[j]) :
    ∀ j (hj : j < 2), W (digit n i hi)[j] := by
  intro j hj
  simp only [digit, Vector.getElem_ofFn]
  exact hn _ _

theorem digit_val (e : Environment K) (n : Word 126) (i : ℕ) (hi : i < 63) :
    wordVal e (digit n i hi) = wordVal e n / 2^(2*i) % 4 := by
  rw [two_bits e]
  simp only [digit, Vector.getElem_ofFn, Nat.add_zero]
  rw [← GF2Signed5Recode.wordVal_bit_at', ← GF2Signed5Recode.wordVal_bit_at',
      Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem digit_step (e : Environment K) (n : Word 126) (i : ℕ) (hi : i < 63) :
    4 * (wordVal e n / 2^(2*(i+1))) + wordVal e (digit n i hi) =
      wordVal e n / 2^(2*i) := by
  rw [digit_val, Nat.mul_add, Nat.mul_one, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  omega

theorem digit_top (e : Environment K) (n : Word 126) :
    wordVal e (digit n 62 (by decide)) = wordVal e n / 2^(2*62) := by
  rw [digit_val, Nat.mod_eq_of_lt]
  have h := wordVal_lt e n
  omega

end Solution.BabyJubJubScalarMulGF2.Short

end
