import Solution.BabyJubJubScalarMulGF2.BitOneProof
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace Solution.BabyJubJubScalarMulGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsKara LowWordTarget

def lut (w D C : ℕ) (u v h t : Wire) : Word w :=
  setBit (Vector.ofFn fun i : Fin w =>
    (bitScaleWord w 1 D)[i.val] +
    (bitScaleWord w v (D ^^^ (D+C)))[i.val] +
    (bitScaleWord w u (D ^^^ (D+8)))[i.val] +
    (bitScaleWord w t (D ^^^ (D+C) ^^^ (D+8) ^^^ (D+C+8)))[i.val]) 1 h

theorem lut_affine {w D C : ℕ} {u v h t : Wire}
    (hu : Affine u) (hv : Affine v) (hh : Affine h) (ht : Affine t) :
    GF2Core.AffineW (lut w D C u v h t) := by
  apply affine_setBit _ hh
  intro i hi
  simp only [lut, Vector.getElem_ofFn]
  exact affine_add (affine_add (affine_add (affine_bitScaleWord w (affine_const 1) D i hi)
    (affine_bitScaleWord w hv _ i hi)) (affine_bitScaleWord w hu _ i hi))
    (affine_bitScaleWord w ht _ i hi)

theorem lut_reads {n w D C : ℕ} {u v h t : Wire}
    (hu : Reads n u) (hv : Reads n v) (hh : Reads n h) (ht : Reads n t) :
    ReadsW n (lut w D C u v h t) := by
  apply reads_setBit _ hh
  intro i hi
  simp only [lut, Vector.getElem_ofFn]
  exact (((reads_bitScaleWord w (Reads.const n 1) D i hi).add
    (reads_bitScaleWord w hv _ i hi)).add (reads_bitScaleWord w hu _ i hi)).add
    (reads_bitScaleWord w ht _ i hi)

theorem lut_selected (e : Environment K) {w D C : ℕ} (hw : 2 ≤ w)
    (u v h t : Wire) (ht : t.eval e = u.eval e * v.eval e) :
    wordVal e (lut w D C u v h t) =
      wordVal e (setBit (bitScaleWord w 1
        (D + (v.eval e).val * C + (u.eval e).val * 8)) 1 h) := by
  apply wordVal_ext
  intro i hi
  by_cases hi1 : i = 1
  · simp [lut, setBit, hi1]
  cases h0 : D.testBit i <;> cases h1 : (D+C).testBit i <;>
  cases h2 : (D+8).testBit i <;> cases h3 : (D+C+8).testBit i <;>
  rcases f2_cases (u.eval e) with hu | hu <;>
  rcases f2_cases (v.eval e) with hv | hv <;>
    simp [lut, setBit, hi1, bitScaleWord, Expression.eval, ht, hu, hv,
      Nat.testBit_xor, h0, h1, h2, h3, show (1 : K).val = 1 by decide,
      show (1 : K) + 1 = 0 by decide]

theorem lut_value (e : Environment K) {w D C : ℕ} (hw : 2 ≤ w)
    (bound : D+C+8 < 2^w)
    (b0 : D.testBit 1 = false) (b1 : (D+C).testBit 1 = false)
    (b2 : (D+8).testBit 1 = false) (b3 : (D+C+8).testBit 1 = false)
    (u v h t : Wire) (ht : t.eval e = u.eval e * v.eval e) :
    wordVal e (lut w D C u v h t) =
      D + (v.eval e).val*C + (u.eval e).val*8 + (h.eval e).val*2 := by
  rw [lut_selected e hw u v h t ht]
  let n := D + (v.eval e).val*C + (u.eval e).val*8
  have hn : n < 2^w := by
    rcases f2_cases (u.eval e) with hu | hu <;>
    rcases f2_cases (v.eval e) with hv | hv <;>
      simp [n, hu, hv, show (1 : K).val = 1 by decide] <;> omega
  have hb : n.testBit 1 = false := by
    rcases f2_cases (u.eval e) with hu | hu <;>
    rcases f2_cases (v.eval e) with hv | hv <;>
      simpa [n, hu, hv, show (1 : K).val = 1 by decide, Nat.add_assoc] using
        (by first | exact b0 | exact b1 | exact b2 | exact b3)
  have hs := wordVal_setBit e (w := w) (j := 1) (by omega) (bitScaleWord w 1 n) h
  have hz : ((bitScaleWord w 1 n)[1]'(by omega)).eval e = 0 := by
    simp [bitScaleWord, hb, Expression.eval]
  rw [hz, wordVal_bitScaleWord, Nat.mod_eq_of_lt hn] at hs
  simp only [Expression.eval, show (0 : K).val = 0 by decide, show (1 : K).val = 1 by decide,
    Nat.zero_mul, Nat.add_zero, Nat.one_mul, pow_one] at hs
  simpa [n] using hs

theorem old_lut_u (e : Environment K) {w C : ℕ} (hw : 4 ≤ w)
    (hb : (Joint.base w C).testBit 3 = false)
    (ha : (Joint.alt w C).testBit 3 = false) (u v : Wire) :
    ((Joint.exposedLut w C u v)[3]'(by omega)).eval e = u.eval e := by
  exact Joint.exposed_lut_three e hw hb ha u v

end Solution.BabyJubJubScalarMulGF2.OneProduct
