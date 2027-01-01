import Solution.BabyJubJubScalarMulFixedBaseGF2.BitOneProof

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsKara

def reduced (w n : ℕ) : ℕ := n % (2^w+1)

def lut (w D C : ℕ) (u v h t : Wire) : Word w :=
  let d0 := reduced w D
  let d1 := reduced w (D+C)
  let d2 := reduced w (D+8)
  let d3 := reduced w (D+C+8)
  setBit0 (Vector.ofFn fun i : Fin w =>
    (bitScaleWord w 1 d0)[i.val] +
    (bitScaleWord w v (d0 ^^^ d1))[i.val] +
    (bitScaleWord w u (d0 ^^^ d2))[i.val] +
    (bitScaleWord w t (d0 ^^^ d1 ^^^ d2 ^^^ d3))[i.val]) h

theorem lut_affine {w D C : ℕ} {u v h t : Wire}
    (hu : Affine u) (hv : Affine v) (hh : Affine h) (ht : Affine t) :
    GF2Core.AffineW (lut w D C u v h t) := by
  apply affine_setBit0 _ hh
  intro i hi
  simp only [lut, Vector.getElem_ofFn]
  exact affine_add (affine_add (affine_add (affine_bitScaleWord w (affine_const 1) _ i hi)
    (affine_bitScaleWord w hv _ i hi)) (affine_bitScaleWord w hu _ i hi))
    (affine_bitScaleWord w ht _ i hi)

theorem lut_reads {n w D C : ℕ} {u v h t : Wire}
    (hu : Reads n u) (hv : Reads n v) (hh : Reads n h) (ht : Reads n t) :
    ReadsW n (lut w D C u v h t) := by
  apply reads_setBit0 _ hh
  intro i hi
  simp only [lut, Vector.getElem_ofFn]
  exact (((reads_bitScaleWord w (Reads.const n 1) _ i hi).add
    (reads_bitScaleWord w hv _ i hi)).add (reads_bitScaleWord w hu _ i hi)).add
    (reads_bitScaleWord w ht _ i hi)

theorem lut_selected (e : Environment K) {w D C : ℕ} (hw : 1 ≤ w)
    (u v h t : Wire) (ht : t.eval e = u.eval e * v.eval e) :
    wordVal e (lut w D C u v h t) =
      wordVal e (setBit0 (bitScaleWord w 1
        (reduced w (D + (v.eval e).val * C + (u.eval e).val * 8))) h) := by
  apply wordVal_ext
  intro i hi
  by_cases hi0 : i = 0
  · simp [lut, setBit0, hi0]
  cases h0 : (reduced w D).testBit i <;> cases h1 : (reduced w (D+C)).testBit i <;>
  cases h2 : (reduced w (D+8)).testBit i <;> cases h3 : (reduced w (D+C+8)).testBit i <;>
  rcases f2_cases (u.eval e) with hu | hu <;>
  rcases f2_cases (v.eval e) with hv | hv <;>
    simp [lut, setBit0, hi0, bitScaleWord, Expression.eval, ht, hu, hv,
      Nat.testBit_xor, h0, h1, h2, h3, show (1 : K).val = 1 by decide,
      show (1 : K) + 1 = 0 by decide]

theorem lut_value (e : Environment K) {w D C : ℕ} (hw : 1 ≤ w)
    (v0 : reduced w D < 2^w) (v1 : reduced w (D+C) < 2^w)
    (v2 : reduced w (D+8) < 2^w) (v3 : reduced w (D+C+8) < 2^w)
    (b0 : (reduced w D).testBit 0 = false) (b1 : (reduced w (D+C)).testBit 0 = false)
    (b2 : (reduced w (D+8)).testBit 0 = false) (b3 : (reduced w (D+C+8)).testBit 0 = false)
    (u v h t : Wire) (ht : t.eval e = u.eval e * v.eval e) :
    wordVal e (lut w D C u v h t) =
      reduced w (D + (v.eval e).val*C + (u.eval e).val*8) + (h.eval e).val := by
  rw [lut_selected e hw u v h t ht]
  let n := reduced w (D + (v.eval e).val*C + (u.eval e).val*8)
  have hn : n < 2^w := by
    rcases f2_cases (u.eval e) with hu | hu <;>
    rcases f2_cases (v.eval e) with hv | hv <;>
      first | (simpa [n, hu, hv, show (1 : K).val = 1 by decide, Nat.add_assoc] using v0)
            | (simpa [n, hu, hv, show (1 : K).val = 1 by decide, Nat.add_assoc] using v1)
            | (simpa [n, hu, hv, show (1 : K).val = 1 by decide, Nat.add_assoc] using v2)
            | (simpa [n, hu, hv, show (1 : K).val = 1 by decide, Nat.add_assoc] using v3)
  have hb : n.testBit 0 = false := by
    rcases f2_cases (u.eval e) with hu | hu <;>
    rcases f2_cases (v.eval e) with hv | hv <;>
      first | (simpa [n, hu, hv, show (1 : K).val = 1 by decide, Nat.add_assoc] using b0)
            | (simpa [n, hu, hv, show (1 : K).val = 1 by decide, Nat.add_assoc] using b1)
            | (simpa [n, hu, hv, show (1 : K).val = 1 by decide, Nat.add_assoc] using b2)
            | (simpa [n, hu, hv, show (1 : K).val = 1 by decide, Nat.add_assoc] using b3)
  have hs := wordVal_setBit0 e (m := w) (by omega) (bitScaleWord w 1 n) h
  have hz : ((bitScaleWord w 1 n)[0]'(by omega)).eval e = 0 := by
    simp [bitScaleWord, hb, Expression.eval]
  rw [hz, wordVal_bitScaleWord, Nat.mod_eq_of_lt hn] at hs
  simp only [Expression.eval, show (0 : K).val = 0 by decide, show (1 : K).val = 1 by decide,
    Nat.zero_mul, Nat.add_zero, Nat.one_mul, pow_zero] at hs
  simpa [n] using hs

theorem old_lut_u (e : Environment K) {w C : ℕ} (hw : 4 ≤ w)
    (hb : (Joint.base w C).testBit 3 = false)
    (ha : (Joint.alt w C).testBit 3 = false) (u v : Wire) :
    ((Joint.exposedLut w C u v)[3]'(by omega)).eval e = u.eval e := by
  exact Joint.exposed_lut_three e hw hb ha u v

end Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct
