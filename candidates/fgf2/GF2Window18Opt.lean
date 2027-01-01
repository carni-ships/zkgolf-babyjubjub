import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
import Solution.BabyJubJubScalarMulFixedBaseGF2.Progression
import Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface

/-!
The first lookup covers the high 16 bits and includes the order-four point.
Four 16-bit and ten 17-bit signed windows cover the low 234 bits.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt

set_option maxRecDepth 4096

open Challenge.F2Bits
open Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface
open Specs.BabyJubJub (q Fq Point base8 scalarBits OnCurve)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GroupLaw
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith

def base0Point13 : Point := Specs.BabyJubJub.add (smul (2 ^ 234) G_half) P4

private def initialCache := Progression.initialRows 16

def win0Table (j : Fin 65536) : ℕ × ℕ := initialCache.get j

theorem win0Table_spec (j : Fin 65536) :
    (win0Table j).1 < q ∧ (win0Table j).2 < q ∧
    edToMont (Specs.BabyJubJub.add base0Point13 (smul j.val (smul (2 ^ 235) G_half))) =
      ⟨(win0Table j).1, (win0Table j).2⟩ :=
  Progression.initial_spec 16 j

private def signedCache : Vector (Vector (ℕ × ℕ) 32768) 4 :=
  Vector.ofFn (fun i => Progression.signedRows 15 (16 * i.val))

def winTable14 (i : Fin 4) (j : Fin 32768) : ℕ × ℕ := signedCache[i.val].get j

theorem winTable14_spec (i : Fin 4) (j : Fin 32768) :
    (winTable14 i j).1 < q ∧ (winTable14 i j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ (16 * i.val)) G_half ≠ Specs.BabyJubJub.zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ (16 * i.val)) G_half) =
      ⟨(winTable14 i j).1, (winTable14 i j).2⟩ := by
  unfold winTable14 signedCache
  rw [Vector.getElem_ofFn]
  exact Progression.signed_spec 15 (16 * i.val) (by decide) (by omega) j

private def signedCache17 : Vector (Vector (ℕ × ℕ) 65536) 10 :=
  Vector.ofFn (fun i => Progression.signedRows 16 (64 + 17 * i.val))

def winTable15 (i : Fin 10) (j : Fin 65536) : ℕ × ℕ := signedCache17[i.val].get j

theorem winTable15_spec (i : Fin 10) (j : Fin 65536) :
    (winTable15 i j).1 < q ∧ (winTable15 i j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ (64 + 17 * i.val)) G_half ≠ Specs.BabyJubJub.zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ (64 + 17 * i.val)) G_half) =
      ⟨(winTable15 i j).1, (winTable15 i j).2⟩ := by
  unfold winTable15 signedCache17
  rw [Vector.getElem_ofFn]
  exact Progression.signed_spec 16 (64 + 17 * i.val) (by decide) (by omega) j

def zsmulG (z : ℤ) : Point :=
  if 0 ≤ z then smul z.toNat G_half else edNeg (smul (-z).toNat G_half)

theorem zsmulG_inSubgroup (z : ℤ) : InSubgroupG (zsmulG z) := by
  unfold zsmulG
  split_ifs
  · exact smul_G_half_inSubgroup _
  · exact edNeg_inSubgroup (smul_G_half_inSubgroup _)

private theorem smul_add_edNeg_cancel {P : Point} (hP : OnCurve P) (a b : ℕ) :
    Specs.BabyJubJub.add (smul (a + b) P) (edNeg (smul b P)) = smul a P := by
  rw [smul_add hP, add_assoc (smul_onCurve hP a) (smul_onCurve hP b) (edNeg_onCurve (smul_onCurve hP b)),
      add_edNeg (smul_onCurve hP b), GroupLaw.add_zero]

private theorem edNeg_add_edNeg {P Q : Point} (hP : OnCurve P) (hQ : OnCurve Q) :
    Specs.BabyJubJub.add (edNeg P) (edNeg Q) = edNeg (Specs.BabyJubJub.add P Q) := by
  have h1 : Specs.BabyJubJub.add (Specs.BabyJubJub.add P Q)
      (Specs.BabyJubJub.add (edNeg P) (edNeg Q)) = Specs.BabyJubJub.zero := by
    rw [add_assoc hP hQ (add_onCurve (edNeg_onCurve hP) (edNeg_onCurve hQ)),
        ← add_assoc hQ (edNeg_onCurve hP) (edNeg_onCurve hQ),
        GroupLaw.add_comm Q (edNeg P),
        add_assoc (edNeg_onCurve hP) hQ (edNeg_onCurve hQ),
        add_edNeg hQ, GroupLaw.add_zero, add_edNeg hP]
  have h2 := congrArg (fun R => Specs.BabyJubJub.add (edNeg (Specs.BabyJubJub.add P Q)) R) h1
  rw [← add_assoc (edNeg_onCurve (add_onCurve hP hQ)) (add_onCurve hP hQ)
        (add_onCurve (edNeg_onCurve hP) (edNeg_onCurve hQ)),
      GroupLaw.add_comm (edNeg (Specs.BabyJubJub.add P Q)) (Specs.BabyJubJub.add P Q),
      add_edNeg (add_onCurve hP hQ), GroupLaw.zero_add, GroupLaw.add_zero] at h2
  exact h2

theorem zsmulG_add (a b : ℤ) : Specs.BabyJubJub.add (zsmulG a) (zsmulG b) = zsmulG (a + b) := by
  unfold zsmulG
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [← smul_add G_half_onCurve]
    congr 1; omega
  · by_cases hab : 0 ≤ a + b
    · simp only [ha, hb, hab, ↓reduceIte]
      have heq : a.toNat = (a + b).toNat + (-b).toNat := by omega
      rw [heq, smul_add_edNeg_cancel G_half_onCurve]
    · simp only [ha, hb, hab, ↓reduceIte]
      have heq : (-b).toNat = (-(a + b)).toNat + a.toNat := by omega
      rw [heq, smul_add G_half_onCurve,
          ← edNeg_add_edNeg (smul_onCurve G_half_onCurve _) (smul_onCurve G_half_onCurve _),
          GroupLaw.add_comm (smul a.toNat G_half),
          add_assoc (edNeg_onCurve (smul_onCurve G_half_onCurve _))
            (edNeg_onCurve (smul_onCurve G_half_onCurve _)) (smul_onCurve G_half_onCurve _),
          GroupLaw.add_comm (edNeg (smul a.toNat G_half)), add_edNeg (smul_onCurve G_half_onCurve _),
          GroupLaw.add_zero]
  · by_cases hab : 0 ≤ a + b
    · simp only [ha, hb, hab, ↓reduceIte]
      rw [GroupLaw.add_comm]
      have heq : b.toNat = (a + b).toNat + (-a).toNat := by omega
      rw [heq, smul_add_edNeg_cancel G_half_onCurve]
    · simp only [ha, hb, hab, ↓reduceIte]
      rw [GroupLaw.add_comm]
      have heq : (-a).toNat = (-(a + b)).toNat + b.toNat := by omega
      rw [heq, smul_add G_half_onCurve,
          ← edNeg_add_edNeg (smul_onCurve G_half_onCurve _) (smul_onCurve G_half_onCurve _),
          GroupLaw.add_comm (smul b.toNat G_half),
          add_assoc (edNeg_onCurve (smul_onCurve G_half_onCurve _))
            (edNeg_onCurve (smul_onCurve G_half_onCurve _)) (smul_onCurve G_half_onCurve _),
          GroupLaw.add_comm (edNeg (smul b.toNat G_half)), add_edNeg (smul_onCurve G_half_onCurve _),
          GroupLaw.add_zero]
  · have hab : ¬ (0 ≤ a + b) := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [edNeg_add_edNeg (smul_onCurve G_half_onCurve _) (smul_onCurve G_half_onCurve _),
        ← smul_add G_half_onCurve]
    congr 2; omega

theorem add_coset_zsmulG (a b : ℤ) :
    Specs.BabyJubJub.add (Specs.BabyJubJub.add (zsmulG a) P4) (zsmulG b) =
      Specs.BabyJubJub.add (zsmulG (a + b)) P4 := by
  rw [add_assoc (zsmulG_inSubgroup a).1 P4_onCurve (zsmulG_inSubgroup b).1,
      GroupLaw.add_comm P4 (zsmulG b),
      ← add_assoc (zsmulG_inSubgroup a).1 (zsmulG_inSubgroup b).1 P4_onCurve,
      zsmulG_add]

def sliceNat (k off w : ℕ) : ℕ := (k / 2 ^ off) % 2 ^ w
def winSign (k off w : ℕ) : Bool := k.testBit (off + (w - 1))
def winMag (k off w : ℕ) : ℕ :=
  let low := (k / 2 ^ off) % 2 ^ (w - 1)
  if winSign k off w then low else (2 ^ (w - 1) - 1) - low

theorem winMag_lt (k off w : ℕ) : winMag k off w < 2 ^ (w - 1) := by
  unfold winMag
  have hlt : (k / 2 ^ off) % 2 ^ (w - 1) < 2 ^ (w - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  dsimp only; split_ifs <;> omega

theorem signedOdd_eq (k off w : ℕ) (hw : 1 ≤ w) :
    (if winSign k off w then (1 : ℤ) else -1) * (2 * (winMag k off w : ℤ) + 1) =
      2 * (sliceNat k off w : ℤ) - ((2 ^ w : ℤ) - 1) := by
  have hw1 : w = (w - 1) + 1 := by omega
  have hpow : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) := by conv_lhs => rw [hw1]; rw [pow_succ, mul_comm]
  have hpowZ : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by exact_mod_cast hpow
  have htb : winSign k off w = decide ((sliceNat k off w) ≥ 2 ^ (w - 1)) := by
    unfold winSign sliceNat
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv1 : k / 2 ^ (off + (w - 1)) = (k / 2 ^ off) / 2 ^ (w - 1) := by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [hdiv1]
    have hdm : ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) / 2 ^ (w - 1) = ((k / 2 ^ off) / 2 ^ (w - 1)) % 2 := by
      rw [mul_comm, Nat.mod_mul_right_div_self]
    rw [hpow]
    have hlt := Nat.mod_lt (k / 2 ^ off) (show 0 < 2 * 2 ^ (w - 1) by positivity)
    by_cases hge : (k / 2 ^ off) % (2 * 2 ^ (w - 1)) ≥ 2 ^ (w - 1)
    · have hq1 : ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) / 2 ^ (w - 1) = 1 := by
        have h1 := Nat.div_add_mod ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) (2 ^ (w - 1))
        have h2 := Nat.mod_lt ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) (Nat.two_pow_pos (w - 1))
        have hlt2 : (k / 2 ^ off) % (2 * 2 ^ (w - 1)) / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm (2 ^ (w - 1)) 2]; exact hlt)
        have hge1 : 1 ≤ (k / 2 ^ off) % (2 * 2 ^ (w - 1)) / 2 ^ (w - 1) := Nat.div_pos hge (Nat.two_pow_pos _)
        omega
      rw [← hdm, hq1]; simp [hge]
    · have hq0 : ((k / 2 ^ off) % (2 * 2 ^ (w - 1))) / 2 ^ (w - 1) = 0 :=
        Nat.div_eq_of_lt (by omega)
      rw [← hdm, hq0]; simp [hge]
  have hlow : (k / 2 ^ off) % 2 ^ (w - 1) = sliceNat k off w % 2 ^ (w - 1) := by
    unfold sliceNat; rw [hpow, Nat.mod_mul_left_mod]
  have hsl_lt : sliceNat k off w < 2 * 2 ^ (w - 1) := by
    unfold sliceNat; rw [← hpow]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold winMag
  cases hs : winSign k off w
  · rw [hs] at htb
    have hlt : sliceNat k off w < 2 ^ (w - 1) := by simp at htb; omega
    have hlow_eq : (k / 2 ^ off) % 2 ^ (w - 1) = sliceNat k off w := by
      rw [hlow, Nat.mod_eq_of_lt hlt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : ((2 ^ (w - 1) - 1 - (k / 2 ^ off) % 2 ^ (w - 1) : ℕ) : ℤ) =
        (2 : ℤ) ^ (w - 1) - 1 - (sliceNat k off w : ℤ) := by
      rw [hlow_eq, Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
    rw [hsub, hpowZ]; ring
  · rw [hs] at htb
    have hge : sliceNat k off w ≥ 2 ^ (w - 1) := by simpa using htb.symm
    have hlow_eq : (k / 2 ^ off) % 2 ^ (w - 1) = sliceNat k off w - 2 ^ (w - 1) := by
      rw [hlow]
      have : sliceNat k off w = (sliceNat k off w - 2 ^ (w - 1)) + 2 ^ (w - 1) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [↓reduceIte]
    have hcast : (((k / 2 ^ off) % 2 ^ (w - 1) : ℕ) : ℤ) = (sliceNat k off w : ℤ) - (2 : ℤ) ^ (w - 1) := by
      rw [hlow_eq, Nat.cast_sub hge]; push_cast; ring
    rw [hcast, hpowZ]; ring

def winOff (m : ℕ) : ℕ :=
  if m = 0 then 234 else if m ≤ 4 then 16 * (m - 1) else 64 + 17 * (m - 5)

def winW (m : ℕ) : ℕ :=
  if m = 0 then 16 else if m ≤ 4 then 16 else 17

def winEnd (m : ℕ) : ℕ :=
  if m ≤ 4 then 16 * m else 64 + 17 * (m - 4)

def foldCoeff (k : ℕ) : ℕ → ℤ
  | 0 => (2 * (sliceNat k 234 16 : ℤ) + 1) * (2 : ℤ)^234
  | m + 1 => foldCoeff k m +
      (if winSign k (winOff (m + 1)) (winW (m + 1)) then (1 : ℤ) else -1) *
        (2 * (winMag k (winOff (m + 1)) (winW (m + 1)) : ℤ) + 1) * (2 : ℤ) ^ (winOff (m + 1))

theorem foldCoeff_eq (k : ℕ) (m : ℕ) (hm : m ≤ 14) :
    foldCoeff k m = (2 * (sliceNat k 234 16 : ℤ) + 1) * (2 : ℤ)^234 +
      2 * ((k % 2 ^ (winEnd m)) : ℤ) - ((2 : ℤ) ^ (winEnd m) - 1) := by
  induction m with
  | zero => simp [foldCoeff, winEnd]
  | succ m ih =>
    unfold foldCoeff
    have hw1 : 1 ≤ winW (m + 1) := by unfold winW; split_ifs <;> omega
    rw [ih (by omega), signedOdd_eq k (winOff (m + 1)) (winW (m + 1)) hw1]
    have hend : winEnd (m + 1) = winEnd m + winW (m + 1) := by
      have hm' : m ≤ 13 := by omega
      interval_cases m <;> decide
    have hoff : winOff (m + 1) = winEnd m := by
      have hm' : m ≤ 13 := by omega
      interval_cases m <;> decide
    have hsplit : k % 2 ^ (winEnd (m + 1)) =
        k % 2 ^ (winEnd m) + sliceNat k (winOff (m + 1)) (winW (m + 1)) * 2 ^ (winOff (m + 1)) := by
      unfold sliceNat
      have hpow : 2 ^ (winEnd (m + 1)) = 2 ^ (winEnd m) * 2 ^ (winW (m + 1)) := by rw [hend, pow_add]
      rw [hpow, hoff, Nat.mod_mul, mul_comm (2 ^ (winEnd m))]
    have hpow2 : (2 : ℤ) ^ (winEnd (m + 1)) = (2 : ℤ) ^ (winW (m + 1)) * (2 : ℤ) ^ (winOff (m + 1)) := by
      rw [hend, hoff, mul_comm, pow_add]
    have hsplitZ : ((k % 2 ^ (winEnd (m + 1)) : ℕ) : ℤ) =
        ((k % 2 ^ (winEnd m) : ℕ) : ℤ) + (sliceNat k (winOff (m + 1)) (winW (m + 1)) : ℤ) * (2 : ℤ) ^ (winOff (m + 1)) := by
      exact_mod_cast hsplit
    push_cast at hsplitZ
    rw [hsplitZ, hpow2, ← hoff]; ring

theorem finalCoeff_eq (k : ℕ) (hk : k < 2 ^ 250) :
    foldCoeff k 14 = 2 * (k : ℤ) + 1 := by
  rw [foldCoeff_eq k 14 (le_refl 14)]
  have hsplit := Nat.mod_add_div k (2^234)
  have hhi : k / 2^234 < 2^16 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^234)).2
    norm_num at hk ⊢
    omega
  simp only [winEnd, Nat.reduceLeDiff, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd,
    sliceNat, Nat.mod_eq_of_lt hhi]
  have hs : ((k % 2^234 : ℕ) : ℤ) + (k / 2^234 : ℕ) * (2:ℤ)^234 = k := by
    rw [Nat.mul_comm] at hsplit
    exact_mod_cast hsplit
  norm_num at hs ⊢
  omega

private theorem smul_two_G_half : smul 2 G_half = base8 := by
  simp [smul, GroupLaw.add_zero, GroupLaw.zero_add, add_G_half_self]

theorem zsmulG_two_mul (k : ℕ) (hk : k < 2 ^ scalarBits) :
    zsmulG (2 * (k : ℤ)) = Specs.BabyJubJub.mul k base8 := by
  unfold zsmulG
  have h0 : 0 ≤ 2 * (k : ℤ) := by omega
  simp only [h0, ↓reduceIte]
  have htn : (2 * (k : ℤ)).toNat = 2 * k := by omega
  rw [htn, mul_comm 2 k, smul_mul G_half_onCurve, smul_two_G_half]
  exact (mul_eq_smul base8_onCurve hk).symm

theorem win0_point_eq (k : ℕ) :
    Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4 =
      Specs.BabyJubJub.add base0Point13 (smul (sliceNat k 234 16) (smul (2^235) G_half)) := by
  unfold base0Point13 zsmulG foldCoeff
  have h0 : (0 : ℤ) ≤ (2 * (sliceNat k 234 16 : ℤ) + 1) * (2 : ℤ)^234 := by positivity
  simp only [h0, ↓reduceIte]
  have htn : (((2 * (sliceNat k 234 16 : ℤ) + 1) * (2 : ℤ)^234)).toNat =
      2^234 + sliceNat k 234 16 * 2^235 := by norm_num; omega
  rw [htn, smul_add G_half_onCurve, smul_mul G_half_onCurve,
      add_assoc (smul_onCurve G_half_onCurve _) (smul_onCurve (smul_onCurve G_half_onCurve _) _) P4_onCurve,
      GroupLaw.add_comm (smul (sliceNat k 234 16) (smul (2^235) G_half)) P4,
      ← add_assoc (smul_onCurve G_half_onCurve _) P4_onCurve (smul_onCurve (smul_onCurve G_half_onCurve _) _)]

/-! ## 2. Bit-slice and sign-folded magnitude words (0 AND gates!) -/

private theorem wordVal_testBit (env : Environment K) {n : ℕ} (w : Word n) (i : ℕ) (hi : i < n) :
    (wordVal env w).testBit i = decide ((w[i].eval env).val = 1) := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    rw [wordVal_pop env w]
    have hlo : wordVal env (vpop w) < 2 ^ m := wordVal_lt env (vpop w)
    have h1val : ((1 : K).val) = 1 := by decide
    by_cases him : i < m
    · have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add]; congr 1; omega
      have hdvd : 2 ^ i ∣ 2 ^ m * (w[m].eval env).val := by
        rw [hpow, Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_of_dvd_left hdvd]
      have hdiv_hi : (2 ^ m * (w[m].eval env).val / 2 ^ i) % 2 = 0 := by
        rw [hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
        have h2 : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 (by omega)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2 _)
      rw [Nat.add_mod, hdiv_hi, Nat.add_zero, Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq]
      have hsub := ih (vpop w) i him
      simpa [vpop] using hsub
    · have hieq : i = m := by omega
      subst i
      rw [Nat.testBit_eq_decide_div_mod_eq, mul_comm (2 ^ m),
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hlo, Nat.zero_add]
      rcases f2_cases (w[m].eval env) with h0 | h1
      · simp [h0, ZMod.val_zero]
      · simp [h1, h1val]

def sliceWord {n : ℕ} (w : Word n) (off len : ℕ) (h : off + len ≤ n) : Word len :=
  Vector.ofFn fun i : Fin len => w[off + i.val]'(by omega)

theorem affine_sliceWord {n : ℕ} {w : Word n} (hw : GF2Core.AffineW w) (off len : ℕ) (h : off + len ≤ n) :
    GF2Core.AffineW (sliceWord w off len h) := fun i hi => by
  simp only [sliceWord, Vector.getElem_ofFn]; exact hw (off + i) (by omega)

theorem reads_sliceWord {k n : ℕ} {w : Word n} (hw : ReadsW k w) (off len : ℕ) (h : off + len ≤ n) :
    ReadsW k (sliceWord w off len h) := fun i hi => by
  simp only [sliceWord, Vector.getElem_ofFn]; exact hw (off + i) (by omega)

private theorem bit_sum_eq_mod (k off : ℕ) :
    ∀ w : ℕ, (∑ j ∈ Finset.range w, (k.testBit (off + j)).toNat * 2 ^ j) = (k / 2 ^ off) % 2 ^ w
  | 0 => by simp [Nat.mod_one]
  | w + 1 => by
    rw [Finset.sum_range_succ, bit_sum_eq_mod k off w]
    have htb : (k.testBit (off + w)).toNat = ((k / 2 ^ off) / 2 ^ w) % 2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
      have hlt := Nat.mod_lt ((k / 2 ^ off) / 2 ^ w) (by decide : 0 < 2)
      by_cases h : ((k / 2 ^ off) / 2 ^ w) % 2 = 1 <;> simp [h] <;> omega
    rw [htb, pow_succ, Nat.mod_mul, mul_comm (2 ^ w)]

theorem wordVal_sliceWord (env : Environment K) {n : ℕ} (w : Word n) (off len : ℕ) (h : off + len ≤ n) :
    wordVal env (sliceWord w off len h) = sliceNat (wordVal env w) off len := by
  rw [wordVal_eq_sum]
  unfold sliceNat
  rw [← bit_sum_eq_mod (wordVal env w) off len]
  apply Finset.sum_congr rfl
  intro j hj
  have hjl : j < len := Finset.mem_range.mp hj
  simp only [sliceWord, Vector.getElem?_eq_getElem hjl, Option.getD_some, Vector.getElem_ofFn]
  rw [wordVal_testBit env w (off + j) (by omega)]
  have h1val : ((1 : K).val) = 1 := by decide
  rcases f2_cases ((w[off + j]'(by omega)).eval env) with h0 | h1
  · simp [h0, ZMod.val_zero]
  · simp [h1, h1val]

def magWord {n : ℕ} (w : Word n) (off len : ℕ) (hlen : 1 ≤ len) (h : off + len ≤ n) : Word (len - 1) :=
  let s := w[off + (len - 1)]'(by omega)
  Vector.ofFn fun i : Fin (len - 1) => w[off + i.val]'(by omega) + ((1 : Wire) + s)

theorem affine_magWord {n : ℕ} {w : Word n} (hw : GF2Core.AffineW w)
    (off len : ℕ) (hlen : 1 ≤ len) (h : off + len ≤ n) :
    GF2Core.AffineW (magWord w off len hlen h) := fun i hi => by
  simp only [magWord, Vector.getElem_ofFn]
  exact affine_add (hw (off + i) (by omega)) (affine_add (affine_const 1) (hw (off + (len - 1)) (by omega)))

theorem reads_magWord {k n : ℕ} {w : Word n} (hw : ReadsW k w)
    (off len : ℕ) (hlen : 1 ≤ len) (h : off + len ≤ n) :
    ReadsW k (magWord w off len hlen h) := fun i hi => by
  simp only [magWord, Vector.getElem_ofFn]
  exact (hw (off + i) (by omega)).add ((Reads.const k 1).add (hw (off + (len - 1)) (by omega)))

private theorem xor_bit_sum_eq_winMag (k off w : ℕ) (hw : 1 ≤ w) :
    (∑ j ∈ Finset.range (w - 1), (xor (k.testBit (off + j)) (!(winSign k off w))).toNat * 2 ^ j) =
      winMag k off w := by
  unfold winMag
  cases hs : winSign k off w
  · simp only [Bool.not_false, Bool.xor_true, Bool.false_eq_true, ↓reduceIte]
    have hcomp : ∀ j, (!k.testBit (off + j)).toNat + (k.testBit (off + j)).toNat = 1 := by
      intro j; cases k.testBit (off + j) <;> rfl
    have hsum1 : (∑ j ∈ Finset.range (w - 1), (!k.testBit (off + j)).toNat * 2 ^ j) +
        (∑ j ∈ Finset.range (w - 1), (k.testBit (off + j)).toNat * 2 ^ j) = 2 ^ (w - 1) - 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j ∈ Finset.range (w - 1),
          (!k.testBit (off + j)).toNat * 2 ^ j + (k.testBit (off + j)).toNat * 2 ^ j = 2 ^ j := by
        intro j _; rw [← Nat.add_mul, hcomp j, one_mul]
      rw [Finset.sum_congr rfl h1]
      clear h1 hcomp hs
      induction (w - 1) with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have := Nat.two_pow_pos m; omega
    rw [bit_sum_eq_mod k off (w - 1)] at hsum1
    omega
  · simp only [Bool.not_true, Bool.xor_false, ↓reduceIte]
    exact bit_sum_eq_mod k off (w - 1)

theorem wordVal_magWord (env : Environment K) {n : ℕ} (w : Word n)
    (off len : ℕ) (hlen : 1 ≤ len) (h : off + len ≤ n) :
    wordVal env (magWord w off len hlen h) = winMag (wordVal env w) off len := by
  rw [wordVal_eq_sum, ← xor_bit_sum_eq_winMag (wordVal env w) off len hlen]
  apply Finset.sum_congr rfl
  intro j hj
  have hjl : j < len - 1 := Finset.mem_range.mp hj
  simp only [magWord, Vector.getElem?_eq_getElem hjl, Option.getD_some, Vector.getElem_ofFn, winSign]
  rw [wordVal_testBit env w (off + j) (by omega),
      wordVal_testBit env w (off + (len - 1)) (by omega)]
  have h1val : ((1 : K).val) = 1 := by decide
  have h11 : (1 : K) + 1 = 0 := by decide
  change (((w[off + j]'(by omega)).eval env + ((1 : K) + (w[off + (len - 1)]'(by omega)).eval env)).val) * 2 ^ j = _
  rcases f2_cases ((w[off + j]'(by omega)).eval env) with hb | hb <;>
    rcases f2_cases ((w[off + (len - 1)]'(by omega)).eval env) with hs | hs <;>
    simp [hb, hs, h1val, h11, ZMod.val_zero]

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt
