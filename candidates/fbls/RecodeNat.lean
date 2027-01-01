import Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve

/-! The fixed-base schedule is moved from carni-ships's Windowed13.
For each signed window we preserve the sign and complement the low bits
exactly when the sign is zero. This operation is an involution. -/
namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13

def winOff (m : Nat) : Nat := 11 + 12 * m + if 19 < m then 3 else 0

def winWid (m : Nat) : Nat := if m = 19 then 15 else 12

theorem winOff_add_wid (i : Nat) : winOff i + winWid i = winOff (i + 1) := by
  unfold winOff winWid; split_ifs <;> omega

theorem winOff_lt_254 (i : Nat) (hi : i < 20) : winOff i + (winWid i - 1) < 254 := by
  unfold winOff winWid; split_ifs <;> omega

theorem winWid_pos (m : Nat) : 1 ≤ winWid m := by
  unfold winWid; split <;> omega

theorem winOff_mono : StrictMono winOff := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [← winOff_add_wid]
  have := winWid_pos m
  omega

def recDigit (k off n : Nat) : Nat :=
  let low := k / 2 ^ off % 2 ^ n
  if k.testBit (off + n) then 2 ^ n + low else 2 ^ n - (low + 1)

theorem recDigit_lt (k off n : Nat) : recDigit k off n < 2 ^ (n + 1) := by
  have : k / 2 ^ off % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [pow_succ]
  unfold recDigit
  dsimp only
  split <;> omega

theorem recDigit_sign (k off n : Nat) :
    (recDigit k off n).testBit n = k.testBit (off + n) := by
  have lt : k / 2 ^ off % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold recDigit
  dsimp only
  cases h : k.testBit (off + n)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.testBit_lt_two_pow (by omega)
  · simp only [↓reduceIte, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lt, Bool.not_false]

theorem recDigit_bit (k off n j : Nat) (hj : j < n) :
    (recDigit k off n).testBit j = xor (k.testBit (off + j)) (!k.testBit (off + n)) := by
  have lt : k / 2 ^ off % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have low : (k / 2 ^ off % 2 ^ n).testBit j = k.testBit (off + j) := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm j]
    simp [hj]
  unfold recDigit
  dsimp only
  cases h : k.testBit (off + n)
  · simp [Nat.testBit_two_pow_sub_succ lt, hj, low]
  · simp [Nat.testBit_two_pow_add_gt hj, low]

def recPacked (k : Nat) : Nat → Nat
  | 0 => k % 2 ^ 11
  | m + 1 => 2 ^ winOff m * recDigit k (winOff m) (winWid m - 1) + recPacked k m

theorem recPacked_lt (k m : Nat) : recPacked k m < 2 ^ winOff m := by
  induction m with
  | zero => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | succ m ih =>
    have hw : winWid m - 1 + 1 = winWid m := by have := winWid_pos m; omega
    have hd := recDigit_lt k (winOff m) (winWid m - 1)
    rw [hw] at hd
    rw [recPacked, ← winOff_add_wid, pow_add]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (2 ^ winOff m) hd)
    rw [Nat.mul_succ]
    exact Nat.add_lt_add_left ih _

def recode (k : Nat) := recPacked k 20

theorem recode_lt (k : Nat) : recode k < 2 ^ 254 := recPacked_lt k 20

theorem recPacked_head (k m i : Nat) (hi : i < 11) :
    (recPacked k m).testBit i = k.testBit i := by
  induction m with
  | zero => rw [recPacked, Nat.testBit_mod_two_pow]; simp [hi]
  | succ m ih =>
    have hmi : i < winOff m := lt_of_lt_of_le hi (winOff_mono.monotone (Nat.zero_le m))
    rw [recPacked, Nat.testBit_two_pow_mul_add _ (recPacked_lt k m), if_pos hmi, ih]

theorem recPacked_bit (k m i j : Nat) (hi : i < m) (hj : j < winWid i) :
    (recPacked k m).testBit (winOff i + j) = (recDigit k (winOff i) (winWid i - 1)).testBit j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [recPacked, Nat.testBit_two_pow_mul_add _ (recPacked_lt k m)]
    by_cases h : i = m
    · subst i
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
    · have him : i < m := by omega
      have hlim := winOff_mono.monotone (show i + 1 ≤ m from him)
      rw [← winOff_add_wid] at hlim
      rw [if_pos (by omega), ih him]

theorem recode_sign (k i : Nat) (hi : i < 20) :
    (recode k).testBit (winOff i + (winWid i - 1)) =
      k.testBit (winOff i + (winWid i - 1)) := by
  have := winWid_pos i
  rw [recode, recPacked_bit k 20 i _ hi (by omega), recDigit_sign]

theorem recode_bit (k i j : Nat) (hi : i < 20) (hj : j < winWid i - 1) :
    (recode k).testBit (winOff i + j) =
      xor (k.testBit (winOff i + j)) (!k.testBit (winOff i + (winWid i - 1))) := by
  rw [recode, recPacked_bit k 20 i _ hi (by omega), recDigit_bit _ _ _ _ hj]

theorem recode_head (k : Nat) : recode k % 2 ^ 11 = k % 2 ^ 11 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : i < 11
  · simp [h, recode, recPacked_head k 20 i h]
  · simp [h]

theorem signedCover (t : Nat) (lo : 11 ≤ t) (hi : t < 254) :
    ∃ i j, i < 20 ∧ j < winWid i ∧ t = winOff i + j := by
  by_cases h : t < 239
  · refine ⟨(t - 11) / 12, (t - 11) % 12, ?_, ?_, ?_⟩
    · omega
    · unfold winWid; split <;> omega
    · unfold winOff; split <;> omega
  · exact ⟨19, t - 239, by decide, by change t - 239 < 15; omega, by change t = 239 + _; omega⟩

theorem recode_twice (k : Nat) (hk : k < 2 ^ 254) : recode (recode k) = k := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases lt : t < 254
  · by_cases h : t < 11
    · exact (recPacked_head (recode k) 20 t h).trans (recPacked_head k 20 t h)
    obtain ⟨i, j, hi, hj, rfl⟩ := signedCover t (by omega) lt
    by_cases top : j = winWid i - 1
    · subst j
      rw [recode_sign _ _ hi, recode_sign _ _ hi]
    have hj' : j < winWid i - 1 := by omega
    rw [recode_bit _ _ _ hi hj', recode_bit _ _ _ hi hj', recode_sign _ _ hi]
    cases k.testBit (winOff i + j) <;> cases k.testBit (winOff i + (winWid i - 1)) <;> decide
  · have hpow : 2 ^ 254 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (recode_lt _) hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hk hpow)]

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13
