import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.SignedPeriod
open Specs.BabyJubJub (q Fq Point base8 scalarBits OnCurve)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GroupLaw
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt

private theorem zsmulG_neg (z : ℤ) : zsmulG (-z) = edNeg (zsmulG z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [zsmulG, smul, edNeg, Specs.BabyJubJub.zero]
    | succ n => simp [zsmulG, edNeg, show ¬ (n : ℤ) ≤ -1 by omega, show (0 : ℤ) ≤ (n : ℤ) + 1 by omega]
  | negSucc n => simp [zsmulG, edNeg, show ¬ (n : ℤ) + 1 < 0 by omega]

private theorem zsmulG_order_mul (n : ℕ) : zsmulG ((l_order : ℤ) * n) = Specs.BabyJubJub.zero := by
  have h : smul (l_order * n) G_half = Specs.BabyJubJub.zero := by
    rw [Nat.mul_comm, smul_mul G_half_onCurve, smul_l_G_half]
    induction n with
    | zero => rfl
    | succ n ih => simp [smul, ih, GroupLaw.zero_add]
  change zsmulG (((l_order * n : ℕ) : ℤ)) = _
  unfold zsmulG
  rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  exact h

private theorem zsmulG_order_zmul (z : ℤ) : zsmulG ((l_order : ℤ) * z) = Specs.BabyJubJub.zero := by
  cases z with
  | ofNat n => exact zsmulG_order_mul n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by rw [Int.negSucc_eq]; push_cast; ring, mul_neg]
    rw [zsmulG_neg, zsmulG_order_mul, edNeg_zero]

private theorem zsmulG_congr (a b : ℤ) (h : a ≡ b [ZMOD (l_order : ℤ)]) : zsmulG a = zsmulG b := by
  have hd : (l_order : ℤ) ∣ b - a := Int.ModEq.dvd h
  obtain ⟨z, hz⟩ := hd
  have he : b = a + (l_order : ℤ) * z := by omega
  rw [he, ← zsmulG_add, zsmulG_order_zmul, GroupLaw.add_zero]

theorem signed_base8 (k m : ℕ) (neg : Prop) [Decidable neg] (hk : k < 2^254)
    (hmod : (2 * (k : ℤ)) ≡ (if neg then -1 else 1) * (2 * (m : ℤ) + 1) [ZMOD (l_order : ℤ)]) :
    Specs.BabyJubJub.mul k base8 = if neg then edNeg (zsmulG (2 * (m : ℤ) + 1)) else zsmulG (2 * (m : ℤ) + 1) := by
  rw [← zsmulG_two_mul k hk, zsmulG_congr _ _ hmod]
  split_ifs with hn
  · simpa only [neg_one_mul] using zsmulG_neg (2 * (m : ℤ) + 1)
  · simp

theorem neg_x (P : Point) : (edNeg P).x.val = if P.x.val = 0 then 0 else q - P.x.val := by
  simp [edNeg, ZMod.neg_val]

end Solution.BabyJubJubScalarMulFixedBaseGF2.SignedPeriod
