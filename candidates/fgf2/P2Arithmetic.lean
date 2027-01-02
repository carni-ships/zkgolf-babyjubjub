import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
import Solution.BabyJubJubScalarMulFixedBaseGF2.P2CoreArithmetic

/- Source-only overlay: this adapter has not been elaborated or kernel checked. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.P2Arithmetic

open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont

/-- The middle equation uses the primitive's no-borrow convention: carry = 1
    means no borrow. `high` is the value of the F2 sum at output bit 29.
    The quotient terms deliberately hide all input/constant bits above 29. -/
theorem low30_subtraction
    (x n low a r c abit cbit carry high xUpper nUpper : ℤ)
    (hlow : 0 ≤ low ∧ low ≤ 1)
    (ha : 0 ≤ a ∧ a < 2 ^ 28)
    (hr : 0 ≤ r ∧ r < 2 ^ 28)
    (hc : 0 ≤ c ∧ c < 2 ^ 28)
    (hab : 0 ≤ abit ∧ abit ≤ 1)
    (hcb : 0 ≤ cbit ∧ cbit ≤ 1)
    (hcarry : 0 ≤ carry ∧ carry ≤ 1)
    (hhigh : 0 ≤ high ∧ high ≤ 1)
    (hx : x = low + 2 * a + 2 ^ 29 * abit + 2 ^ 30 * xUpper)
    (hn : n = 2 * c + 2 ^ 29 * cbit + 2 ^ 30 * nUpper)
    (hsub : a + 2 ^ 28 = r + c + 2 ^ 28 * carry)
    (hparity : high % 2 = (abit + cbit + 1 + carry) % 2) :
    (low + 2 * r + 2 ^ 29 * high) ≡ x - n [ZMOD (2 ^ 30 : ℤ)] := by
  change (low + 2 * r + 2 ^ 29 * high) % (2 ^ 30 : ℤ) =
    (x - n) % (2 ^ 30 : ℤ)
  norm_num at ha hr hc hx hn hsub ⊢
  exact _root_.P2CoreArithmetic.low30_subtraction
    x n low a r c abit cbit carry high xUpper nUpper
    hlow ha hr hc hab hcb hcarry hhigh hx hn hsub hparity

-- These computations are attempted directly from the release definitions,
-- not assumed as hypotheses about a replacement constant.
theorem negX4_even : negX4Nat % 2 = 0 := by
  decide

theorem negX4_low31 : negX4Nat % 2 ^ 31 = 1387151098 := by
  decide

theorem negX4_low30 : negX4Nat % 2 ^ 30 = 313409274 := by
  decide

theorem negX4_middle : (negX4Nat / 2) % 2 ^ 28 = 156704637 := by
  decide

theorem negX4_bit29 : negX4Nat.testBit 29 = false := by
  decide

end Solution.BabyJubJubScalarMulFixedBaseGF2.P2Arithmetic
