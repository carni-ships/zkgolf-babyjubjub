import Lean.Elab.Tactic.Omega

/- Source-only diagnostic: none of these proof attempts has been elaborated. -/
namespace P2CoreArithmetic

/-- The carry is the no-borrow carry; upper words include all bits >= 30. -/
theorem low30_subtraction
    (x n low a r c abit cbit carry high xUpper nUpper : Int)
    (hlow : 0 ≤ low ∧ low ≤ 1)
    (ha : 0 ≤ a ∧ a < 268435456)
    (hr : 0 ≤ r ∧ r < 268435456)
    (hc : 0 ≤ c ∧ c < 268435456)
    (hab : 0 ≤ abit ∧ abit ≤ 1)
    (hcb : 0 ≤ cbit ∧ cbit ≤ 1)
    (hcarry : 0 ≤ carry ∧ carry ≤ 1)
    (hhigh : 0 ≤ high ∧ high ≤ 1)
    (hx : x = low + 2 * a + 536870912 * abit + 1073741824 * xUpper)
    (hn : n = 2 * c + 536870912 * cbit + 1073741824 * nUpper)
    (hsub : a + 268435456 = r + c + 268435456 * carry)
    (hparity : high % 2 = (abit + cbit + 1 + carry) % 2) :
    (low + 2 * r + 536870912 * high) % 1073741824 =
      (x - n) % 1073741824 := by
  omega

/- These are arithmetic on transcribed literals, not facts about any provider. -/
def literalQ : Nat :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

def literalX4 : Nat :=
  18930368022820495955728484915491405972470733850014661777449844430438130630919

def literalNegX4 : Nat := literalQ - literalX4

theorem literal_even : literalNegX4 % 2 = 0 := by decide

theorem literal_low31 : literalNegX4 % 2147483648 = 1387151098 := by decide

theorem literal_low30 : literalNegX4 % 1073741824 = 313409274 := by decide

theorem literal_middle : (literalNegX4 / 2) % 268435456 = 156704637 := by decide

theorem literal_bit29 : literalNegX4.testBit 29 = false := by decide

end P2CoreArithmetic
