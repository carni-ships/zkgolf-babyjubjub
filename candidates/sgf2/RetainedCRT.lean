import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.RetainedPair
import Solution.BabyJubJubScalarMulGF2.SquareCircuitBridge

set_option exponentiation.threshold 600
set_option maxHeartbeats 2000000
namespace GF2BatchTileTree.HighWindow
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod

def squarePairPrefix : List ℕ := [7,9,11,13,19,23,17,25,29]
def squareRetainedMods : List ℕ :=
  2^31 :: (pairModList squarePairPrefix ++ [2^31-1] ++ fermModList fermWs)

theorem retained_list_lcm_dvd {l : List ℕ} {a : ℕ} (h : ∀ m ∈ l, m ∣ a) :
    listLcm l ∣ a := by
  induction l with
  | nil => exact one_dvd a
  | cons m ms ih =>
    simp only [listLcm]
    exact Nat.lcm_dvd (h m (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem m hx))

theorem square_retained_modulus_eq : (listLcm squareRetainedMods : ℤ) = squareRetainedModulus := by
  simp only [squareRetainedMods, squarePairPrefix, pairModList, fermModList, fermWs,
    listLcm, List.cons_append, List.nil_append]
  norm_num [squareRetainedModulus]

theorem square_retained_modulus_dvd (x : ℤ)
    (hpow : (2^31 : ℤ) ∣ x)
    (hpair : ∀ m ∈ pairModList squarePairPrefix, (m : ℤ) ∣ x)
    (hlast : (modVal .mers 31 : ℤ) ∣ x)
    (hferm : ∀ m ∈ fermModList fermWs, (m : ℤ) ∣ x) :
    squareRetainedModulus ∣ x := by
  rw [← square_retained_modulus_eq]
  apply Int.ofNat_dvd_left.mpr
  apply retained_list_lcm_dvd
  intro m hm
  apply Int.ofNat_dvd_left.mp
  simp only [squareRetainedMods, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | ((hm | rfl) | hm)
  · exact hpow
  · exact hpair m hm
  · simpa [modVal] using hlast
  · exact hferm m hm

end GF2BatchTileTree.HighWindow
