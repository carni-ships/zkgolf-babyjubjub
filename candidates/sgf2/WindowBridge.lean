import Solution.BabyJubJubScalarMulGF2.BitInterval
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.TangentWindow
import Solution.BabyJubJubScalarMulGF2.WindowZero

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

theorem lowValue_lt (env : Environment K) (xs : List Wire) : lowValue env xs < 2^xs.length := by
  induction xs with
  | nil => simp [lowValue]
  | cons x xs ih =>
    have hx := f2_val_lt (x.eval env)
    simp only [lowValue, List.length_cons, Nat.pow_succ]
    omega

/-- The checked column circuit implies the signed interval once the caller
    identifies its computed integer, supplies its explicit public offset,
    and proves the 42-bit wrap bound. -/
theorem signedWindow_interval (env : Environment K)
    (positive negative bias : List (List Wire)) (free : ℕ) (j a : ℤ)
    (hlen : (signedWindowBuckets positive negative bias).length = 42)
    (hfree : free ≤ 42) (hwidth : (2 : ℤ)^free ≤ 256)
    (hvalue : j-a = (bucketValue env positive : ℤ) - bucketValue env negative +
      bucketValue env bias + bucketWeight negative)
    (hjlo : -(2^41 : ℤ) < j) (hjhi : j < (2^41 : ℤ))
    (halo : -256 ≤ a) (hahi : a ≤ 0) :
    soundJudge env (signedWindow positive negative bias free) (fun _ =>
      a ≤ j ∧ j < a + (2 : ℤ)^free) := by
  refine soundJudge.weaken (signedWindow_sound env positive negative bias free) fun out hs => ?_
  have hout : out.1.length = free := by simpa [List.length_take, hlen, Nat.min_eq_left hfree] using hs.2
  have hl := lowValue_lt env out.1
  rw [hout] at hl
  have hli : (lowValue env out.1 : ℤ) < (2 : ℤ)^free := by exact_mod_cast hl
  have hli0 : (0 : ℤ) ≤ lowValue env out.1 := by positivity
  have hcong : j-a = (lowValue env out.1 : ℤ) + (2:ℤ)^42 * (wireSum env out.2 : ℤ) := by
    rw [hvalue]
    rw [hlen] at hs
    omega
  have hsmall : (lowValue env out.1 : ℤ) < (2:ℤ)^42 := by norm_num at hwidth ⊢; omega
  have hmod : (j-a) % (2:ℤ)^42 = lowValue env out.1 := by omega
  apply signed_42bit_window j a ((2:ℤ)^free) hjlo hjhi halo hahi (by positivity) hwidth
  rw [hmod]
  exact hli
/-- The reusable soundness bridge from concrete bucket constraints and a
    certified arithmetic approximation to exact integer equality. -/
theorem signedWindow_implies_zero (env : Environment K)
    (positive negative bias : List (List Wire)) (free : ℕ)
    (j a e L d D α β : ℤ)
    (hlen : (signedWindowBuckets positive negative bias).length = 42)
    (hfree : free ≤ 42) (hwidth : (2 : ℤ)^free ≤ 256)
    (hvalue : j-a = (bucketValue env positive : ℤ) - bucketValue env negative +
      bucketValue env bias + bucketWeight negative)
    (hjlo : -(2^41 : ℤ) < j) (hjhi : j < (2^41 : ℤ))
    (halo : -256 ≤ a) (hahi : a ≤ 0)
    (hL : 0 < L) (hD : 0 < D) (hd : 0 < d) (hdiv : L ∣ e)
    (hlo : α*D ≤ j*D-d*e) (hhi : j*D-d*e ≤ β*D)
    (gap1 : (a + (2:ℤ)^free - 1 - α)*D < d*L)
    (gap2 : (β-a)*D < d*L) :
    soundJudge env (signedWindow positive negative bias free) (fun _ => e=0) := by
  refine soundJudge.weaken (signedWindow_interval env positive negative bias free j a
    hlen hfree hwidth hvalue hjlo hjhi halo hahi) fun _ hj => ?_
  exact window_zero e L d D j α β a (a+(2:ℤ)^free-1) hL hD hd hdiv hlo hhi hj.1 (by omega) gap1 gap2
end GF2BatchTileTree.HighWindow
