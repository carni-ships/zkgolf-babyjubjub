import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OrderShiftAddPadding
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

namespace OptOrderWindow7
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderShiftAddPadding

set_option maxRecDepth 8192

/-- Split a word at `s` into its low `s` bits and its remaining high bits. -/
theorem sliceSplit {N s : ℕ} (a : Word N) (hs : s ≤ N) :
    sliceWord 0 s a ++ sliceWord s (N - s) a = a.cast (by omega : N = s + (N - s)) := by
  ext i hi
  by_cases h : i < s
  · rw [Vector.getElem_append_left h]
    simp [sliceWord, show i < N by omega]
  · rw [Vector.getElem_append_right hi (by omega)]
    simp [sliceWord, show s + (i - s) = i by omega, show i < N by omega]

theorem wordVal_cast {N M : ℕ} (env : Environment K) (a : Word N) (h : N = M) :
    wordVal env (a.cast h) = wordVal env a := by
  cases h
  rfl

/-- A low slice of width `w` preserves the value of a word bounded below `2^w`. -/
theorem sliceWord_zero_value {N w : ℕ} (env : Environment K) (a : Word N)
    (hw : w ≤ N) (ha : wordVal env a < 2^w) :
    wordVal env (sliceWord 0 w a) = wordVal env a := by
  have hm : wordVal env (sliceWord 0 w a) ≡ wordVal env a [MOD 2^w] := by
    exact_mod_cast wordVal_sliceWord_zero env w a hw
  exact Nat.ModEq.eq_of_lt_of_lt hm (wordVal_lt env _) ha

/-- Pad the high slice above bit `s` to the step adder width `w`. -/
def paddedHigh {n s w : ℕ} (acc : Word n) (hs : s ≤ n) (hw : n ≤ s + w) : Word w :=
  (by have heq : (n - s) + (s + w - n) = w := by omega
      exact heq ▸ zextWord (sliceWord s (n - s) acc) (s + w - n))

theorem paddedHigh_value {n s w : ℕ} (env : Environment K) (acc : Word n)
    (hs : s ≤ n) (hw : n ≤ s + w) :
    wordVal env (paddedHigh acc hs hw) = wordVal env (sliceWord s (n - s) acc) :=
  zext_cast_value env (sliceWord s (n - s) acc) _

theorem paddedHigh_affine {n s w : ℕ} (acc : Word n) (hs : s ≤ n) (hw : n ≤ s + w)
    (ha : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW acc) :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (paddedHigh acc hs hw) :=
  zext_cast_affine (sliceWord s (n - s) acc) _ (affine_sliceWord s (n - s) ha)

theorem paddedHigh_reads {n s w m : ℕ} (acc : Word n) (hs : s ≤ n) (hw : n ≤ s + w)
    (ha : ReadsW m acc) : ReadsW m (paddedHigh acc hs hw) :=
  zext_cast_reads (sliceWord s (n - s) acc) _ (reads_sliceWord s (n - s) ha)

/-- Add the next shifted word, retaining the full carry above the low prefix. -/
def shiftAddStep {s w : ℕ} (low : Word s) (high a : Word w) :
    Circuit K (Word (s + w + 1)) := do
  let upper ← addWord high a
  pure (low ++ upper)

theorem shiftAddStep_cost {s w : ℕ} (low : Word s) (high a : Word w) :
    CostIs (shiftAddStep low high a) ⟨w, w⟩ := by
  apply costIs_eq
    (CostIs.bind (addWord_cost high a) fun upper => CostIs.pure (low ++ upper))
  rfl

theorem shiftAddStep_elab {s w : ℕ} (low : Word s) (high a : Word w) :
    ElabSpec (shiftAddStep low high a) w := by
  apply ElabSpec.eq
    (ElabSpec.bind (addWord_elab high a) fun upper => ElabSpec.pure (low ++ upper))
  omega

theorem shiftAddStep_checked {s w : ℕ} {aff : Prop} (low : Word s) (high a : Word w)
    (hlow : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW low)
    (hhigh : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW high)
    (ha : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW a) :
    Checked aff (shiftAddStep low high a)
      (fun out => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW out) := by
  apply Checked.bind (addWord_checked high a hhigh ha); intro upper hupper
  apply Checked.pure
  intro h i hi
  by_cases hlt : i < s
  · rw [Vector.getElem_append_left hlt]
    exact hlow h i hlt
  · have hle : s ≤ i := Nat.le_of_not_lt hlt
    have hidx : i - s < w + 1 := by omega
    rw [Vector.getElem_append_right (n := s) (m := w + 1) (i := i)
      (xs := low) (ys := upper) hi hle]
    exact hupper h (i - s) hidx

theorem shiftAddStep_safe {s w m : ℕ} (low : Word s) (high a : Word w)
    (hlow : ReadsW m low) (hhigh : ReadsW m high) (ha : ReadsW m a) :
    Safe m (shiftAddStep low high a) (fun m' out => ReadsW m' out) := by
  apply Safe.bind (addWord_safe high a hhigh ha); intro m1 hm1 upper hupper
  apply Safe.pure
  intro m' hm' i hi
  by_cases hlt : i < s
  · rw [Vector.getElem_append_left hlt]
    exact readsW_mono hlow (le_trans hm1 hm') i hlt
  · have hle : s ≤ i := Nat.le_of_not_lt hlt
    have hidx : i - s < w + 1 := by omega
    rw [Vector.getElem_append_right (n := s) (m := w + 1) (i := i)
      (xs := low) (ys := upper) hi hle]
    exact readsW_mono hupper hm' (i - s) hidx

theorem shiftAddStep_sound {s w : ℕ} (env : Environment K) (low : Word s) (high a : Word w) :
    soundJudge env (shiftAddStep low high a) (fun out =>
      wordVal env out = wordVal env low + 2^s * (wordVal env high + wordVal env a)) :=
  soundJudge.bind (addWord_sound env high a) fun upper hu =>
  soundJudge.pure _ (by rw [wordVal_append, hu])

theorem shiftAddStep_complete {s w : ℕ} (env : ProverEnvironment K) (low : Word s) (high a : Word w) :
    completeJudge env (shiftAddStep low high a) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment low + 2^s * (wordVal env.toEnvironment high + wordVal env.toEnvironment a)) :=
  completeJudge.bind (addWord_complete env high a) fun upper hu =>
  completeJudge.pure _ (by rw [wordVal_append, hu])

/-- A variable-width shift/add step. The adder width `w` is chosen per step. -/
def stepVar {n s w : ℕ} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (_hw134 : w ≤ 134) :
    Circuit K (Word (s + w + 1)) :=
  shiftAddStep (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a)

theorem stepVar_cost {n s w : ℕ} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134) :
    CostIs (stepVar acc a hs hw hw134) ⟨w, w⟩ :=
  shiftAddStep_cost _ _ _

theorem stepVar_elab {n s w : ℕ} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134) :
    ElabSpec (stepVar acc a hs hw hw134) w :=
  shiftAddStep_elab _ _ _

theorem stepVar_checked {n s w : ℕ} {aff : Prop} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
    (ha : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW acc)
    (hb : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW a) :
    Checked aff (stepVar acc a hs hw hw134)
      (fun out => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW out) :=
  shiftAddStep_checked (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a)
    (fun h => affine_sliceWord 0 s (ha h))
    (fun h => paddedHigh_affine acc hs hw (ha h))
    (fun h => affine_sliceWord 0 w (hb h))

theorem stepVar_safe {n s w m : ℕ} (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
    (ha : ReadsW m acc) (hb : ReadsW m a) :
    Safe m (stepVar acc a hs hw hw134) (fun m' out => ReadsW m' out) :=
  shiftAddStep_safe (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a)
    (reads_sliceWord 0 s ha) (paddedHigh_reads acc hs hw ha) (reads_sliceWord 0 w hb)

theorem stepVar_sound {n s w : ℕ} (env : Environment K) (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
    (ha : wordVal env a < 2^w) :
    soundJudge env (stepVar acc a hs hw hw134) (fun out =>
      wordVal env out = wordVal env acc + 2^s * wordVal env a) := by
  apply soundJudge.weaken
    (shiftAddStep_sound env (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a))
  intro out h
  rw [h, paddedHigh_value, sliceWord_zero_value env a hw134 ha]
  have hsplit := congrArg (wordVal env) (sliceSplit acc hs)
  rw [wordVal_append, wordVal_cast] at hsplit
  rw [← hsplit]
  ring

theorem stepVar_complete {n s w : ℕ} (env : ProverEnvironment K) (acc : Word n) (a : Word 134)
    (hs : s ≤ n) (hw : n ≤ s + w) (hw134 : w ≤ 134)
    (ha : wordVal env.toEnvironment a < 2^w) :
    completeJudge env (stepVar acc a hs hw hw134) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment acc + 2^s * wordVal env.toEnvironment a) := by
  apply completeJudge.weaken
    (shiftAddStep_complete env (sliceWord 0 s acc) (paddedHigh acc hs hw) (sliceWord 0 w a))
  intro out h
  rw [h, paddedHigh_value, sliceWord_zero_value env.toEnvironment a hw134 ha]
  have hsplit := congrArg (wordVal env.toEnvironment) (sliceSplit acc hs)
  rw [wordVal_append, wordVal_cast] at hsplit
  rw [← hsplit]
  ring

end OptOrderWindow7







