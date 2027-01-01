import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.TangentBase
import Solution.BabyJubJubScalarMulGF2.TangentCRT

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

private theorem merge_shape_br {a b c d : List (List Wire)}
    (ha : a.map List.length = c.map List.length)
    (hb : b.map List.length = d.map List.length) :
    (mergeBuckets a b).map List.length = (mergeBuckets c d).map List.length := by
  induction a generalizing b c d with
  | nil =>
    cases c with
    | nil => simpa [mergeBuckets] using hb
    | cons x xs => simp at ha
  | cons x xs ih =>
    cases c with
    | nil => simp at ha
    | cons z zs =>
      simp only [List.map_cons, List.cons.injEq] at ha
      cases b with
      | nil =>
        cases d with
        | nil => simpa [mergeBuckets, ha.1] using ha.2
        | cons w ws => simp at hb
      | cons y ys =>
        cases d with
        | nil => simp at hb
        | cons w ws =>
          simp only [List.map_cons, List.cons.injEq] at hb
          simp only [mergeBuckets, List.map_cons, List.length_append, ha.1, hb.1,
            ih ha.2 hb.2]

private theorem filterMap_ite_length_br {α β γ : Type} (xs : List α) (p : α → Prop)
    [DecidablePred p] (f : α → β) (g : α → γ) :
    (xs.filterMap (fun i => if p i then some (f i) else none)).length =
    (xs.filterMap (fun i => if p i then some (g i) else none)).length := by
  induction xs with
  | nil => rfl
  | cons a as ih => by_cases h : p a <;> simp [h, ih]

private theorem flatMap_shape_br {α β γ : Type} (xs : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ i ∈ xs, (f i).length = (g i).length) :
    (xs.flatMap f).length = (xs.flatMap g).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [h a (by simp), ih (by intro i hi; exact h i (by simp [hi]))]

private theorem rectangleColumn_shape_br (a b c d : List Wire)
    (ha : a.length = c.length) (hb : b.length = d.length) (h skip k : ℕ) :
    (rectangleColumn a b h skip k).length = (rectangleColumn c d h skip k).length := by
  unfold rectangleColumn
  rw [ha, hb]
  apply flatMap_shape_br
  intro i hi
  exact filterMap_ite_length_br _ _ _ _

private theorem rectangleBuckets_shape_br (a b c d : List Wire)
    (ha : a.length = c.length) (hb : b.length = d.length) (h skip width : ℕ) :
    (rectangleBuckets a b h skip width).map List.length =
      (rectangleBuckets c d h skip width).map List.length := by
  unfold rectangleBuckets
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact rectangleColumn_shape_br a b c d ha hb h skip i

private theorem wordBuckets_shape_br (a b : List Wire) (h : a.length = b.length) (s w : ℕ) :
    (wordBuckets a s w).map List.length = (wordBuckets b s w).map List.length := by
  simp only [wordBuckets, List.map_map]
  apply List.map_congr_left
  intro i hi
  change (wordColumn a s i).length = (wordColumn b s i).length
  unfold wordColumn
  rw [h]
  split <;> simp

private theorem quotientBuckets_shape_br (a b : List Wire) (hl : a.length = b.length)
    (h d w : ℕ) (positive : Bool) :
    (quotientBuckets a h d w positive).map List.length =
      (quotientBuckets b h d w positive).map List.length := by
  simp only [quotientBuckets, List.map_map]
  apply List.map_congr_left
  intro i hi
  unfold quotientColumn
  rw [hl]
  apply flatMap_shape_br
  intro j hj
  exact filterMap_ite_length_br _ _ _ _

private theorem triangleBuckets_shape_br (a b : List Wire) (hl : a.length = b.length)
    (h w : ℕ) :
    (triangleBuckets a h w).map List.length = (triangleBuckets b h w).map List.length := by
  simp only [triangleBuckets, List.map_map]
  apply List.map_congr_left
  intro i hi
  unfold triangleColumn
  rw [hl]
  apply flatMap_shape_br
  intro j hj
  exact filterMap_ite_length_br _ _ _ _

theorem tangentNegative_weight (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    bucketWeight (tangentNegative a b x k 34 42) = 137993920723 := by
  let z34 : List Wire := List.replicate 34 0
  let z36 : List Wire := List.replicate 36 0
  have hshape : (tangentNegative a b x k 34 42).map List.length =
      (tangentNegative z34 z34 z34 z36 34 42).map List.length := by
    unfold tangentNegative
    apply merge_shape_br
    · apply merge_shape_br
      · apply merge_shape_br
        · exact rectangleBuckets_shape_br a b z34 z34 (by simpa [z34] using ha) (by simpa [z34] using hb) 34 0 42
        · exact wordBuckets_shape_br x z34 (by simpa [z34] using hx) 0 42
      · exact wordBuckets_shape_br x z34 (by simpa [z34] using hx) 1 42
    · exact quotientBuckets_shape_br k z36 (by simpa [z36] using hk) 34 1 42 true
  rw [bucketWeight_shapes _ _ hshape]
  decide

theorem tangent_hvalue_relation (env : Environment K) (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34) (hk : k.length = 36) :
    (tangentApprox env a b x k + tangentBiasQuot) - (-65) =
      tangentApprox env a b x k +
        (bucketValue env (wordBuckets tangentPublicBias.toList 0 42) : ℤ) +
        bucketWeight (tangentNegative a b x k 34 42) - (2:ℤ)^42 := by
  have hbias := tangentBiasValue env
  have hw := tangentNegative_weight a b x k ha hb hx hk
  have hrel := tangentBiasConstant_relation
  have hwZ : (bucketWeight (tangentNegative a b x k 34 42) : ℤ) = 137993920723 := by exact_mod_cast hw
  have hrel' : (4289518856646 : ℤ) + 137993920723 = (2:ℤ)^42 + tangentBiasQuot - (-65) := hrel
  have hbias' : (bucketValue env (wordBuckets tangentPublicBias.toList 0 42) : ℤ) = 4289518856646 := hbias
  linarith

theorem tangent_carry_residual (env : Environment K)
    (lam v u : Word 254) (klam : Word 256) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    let j := tangentApprox env a b x k + tangentBiasQuot
    let z := 2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
      3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ))
    (-62 * tangentD ≤ j * tangentD - z ∧ j * tangentD - z ≤ 47 * tangentD) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  let H := tangentApprox env a b x k
  let P : ℤ := 2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
    3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ)
  let j := H + tangentBiasQuot
  let z := P + ((dblBiasQ : ℤ) - (aW_nat : ℤ))
  have hint := tangent_interval env lam v u klam
  dsimp only at hint
  have hbs := tangentBiasSplit
  have hbr := tangentBiasRem_bounds
  have hz : z = P + tangentD * tangentBiasQuot + tangentBiasRem := by
    dsimp only [z, P]
    rw [show (dblBiasQ : ℤ) - (aW_nat : ℤ) = tangentD * tangentBiasQuot + tangentBiasRem from hbs]
    ring
  have hj : j * tangentD - z = H * tangentD - P - tangentBiasRem := by
    dsimp only [j]
    rw [hz]
    ring
  change (-62 * tangentD ≤ j * tangentD - z ∧ j * tangentD - z ≤ 47 * tangentD)
  rw [hj]
  constructor <;> nlinarith [hint.1, hint.2, hbr.1, hbr.2]



theorem signedWindowBuckets_value_eq (env : Environment K)
    (positive negative bias : List (List Wire)) :
    (bucketValue env (signedWindowBuckets positive negative bias) : ℤ) =
      (bucketValue env positive : ℤ) - bucketValue env negative +
        bucketValue env bias + bucketWeight negative := by
  unfold signedWindowBuckets
  have hm := bucketValue_merge env (mergeBuckets positive (complementBuckets negative)) bias
  have hp := bucketValue_merge env positive (complementBuckets negative)
  have hn := bucketValue_complement env negative
  have hmZ : (bucketValue env (mergeBuckets (mergeBuckets positive (complementBuckets negative)) bias) : ℤ) =
      (bucketValue env (mergeBuckets positive (complementBuckets negative)) : ℤ) +
        bucketValue env bias := by exact_mod_cast hm
  have hpZ : (bucketValue env (mergeBuckets positive (complementBuckets negative)) : ℤ) =
      (bucketValue env positive : ℤ) + bucketValue env (complementBuckets negative) := by
    exact_mod_cast hp
  have hnZ : (bucketValue env (complementBuckets negative) : ℤ) =
      (bucketWeight negative : ℤ) - bucketValue env negative := by
    have h := hn
    omega
  linarith

theorem tangent_honest_bounds (env : Environment K)
    (lam v u : Word 254) (klam : Word 256)
    (hz : 2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
      3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    let j := tangentApprox env a b x k + tangentBiasQuot
    (-65 ≤ j ∧ j < 63) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  let j := tangentApprox env a b x k + tangentBiasQuot
  have hcar := tangent_carry_residual env lam v u klam
  dsimp only at hcar
  change -62 * tangentD ≤ j * tangentD -
    (2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
      3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ))) ∧
    j * tangentD -
    (2 * (wordVal env lam : ℤ) * (wordVal env v : ℤ) -
      3 * (wordVal env u : ℤ)^2 - (q : ℤ) * (wordVal env klam : ℤ) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ))) ≤ 47 * tangentD at hcar
  rw [hz, sub_zero] at hcar
  have hDpos := tangentD_pos
  constructor <;> nlinarith [hcar.1, hcar.2, hDpos]

theorem tangent_honest_window (env : ProverEnvironment K)
    (lam v u : Word 254) (klam : Word 256)
    (hz : 2 * (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment v : ℤ) -
      3 * (wordVal env.toEnvironment u : ℤ)^2 - (q : ℤ) * (wordVal env.toEnvironment klam : ℤ) +
      ((dblBiasQ : ℤ) - (aW_nat : ℤ)) = 0) :
    let a := (tangentHi34 lam).toList
    let b := (tangentHi34 v).toList
    let x := (tangentHi34 u).toList
    let k := (tangentKHi klam).toList
    (bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) % (2^42) < 2^7) := by
  dsimp only
  let a := (tangentHi34 lam).toList
  let b := (tangentHi34 v).toList
  let x := (tangentHi34 u).toList
  let k := (tangentKHi klam).toList
  let H := tangentApprox env.toEnvironment a b x k
  let j := H + tangentBiasQuot
  change (bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) % (2^42) < 2^7)
  have hbounds := tangent_honest_bounds env.toEnvironment lam v u klam hz
  dsimp only at hbounds
  change -65 ≤ j ∧ j < 63 at hbounds
  have hval := tangent_hvalue_relation env.toEnvironment a b x k (by simp [a]) (by simp [b]) (by simp [x]) (by simp [k])
  have hsw := signedWindowBuckets_value_eq env.toEnvironment (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)
  have hj : (bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) : ℤ) =
      (j - (-65)) + (2:ℤ)^42 * 1 := by
    rw [hsw]
    dsimp only [j, H, tangentApprox]
    linarith
  have hnon : 0 ≤ j - (-65) := by linarith [hbounds.1]
  have hupper : j - (-65) < (2:ℤ)^42 := by norm_num; linarith [hbounds.2]
  have hmod : (bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) : ℤ) % (2:ℤ)^42 =
      j - (-65) := by
    rw [hj]
    simp only [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hnon (by linarith)
  have hlt : ((j - (-65)) : ℤ) < (2:ℤ)^7 := by norm_num; linarith [hbounds.2]
  have hlt' : ((bucketValue env.toEnvironment (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) (wordBuckets tangentPublicBias.toList 0 42)) % (2^42) : ℕ) : ℤ) <
      (2:ℤ)^7 := by
    rw [Int.natCast_emod]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hmod]
    exact hlt
  exact_mod_cast hlt'



end GF2BatchTileTree.HighWindow
