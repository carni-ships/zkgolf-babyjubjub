import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Solution.BabyJubJubScalarMulGF2.CheckedColumn
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.ColumnCompress
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.EmitColumn
import Solution.BabyJubJubScalarMulGF2.GF2Core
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
import Solution.BabyJubJubScalarMulGF2.RectangleRows
import Solution.BabyJubJubScalarMulGF2.SignedBuckets
import Solution.BabyJubJubScalarMulGF2.SquareShape
import Solution.BabyJubJubScalarMulGF2.TangentBase
import Solution.BabyJubJubScalarMulGF2.TangentCarry
import Solution.BabyJubJubScalarMulGF2.TangentWindow
import Solution.BabyJubJubScalarMulGF2.TangentWindowMeta
import Solution.BabyJubJubScalarMulGF2.WindowCompress
import Solution.BabyJubJubScalarMulGF2.WordRows


section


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
set_option exponentiation.threshold 1024

/-! ## Tangent window with literal-zero public-bias wires omitted -/

def tangentBiasNZBuckets : List (List Wire) :=
  (List.range 42).map (fun k =>
    if (4289518856646).testBit k then [(1 : Wire)] else [])

theorem affineBuckets_tangentBiasNZ : AffineBuckets tangentBiasNZBuckets := by
  intro col hcol
  simp only [tangentBiasNZBuckets, List.mem_map, List.mem_range] at hcol
  rcases hcol with ⟨k, hk, rfl⟩
  split_ifs
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact affine_const 1
  · intro x hx
    cases hx

theorem readsBuckets_tangentBiasNZ {n : ℕ} : ReadsBuckets n tangentBiasNZBuckets := by
  intro col hcol
  simp only [tangentBiasNZBuckets, List.mem_map, List.mem_range] at hcol
  rcases hcol with ⟨k, hk, rfl⟩
  split_ifs
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Reads.const n 1
  · intro x hx
    cases hx

theorem wireSum_constBit (env : Environment K) (b : Bool) :
    wireSum env [constBit b] = wireSum env (if b then [(1 : Wire)] else []) := by
  cases b <;> simp [constBit, wireSum, Expression.eval]

theorem wireSum_biasNZ (env : Environment K) :
    (wordBuckets tangentPublicBias.toList 0 42).map (wireSum env) =
    tangentBiasNZBuckets.map (wireSum env) := by
  unfold wordBuckets tangentBiasNZBuckets
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply]
  have hk' : k < 42 := List.mem_range.mp hk
  have hcol : wordColumn tangentPublicBias.toList 0 k =
      [constBit ((4289518856646).testBit k)] := by
    unfold wordColumn
    have hcond : 0 ≤ k ∧ k - 0 < tangentPublicBias.toList.length := by
      constructor <;> simp [tangentPublicBias, hk']
    rw [if_pos hcond]
    congr 1
    have hget : tangentPublicBias.toList[k]?.getD 0 =
        constBit ((4289518856646).testBit k) := by
      simp [tangentPublicBias, constWord, constBit, hk']
    exact hget
  rw [hcol]
  exact wireSum_constBit env _

theorem bucketValue_congr_wireSum (env : Environment K) :
    ∀ (xs ys : List (List Wire)), xs.length = ys.length →
      xs.map (wireSum env) = ys.map (wireSum env) →
      bucketValue env xs = bucketValue env ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hmap => by
    simp only [List.map_cons, List.cons.injEq] at hmap
    simp only [bucketValue, hmap.1, bucketValue_congr_wireSum env xs ys (by simpa using hlen) hmap.2]

theorem tangentBiasNZ_bucketValue (env : Environment K) :
    bucketValue env tangentBiasNZBuckets = bucketValue env (wordBuckets tangentPublicBias.toList 0 42) := by
  apply bucketValue_congr_wireSum env
  · simp [tangentBiasNZBuckets, wordBuckets]
  · exact (wireSum_biasNZ env).symm

theorem tangentBiasNZ_buckets_length : tangentBiasNZBuckets.length = 42 := by
  simp [tangentBiasNZBuckets]

theorem signedWindowBuckets_NZ_value (env : Environment K)
    (positive negative : List (List Wire)) :
    bucketValue env (signedWindowBuckets positive negative tangentBiasNZBuckets) =
      bucketValue env (signedWindowBuckets positive negative (wordBuckets tangentPublicBias.toList 0 42)) := by
  unfold signedWindowBuckets
  simp only [bucketValue_merge, tangentBiasNZ_bucketValue]

theorem mergeBuckets_map_length (xs ys : List (List Wire)) (h : xs.length = ys.length) :
    (mergeBuckets xs ys).map List.length =
      List.zipWith (fun a b => a + b) (xs.map List.length) (ys.map List.length) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [mergeBuckets]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [mergeBuckets, List.map_cons, List.length_append, List.zipWith_cons_cons]
      congr 1
      exact ih ys (by simpa using h)

theorem zipWith_replicate_one_inv :
    ∀ (X S : List ℕ), X.length = S.length →
      List.zipWith (·+·) X (List.replicate X.length 1) = S →
      X = S.map (· - 1) := by
  intro X
  induction X with
  | nil => intro S _ h; cases S <;> simp_all
  | cons x xs ih =>
    intro S hlen h
    cases S with
    | nil => simp at hlen
    | cons s ss =>
      have hrec : List.replicate (xs.length + 1) 1 = 1 :: List.replicate xs.length 1 := by
        rw [List.replicate_succ]
      simp only [List.length_cons, hrec, List.zipWith_cons_cons] at h
      simp only [List.map_cons]
      rcases List.cons.inj h with ⟨hx, hrest⟩
      have hlen' : xs.length = ss.length := by injection hlen
      have ihs := ih ss hlen' hrest
      rw [← hx]
      simp only [Nat.add_sub_cancel]
      rw [ihs]

def tangentBiasNZLens : List ℕ := tangentBiasNZBuckets.map List.length

def tangentNZColShape : List ℕ :=
  [65, 82, 80, 76, 74, 72, 70, 68, 65, 62, 59, 58, 55, 53, 51, 47,
   46, 44, 41, 39, 36, 34, 31, 29, 27, 25, 22, 20, 18, 15, 12, 11,
   8, 7, 3, 1, 0, 1, 1, 1, 1, 1]

theorem signedWindowBuckets_map_length (pos neg bias : List (List Wire))
    (hp : pos.length = 42) (hn : neg.length = 42) (hb : bias.length = 42) :
    (signedWindowBuckets pos neg bias).map List.length =
      List.zipWith (·+·) (List.zipWith (·+·) (pos.map List.length) (neg.map List.length))
        (bias.map List.length) := by
  unfold signedWindowBuckets
  have hc : (complementBuckets neg).length = 42 := by simp [complementBuckets, hn]
  have h1 : (mergeBuckets pos (complementBuckets neg)).length = 42 := by
    rw [mergeBuckets_length, hp, hc, max_self]
  have hm1 := mergeBuckets_map_length pos (complementBuckets neg) (by rw [hc, hp])
  have hcomp : (complementBuckets neg).map List.length = neg.map List.length := by
    simp [complementBuckets, List.map_map]
  have hm2 := mergeBuckets_map_length (mergeBuckets pos (complementBuckets neg)) bias (by rw [h1, hb])
  rw [hm2, hm1, hcomp]

theorem tangentNZ_shape (a b x k bias : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) (hbias : bias.length = 42) :
    (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets).map List.length =
      tangentNZColShape := by
  have hp : (tangentPositive a b x k 34 42).length = 42 := by
    simp [tangentPositive, mergeBuckets_length, wordBuckets_length, triangleBuckets_length,
      quotientBuckets_length, shiftedBuckets]
  have hn : (tangentNegative a b x k 34 42).length = 42 := by
    simp [tangentNegative, mergeBuckets_length, wordBuckets_length, rectangleBuckets_length,
      quotientBuckets_length]
  have hbNZ : tangentBiasNZBuckets.length = 42 := tangentBiasNZ_buckets_length
  have hnew := signedWindowBuckets_map_length (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) tangentBiasNZBuckets hp hn hbNZ
  have horig := tangent_shape_cc a b x k bias ha hb hx hk hbias
  have hb0 : (wordBuckets bias 0 42).length = 42 := by simp [wordBuckets]
  have hneworig := signedWindowBuckets_map_length (tangentPositive a b x k 34 42)
    (tangentNegative a b x k 34 42) (wordBuckets bias 0 42) hp hn hb0
  have hbiaslen : (wordBuckets bias 0 42).map List.length = List.replicate 42 1 := by
    unfold wordBuckets
    rw [List.map_map]
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_replicate]
      unfold wordColumn
      have hcond : 0 ≤ i ∧ i - 0 < bias.length := by
        have hi : i < 42 := by simpa using hi1
        constructor <;> omega
      simp [show i < bias.length by omega]
  have hinner : List.zipWith (·+·) ((tangentPositive a b x k 34 42).map List.length)
      ((tangentNegative a b x k 34 42).map List.length) = tangentColShape.map (· - 1) := by
    apply zipWith_replicate_one_inv
    · simp [hp, hn, tangentColShape]
    · have hXlen : (List.zipWith (·+·) ((tangentPositive a b x k 34 42).map List.length)
          ((tangentNegative a b x k 34 42).map List.length)).length = 42 := by
        simp [hp, hn]
      rw [hXlen, ← hbiaslen, ← hneworig]
      exact horig
  rw [hnew, hinner]
  decide

theorem tangentNZ_bucket_length (a b x k : List Wire) (h : ℕ) :
    (signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets).length = 42 := by
  simp [signedWindowBuckets, tangentPositive, tangentNegative, mergeBuckets_length,
    wordBuckets_length, triangleBuckets_length, rectangleBuckets_length, quotientBuckets_length,
    complementBuckets, shiftedBuckets, tangentBiasNZ_buckets_length]

theorem tangentNZ_carry_length (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) (n : ℕ) :
    ((windowCheck (signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets) 7).output n).2.length = 1 := by
  rw [windowCheck_carry_length]
  have hshape := tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have htake : ((signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).map List.length =
      tangentNZColShape.take 7 := by
    rw [← hshape, List.map_take]
  have hdrop : ((signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).map List.length =
      tangentNZColShape.drop 7 := by
    rw [← hshape, List.map_drop]
  rw [htake, hdrop]
  rw [emittedFinalCarry_eq_carryFold, emittedFinalCarry_eq_carryFold]
  decide

def tangentWindowNZ (a b x k : List Wire) (h : ℕ) : Circuit K (List Wire × List Wire) :=
  windowCheck (signedWindowBuckets (tangentPositive a b x k h 42)
    (tangentNegative a b x k h 42) tangentBiasNZBuckets) 7

def tangentWindowCheckedNZ (a b x k : List Wire) (h : ℕ) :
    Circuit K (List Wire × List Wire) := do
  let out ← tangentWindowNZ a b x k h
  let c := out.2.getD 0 0
  let _ ← assertEqWire c 1
  pure out

def tangentWindowCheckedNZCost (a b x k : List Wire) (h : ℕ) : Count :=
  (emittedBucketCount (((signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets).take 7).map List.length) 0 +
    checkedBucketCount (((signedWindowBuckets (tangentPositive a b x k h 42)
      (tangentNegative a b x k h 42) tangentBiasNZBuckets).drop 7).map List.length)
        (emittedFinalCarry (((signedWindowBuckets (tangentPositive a b x k h 42)
          (tangentNegative a b x k h 42) tangentBiasNZBuckets).take 7).map List.length) 0)) +
    (⟨0, 1⟩ : Count)

theorem tangentWindowCheckedNZ_cost (a b x k : List Wire) (h : ℕ) :
    CostIs (tangentWindowCheckedNZ a b x k h) (tangentWindowCheckedNZCost a b x k h) := by
  unfold tangentWindowCheckedNZ tangentWindowNZ
  refine costIs_eq (CostIs.bind (windowCheck_cost _ 7) fun out =>
    CostIs.bind (assertEqWire_cost (out.2.getD 0 0) 1) fun _ =>
    CostIs.pure out) ?_
  unfold tangentWindowCheckedNZCost
  simp only [Count.add_zero]

def tangentWindowCheckedNZCostConst : Count := ⟨1472, 1508⟩

theorem tangentWindowCheckedNZCost_shape (a b x k : List Wire)
    (ha : a.length = 34) (hb : b.length = 34) (hx : x.length = 34)
    (hk : k.length = 36) :
    tangentWindowCheckedNZCost a b x k 34 = tangentWindowCheckedNZCostConst := by
  have hshape := tangentNZ_shape a b x k tangentPublicBias.toList ha hb hx hk (by simp [tangentPublicBias])
  have htake : ((signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets).take 7).map List.length =
      tangentNZColShape.take 7 := by
    rw [← hshape, List.map_take]
  have hdrop : ((signedWindowBuckets (tangentPositive a b x k 34 42)
      (tangentNegative a b x k 34 42) tangentBiasNZBuckets).drop 7).map List.length =
      tangentNZColShape.drop 7 := by
    rw [← hshape, List.map_drop]
  unfold tangentWindowCheckedNZCost tangentWindowCheckedNZCostConst
  simp only [htake, hdrop]
  decide +kernel

def tangentWindowCheckedNZElabConst : ℕ := tangentWindowCheckedNZCostConst.allocations





private theorem affineList_getD' {xs : List Wire} (h : AffineList xs) (i : ℕ) :
    Affine (xs.getD i 0) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact affine_const 0

private theorem readsList_getD' {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (i : ℕ) :
    Reads n (xs.getD i 0) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Reads.const n 0









end GF2BatchTileTree.HighWindow

end

section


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
set_option exponentiation.threshold 1024

/-! ## Fused checker tails for the last empty and literal-one columns -/

private def assertZeroWire (e : Wire) : Circuit K Unit := Circuit.assertZero e

private theorem assertZeroWire_cost (e : Wire) : CostIs (assertZeroWire e) ⟨0, 1⟩ := fun _ => rfl

private theorem assertZeroWire_elab (e : Wire) : ElabSpec (assertZeroWire e) 0 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

private theorem assertZeroWire_checked {aff : Prop} (e : Wire) (hrow : aff → isR1CSRow e) :
    Checked aff (assertZeroWire e) (fun _ => True) where
  rank h := fun _ => ⟨hrow h, trivial⟩
  ir _ := trivial
  output _ _ := trivial

private theorem assertZeroWire_safe (n : ℕ) (e : Wire) :
    Safe n (assertZeroWire e) (fun _ _ => True) :=
  fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩

private theorem assertZeroWire_sound (env : Environment K) (e : Wire) :
    soundJudge env (assertZeroWire e) (fun _ => e.eval env = 0) := by
  intro n hs
  exact ⟨hs.1, ⟨trivial, trivial⟩⟩

private theorem assertZeroWire_complete (env : ProverEnvironment K) (e : Wire)
    (h : e.eval env.toEnvironment = 0) :
    completeJudge env (assertZeroWire e) (fun _ => True) := by
  intro n _
  exact ⟨trivial, h, trivial⟩

theorem wireSum_le_length (env : Environment K) (xs : List Wire) :
    wireSum env xs ≤ xs.length := by
  induction xs with
  | nil => simp [wireSum]
  | cons x xs ih =>
      simp only [wireSum, List.map_cons, List.sum_cons, List.length_cons] at *
      have hx : (x.eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
      omega


private theorem affineList_getD_fuse {xs : List Wire} (h : AffineList xs) (i : ℕ) :
    Affine (xs.getD i 0) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact affine_const 0

def checkTailTwo (carry : List Wire) : Circuit K (List Wire) := do
  let a := carry.getD 0 (0 : Wire)
  let b := carry.getD 1 (0 : Wire)
  assertZeroWire (a * b + (1 : Wire))
  pure [(1 : Wire)]

theorem checkTailTwo_cost (carry : List Wire) :
    CostIs (checkTailTwo carry) ⟨0, 1⟩ := by
  unfold checkTailTwo
  exact costIs_eq (CostIs.bind (assertZeroWire_cost _) fun _ => CostIs.pure _) (by rfl)

theorem checkTailTwo_elab (carry : List Wire) : ElabSpec (checkTailTwo carry) 0 := by
  unfold checkTailTwo
  exact ElabSpec.eq (ElabSpec.bind (assertZeroWire_elab _) fun _ => ElabSpec.pure _) rfl

theorem checkTailTwo_checked {aff : Prop} (carry : List Wire)
    (hc : aff → AffineList carry) :
    Checked aff (checkTailTwo carry) (fun out => AffineList out) := by
  unfold checkTailTwo
  refine Checked.bind (assertZeroWire_checked _ (fun h => isR1CSRow_mul_add
    (affineList_getD_fuse (hc h) 0) (affineList_getD_fuse (hc h) 1) (affine_const 1))) fun _ _ => ?_
  exact Checked.pure _ (fun h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact affine_const 1)

theorem checkTailTwo_safe {n : ℕ} (carry : List Wire) :
    Safe n (checkTailTwo carry) (fun k out => ReadsList k out) := by
  unfold checkTailTwo
  refine Safe.bind (assertZeroWire_safe n _) fun k _ _ _ => ?_
  exact Safe.pure _ (fun k' _ => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Reads.const k' 1)

theorem checkTailTwo_sound (env : Environment K) (carry : List Wire)
    (hlen : carry.length = 2) :
    soundJudge env (checkTailTwo carry) (fun out =>
      out = [(1 : Wire)] ∧ wireSum env carry = 2) := by
  cases carry with
  | nil => simp at hlen
  | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b u =>
          cases u with
          | nil =>
              unfold checkTailTwo
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
              refine soundJudge.bind (assertZeroWire_sound env
                (a * b + (1 : Wire))) fun _ hz => ?_
              apply soundJudge.pure
              constructor
              · rfl
              · have hz' : a.eval env * b.eval env + 1 = 0 := by
                  simpa [Expression.eval] using hz
                have hv : (a.eval env).val + (b.eval env).val = 2 := by
                  rcases f2_cases (a.eval env) with ha | ha <;>
                    rcases f2_cases (b.eval env) with hb | hb <;>
                    simp [ha, hb] at hz' ⊢ <;> decide
                simpa [wireSum] using hv
          | cons c u => simp at hlen

theorem checkTailTwo_complete (env : ProverEnvironment K) (carry : List Wire)
    (hlen : carry.length = 2) (hsum : wireSum env.toEnvironment carry = 2) :
    completeJudge env (checkTailTwo carry) (fun out => out = [(1 : Wire)]) := by
  cases carry with
  | nil => simp at hlen
  | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b u =>
          cases u with
          | nil =>
              unfold checkTailTwo
              simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
              have hv : (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val = 2 := by
                simpa [wireSum] using hsum
              have hpair : (a.eval env.toEnvironment).val = 1 ∧
                  (b.eval env.toEnvironment).val = 1 := by
                have ha := f2_val_lt (a.eval env.toEnvironment)
                have hb := f2_val_lt (b.eval env.toEnvironment)
                omega
              have heq : a.eval env.toEnvironment = 1 ∧ b.eval env.toEnvironment = 1 := by
                have hv1 : ((1 : K).val) = 1 := rfl
                constructor
                · apply ZMod.val_injective 2
                  rw [hv1]; exact hpair.1
                · apply ZMod.val_injective 2
                  rw [hv1]; exact hpair.2
              have hz : (a * b + (1 : Wire)).eval env.toEnvironment = 0 := by
                simp [Expression.eval, heq.1, heq.2]
                decide
              refine completeJudge.bind (assertZeroWire_complete env _ hz) fun _ _ => ?_
              apply completeJudge.pure
              rfl
          | cons c u => simp at hlen

def checkTailThree (carry : List Wire) : Circuit K (List Wire) := do
  let a := carry.getD 0 (0 : Wire)
  let b := carry.getD 1 (0 : Wire)
  let c := carry.getD 2 (0 : Wire)
  assertZeroWire (a + b + c)
  assertZeroWire ((a + b) * (a + c) + (a + (1 : Wire)))
  pure [(1 : Wire)]

theorem checkTailThree_cost (carry : List Wire) :
    CostIs (checkTailThree carry) ⟨0, 2⟩ := by
  unfold checkTailThree
  exact costIs_eq (CostIs.bind (assertZeroWire_cost _) fun _ =>
    CostIs.bind (assertZeroWire_cost _) fun _ => CostIs.pure _) (by rfl)

theorem checkTailThree_elab (carry : List Wire) : ElabSpec (checkTailThree carry) 0 := by
  unfold checkTailThree
  exact ElabSpec.eq (ElabSpec.bind (assertZeroWire_elab _) fun _ =>
    ElabSpec.bind (assertZeroWire_elab _) fun _ => ElabSpec.pure _) rfl

theorem checkTailThree_checked {aff : Prop} (carry : List Wire)
    (hc : aff → AffineList carry) :
    Checked aff (checkTailThree carry) (fun out => AffineList out) := by
  unfold checkTailThree
  refine Checked.bind (assertZeroWire_checked _
    (fun h => Solution.BabyJubJubScalarMulGF2.GF2Core.isR1CSRow_of_affine (affine_add (affine_add
      (affineList_getD_fuse (hc h) 0) (affineList_getD_fuse (hc h) 1))
      (affineList_getD_fuse (hc h) 2)))) fun _ _ => ?_
  refine Checked.bind (assertZeroWire_checked _
    (fun h => isR1CSRow_mul_add
      (affine_add (affineList_getD_fuse (hc h) 0) (affineList_getD_fuse (hc h) 1))
      (affine_add (affineList_getD_fuse (hc h) 0) (affineList_getD_fuse (hc h) 2))
      (affine_add (affineList_getD_fuse (hc h) 0) (affine_const 1)))) fun _ _ => ?_
  exact Checked.pure _ (fun h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact affine_const 1)

theorem checkTailThree_safe {n : ℕ} (carry : List Wire) :
    Safe n (checkTailThree carry) (fun k out => ReadsList k out) := by
  unfold checkTailThree
  refine Safe.bind (assertZeroWire_safe n _) fun k _ _ _ => ?_
  refine Safe.bind (assertZeroWire_safe k _) fun k' _ _ _ => ?_
  exact Safe.pure _ (fun k'' _ => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Reads.const k'' 1)

private theorem f2_triple_two (a b c : K)
    (hpar : a + b + c = 0) (hprod : (a + b) * (a + c) + (a + 1) = 0) :
    a.val + b.val + c.val = 2 := by
  rcases f2_cases a with rfl | rfl <;>
    rcases f2_cases b with rfl | rfl <;>
    rcases f2_cases c with rfl | rfl
  all_goals first
    | (exfalso; revert hpar hprod; decide)
    | (simp only [ZMod.val_zero, ZMod.val_one]; try norm_num)

private theorem f2_triple_two_rev (a b c : K) (h : a.val + b.val + c.val = 2) :
    a + b + c = 0 ∧ (a + b) * (a + c) + (a + 1) = 0 := by
  rcases f2_cases a with rfl | rfl <;>
    rcases f2_cases b with rfl | rfl <;>
    rcases f2_cases c with rfl | rfl
  all_goals first
    | (exfalso; revert h; decide)
    | decide

theorem checkTailThree_sound (env : Environment K) (carry : List Wire)
    (hlen : carry.length = 3) :
    soundJudge env (checkTailThree carry) (fun out =>
      out = [(1 : Wire)] ∧ wireSum env carry = 2) := by
  cases carry with
  | nil => simp at hlen
  | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b u =>
          cases u with
          | nil => simp at hlen
          | cons c v =>
              cases v with
              | nil =>
                  unfold checkTailThree
                  simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
                  refine soundJudge.bind (assertZeroWire_sound env
                    (a + b + c)) fun _ h1 => ?_
                  refine soundJudge.bind (assertZeroWire_sound env
                    ((a + b) * (a + c) + (a + (1 : Wire)))) fun _ h2 => ?_
                  apply soundJudge.pure
                  constructor
                  · rfl
                  · have h1' : a.eval env + b.eval env + c.eval env = 0 := by
                      simpa [Expression.eval] using h1
                    have h2' : (a.eval env + b.eval env) * (a.eval env + c.eval env) +
                        (a.eval env + 1) = 0 := by
                      simpa [Expression.eval] using h2
                    have hv := f2_triple_two (a.eval env) (b.eval env) (c.eval env) h1' h2'
                    simpa [wireSum, Nat.add_assoc] using hv
              | cons d w => simp at hlen

theorem checkTailThree_complete (env : ProverEnvironment K) (carry : List Wire)
    (hlen : carry.length = 3) (hsum : wireSum env.toEnvironment carry = 2) :
    completeJudge env (checkTailThree carry) (fun out => out = [(1 : Wire)]) := by
  cases carry with
  | nil => simp at hlen
  | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b u =>
          cases u with
          | nil => simp at hlen
          | cons c v =>
              cases v with
              | nil =>
                  unfold checkTailThree
                  simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
                  have hv : (a.eval env.toEnvironment).val +
                      (b.eval env.toEnvironment).val +
                      (c.eval env.toEnvironment).val = 2 := by
                    simpa [wireSum, Nat.add_assoc] using hsum
                  have hboth := f2_triple_two_rev (a.eval env.toEnvironment)
                    (b.eval env.toEnvironment) (c.eval env.toEnvironment) hv
                  have h1 : (a + b + c).eval env.toEnvironment = 0 := by
                    simpa [Expression.eval] using hboth.1
                  have h2 : ((a + b) * (a + c) + (a + (1 : Wire))).eval env.toEnvironment = 0 := by
                    simpa [Expression.eval] using hboth.2
                  refine completeJudge.bind (assertZeroWire_complete env _ h1) fun _ _ => ?_
                  refine completeJudge.bind (assertZeroWire_complete env _ h2) fun _ _ => ?_
                  apply completeJudge.pure
                  rfl
              | cons d w => simp at hlen

theorem checkBuckets_sound_len (env : Environment K) (cols : List (List Wire))
    (carry : List Wire) (L : ℕ)
    (hlen : ∀ n, ((checkBuckets cols carry).output n).length = L) :
    soundJudge env (checkBuckets cols carry) (fun out =>
      out.length = L ∧
      wireSum env carry + bucketValue env cols = 2^cols.length * wireSum env out) := by
  intro n hs
  obtain ⟨hval, hreq⟩ := checkBuckets_sound env cols carry n hs
  exact ⟨⟨hlen n, hval⟩, hreq⟩

theorem checkBuckets_complete_len (env : ProverEnvironment K) (cols : List (List Wire))
    (carry : List Wire) (L : ℕ)
    (hlen : ∀ n, ((checkBuckets cols carry).output n).length = L)
    (hdiv : 2^cols.length ∣ wireSum env.toEnvironment carry + bucketValue env.toEnvironment cols) :
    completeJudge env (checkBuckets cols carry) (fun out =>
      out.length = L ∧
      wireSum env.toEnvironment carry + bucketValue env.toEnvironment cols =
        2^cols.length * wireSum env.toEnvironment out) := by
  intro n hs
  obtain ⟨hval, hreq⟩ := checkBuckets_complete env cols carry hdiv n hs
  exact ⟨⟨hlen n, hval⟩, hreq⟩

theorem checkTailTwo_output (carry : List Wire) (n : ℕ) :
    ((checkTailTwo carry).output n) = [(1 : Wire)] := rfl

theorem checkTailThree_output (carry : List Wire) (n : ℕ) :
    ((checkTailThree carry).output n) = [(1 : Wire)] := rfl

private theorem wireSum_oneWire_fuse (env : Environment K) :
    wireSum env [(1 : Wire)] = 1 := by
  simp [wireSum]
  change (ZMod.val (1 : K)) = 1
  decide

private theorem bucketValue_replicate_one_fuse (env : Environment K) (m : ℕ) :
    bucketValue env (List.replicate m [(1 : Wire)]) = 2^m - 1 := by
  induction m with
  | zero => simp [bucketValue]
  | succ m ih =>
      rw [List.replicate_succ, bucketValue]
      simp only [wireSum_oneWire_fuse, ih, Nat.pow_succ]
      have hpos : 0 < 2^m := Nat.two_pow_pos m
      omega

theorem bucketValue_tail_square (env : Environment K) :
    bucketValue env (([] : List Wire) :: List.replicate 6 [(1 : Wire)]) = 126 := by
  simp only [bucketValue, wireSum, List.map_nil, List.sum_nil, Nat.zero_add]
  rw [bucketValue_replicate_one_fuse env 6]
  norm_num

theorem bucketValue_tail_tangent (env : Environment K) :
    bucketValue env (([] : List Wire) :: List.replicate 5 [(1 : Wire)]) = 62 := by
  simp only [bucketValue, wireSum, List.map_nil, List.sum_nil, Nat.zero_add]
  rw [bucketValue_replicate_one_fuse env 5]
  norm_num

end GF2BatchTileTree.HighWindow

end
