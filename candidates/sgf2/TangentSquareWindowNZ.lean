import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.EndColumnInterface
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
import Solution.BabyJubJubScalarMulGF2.RectangleTailBridge
import Solution.BabyJubJubScalarMulGF2.RetainedSquareInterface
import Solution.BabyJubJubScalarMulGF2.RetainedSquareLow
import Solution.BabyJubJubScalarMulGF2.SquareCallerWords
import Solution.BabyJubJubScalarMulGF2.SquareConcrete
import Solution.BabyJubJubScalarMulGF2.SquareCostEval
import Solution.BabyJubJubScalarMulGF2.SquareWindow
import Solution.BabyJubJubScalarMulGF2.TangentCarry
import Solution.BabyJubJubScalarMulGF2.TangentWindowOne
import Solution.BabyJubJubScalarMulGF2.WindowBridge
import Solution.BabyJubJubScalarMulGF2.WindowCompletion
import Solution.BabyJubJubScalarMulGF2.WindowZero


section









namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

/-! ## Square window with literal-zero public-bias wires omitted and trailing-one emission -/

private theorem squareBiasNZ_buckets_length' : squareBiasNZBuckets.length = 42 := by
  simp [squareBiasNZBuckets]

private theorem squareBiasNZ_bucketValue' (env : Environment K) :
    bucketValue env squareBiasNZBuckets =
      bucketValue env (wordBuckets squarePublicBias.toList 0 42) := by
  simpa [squarePublicBias] using squareBiasNZ_bucketValue env

theorem affineBuckets_squareBiasNZ : AffineBuckets squareBiasNZBuckets := by
  intro col hcol
  simp only [squareBiasNZBuckets, List.mem_map, List.mem_range] at hcol
  rcases hcol with ⟨k, hk, rfl⟩
  split_ifs
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact affine_const 1
  · intro x hx
    cases hx

theorem readsBuckets_squareBiasNZ {n : ℕ} : ReadsBuckets n squareBiasNZBuckets := by
  intro col hcol
  simp only [squareBiasNZBuckets, List.mem_map, List.mem_range] at hcol
  rcases hcol with ⟨k, hk, rfl⟩
  split_ifs
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Reads.const n 1
  · intro x hx
    cases hx

def squareBiasNZLens : List ℕ := squareBiasNZBuckets.map List.length

def squareNZColShape : List ℕ :=
  [31, 29, 29, 27, 28, 26, 26, 24, 23, 21, 22, 20, 19, 18, 18, 16,
   17, 15, 14, 13, 12, 11, 12, 10, 9, 8, 8, 6, 5, 4, 5, 3,
   4, 2, 2, 0, 1, 1, 1, 1, 1, 1]

theorem squareWindowPositive_length (x k : List Wire) (h : ℕ) :
    (squareWindowPositive x k h 42).length = 42 := by
  simp [squareWindowPositive, mergeBuckets_length, wordBuckets_length, quotientBuckets_length]

theorem squareWindowNegative_length (x k : List Wire) (h : ℕ) :
    (squareWindowNegative x k h 42).length = 42 := by
  simp [squareWindowNegative, mergeBuckets_length, wordBuckets_length, triangleBuckets_length,
    quotientBuckets_length]

theorem squareNZ_shape (x : Word 33) (k : Word 35) :
    (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length =
      squareNZColShape := by
  have hp : (squareWindowPositive x.toList k.toList 33 42).length = 42 :=
    squareWindowPositive_length x.toList k.toList 33
  have hn : (squareWindowNegative x.toList k.toList 33 42).length = 42 :=
    squareWindowNegative_length x.toList k.toList 33
  have hbNZ : squareBiasNZBuckets.length = 42 := squareBiasNZ_buckets_length'
  have hnew := signedWindowBuckets_map_length (squareWindowPositive x.toList k.toList 33 42)
    (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets hp hn hbNZ
  have horig := square_shapes_fixed x k
  have hb0 : (wordBuckets squarePublicBias.toList 0 42).length = 42 := by simp [wordBuckets]
  have hneworig := signedWindowBuckets_map_length (squareWindowPositive x.toList k.toList 33 42)
    (squareWindowNegative x.toList k.toList 33 42) (wordBuckets squarePublicBias.toList 0 42) hp hn hb0
  have hbiaslen : (wordBuckets squarePublicBias.toList 0 42).map List.length = List.replicate 42 1 :=
    square_bias_shape
  let X := List.zipWith (·+·) ((squareWindowPositive x.toList k.toList 33 42).map List.length)
      ((squareWindowNegative x.toList k.toList 33 42).map List.length)
  let orig := (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42)
      (wordBuckets squarePublicBias.toList 0 42)).map List.length
  have hXlen : X.length = 42 := by
    simp [X, hp, hn]
  have horiglen : orig.length = 42 := by
    have h := square_shapes_fixed x k
    dsimp only [orig]
    rw [h]
    decide
  have hzip : List.zipWith (·+·) X (List.replicate X.length 1) = orig := by
    have hrep : List.replicate X.length 1 = List.replicate 42 1 := by rw [hXlen]
    rw [hrep]
    dsimp only [orig]
    rw [hneworig, hbiaslen]
  have hinner : X = orig.map (· - 1) :=
    zipWith_replicate_one_inv X orig (by omega) hzip
  rw [hnew]
  change List.zipWith (·+·) X (squareBiasNZBuckets.map List.length) = squareNZColShape
  rw [hinner]
  dsimp only [orig]
  rw [square_shapes_fixed x k]
  decide

private theorem sqTestBit_zero : Nat.testBit 4360545977589 0 = true := by
  rw [Nat.testBit_zero]
  norm_num

private theorem sqTestBit_two : Nat.testBit 4360545977589 2 = true := by
  rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_zero]
  norm_num

private theorem sqTestBit_four : Nat.testBit 4360545977589 4 = true := by
  rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
    Nat.testBit_zero]
  norm_num

theorem squareBiasNZ_getD_zero : squareBiasNZBuckets.getD 0 [] = [(1 : Wire)] := by
  unfold squareBiasNZBuckets
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  rw [sqTestBit_zero]
  simp

theorem squareBiasNZ_getD_two : squareBiasNZBuckets.getD 2 [] = [(1 : Wire)] := by
  unfold squareBiasNZBuckets
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  rw [sqTestBit_two]
  simp

theorem squareBiasNZ_getD_four : squareBiasNZBuckets.getD 4 [] = [(1 : Wire)] := by
  unfold squareBiasNZBuckets
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  rw [sqTestBit_four]
  simp

private theorem dropLast_append_one_append_sq (xs ys : List Wire) :
    (xs ++ (ys ++ [(1 : Wire)])).dropLast ++ [(1 : Wire)] = xs ++ (ys ++ [(1 : Wire)]) := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

theorem squareNZ_col_last_one (x k : List Wire) (h kk : ℕ)
    (hkk : kk < 42) (hb : squareBiasNZBuckets.getD kk [] = [(1 : Wire)]) :
    ((signedWindowBuckets (squareWindowPositive x k h 42)
        (squareWindowNegative x k h 42) squareBiasNZBuckets).getD kk []).dropLast ++ [(1 : Wire)] =
      (signedWindowBuckets (squareWindowPositive x k h 42)
        (squareWindowNegative x k h 42) squareBiasNZBuckets).getD kk [] := by
  have hp : kk < (squareWindowPositive x k h 42).length := by
    rw [squareWindowPositive_length]; exact hkk
  have hn : kk < (squareWindowNegative x k h 42).length := by
    rw [squareWindowNegative_length]; exact hkk
  have hbl : kk < squareBiasNZBuckets.length := by
    rw [squareBiasNZ_buckets_length']; exact hkk
  have hcol := signedWindowBuckets_getD_lt (squareWindowPositive x k h 42)
    (squareWindowNegative x k h 42) squareBiasNZBuckets kk hp hn hbl
  rw [hb] at hcol
  rw [hcol]
  simpa only [List.append_assoc] using dropLast_append_one_append_sq _ _

theorem squareNZ_bucket_length (x k : List Wire) (h : ℕ) :
    (signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasNZBuckets).length = 42 := by
  simp [signedWindowBuckets, squareWindowPositive, squareWindowNegative, mergeBuckets_length,
    wordBuckets_length, triangleBuckets_length, quotientBuckets_length, complementBuckets,
    squareBiasNZ_buckets_length']

theorem squareBiasNZ_getD_tail (kk : ℕ) (h1 : 36 ≤ kk) (h2 : kk < 42) :
    squareBiasNZBuckets.getD kk [] = [(1 : Wire)] := by
  unfold squareBiasNZBuckets
  rw [List.getD_eq_getElem _ _ (by simp [h2])]
  simp only [List.getElem_map, List.getElem_range]
  interval_cases kk <;>
    (rw [show Nat.testBit 4360545977589 _ = true by decide]; simp)

theorem squareNZ_col_eq_one (x : Word 33) (k : Word 35)
    (kk : ℕ) (h1 : 36 ≤ kk) (h2 : kk < 42) :
    (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).getD kk [] = [(1 : Wire)] := by
  let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets
  have hshape : cols.map List.length = squareNZColShape := by
    dsimp only [cols]; exact squareNZ_shape x k
  have hlen_cols : cols.length = 42 := by
    dsimp only [cols]; exact squareNZ_bucket_length x.toList k.toList 33
  have hkklen : kk < cols.length := by rw [hlen_cols]; exact h2
  have hclen : (cols.getD kk []).length = 1 := by
    rw [getD_length_of_shape cols squareNZColShape hshape kk hkklen]
    interval_cases kk <;> decide
  have hlast : (cols.getD kk []).dropLast ++ [(1:Wire)] = cols.getD kk [] := by
    dsimp only [cols]
    exact squareNZ_col_last_one x.toList k.toList 33 kk h2 (squareBiasNZ_getD_tail kk h1 h2)
  have hdrop : (cols.getD kk []).dropLast = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_dropLast, hclen]
  rw [← hlast, hdrop]
  rfl

theorem squareNZ_col35_empty (x : Word 33) (k : Word 35) :
    let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets
    cols.getD 35 [] = [] := by
  intro cols
  have hlen : cols.length = 42 := squareNZ_bucket_length x.toList k.toList 33
  have hshape : cols.map List.length = squareNZColShape := by
    dsimp only [cols]; exact squareNZ_shape x k
  have h35 : (cols.getD 35 []).length = 0 := by
    rw [getD_length_of_shape cols squareNZColShape hshape 35 (by rw [hlen]; omega)]
    decide
  exact List.eq_nil_of_length_eq_zero h35

theorem squareNZ_tail_after30 (x : Word 33) (k : Word 35) :
    let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets
    (cols.drop 5).drop 30 = ([] : List Wire) :: List.replicate 6 [(1:Wire)] := by
  intro cols
  have hlen : cols.length = 42 := squareNZ_bucket_length x.toList k.toList 33
  apply List.ext_getElem
  · simp [List.length_drop, hlen]
  · intro i hi1 hi2
    have hi : i < 7 := by simpa using hi2
    have hi7 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hi7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h35 := squareNZ_col35_empty x k
      dsimp only at h35
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at h35
      simp only [List.getElem_drop, List.getElem_cons_zero]
      exact h35
    · have hcol := squareNZ_col_eq_one x k 36 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol
    · have hcol := squareNZ_col_eq_one x k 37 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol
    · have hcol := squareNZ_col_eq_one x k 38 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol
    · have hcol := squareNZ_col_eq_one x k 39 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol
    · have hcol := squareNZ_col_eq_one x k 40 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol
    · have hcol := squareNZ_col_eq_one x k 41 (by omega) (by omega)
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
      simp only [List.getElem_drop, List.getElem_cons_succ, List.getElem_replicate]
      exact hcol

theorem squareNZ_tail_after28 (x : Word 33) (k : Word 35) :
    let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets
    (cols.drop 5).drop 28 = (cols.getD 33 []) :: (cols.getD 34 []) ::
      ([] : List Wire) :: List.replicate 6 [(1:Wire)] := by
  intro cols
  have hlen : cols.length = 42 := squareNZ_bucket_length x.toList k.toList 33
  have hlt : 28 < (cols.drop 5).length := by simp [List.length_drop, hlen]
  rw [List.drop_eq_getElem_cons hlt]
  have hget : (cols.drop 5)[28]'hlt = cols.getD 33 [] := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
    simp
  rw [hget]
  have hlt29 : 29 < (cols.drop 5).length := by simp [List.length_drop, hlen]
  rw [List.drop_eq_getElem_cons hlt29]
  have hget2 : (cols.drop 5)[29]'hlt29 = cols.getD 34 [] := by
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
    simp
  rw [hget2]
  simpa using squareNZ_tail_after30 x k

theorem squarePrefix_carry_len_two (x : Word 33) (k : Word 35)
    (carry : List Wire) (hlen : carry.length = 27) (n : ℕ) :
    ((checkBuckets (((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).drop 5).take 30) carry).output n).length = 2 := by
  let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets
  have hshape : cols.map List.length = squareNZColShape := by
    dsimp only [cols]; exact squareNZ_shape x k
  rw [checkBuckets_carry_length, hlen]
  have hmap : (((cols.drop 5).take 30).map List.length) = (squareNZColShape.drop 5).take 30 := by
    rw [← hshape, List.map_take, List.map_drop]
  rw [hmap]
  decide +kernel

def squareFlags : List Bool := [true, false, true, false, true]

def squareTokRestFlags : List Bool :=
  (List.range 27).map (fun i => Nat.testBit 4360545977589 (6 + i))

def squareTokShape : List ℕ := (squareNZColShape.drop 5).take 28

def squareEmitNZ (cols : List (List Wire)) : Circuit K (List Wire × List Wire) :=
  emitBucketsOne cols squareFlags []

def emitSquareWindowOne (cols : List (List Wire)) : Circuit K (List Wire × List Wire) := do
  let out ← squareEmitNZ cols
  let carry ← checkWindowTok ((cols.drop 5).take 28) (true :: squareTokRestFlags) out.2
  let tail ← checkTailColTwo (cols.getD 33 []) (cols.getD 34 []) carry
  pure (out.1, tail)

def squareWindowNZ1 (x k : List Wire) (h : ℕ) : Circuit K (List Wire × List Wire) :=
  emitSquareWindowOne (signedWindowBuckets (squareWindowPositive x k h 42)
    (squareWindowNegative x k h 42) squareBiasNZBuckets)

theorem squareNZ_flagsLastOne (x k : List Wire) (h : ℕ) :
    FlagsLastOne (signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasNZBuckets) squareFlags := by
  intro i hi hfi
  have hi5 : i < 5 := by simpa [squareFlags] using hi
  interval_cases i <;> simp [squareFlags] at hfi
  · exact squareNZ_col_last_one x k h 0 (by omega) squareBiasNZ_getD_zero
  · exact squareNZ_col_last_one x k h 2 (by omega) squareBiasNZ_getD_two
  · exact squareNZ_col_last_one x k h 4 (by omega) squareBiasNZ_getD_four

private theorem getD_checked_42_sq (cols : List (List Wire)) (hlen : cols.length = 42)
    (start len i : ℕ) (hi : i < len) (hsum : start + len ≤ 42) :
    (((cols.drop start).take len).getD i []) = cols.getD (start + i) [] := by
  have h1 : i < ((cols.drop start).take len).length := by
    rw [List.length_take, List.length_drop, hlen]; omega
  rw [List.getD_eq_getElem _ _ h1]
  have h2 : start + i < cols.length := by omega
  rw [List.getD_eq_getElem _ _ h2]
  simp only [List.getElem_take, List.getElem_drop]

theorem squareBiasNZ_getD_of_testBit (kk : ℕ) (hkk : kk < 42)
    (h : Nat.testBit 4360545977589 kk = true) :
    squareBiasNZBuckets.getD kk [] = [(1 : Wire)] := by
  unfold squareBiasNZBuckets
  rw [List.getD_eq_getElem _ _ (by simp [hkk])]
  simp only [List.getElem_map, List.getElem_range]
  rw [h]
  simp

theorem squareTokRestFlags_length : squareTokRestFlags.length = 27 := by
  simp [squareTokRestFlags]

theorem squareTokRestFlags_getD (i : ℕ) (hi : i < 27) :
    squareTokRestFlags.getD i false = Nat.testBit 4360545977589 (6 + i) := by
  unfold squareTokRestFlags
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

theorem squareTokFlagsLastOne (x k : List Wire) (h : ℕ) :
    TokFlagsLastOne (((signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasNZBuckets).drop 5).take 28)
      (true :: squareTokRestFlags) := by
  intro i hi hfi
  have hi28 : i < 28 := by
    have := hi
    rw [List.length_cons, squareTokRestFlags_length] at this
    omega
  let cols := signedWindowBuckets (squareWindowPositive x k h 42)
    (squareWindowNegative x k h 42) squareBiasNZBuckets
  have hlen : cols.length = 42 := squareNZ_bucket_length x k h
  have hget : (((cols.drop 5).take 28).getD i []) = cols.getD (5 + i) [] := by
    exact getD_checked_42_sq cols hlen 5 28 i hi28 (by omega)
  change (((cols.drop 5).take 28).getD i []).dropLast ++ [(1 : Wire)] =
    ((cols.drop 5).take 28).getD i []
  rw [hget]
  cases i with
  | zero =>
      have hbit : Nat.testBit 4360545977589 5 = true := by decide
      exact squareNZ_col_last_one x k h 5 (by omega)
        (squareBiasNZ_getD_of_testBit 5 (by omega) hbit)
  | succ j =>
      have hj : j < 27 := by omega
      have hflag : squareTokRestFlags.getD j false = true := by simpa using hfi
      have hbit : Nat.testBit 4360545977589 (6 + j) = true := by
        rw [← squareTokRestFlags_getD j hj]; exact hflag
      have hidx : 5 + (j + 1) = 6 + j := by omega
      rw [hidx]
      exact squareNZ_col_last_one x k h (6 + j) (by omega)
        (squareBiasNZ_getD_of_testBit (6 + j) (by omega) hbit)

theorem squareChecked_cons (x k : List Wire) (h : ℕ) :
    let cs := ((signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasNZBuckets).drop 5).take 28
    ∃ col rest, cs = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧
      TokFlagsLastOne rest squareTokRestFlags ∧ rest.length = 27 := by
  intro cs
  have hcolslen : (signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasNZBuckets).length = 42 :=
    squareNZ_bucket_length x k h
  have hcslen : cs.length = 28 := by
    dsimp only [cs]; rw [List.length_take, List.length_drop, hcolslen]; omega
  have hfull : TokFlagsLastOne cs (true :: squareTokRestFlags) := by
    dsimp only [cs]; exact squareTokFlagsLastOne x k h
  cases hcs : cs with
  | nil => rw [hcs] at hcslen; simp at hcslen
  | cons col rest =>
      rw [hcs] at hcslen hfull
      have hrestlen : rest.length = 27 := by
        simp only [List.length_cons] at hcslen; omega
      have hcol : col.dropLast ++ [(1 : Wire)] = col := by
        have := hfull 0 (by simp) (by simp)
        simpa using this
      have hflags : TokFlagsLastOne rest squareTokRestFlags := by
        intro i hi hfi
        have hfi' : (true :: squareTokRestFlags).getD (i + 1) false = true := by
          simpa using hfi
        have := hfull (i + 1) (by simp [hi]) hfi'
        simpa using this
      exact ⟨col, rest, rfl, hcol, hflags, hrestlen⟩

theorem squareTokCostNumeric :
    checkWindowTokCount squareTokShape (true :: squareTokRestFlags) 27 = ⟨370, 398⟩ := by
  decide +kernel

theorem squareTokElabNumeric :
    checkWindowTokElab squareTokShape (true :: squareTokRestFlags) 27 = 370 := by
  decide +kernel

theorem squareTokCarryNumeric :
    checkWindowTokCarryLen squareTokShape (true :: squareTokRestFlags) 27 = 4 := by
  decide +kernel

theorem squareEmitCostNumeric :
    emittedBucketCountOne squareNZColShape squareFlags 0 = ⟨114, 114⟩ := by
  decide +kernel

theorem squareEmitElabNumeric :
    emittedBucketElabOne squareNZColShape squareFlags 0 = 114 := by
  decide +kernel

theorem squareEmitCarryNumeric :
    emittedFinalCarryOne squareNZColShape squareFlags 0 = 27 := by
  decide +kernel

theorem squareCheckedCostNumeric :
    checkedBucketCount ((squareNZColShape.drop 5).take 30) 27 = ⟨388, 418⟩ := by
  decide +kernel

theorem squareTailCostNumeric :
    checkedBucketCount ((squareNZColShape.drop 5).take 30) 27 + (⟨0, 1⟩ : Count) = ⟨388, 419⟩ := by
  decide +kernel

theorem squareWindowNZ1_cost (x : Word 33) (k : Word 35) :
    CostIs (squareWindowNZ1 x.toList k.toList 33)
      (emittedBucketCountOne
          ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length)
          squareFlags 0 +
        checkWindowTokCount
          ((((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).drop 5).take 28).map List.length)
          (true :: squareTokRestFlags)
          (emittedFinalCarryOne
            ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
              (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length)
            squareFlags 0) + ⟨1, 3⟩) := by
  unfold squareWindowNZ1 emitSquareWindowOne squareEmitNZ
  intro n
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    emitBucketsOne_cost _ squareFlags [] n]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    checkTailColTwo_cost _ _ _]
  let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
    (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets
  have hshape : cols.map List.length = squareNZColShape := by
    dsimp only [cols]; exact squareNZ_shape x k
  have houtlen : ((emitBucketsOne cols squareFlags []).output n).2.length = 27 := by
    rw [emitBucketsOne_carry_length, hshape]
    exact squareEmitCarryNumeric
  have hcons := squareChecked_cons x.toList k.toList 33
  dsimp only at hcons
  rcases hcons with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hcs' : ((cols.drop 5).take 28) = col :: rest := by simpa [cols] using hcs
  have hmapTok : (col.length :: rest.map List.length) = squareTokShape := by
    have hmap : (((cols.drop 5).take 28).map List.length) = squareTokShape := by
      dsimp only [squareTokShape]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs'] at hmap
    simpa [List.map_cons] using hmap
  have hrestlen' : squareTokRestFlags.length = rest.length := by
    rw [squareTokRestFlags_length, hrestlen]
  have hcarryNum : emittedFinalCarryOne (List.map List.length cols) squareFlags 0 = 27 := by
    rw [hshape]; exact squareEmitCarryNumeric
  have htokcost := checkWindowTok_cost col rest squareTokRestFlags
    ((emitBucketsOne cols squareFlags []).output n).2 hrestlen' hcol hflagsTok
    (n + (emitBucketsOne cols squareFlags []).localLength n)
  rw [hcs']
  rw [htokcost]
  simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero, Count.add_assoc,
    emitBucketsOne_carry_length, List.length_nil]
  simp only [List.map_cons]
  rw [hcarryNum, hmapTok]

theorem squareWindowNZ1_elab (x : Word 33) (k : Word 35) :
    ElabSpec (squareWindowNZ1 x.toList k.toList 33)
      (emittedBucketElabOne
          ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length)
          squareFlags 0 +
        checkWindowTokElab
          ((((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).drop 5).take 28).map List.length)
          (true :: squareTokRestFlags)
          (emittedFinalCarryOne
            ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
              (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length)
            squareFlags 0) + 1) := by
  unfold squareWindowNZ1 emitSquareWindowOne squareEmitNZ
  let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
    (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets
  have hshape : cols.map List.length = squareNZColShape := by
    dsimp only [cols]; exact squareNZ_shape x k
  have hcons := squareChecked_cons x.toList k.toList 33
  dsimp only at hcons
  rcases hcons with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hcs' : ((cols.drop 5).take 28) = col :: rest := by simpa [cols] using hcs
  have hmapTok : (col.length :: rest.map List.length) = squareTokShape := by
    have hmap : (((cols.drop 5).take 28).map List.length) = squareTokShape := by
      dsimp only [squareTokShape]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs'] at hmap
    simpa [List.map_cons] using hmap
  have hrestlen' : squareTokRestFlags.length = rest.length := by
    rw [squareTokRestFlags_length, hrestlen]
  have hcarryNum : emittedFinalCarryOne (List.map List.length cols) squareFlags 0 = 27 := by
    rw [hshape]; exact squareEmitCarryNumeric
  have houtlen : ∀ n, (((emitBucketsOne cols squareFlags []).output n).2).length = 27 := by
    intro n
    rw [emitBucketsOne_carry_length, hshape]
    exact squareEmitCarryNumeric
  refine ElabSpec.eq (ElabSpec.bind_pair_len
    (β := List Wire × List Wire)
    (l1 := emittedBucketElabOne (List.map List.length cols) squareFlags 0)
    (L := 27)
    (l2 := checkWindowTokElab (col.length :: rest.map List.length) (true :: squareTokRestFlags) 27 + 1)
    (c := emitBucketsOne cols squareFlags [])
    (f := fun out => do
      let carry ← checkWindowTok ((cols.drop 5).take 28) (true :: squareTokRestFlags) out.2
      let tail ← checkTailColTwo (cols.getD 33 []) (cols.getD 34 []) carry
      pure (out.1, tail))
    (emitBucketsOne_elab cols squareFlags []) houtlen ?_) ?_
  · intro out hout
    rw [hcs']
    have hcw := checkWindowTok_elab col rest squareTokRestFlags out.2 hrestlen' hcol hflagsTok
    have hcw' : ElabSpec (checkWindowTok (col :: rest) (true :: squareTokRestFlags) out.2)
        (checkWindowTokElab (col.length :: rest.map List.length) (true :: squareTokRestFlags) 27) := by
      refine ElabSpec.eq hcw ?_
      rw [hout]
    have hrest := ElabSpec.bind hcw'
      (fun carry => ElabSpec.bind (checkTailColTwo_elab (cols.getD 33 []) (cols.getD 34 []) carry) fun tail => ElabSpec.pure (out.1, tail))
    refine ElabSpec.eq hrest ?_
    simp
  · dsimp only [cols] at *
    rw [hcs']
    simp [hcarryNum, hmapTok]
    omega

theorem emitSquareWindowOne_carry_length (cols : List (List Wire)) (n : ℕ) :
    ((emitSquareWindowOne cols).output n).2.length = 1 := by
  unfold emitSquareWindowOne squareEmitNZ
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]
  rw [checkTailColTwo_output]
  simp

theorem squareWindowNZ1_carry_length (x : Word 33) (k : Word 35) (n : ℕ) :
    ((squareWindowNZ1 x.toList k.toList 33).output n).2.length = 1 := by
  unfold squareWindowNZ1
  exact emitSquareWindowOne_carry_length _ n

theorem emitSquareWindowOne_checked {aff : Prop} (cols : List (List Wire))
    (hc : aff → AffineBuckets cols) :
    Checked aff (emitSquareWindowOne cols) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold emitSquareWindowOne squareEmitNZ
  refine Checked.bind (emitBucketsOne_checked cols squareFlags []
    hc (fun _ => by simp [AffineList])) fun out hout => ?_
  refine Checked.bind (checkWindowTok_checked ((cols.drop 5).take 28) (true :: squareTokRestFlags) out.2
    (fun h => by
      intro x hx
      exact hc h x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    (fun h => (hout h).2)) fun carry hcarry => ?_
  have hgetAff : ∀ kk : ℕ, aff → AffineList (cols.getD kk []) := by
    intro kk h x hx
    by_cases hk : kk < cols.length
    · rw [List.getD_eq_getElem _ _ hk] at hx
      exact (hc h (cols[kk]'hk) (List.getElem_mem hk)) x hx
    · rw [List.getD_eq_default _ _ (by omega)] at hx
      cases hx
  refine Checked.bind (checkTailColTwo_checked (cols.getD 33 []) (cols.getD 34 []) carry
    (hgetAff 33) (hgetAff 34) hcarry) fun tail htail => ?_
  exact Checked.pure _ (fun h => ⟨(hout h).1, htail h⟩)

theorem emitSquareWindowOne_safe {n : ℕ} (cols : List (List Wire))
    (hc : ReadsBuckets n cols) :
    Safe n (emitSquareWindowOne cols) (fun k out => ReadsList k out.1 ∧ ReadsList k out.2) := by
  unfold emitSquareWindowOne squareEmitNZ
  refine Safe.bind (emitBucketsOne_safe cols squareFlags [] hc (by simp [ReadsList])) fun k hk out hout => ?_
  refine Safe.bind (checkWindowTok_safe ((cols.drop 5).take 28) (true :: squareTokRestFlags) out.2
    (readsBuckets_mono (fun x hx => hc x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) hk) hout.2)
    fun k' hk' carry hcarry => ?_
  have hgetReads : ∀ kk : ℕ, ReadsList n (cols.getD kk []) := by
    intro kk x hx
    by_cases hk : kk < cols.length
    · rw [List.getD_eq_getElem _ _ hk] at hx
      exact hc (cols[kk]'hk) (List.getElem_mem hk) x hx
    · rw [List.getD_eq_default _ _ (by omega)] at hx
      cases hx
  refine Safe.bind (checkTailColTwo_safe (cols.getD 33 []) (cols.getD 34 []) carry
    (readsList_mono (hgetReads 33) (le_trans hk hk'))
    (readsList_mono (hgetReads 34) (le_trans hk hk')) hcarry)
    fun k'' hk'' tail htail => ?_
  exact Safe.pure _ (fun k3 hk3 =>
    ⟨readsList_mono hout.1 (le_trans (le_trans hk' hk'') hk3),
     readsList_mono htail hk3⟩)

theorem emitSquareWindowOne_sound (env : Environment K) (cols : List (List Wire))
    (hlen : 5 ≤ cols.length) (hflags : FlagsLastOne cols squareFlags)
    (hshape : cols.map List.length = squareNZColShape)
    (htail : (cols.drop 5).drop 28 = (cols.getD 33 []) :: (cols.getD 34 []) ::
      ([] : List Wire) :: List.replicate 6 [(1:Wire)])
    (hlast33 : (cols.getD 33 []).dropLast ++ [(1 : Wire)] = cols.getD 33 [])
    (hlast34 : (cols.getD 34 []).dropLast ++ [(1 : Wire)] = cols.getD 34 [])
    (hchecked : ∃ col rest, ((cols.drop 5).take 28) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest squareTokRestFlags ∧
      rest.length = 27) :
    soundJudge env (emitSquareWindowOne cols) (fun out =>
      bucketValue env cols = lowValue env out.1 + 2^cols.length * wireSum env out.2 ∧
      out.1.length = (cols.take 5).length ∧ out.2 = [(1:Wire)]) := by
  unfold emitSquareWindowOne squareEmitNZ
  refine soundJudge.bind (emitBucketsOne_sound_len env cols squareFlags [] hlen hflags) fun out0 h0 => ?_
  have hout0len : out0.2.length = 27 := by
    have := h0.2.2
    rw [hshape] at this
    simpa [squareEmitCarryNumeric] using this
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : squareTokRestFlags.length = rest.length := by
    rw [squareTokRestFlags_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = squareTokShape := by
    have hmap : (((cols.drop 5).take 28).map List.length) = squareTokShape := by
      dsimp only [squareTokShape]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs] at hmap
    simpa [List.map_cons] using hmap
  have hcarryLenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: squareTokRestFlags) out0.2.length = 4 := by
    rw [hout0len, hmapTok]
    exact squareTokCarryNumeric
  have hcolslen : cols.length = 42 := by
    have := congrArg List.length hshape
    simp only [List.length_map] at this
    rw [this]; decide
  have h33len : (cols.getD 33 []).length = 2 := by
    rw [getD_length_of_shape cols squareNZColShape hshape 33 (by rw [hcolslen]; omega)]
    decide
  have h34len : (cols.getD 34 []).length = 2 := by
    rw [getD_length_of_shape cols squareNZColShape hshape 34 (by rw [hcolslen]; omega)]
    decide
  rw [hcs]
  refine soundJudge.bind (checkWindowTok_sound_len env col rest squareTokRestFlags out0.2
    hrestlen' hcol hflagsTok 4 hcarryLenL) fun carry hcarry => ?_
  refine soundJudge.bind (checkTailColTwo_sound env (cols.getD 33 []) (cols.getD 34 []) carry
    h33len h34len hcarry.2.2 hlast33 hlast34 hcarry.2.1) fun tail htail' => ?_
  refine soundJudge.pure (out0.1, tail) ?_
  dsimp only
  have hzero : wireSum env [] = 0 := by simp [wireSum]
  have h0' := h0.1
  rw [hzero, Nat.zero_add] at h0'
  have htflen : squareFlags.length = 5 := rfl
  rw [htflen] at h0'
  have htakeLen : (cols.take 5).length = 5 := by rw [List.length_take]; omega
  have hdrop_len : (cols.drop 5).length = 37 := by simp [List.length_drop, hcolslen]
  have htake28len : ((cols.drop 5).take 28).length = 28 := by
    simp [List.length_take, hdrop_len]
  have htake_drop : (cols.drop 5).take 28 ++ (cols.drop 5).drop 28 = cols.drop 5 :=
    List.take_append_drop 28 _
  have htailval : bucketValue env ((cols.drop 5).drop 28) =
      wireSum env (cols.getD 33 []) + 2 * wireSum env (cols.getD 34 []) + 504 := by
    rw [htail]
    change bucketValue env ([cols.getD 33 [], cols.getD 34 []] ++
      ([] :: List.replicate 6 [(1:Wire)])) = _
    rw [bucketValue_append]
    have hb : bucketValue env ([] :: List.replicate 6 [(1:Wire)]) = 126 :=
      bucketValue_tail_square env
    rw [hb]
    simp [bucketValue]
  have htail_sum : wireSum env out0.2 + bucketValue env (cols.drop 5) = 2^37 := by
    have hbapp := bucketValue_append env ((cols.drop 5).take 28) ((cols.drop 5).drop 28)
    rw [← htake_drop, hbapp, ← Nat.add_assoc]
    have hprefrel := hcarry.1
    rw [← hcs, hrestlen] at hprefrel
    rw [hprefrel, htake28len, htailval, ← Nat.mul_add]
    have hinner : wireSum env carry + (wireSum env (cols.getD 33 []) +
        2 * wireSum env (cols.getD 34 []) + 504) = 8 + 504 := by omega
    rw [hinner]
    norm_num
  constructor
  · calc bucketValue env cols
        = bucketValue env (cols.take 5) + 2^(cols.take 5).length * bucketValue env (cols.drop 5) :=
            bucketValue_take_drop env cols 5
      _ = (lowValue env out0.1 + 2^5 * wireSum env out0.2) +
            2^5 * bucketValue env (cols.drop 5) := by rw [h0', htakeLen]
      _ = lowValue env out0.1 + 2^5 * (wireSum env out0.2 + bucketValue env (cols.drop 5)) := by ring
      _ = lowValue env out0.1 + 2^5 * 2^37 := by rw [htail_sum]
      _ = lowValue env out0.1 + 2^cols.length * wireSum env tail := by
            rw [hcolslen, htail'.1, wireSum_oneWire]
            norm_num
  · exact ⟨by rw [h0.2.1, htakeLen]; rfl, htail'.1⟩

theorem emitSquareWindowOne_complete (env : ProverEnvironment K) (cols : List (List Wire))
    (hlen : 5 ≤ cols.length) (hflags : FlagsLastOne cols squareFlags)
    (hshape : cols.map List.length = squareNZColShape)
    (htail : (cols.drop 5).drop 28 = (cols.getD 33 []) :: (cols.getD 34 []) ::
      ([] : List Wire) :: List.replicate 6 [(1:Wire)])
    (hlast33 : (cols.getD 33 []).dropLast ++ [(1 : Wire)] = cols.getD 33 [])
    (hlast34 : (cols.getD 34 []).dropLast ++ [(1 : Wire)] = cols.getD 34 [])
    (hchecked : ∃ col rest, ((cols.drop 5).take 28) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest squareTokRestFlags ∧
      rest.length = 27)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] + bucketValue env.toEnvironment (cols.take 5) =
        lowValue env.toEnvironment low + 2^(cols.take 5).length * wireSum env.toEnvironment carry →
      low.length = (cols.take 5).length →
      2^(cols.drop 5).length ∣
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.drop 5)) :
    completeJudge env (emitSquareWindowOne cols) (fun out =>
      bucketValue env.toEnvironment cols =
        lowValue env.toEnvironment out.1 + 2^cols.length * wireSum env.toEnvironment out.2 ∧
      out.1.length = (cols.take 5).length ∧ out.2 = [(1:Wire)]) := by
  unfold emitSquareWindowOne squareEmitNZ
  refine completeJudge.bind (emitBucketsOne_complete_len env cols squareFlags [] hlen hflags) fun out0 h0 => ?_
  have hout0len : out0.2.length = 27 := by
    have := h0.2.2
    rw [hshape] at this
    simpa [squareEmitCarryNumeric] using this
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : squareTokRestFlags.length = rest.length := by
    rw [squareTokRestFlags_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = squareTokShape := by
    have hmap : (((cols.drop 5).take 28).map List.length) = squareTokShape := by
      dsimp only [squareTokShape]
      rw [← hshape, List.map_take, List.map_drop]
    rw [hcs] at hmap
    simpa [List.map_cons] using hmap
  have hcarryLenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: squareTokRestFlags) out0.2.length = 4 := by
    rw [hout0len, hmapTok]
    exact squareTokCarryNumeric
  have htakeLen : (cols.take 5).length = 5 := by rw [List.length_take]; omega
  have hcolslen : cols.length = 42 := by
    have := congrArg List.length hshape
    simp only [List.length_map] at this
    rw [this]; decide
  have hzero : wireSum env.toEnvironment [] = 0 := by simp [wireSum]
  have htflen : squareFlags.length = 5 := rfl
  have hdrop_len : (cols.drop 5).length = 37 := by simp [List.length_drop, hcolslen]
  have htake28len : ((cols.drop 5).take 28).length = 28 := by
    simp [List.length_take, hdrop_len]
  have h33len : (cols.getD 33 []).length = 2 := by
    rw [getD_length_of_shape cols squareNZColShape hshape 33 (by rw [hcolslen]; omega)]
    decide
  have h34len : (cols.getD 34 []).length = 2 := by
    rw [getD_length_of_shape cols squareNZColShape hshape 34 (by rw [hcolslen]; omega)]
    decide
  have htailval : bucketValue env.toEnvironment ((cols.drop 5).drop 28) =
      wireSum env.toEnvironment (cols.getD 33 []) +
        2 * wireSum env.toEnvironment (cols.getD 34 []) + 504 := by
    rw [htail]
    change bucketValue env.toEnvironment ([cols.getD 33 [], cols.getD 34 []] ++
      ([] :: List.replicate 6 [(1:Wire)])) = _
    rw [bucketValue_append]
    have hb : bucketValue env.toEnvironment ([] :: List.replicate 6 [(1:Wire)]) = 126 :=
      bucketValue_tail_square env.toEnvironment
    rw [hb]
    simp [bucketValue]
  have hRle : bucketValue env.toEnvironment ((cols.drop 5).drop 28) ≤ 510 := by
    rw [htailval]
    have h1 := wireSum_le_length env.toEnvironment (cols.getD 33 [])
    have h2 := wireSum_le_length env.toEnvironment (cols.getD 34 [])
    rw [h33len] at h1
    rw [h34len] at h2
    omega
  have h01 := h0.1
  rw [hzero, Nat.zero_add, htflen] at h01
  have hdiv_full : 2^37 ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment (cols.drop 5) := by
    have hd := hdiv out0.1 out0.2 (by simpa [hzero, htakeLen] using h01)
      (by rw [h0.2.1, htflen, htakeLen])
    simpa [hdrop_len] using hd
  have htake_drop : (cols.drop 5).take 28 ++ (cols.drop 5).drop 28 = cols.drop 5 :=
    List.take_append_drop 28 _
  have hdecomp : wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 5) =
      (wireSum env.toEnvironment out0.2 +
        bucketValue env.toEnvironment ((cols.drop 5).take 28)) +
          2^28 * bucketValue env.toEnvironment ((cols.drop 5).drop 28) := by
    calc wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 5)
        = wireSum env.toEnvironment out0.2 +
            bucketValue env.toEnvironment ((cols.drop 5).take 28 ++ (cols.drop 5).drop 28) := by
            rw [htake_drop]
      _ = wireSum env.toEnvironment out0.2 +
            (bucketValue env.toEnvironment ((cols.drop 5).take 28) +
              2^((cols.drop 5).take 28).length *
                bucketValue env.toEnvironment ((cols.drop 5).drop 28)) := by
            rw [bucketValue_append]
      _ = (wireSum env.toEnvironment out0.2 +
            bucketValue env.toEnvironment ((cols.drop 5).take 28)) +
          2^28 * bucketValue env.toEnvironment ((cols.drop 5).drop 28) := by
            rw [htake28len]; ring
  obtain ⟨q, hq⟩ := hdiv_full
  have hdiv_prefix : 2^28 ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 5).take 28) := by
    rw [hdecomp] at hq
    have h37 : (2:ℕ)^37 = 2^28 * 512 := by decide
    have hq' : (wireSum env.toEnvironment out0.2 +
        bucketValue env.toEnvironment ((cols.drop 5).take 28)) +
          2^28 * bucketValue env.toEnvironment ((cols.drop 5).drop 28) =
        2^28 * (512 * q) := by
      rw [hq, h37]; ring
    have hle : 2^28 * bucketValue env.toEnvironment ((cols.drop 5).drop 28) ≤
        2^28 * (512 * q) := by omega
    have hqge : bucketValue env.toEnvironment ((cols.drop 5).drop 28) ≤ 512 * q :=
      Nat.le_of_mul_le_mul_left hle (by positivity)
    use 512 * q - bucketValue env.toEnvironment ((cols.drop 5).drop 28)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdiv_prefix' : 2^((cols.drop 5).take 28).length ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 5).take 28) := by
    simpa [htake28len] using hdiv_prefix
  have hdivTok : 2^(rest.length + 1) ∣
      wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (col :: rest) := by
    have h := hdiv_prefix'
    rw [htake28len, hcs] at h
    have hlen28 : rest.length + 1 = 28 := by omega
    rw [hlen28]
    exact h
  rw [hcs]
  refine completeJudge.bind (checkWindowTok_complete_len env col rest squareTokRestFlags out0.2
    hrestlen' hcol hflagsTok 4 hcarryLenL hdivTok) fun carry hcarry => ?_
  have hcarryrel : wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 5).take 28) = 2^28 * wireSum env.toEnvironment carry := by
    have h := hcarry.1
    rw [← hcs, hrestlen] at h
    simpa using h
  have hdecomp' : wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 5) =
      2^28 * (wireSum env.toEnvironment carry +
        bucketValue env.toEnvironment ((cols.drop 5).drop 28)) := by
    rw [hdecomp, hcarryrel]; ring
  have hq' : 2^28 * (wireSum env.toEnvironment carry +
      bucketValue env.toEnvironment ((cols.drop 5).drop 28)) = 2^28 * (512 * q) := by
    rw [← hdecomp', hq]
    have h37 : (2:ℕ)^37 = 2^28 * 512 := by decide
    rw [h37]; ring
  have hsumS : wireSum env.toEnvironment carry +
      bucketValue env.toEnvironment ((cols.drop 5).drop 28) = 512 * q :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hq'
  have hcarry_le : wireSum env.toEnvironment carry ≤ 4 := by
    have := wireSum_le_length env.toEnvironment carry
    rw [hcarry.2.2] at this
    exact this
  have h33_le : wireSum env.toEnvironment (cols.getD 33 []) ≤ 2 := by
    have := wireSum_le_length env.toEnvironment (cols.getD 33 [])
    rw [h33len] at this
    exact this
  have h34_le : wireSum env.toEnvironment (cols.getD 34 []) ≤ 2 := by
    have := wireSum_le_length env.toEnvironment (cols.getD 34 [])
    rw [h34len] at this
    exact this
  have hcarry_ge : 1 ≤ wireSum env.toEnvironment carry := by
    have h := wireSum_token env.toEnvironment carry hcarry.2.1
    omega
  have h33_ge : 1 ≤ wireSum env.toEnvironment (cols.getD 33 []) := by
    have h := wireSum_token env.toEnvironment (cols.getD 33 []) hlast33
    omega
  have h34_ge : 1 ≤ wireSum env.toEnvironment (cols.getD 34 []) := by
    have h := wireSum_token env.toEnvironment (cols.getD 34 []) hlast34
    omega
  have hsum8 : wireSum env.toEnvironment carry + wireSum env.toEnvironment (cols.getD 33 []) +
      2 * wireSum env.toEnvironment (cols.getD 34 []) = 8 := by
    rw [htailval] at hsumS
    omega
  refine completeJudge.bind (checkTailColTwo_complete env (cols.getD 33 []) (cols.getD 34 []) carry
    h33len h34len hcarry.2.2 hlast33 hlast34 hcarry.2.1 hsum8) fun tail htail' => ?_
  refine completeJudge.pure (out0.1, tail) ?_
  dsimp only
  have h0' := h0.1
  rw [hzero, Nat.zero_add, htflen] at h0'
  have htail_sum : wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment (cols.drop 5) = 2^37 := by
    rw [hdecomp', htailval]
    have hinner : wireSum env.toEnvironment carry + (wireSum env.toEnvironment (cols.getD 33 []) +
        2 * wireSum env.toEnvironment (cols.getD 34 []) + 504) = 512 := by omega
    rw [hinner]
    norm_num
  constructor
  · calc bucketValue env.toEnvironment cols
        = bucketValue env.toEnvironment (cols.take 5) +
            2^(cols.take 5).length * bucketValue env.toEnvironment (cols.drop 5) :=
            bucketValue_take_drop env.toEnvironment cols 5
      _ = (lowValue env.toEnvironment out0.1 + 2^5 * wireSum env.toEnvironment out0.2) +
            2^5 * bucketValue env.toEnvironment (cols.drop 5) := by rw [h0', htakeLen]
      _ = lowValue env.toEnvironment out0.1 +
            2^5 * (wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 5)) := by ring
      _ = lowValue env.toEnvironment out0.1 + 2^5 * 2^37 := by rw [htail_sum]
      _ = lowValue env.toEnvironment out0.1 +
            2^cols.length * wireSum env.toEnvironment tail := by
            rw [hcolslen, htail', wireSum_oneWire]
            norm_num
  · exact ⟨by rw [h0.2.1, htakeLen]; rfl, htail'⟩

theorem affineBuckets_squareWindowPositive (x k : List Wire) (h : ℕ)
    (hx : AffineList x) (hk : AffineList k) :
    AffineBuckets (squareWindowPositive x k h 42) := by
  unfold squareWindowPositive
  exact affineBuckets_mergeBuckets (affineBuckets_wordBuckets hx 0 42)
    (affineBuckets_quotientBuckets hk h 1 42 false)

theorem affineBuckets_squareWindowNegative (x k : List Wire) (h : ℕ)
    (hx : AffineList x) (hk : AffineList k) :
    AffineBuckets (squareWindowNegative x k h 42) := by
  unfold squareWindowNegative
  exact affineBuckets_mergeBuckets (affineBuckets_triangleBuckets hx h 42)
    (affineBuckets_quotientBuckets hk h 1 42 true)

theorem readsBuckets_squareWindowPositive {n : ℕ} (x k : List Wire) (h : ℕ)
    (hx : ReadsList n x) (hk : ReadsList n k) :
    ReadsBuckets n (squareWindowPositive x k h 42) := by
  unfold squareWindowPositive
  exact readsBuckets_mergeBuckets (readsBuckets_wordBuckets hx 0 42)
    (readsBuckets_quotientBuckets hk h 1 42 false)

theorem readsBuckets_squareWindowNegative {n : ℕ} (x k : List Wire) (h : ℕ)
    (hx : ReadsList n x) (hk : ReadsList n k) :
    ReadsBuckets n (squareWindowNegative x k h 42) := by
  unfold squareWindowNegative
  exact readsBuckets_mergeBuckets (readsBuckets_triangleBuckets hx h 42)
    (readsBuckets_quotientBuckets hk h 1 42 true)

theorem squareWindowNZ1_checked {aff : Prop} (x k : List Wire) (h : ℕ)
    (hx : aff → AffineList x) (hk : aff → AffineList k) :
    Checked aff (squareWindowNZ1 x k h) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold squareWindowNZ1
  refine emitSquareWindowOne_checked _ fun h' => ?_
  exact affineBuckets_mergeBuckets
    (affineBuckets_mergeBuckets
      (affineBuckets_squareWindowPositive x k h (hx h') (hk h'))
      (affineBuckets_complementBuckets
        (affineBuckets_squareWindowNegative x k h (hx h') (hk h'))))
    affineBuckets_squareBiasNZ

theorem squareWindowNZ1_safe {n : ℕ} (x k : List Wire) (h : ℕ)
    (hx : ReadsList n x) (hk : ReadsList n k) :
    Safe n (squareWindowNZ1 x k h) (fun m out => ReadsList m out.1 ∧ ReadsList m out.2) := by
  unfold squareWindowNZ1
  refine emitSquareWindowOne_safe _ ?_
  exact readsBuckets_mergeBuckets
    (readsBuckets_mergeBuckets
      (readsBuckets_squareWindowPositive x k h hx hk)
      (readsBuckets_complementBuckets
        (readsBuckets_squareWindowNegative x k h hx hk)))
    readsBuckets_squareBiasNZ

theorem squareWindowNZ1_sound (env : Environment K) (x : Word 33) (k : Word 35) :
    soundJudge env (squareWindowNZ1 x.toList k.toList 33) (fun out =>
      bucketValue env (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets) =
        lowValue env out.1 +
          2^(signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).length * wireSum env out.2 ∧
      out.1.length = ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).take 5).length ∧
      out.2 = [(1:Wire)]) := by
  unfold squareWindowNZ1
  exact emitSquareWindowOne_sound env _ (by rw [squareNZ_bucket_length]; omega)
    (squareNZ_flagsLastOne x.toList k.toList 33)
    (squareNZ_shape x k) (squareNZ_tail_after28 x k)
    (squareNZ_col_last_one x.toList k.toList 33 33 (by omega)
      (squareBiasNZ_getD_of_testBit 33 (by omega) (by decide)))
    (squareNZ_col_last_one x.toList k.toList 33 34 (by omega)
      (squareBiasNZ_getD_of_testBit 34 (by omega) (by decide)))
    (squareChecked_cons x.toList k.toList 33)

theorem squareWindowNZ1_complete (env : ProverEnvironment K) (x : Word 33) (k : Word 35)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] +
        bucketValue env.toEnvironment ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).take 5) =
        lowValue env.toEnvironment low +
          2^((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).take 5).length *
            wireSum env.toEnvironment carry →
      low.length = ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).take 5).length →
      2^((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).drop 5).length ∣
        wireSum env.toEnvironment carry +
          bucketValue env.toEnvironment ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).drop 5)) :
    completeJudge env (squareWindowNZ1 x.toList k.toList 33) (fun out =>
      bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets) =
        lowValue env.toEnvironment out.1 +
          2^(signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 ∧
      out.1.length = ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).take 5).length ∧
      out.2 = [(1:Wire)]) := by
  unfold squareWindowNZ1
  exact emitSquareWindowOne_complete env _ (by rw [squareNZ_bucket_length]; omega)
    (squareNZ_flagsLastOne x.toList k.toList 33)
    (squareNZ_shape x k) (squareNZ_tail_after28 x k)
    (squareNZ_col_last_one x.toList k.toList 33 33 (by omega)
      (squareBiasNZ_getD_of_testBit 33 (by omega) (by decide)))
    (squareNZ_col_last_one x.toList k.toList 33 34 (by omega)
      (squareBiasNZ_getD_of_testBit 34 (by omega) (by decide)))
    (squareChecked_cons x.toList k.toList 33)
    hdiv

theorem squareWindowNZ1_complete_of_window (env : ProverEnvironment K)
    (x : Word 33) (k : Word 35)
    (hwin : bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets) % (2^42) < 2^5) :
    completeJudge env (squareWindowNZ1 x.toList k.toList 33) (fun out =>
      bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets) =
        lowValue env.toEnvironment out.1 +
          2^(signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 ∧
      out.1.length = ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).take 5).length ∧
      out.2 = [(1:Wire)]) := by
  apply squareWindowNZ1_complete env x k
  intro low carry heq hlowlen
  let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
    (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets
  have hlen : cols.length = 42 := squareNZ_bucket_length x.toList k.toList 33
  have htake : (cols.take 5).length = 5 := by
    simp [List.length_take, hlen]
  have hdrop : (cols.drop 5).length = 37 := by
    simp [List.length_drop, hlen]
  have hlow : lowValue env.toEnvironment low < 2^5 := by
    have h := lowValue_lt env.toEnvironment low
    rw [hlowlen, htake] at h
    exact h
  have hdecomp : bucketValue env.toEnvironment cols =
      lowValue env.toEnvironment low + 2^5 *
        (wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.drop 5)) := by
    rw [bucketValue_take_drop env.toEnvironment cols 5, htake]
    simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at heq
    rw [htake] at heq
    rw [heq, Nat.mul_add, Nat.add_assoc]
    rfl
  rw [hdrop]
  exact windowHighDivisibility 5 _ _ _ (Or.inl rfl) hlow hdecomp hwin

theorem signedWindowBuckets_squareNZ_value (env : Environment K)
    (positive negative : List (List Wire)) :
    bucketValue env (signedWindowBuckets positive negative squareBiasNZBuckets) =
      bucketValue env (signedWindowBuckets positive negative (wordBuckets squarePublicBias.toList 0 42)) := by
  unfold signedWindowBuckets
  simp only [bucketValue_merge, squareBiasNZ_bucketValue']

theorem signedWindowBuckets_squareNZ_eq (env : Environment K)
    (positive negative : List (List Wire)) :
    (bucketValue env (signedWindowBuckets positive negative squareBiasNZBuckets) : ℤ) =
      (bucketValue env positive : ℤ) - bucketValue env negative +
        bucketValue env squareBiasNZBuckets + bucketWeight negative := by
  unfold signedWindowBuckets
  have hm := bucketValue_merge env (mergeBuckets positive (complementBuckets negative)) squareBiasNZBuckets
  have hp := bucketValue_merge env positive (complementBuckets negative)
  have hn := bucketValue_complement env negative
  have hmZ : (bucketValue env (mergeBuckets (mergeBuckets positive (complementBuckets negative)) squareBiasNZBuckets) : ℤ) =
      (bucketValue env (mergeBuckets positive (complementBuckets negative)) : ℤ) +
        bucketValue env squareBiasNZBuckets := by exact_mod_cast hm
  have hpZ : (bucketValue env (mergeBuckets positive (complementBuckets negative)) : ℤ) =
      (bucketValue env positive : ℤ) + bucketValue env (complementBuckets negative) := by
    exact_mod_cast hp
  have hnZ : (bucketValue env (complementBuckets negative) : ℤ) =
      (bucketWeight negative : ℤ) - bucketValue env negative := by
    have h := hn
    omega
  linarith

def squareWindowNZ1CostConst : Count := ⟨485, 515⟩

theorem squareWindowNZ1Cost_shape (x : Word 33) (k : Word 35) :
    (emittedBucketCountOne
        ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length)
        squareFlags 0 +
      checkWindowTokCount
        ((((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).drop 5).take 28).map List.length)
        (true :: squareTokRestFlags)
        (emittedFinalCarryOne
          ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length)
          squareFlags 0) + ⟨1, 3⟩) = squareWindowNZ1CostConst := by
  have hshape := squareNZ_shape x k
  have hdrop : (((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).drop 5).take 28).map List.length =
      squareTokShape := by
    dsimp only [squareTokShape]
    rw [← hshape, List.map_take, List.map_drop]
  dsimp only [squareWindowNZ1CostConst]
  rw [hshape, hdrop, squareEmitCostNumeric, squareEmitCarryNumeric, squareTokCostNumeric]
  decide

def squareWindowNZ1ElabConst : ℕ := squareWindowNZ1CostConst.allocations

theorem squareWindowNZ1_elab_eq (x : Word 33) (k : Word 35) :
    ElabSpec (squareWindowNZ1 x.toList k.toList 33) squareWindowNZ1ElabConst := by
  have hel := squareWindowNZ1_elab x k
  have hshape := squareNZ_shape x k
  have hdrop : (((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).drop 5).take 28).map List.length =
      squareTokShape := by
    dsimp only [squareTokShape]
    rw [← hshape, List.map_take, List.map_drop]
  have hcost : emittedBucketElabOne
        ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length)
        squareFlags 0 +
      checkWindowTokElab
        ((((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).drop 5).take 28).map List.length)
        (true :: squareTokRestFlags)
        (emittedFinalCarryOne
          ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).map List.length)
          squareFlags 0) + 1 = squareWindowNZ1ElabConst := by
    rw [hshape, hdrop, squareEmitElabNumeric, squareEmitCarryNumeric, squareTokElabNumeric]
    decide
  rw [hcost] at hel
  exact hel

theorem squareWindowNZ1_cost_const (x : Word 33) (k : Word 35) :
    CostIs (squareWindowNZ1 x.toList k.toList 33) squareWindowNZ1CostConst := by
  have hc := squareWindowNZ1_cost x k
  have hcost := squareWindowNZ1Cost_shape x k
  rw [hcost] at hc
  exact hc

theorem squareWindowNZ1_interval_wrapped (env : Environment K)
    (x : Word 33) (k : Word 35) (j a wrap : ℤ)
    (hlen : (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).length = 42)
    (hvalue : j-a = (bucketValue env (squareWindowPositive x.toList k.toList 33 42) : ℤ) -
      bucketValue env (squareWindowNegative x.toList k.toList 33 42) +
      bucketValue env squareBiasNZBuckets +
      bucketWeight (squareWindowNegative x.toList k.toList 33 42) - (2:ℤ)^42 * wrap)
    (hjlo : -(2^41 : ℤ) < j) (hjhi : j < (2^41 : ℤ))
    (halo : -256 ≤ a) (hahi : a ≤ 0) :
    soundJudge env (squareWindowNZ1 x.toList k.toList 33) (fun _ =>
      a ≤ j ∧ j < a + (2 : ℤ)^5) := by
  refine soundJudge.weaken (squareWindowNZ1_sound env x k) fun out hs => ?_
  have hout : out.1.length = 5 := by
    have h := hs.2.1
    simpa [List.length_take, hlen] using h
  have hsum1 : wireSum env out.2 = 1 := by rw [hs.2.2, wireSum_oneWire]
  have hl := lowValue_lt env out.1
  rw [hout] at hl
  have hli : (lowValue env out.1 : ℤ) < (2 : ℤ)^5 := by exact_mod_cast hl
  have hli0 : (0 : ℤ) ≤ lowValue env out.1 := by exact_mod_cast Nat.zero_le (lowValue env out.1)
  have hb := hs.1
  rw [hlen] at hb
  have heq := signedWindowBuckets_squareNZ_eq env
    (squareWindowPositive x.toList k.toList 33 42) (squareWindowNegative x.toList k.toList 33 42)
  have hcong : j-a = (lowValue env out.1 : ℤ) + (2:ℤ)^42 * ((wireSum env out.2 : ℤ) - wrap) := by
    have hcast : ((bucketValue env (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets) : ℤ)) =
        (lowValue env out.1 : ℤ) + (2:ℤ)^42 * (wireSum env out.2 : ℤ) := by
      rw [hb]
      push_cast
      ring
    linarith
  have hsmall : (lowValue env out.1 : ℤ) < (2:ℤ)^42 := by norm_num; linarith
  have hmod : (j-a) % (2:ℤ)^42 = lowValue env out.1 := by
    rw [hcong]
    simp only [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hli0 hsmall
  apply signed_42bit_window j a ((2:ℤ)^5) hjlo hjhi halo hahi (by norm_num) (by norm_num)
  rw [hmod]
  exact hli

theorem squareWindowNZ1_wrapped_implies_zero (env : Environment K)
    (x : Word 33) (k : Word 35)
    (j a wrap e L d D α β : ℤ)
    (hlen : (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).length = 42)
    (hvalue : j-a = (bucketValue env (squareWindowPositive x.toList k.toList 33 42) : ℤ) -
      bucketValue env (squareWindowNegative x.toList k.toList 33 42) +
      bucketValue env squareBiasNZBuckets +
      bucketWeight (squareWindowNegative x.toList k.toList 33 42) - (2:ℤ)^42 * wrap)
    (hjlo : -(2^41 : ℤ) < j) (hjhi : j < (2^41 : ℤ))
    (halo : -256 ≤ a) (hahi : a ≤ 0)
    (hL : 0 < L) (hD : 0 < D) (hd : 0 < d) (hdiv : L ∣ e)
    (hlo : α*D ≤ j*D-d*e) (hhi : j*D-d*e ≤ β*D)
    (gap1 : (a + (2:ℤ)^5 - 1 - α)*D < d*L)
    (gap2 : (β-a)*D < d*L) :
    soundJudge env (squareWindowNZ1 x.toList k.toList 33) (fun _ => e=0) := by
  refine soundJudge.weaken (squareWindowNZ1_interval_wrapped env x k j a wrap hlen hvalue
    hjlo hjhi halo hahi) fun _ hj => ?_
  exact window_zero e L d D j α β a (a+(2:ℤ)^5-1) hL hD hd hdiv hlo hhi hj.1 (by omega) gap1 gap2

theorem squareWindowNZ1_sound_concrete (env : Environment K)
    (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT)
    (hw : 0 ≤ w ∧ w < certT)
    (hdiv : squareRetainedModulus ∣ squareResidual env (xlo ++ xhi) (klo ++ khi) u v w) :
    soundJudge env (squareWindowNZ1 xhi.toList khi.toList 33)
      (fun _ => squareResidual env (xlo ++ xhi) (klo ++ khi) u v w = 0) := by
  have hi := square_caller_interval env xlo xhi klo khi u v w hu hv hw
  have hn := square_caller_no_wrap env xlo xhi klo khi u v w hu hv hw
  dsimp only at hi hn
  change -8*squareScale ≤ squareApprox env xhi khi*squareScale -
    squareResidual env (xlo ++ xhi) (klo ++ khi) u v w ∧
    squareApprox env xhi khi*squareScale - squareResidual env (xlo ++ xhi) (klo ++ khi) u v w ≤ 23*squareScale at hi
  change -(2:ℤ)^41 < squareApprox env xhi khi ∧ squareApprox env xhi khi < (2:ℤ)^41 at hn
  have hlen : (signedWindowBuckets (squareWindowPositive xhi.toList khi.toList 33 42)
      (squareWindowNegative xhi.toList khi.toList 33 42) squareBiasNZBuckets).length = 42 :=
    squareNZ_bucket_length xhi.toList khi.toList 33
  have hvalue : squareApprox env xhi khi - (-8) =
      (bucketValue env (squareWindowPositive xhi.toList khi.toList 33 42) : ℤ) -
      bucketValue env (squareWindowNegative xhi.toList khi.toList 33 42) +
      bucketValue env squareBiasNZBuckets +
      bucketWeight (squareWindowNegative xhi.toList khi.toList 33 42) - (2:ℤ)^42 * 1 := by
    have h := square_concrete_value env xhi khi
    have hb := squareBiasNZ_bucketValue' env
    have hbZ : (bucketValue env squareBiasNZBuckets : ℤ) =
        (bucketValue env (wordBuckets squarePublicBias.toList 0 42) : ℤ) := by exact_mod_cast hb
    rw [hbZ]
    linarith
  exact squareWindowNZ1_wrapped_implies_zero env xhi khi
    (squareApprox env xhi khi) (-8) 1
    (squareResidual env (xlo ++ xhi) (klo ++ khi) u v w) squareRetainedModulus 1 squareScale (-8) 23
    hlen hvalue hn.1 hn.2 (by norm_num) (by norm_num)
    (by norm_num [squareRetainedModulus]) (by norm_num [squareScale]) (by norm_num) hdiv
    (by simpa using hi.1) (by simpa using hi.2)
    (by norm_num [squareScale, squareRetainedModulus])
    (by norm_num [squareScale, squareRetainedModulus])

theorem squareWindowNZ1_complete_of_window_cast (env : ProverEnvironment K)
    (x : Word 33) (k : Word 35)
    (hwin : bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets) % (2^42) < 2^5) :
    completeJudge env (squareWindowNZ1 x.toList k.toList 33) (fun out =>
      (bucketValue env.toEnvironment (squareWindowPositive x.toList k.toList 33 42) : ℤ) -
        bucketValue env.toEnvironment (squareWindowNegative x.toList k.toList 33 42) +
        bucketValue env.toEnvironment squareBiasNZBuckets =
        (lowValue env.toEnvironment out.1 : ℤ) +
        (2 : ℤ)^(signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 -
            bucketWeight (squareWindowNegative x.toList k.toList 33 42) ∧
      out.1.length = ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).take 5).length) := by
  refine completeJudge.weaken (squareWindowNZ1_complete_of_window env x k hwin) fun out hout => ?_
  have heq := signedWindowBuckets_squareNZ_eq env.toEnvironment
    (squareWindowPositive x.toList k.toList 33 42) (squareWindowNegative x.toList k.toList 33 42)
  have hZ : (bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets) : ℤ) =
      (lowValue env.toEnvironment out.1 : ℤ) +
        (2 : ℤ)^(signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 := by
    rw [hout.1]
    push_cast
    ring
  constructor
  · linarith
  · exact hout.2.1

theorem squareWindowNZ1_complete_wrapped (env : ProverEnvironment K)
    (x : Word 33) (k : Word 35) (j a wrap : ℤ)
    (hlen : (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).length = 42)
    (hvalue : j-a = (bucketValue env.toEnvironment (squareWindowPositive x.toList k.toList 33 42) : ℤ) -
      bucketValue env.toEnvironment (squareWindowNegative x.toList k.toList 33 42) +
      bucketValue env.toEnvironment squareBiasNZBuckets +
      bucketWeight (squareWindowNegative x.toList k.toList 33 42) - (2:ℤ)^42 * wrap)
    (hlo : a ≤ j) (hhi : j < a + (2:ℤ)^5) :
    completeJudge env (squareWindowNZ1 x.toList k.toList 33) (fun out =>
      (bucketValue env.toEnvironment (squareWindowPositive x.toList k.toList 33 42) : ℤ) -
        bucketValue env.toEnvironment (squareWindowNegative x.toList k.toList 33 42) +
        bucketValue env.toEnvironment squareBiasNZBuckets =
        (lowValue env.toEnvironment out.1 : ℤ) +
        (2 : ℤ)^(signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).length *
            wireSum env.toEnvironment out.2 -
            bucketWeight (squareWindowNegative x.toList k.toList 33 42) ∧
      out.1.length = ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets).take 5).length) := by
  apply squareWindowNZ1_complete_of_window_cast env x k
  have hsw := signedWindowBuckets_squareNZ_eq env.toEnvironment
    (squareWindowPositive x.toList k.toList 33 42) (squareWindowNegative x.toList k.toList 33 42)
  have hv : (bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets) : ℤ) =
      j - a + (2:ℤ)^42 * wrap := by
    rw [hsw]
    linarith
  have hnon : 0 ≤ j - a := by omega
  have hupper : j - a < (2:ℤ)^42 := by omega
  have hi : (bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasNZBuckets) : ℤ) % (2:ℤ)^42 < (2:ℤ)^5 := by
    rw [hv]
    simp only [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]
    rw [Int.emod_eq_of_lt hnon hupper]
    omega
  exact_mod_cast hi

theorem squareWindowNZ1_complete_concrete (env : ProverEnvironment K)
    (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (u v w : ℤ) (hu : 0 ≤ u ∧ u < certT) (hv : 0 ≤ v ∧ v < certT)
    (hw : 0 ≤ w ∧ w < certT)
    (he : squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ khi) u v w = 0) :
    completeJudge env (squareWindowNZ1 xhi.toList khi.toList 33)
      (fun out =>
        (bucketValue env.toEnvironment (squareWindowPositive xhi.toList khi.toList 33 42) : ℤ) -
          bucketValue env.toEnvironment (squareWindowNegative xhi.toList khi.toList 33 42) +
          bucketValue env.toEnvironment squareBiasNZBuckets =
          (lowValue env.toEnvironment out.1 : ℤ) +
          (2 : ℤ)^(signedWindowBuckets (squareWindowPositive xhi.toList khi.toList 33 42)
            (squareWindowNegative xhi.toList khi.toList 33 42)
            squareBiasNZBuckets).length *
              wireSum env.toEnvironment out.2 -
              bucketWeight (squareWindowNegative xhi.toList khi.toList 33 42) ∧
        out.1.length = ((signedWindowBuckets (squareWindowPositive xhi.toList khi.toList 33 42)
          (squareWindowNegative xhi.toList khi.toList 33 42)
          squareBiasNZBuckets).take 5).length) := by
  have hi := square_caller_interval env.toEnvironment xlo xhi klo khi u v w hu hv hw
  change -8*squareScale ≤ squareApprox env.toEnvironment xhi khi*squareScale -
    squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ khi) u v w ∧
    squareApprox env.toEnvironment xhi khi*squareScale -
      squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ khi) u v w ≤ 23*squareScale at hi
  rw [he, sub_zero] at hi
  have hp : 0 < squareScale := by norm_num [squareScale]
  have hlo : -8 ≤ squareApprox env.toEnvironment xhi khi := by nlinarith [hi.1]
  have hhi : squareApprox env.toEnvironment xhi khi < -8 + (2:ℤ)^5 := by norm_num; nlinarith [hi.2]
  have hlen : (signedWindowBuckets (squareWindowPositive xhi.toList khi.toList 33 42)
      (squareWindowNegative xhi.toList khi.toList 33 42) squareBiasNZBuckets).length = 42 :=
    squareNZ_bucket_length xhi.toList khi.toList 33
  have hvalue : squareApprox env.toEnvironment xhi khi - (-8) =
      (bucketValue env.toEnvironment (squareWindowPositive xhi.toList khi.toList 33 42) : ℤ) -
      bucketValue env.toEnvironment (squareWindowNegative xhi.toList khi.toList 33 42) +
      bucketValue env.toEnvironment squareBiasNZBuckets +
      bucketWeight (squareWindowNegative xhi.toList khi.toList 33 42) - (2:ℤ)^42 * 1 := by
    have h := square_concrete_value env.toEnvironment xhi khi
    have hb := squareBiasNZ_bucketValue' env.toEnvironment
    have hbZ : (bucketValue env.toEnvironment squareBiasNZBuckets : ℤ) =
        (bucketValue env.toEnvironment (wordBuckets squarePublicBias.toList 0 42) : ℤ) := by
      exact_mod_cast hb
    rw [hbZ]
    linarith
  exact squareWindowNZ1_complete_wrapped env xhi khi
    (squareApprox env.toEnvironment xhi khi) (-8) 1 hlen hvalue hlo hhi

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

/-! ## Square window with the two structurally zero top quotient bits omitted -/

def squareK33Bias : ℕ := 4386523894101

def squareBiasK33Buckets : List (List Wire) :=
  (List.range 42).map (fun k =>
    if squareK33Bias.testBit k then [(1 : Wire)] else [])

theorem squareBiasK33_buckets_length : squareBiasK33Buckets.length = 42 := by
  simp [squareBiasK33Buckets]

theorem wireSum_constBit_k33 (env : Environment K) (b : Bool) :
    wireSum env [constBit b] = wireSum env (if b then [(1 : Wire)] else []) := by
  cases b <;> simp [constBit, wireSum, Expression.eval]

theorem wireSum_squareBiasK33 (env : Environment K) :
    (wordBuckets (constWord 42 squareK33Bias).toList 0 42).map (wireSum env) =
    squareBiasK33Buckets.map (wireSum env) := by
  unfold wordBuckets squareBiasK33Buckets
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply]
  have hk' : k < 42 := List.mem_range.mp hk
  have hcol : wordColumn (constWord 42 squareK33Bias).toList 0 k =
      [constBit (squareK33Bias.testBit k)] := by
    unfold wordColumn
    have hcond : 0 ≤ k ∧ k - 0 < (constWord 42 squareK33Bias).toList.length := by
      constructor <;> simp [constWord, hk']
    rw [if_pos hcond]
    congr 1
    have hget : (constWord 42 squareK33Bias).toList[k]?.getD 0 =
        constBit (squareK33Bias.testBit k) := by
      simp [constWord, constBit, hk']
    exact hget
  rw [hcol]
  exact wireSum_constBit_k33 env _

theorem squareBiasK33_bucketValue_word (env : Environment K) :
    bucketValue env squareBiasK33Buckets =
      bucketValue env (wordBuckets (constWord 42 squareK33Bias).toList 0 42) := by
  apply bucketValue_congr_wireSum_sq env
  · simp [squareBiasK33Buckets, wordBuckets]
  · exact (wireSum_squareBiasK33 env).symm

theorem squareBiasK33_value_word (env : Environment K) :
    (bucketValue env (wordBuckets (constWord 42 squareK33Bias).toList 0 42) : ℤ) =
      4386523894101 := by
  rw [wordBuckets_highValue env _ 42 (by simp [squareK33Bias])]
  rw [show (constWord 42 squareK33Bias).toList.length = 42 by simp]
  rw [highValue_word]
  simp [squareK33Bias, wordVal_constWord]

theorem squareBiasK33_bucketValue_nat (env : Environment K) :
    bucketValue env squareBiasK33Buckets =
      bucketValue env squareBiasNZBuckets + 25977916512 := by
  apply Nat.cast_injective (R := ℤ)
  push_cast
  have hb : bucketValue env squareBiasNZBuckets =
      bucketValue env (wordBuckets squarePublicBias.toList 0 42) := by
    simpa [squarePublicBias] using squareBiasNZ_bucketValue env
  have hbZ : (bucketValue env squareBiasNZBuckets : ℤ) = 4360545977589 := by
    rw [hb]; exact square_bias_value env
  rw [squareBiasK33_bucketValue_word, squareBiasK33_value_word, hbZ]
  norm_num

def squareNZK33ColShape : List ℕ :=
  [30, 28, 29, 26, 27, 24, 25, 22, 23, 21, 20, 19, 19, 17, 18, 16,
   15, 14, 13, 12, 13, 11, 10, 9, 9, 7, 6, 5, 6, 4, 5, 2,
   3, 0, 1, 1, 1, 1, 1, 1, 1, 1]

theorem squareBiasK33_shape :
    squareBiasK33Buckets.map List.length =
    [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1,
     0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0,
     1, 0, 1, 1, 1, 1, 1, 1, 1, 1] := by
  decide

theorem quotient_shape_false_33 :
    (quotientBuckets (List.replicate 33 (0 : Wire)) 33 1 42 false).map List.length =
    [5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2,
     2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

theorem quotient_shape_true_33 :
    (quotientBuckets (List.replicate 33 (0 : Wire)) 33 1 42 true).map List.length =
    [7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 4,
     4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1,
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

theorem square_shape_parts_K33 (x : Word 33) (k : Word 33) :
    (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).map List.length =
    shapeMerge (shapeMerge
      (shapeMerge ((wordBuckets x.toList 0 42).map List.length)
        ((quotientBuckets k.toList 33 1 42 false).map List.length))
      (shapeMerge ((triangleBuckets x.toList 33 42).map List.length)
        ((quotientBuckets k.toList 33 1 42 true).map List.length)))
      (squareBiasK33Buckets.map List.length) := by
  simp only [signedWindowBuckets, squareWindowPositive, squareWindowNegative,
    merge_lengths, complementBuckets_shapes]

theorem squareK33_shape (x k : Word 33) :
    (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).map List.length =
    squareNZK33ColShape := by
  rw [square_shape_parts_K33]
  rw [wordBuckets_shape x.toList (List.replicate 33 (0 : Wire)) (by simp),
      quotientBuckets_shape k.toList (List.replicate 33 (0 : Wire)) (by simp),
      triangleBuckets_shape x.toList (List.replicate 33 (0 : Wire)) (by simp),
      quotientBuckets_shape k.toList (List.replicate 33 (0 : Wire)) (by simp),
      square_word_shape, quotient_shape_false_33, triangle_shape_fixed,
      quotient_shape_true_33, squareBiasK33_shape]
  decide

theorem squareK33_bucket_length (x k : List Wire) (h : ℕ) :
    (signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasK33Buckets).length = 42 := by
  simp [signedWindowBuckets, squareWindowPositive, squareWindowNegative, mergeBuckets_length,
    wordBuckets_length, triangleBuckets_length, quotientBuckets_length, complementBuckets,
    squareBiasK33_buckets_length]

theorem squareBiasK33_getD_of_testBit (kk : ℕ) (hkk : kk < 42)
    (h : Nat.testBit squareK33Bias kk = true) :
    squareBiasK33Buckets.getD kk [] = [(1 : Wire)] := by
  unfold squareBiasK33Buckets
  rw [List.getD_eq_getElem _ _ (by simp [hkk])]
  simp only [List.getElem_map, List.getElem_range]
  rw [h]
  simp

private theorem dropLast_append_one_append_k33 (xs ys : List Wire) :
    (xs ++ (ys ++ [(1 : Wire)])).dropLast ++ [(1 : Wire)] = xs ++ (ys ++ [(1 : Wire)]) := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

theorem squareK33_col_last_one (x k : List Wire) (h kk : ℕ)
    (hkk : kk < 42) (hb : squareBiasK33Buckets.getD kk [] = [(1 : Wire)]) :
    ((signedWindowBuckets (squareWindowPositive x k h 42)
        (squareWindowNegative x k h 42) squareBiasK33Buckets).getD kk []).dropLast ++ [(1 : Wire)] =
      (signedWindowBuckets (squareWindowPositive x k h 42)
        (squareWindowNegative x k h 42) squareBiasK33Buckets).getD kk [] := by
  have hp : kk < (squareWindowPositive x k h 42).length := by
    rw [squareWindowPositive_length]; exact hkk
  have hn : kk < (squareWindowNegative x k h 42).length := by
    rw [squareWindowNegative_length]; exact hkk
  have hbl : kk < squareBiasK33Buckets.length := by
    rw [squareBiasK33_buckets_length]; exact hkk
  have hcol := signedWindowBuckets_getD_lt (squareWindowPositive x k h 42)
    (squareWindowNegative x k h 42) squareBiasK33Buckets kk hp hn hbl
  rw [hb] at hcol
  rw [hcol]
  simpa only [List.append_assoc] using dropLast_append_one_append_k33 _ _

theorem squareK33_flagsLastOne (x k : List Wire) (h : ℕ) :
    FlagsLastOne (signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasK33Buckets) squareFlags := by
  intro i hi hfi
  have hi5 : i < 5 := by simpa [squareFlags] using hi
  interval_cases i <;> simp [squareFlags] at hfi
  · exact squareK33_col_last_one x k h 0 (by omega)
      (squareBiasK33_getD_of_testBit 0 (by omega) (by decide))
  · exact squareK33_col_last_one x k h 2 (by omega)
      (squareBiasK33_getD_of_testBit 2 (by omega) (by decide))
  · exact squareK33_col_last_one x k h 4 (by omega)
      (squareBiasK33_getD_of_testBit 4 (by omega) (by decide))

private theorem getD_checked_42_k33 (cols : List (List Wire)) (hlen : cols.length = 42)
    (start len i : ℕ) (hi : i < len) (hsum : start + len ≤ 42) :
    (((cols.drop start).take len).getD i []) = cols.getD (start + i) [] := by
  have h1 : i < ((cols.drop start).take len).length := by
    rw [List.length_take, List.length_drop, hlen]; omega
  rw [List.getD_eq_getElem _ _ h1]
  have h2 : start + i < cols.length := by omega
  rw [List.getD_eq_getElem _ _ h2]
  simp only [List.getElem_take, List.getElem_drop]

theorem squareK33_tail_after34 (x k : Word 33) :
    let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets
    cols.drop 34 = List.replicate 8 [(1 : Wire)] := by
  intro cols
  have hlen : cols.length = 42 := squareK33_bucket_length x.toList k.toList 33
  have hshape : cols.map List.length = squareNZK33ColShape := squareK33_shape x k
  apply List.ext_getElem
  · simp [List.length_drop, hlen]
  · intro i hi1 hi2
    have hi : i < 8 := by simpa using hi2
    have hlen1 : (cols.getD (34 + i) []).length = 1 := by
      rw [getD_length_of_shape cols squareNZK33ColShape hshape (34 + i)
        (by rw [hlen]; omega)]
      interval_cases i <;> decide
    have hbit : Nat.testBit squareK33Bias (34 + i) = true := by
      interval_cases i <;> decide
    have hlast : (cols.getD (34 + i) []).dropLast ++ [(1 : Wire)] = cols.getD (34 + i) [] :=
      squareK33_col_last_one x.toList k.toList 33 (34 + i) (by omega)
        (squareBiasK33_getD_of_testBit (34 + i) (by omega) hbit)
    have hdrop : (cols.getD (34 + i) []).dropLast = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_dropLast, hlen1]
    have hcol : cols.getD (34 + i) [] = [(1 : Wire)] := by
      rw [← hlast, hdrop]; simp
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at hcol
    simp only [List.getElem_drop, List.getElem_replicate]
    exact hcol

def squareK33TokRestFlags : List Bool :=
  (List.range 27).map (fun i => Nat.testBit squareK33Bias (7 + i))

def squareK33TokShape : List ℕ := (squareNZK33ColShape.drop 6).take 28

theorem squareK33TokRestFlags_length : squareK33TokRestFlags.length = 27 := by
  simp [squareK33TokRestFlags]

theorem squareK33TokRestFlags_getD (i : ℕ) (hi : i < 27) :
    squareK33TokRestFlags.getD i false = Nat.testBit squareK33Bias (7 + i) := by
  unfold squareK33TokRestFlags
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

theorem squareK33TokFlagsLastOne (x k : List Wire) (h : ℕ) :
    TokFlagsLastOne (((signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasK33Buckets).drop 6).take 28)
      (true :: squareK33TokRestFlags) := by
  intro i hi hfi
  have hi28 : i < 28 := by
    have := hi
    rw [List.length_cons, squareK33TokRestFlags_length] at this
    omega
  let cols := signedWindowBuckets (squareWindowPositive x k h 42)
    (squareWindowNegative x k h 42) squareBiasK33Buckets
  have hlen : cols.length = 42 := squareK33_bucket_length x k h
  have hget : (((cols.drop 6).take 28).getD i []) = cols.getD (6 + i) [] := by
    exact getD_checked_42_k33 cols hlen 6 28 i hi28 (by omega)
  change (((cols.drop 6).take 28).getD i []).dropLast ++ [(1 : Wire)] =
    ((cols.drop 6).take 28).getD i []
  rw [hget]
  cases i with
  | zero =>
      have hbit : Nat.testBit squareK33Bias 6 = true := by decide
      exact squareK33_col_last_one x k h 6 (by omega)
        (squareBiasK33_getD_of_testBit 6 (by omega) hbit)
  | succ j =>
      have hj : j < 27 := by omega
      have hflag : squareK33TokRestFlags.getD j false = true := by simpa using hfi
      have hbit : Nat.testBit squareK33Bias (7 + j) = true := by
        rw [← squareK33TokRestFlags_getD j hj]; exact hflag
      have hidx : 6 + (j + 1) = 7 + j := by omega
      rw [hidx]
      exact squareK33_col_last_one x k h (7 + j) (by omega)
        (squareBiasK33_getD_of_testBit (7 + j) (by omega) hbit)

theorem squareK33Checked_cons (x k : List Wire) (h : ℕ) :
    let cs := ((signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasK33Buckets).drop 6).take 28
    ∃ col rest, cs = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧
      TokFlagsLastOne rest squareK33TokRestFlags ∧ rest.length = 27 := by
  intro cs
  have hcolslen : (signedWindowBuckets (squareWindowPositive x k h 42)
      (squareWindowNegative x k h 42) squareBiasK33Buckets).length = 42 :=
    squareK33_bucket_length x k h
  have hcslen : cs.length = 28 := by
    dsimp only [cs]; rw [List.length_take, List.length_drop, hcolslen]; omega
  have hfull : TokFlagsLastOne cs (true :: squareK33TokRestFlags) := by
    dsimp only [cs]; exact squareK33TokFlagsLastOne x k h
  cases hcs : cs with
  | nil => rw [hcs] at hcslen; simp at hcslen
  | cons col rest =>
      rw [hcs] at hcslen hfull
      have hrestlen : rest.length = 27 := by
        simp only [List.length_cons] at hcslen; omega
      have hcol : col.dropLast ++ [(1 : Wire)] = col := by
        have := hfull 0 (by simp) (by simp)
        simpa using this
      have hflags : TokFlagsLastOne rest squareK33TokRestFlags := by
        intro i hi hfi
        have hfi' : (true :: squareK33TokRestFlags).getD (i + 1) false = true := by
          simpa using hfi
        have := hfull (i + 1) (by simp [hi]) hfi'
        simpa using this
      exact ⟨col, rest, rfl, hcol, hflags, hrestlen⟩

theorem squareK33EmitCostNumeric :
    emittedBucketCountOne squareNZK33ColShape squareFlags 0 = ⟨109, 109⟩ := by
  decide +kernel

theorem squareK33EmitElabNumeric :
    emittedBucketElabOne squareNZK33ColShape squareFlags 0 = 109 := by
  decide +kernel

theorem squareK33EmitCarryNumeric :
    emittedFinalCarryOne squareNZK33ColShape squareFlags 0 = 26 := by
  decide +kernel

theorem squareK33PlainCostNumeric :
    checkedBucketCount [24] 26 = ⟨24, 25⟩ := by
  decide +kernel

theorem squareK33PlainCarryNumeric :
    emittedFinalCarry [24] 26 = 25 := by
  decide +kernel

theorem squareK33TokCostNumeric :
    checkWindowTokCount squareK33TokShape (true :: squareK33TokRestFlags) 25 = ⟨326, 354⟩ := by
  decide +kernel

theorem squareK33TokElabNumeric :
    checkWindowTokElab squareK33TokShape (true :: squareK33TokRestFlags) 25 = 326 := by
  decide +kernel

theorem squareK33TokCarryNumeric :
    checkWindowTokCarryLen squareK33TokShape (true :: squareK33TokRestFlags) 25 = 1 := by
  decide +kernel

def emitSquareWindowK33 (cols : List (List Wire)) : Circuit K (List Wire × List Wire) := do
  let out ← emitBucketsOne cols squareFlags []
  let carry1 ← checkBuckets ((cols.drop 5).take 1) out.2
  let carry2 ← checkWindowTok ((cols.drop 6).take 28) (true :: squareK33TokRestFlags) carry1
  pure (out.1, carry2)

def squareWindowNZ1K33 (x k : List Wire) (h : ℕ) : Circuit K (List Wire × List Wire) :=
  emitSquareWindowK33 (signedWindowBuckets (squareWindowPositive x k h 42)
    (squareWindowNegative x k h 42) squareBiasK33Buckets)

def squareWindowK33Count (shape : List ℕ) : Count :=
  emittedBucketCountOne shape squareFlags 0 +
  checkedBucketCount ((shape.drop 5).take 1) (emittedFinalCarryOne shape squareFlags 0) +
  checkWindowTokCount ((shape.drop 6).take 28) (true :: squareK33TokRestFlags)
    (emittedFinalCarry ((shape.drop 5).take 1)
      (emittedFinalCarryOne shape squareFlags 0))

def squareWindowK33Elab (shape : List ℕ) : ℕ :=
  emittedBucketElabOne shape squareFlags 0 +
  (checkedBucketCount ((shape.drop 5).take 1) (emittedFinalCarryOne shape squareFlags 0)).allocations +
  checkWindowTokElab ((shape.drop 6).take 28) (true :: squareK33TokRestFlags)
    (emittedFinalCarry ((shape.drop 5).take 1)
      (emittedFinalCarryOne shape squareFlags 0))

theorem squareWindowK33CountNumeric :
    squareWindowK33Count squareNZK33ColShape = ⟨459, 488⟩ := by
  unfold squareWindowK33Count
  rw [squareK33EmitCostNumeric, squareK33EmitCarryNumeric]
  have hdrop : (squareNZK33ColShape.drop 5).take 1 = [24] := by decide
  have hdrop6 : (squareNZK33ColShape.drop 6).take 28 = squareK33TokShape := rfl
  rw [hdrop, hdrop6, squareK33PlainCostNumeric, squareK33PlainCarryNumeric,
    squareK33TokCostNumeric]
  decide

theorem squareWindowK33ElabNumeric :
    squareWindowK33Elab squareNZK33ColShape = 459 := by
  unfold squareWindowK33Elab
  rw [squareK33EmitElabNumeric, squareK33EmitCarryNumeric]
  have hdrop : (squareNZK33ColShape.drop 5).take 1 = [24] := by decide
  have hdrop6 : (squareNZK33ColShape.drop 6).take 28 = squareK33TokShape := rfl
  rw [hdrop, hdrop6, squareK33PlainCostNumeric, squareK33PlainCarryNumeric,
    squareK33TokElabNumeric]
  decide

theorem affineBuckets_squareBiasK33 : AffineBuckets squareBiasK33Buckets := by
  intro col hcol
  simp only [squareBiasK33Buckets, List.mem_map, List.mem_range] at hcol
  rcases hcol with ⟨k, hk, rfl⟩
  split_ifs
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact affine_const 1
  · intro x hx
    cases hx

theorem readsBuckets_squareBiasK33 {n : ℕ} : ReadsBuckets n squareBiasK33Buckets := by
  intro col hcol
  simp only [squareBiasK33Buckets, List.mem_map, List.mem_range] at hcol
  rcases hcol with ⟨k, hk, rfl⟩
  split_ifs
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact Reads.const n 1
  · intro x hx
    cases hx

theorem emitSquareWindowK33_checked {aff : Prop} (cols : List (List Wire))
    (hc : aff → AffineBuckets cols) :
    Checked aff (emitSquareWindowK33 cols) (fun out => AffineList out.1 ∧ AffineList out.2) := by
  unfold emitSquareWindowK33
  refine Checked.bind (emitBucketsOne_checked cols squareFlags []
    hc (fun _ => by simp [AffineList])) fun out hout => ?_
  refine Checked.bind (checkBuckets_checked ((cols.drop 5).take 1) out.2
    (fun h => by
      intro x hx
      exact hc h x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    (fun h => (hout h).2)) fun carry1 hcarry1 => ?_
  refine Checked.bind (checkWindowTok_checked ((cols.drop 6).take 28)
    (true :: squareK33TokRestFlags) carry1
    (fun h => by
      intro x hx
      exact hc h x (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    (fun h => hcarry1 h)) fun carry2 hcarry2 => ?_
  exact Checked.pure _ (fun h => ⟨(hout h).1, hcarry2 h⟩)

theorem emitSquareWindowK33_safe {n : ℕ} (cols : List (List Wire))
    (hc : ReadsBuckets n cols) :
    Safe n (emitSquareWindowK33 cols) (fun k out => ReadsList k out.1 ∧ ReadsList k out.2) := by
  unfold emitSquareWindowK33
  refine Safe.bind (emitBucketsOne_safe cols squareFlags [] hc (by simp [ReadsList])) fun k hk out hout => ?_
  refine Safe.bind (checkBuckets_safe ((cols.drop 5).take 1) out.2
    (readsBuckets_mono (fun x hx => hc x (List.mem_of_mem_drop (List.mem_of_mem_take hx))) hk) hout.2)
    fun k' hk' carry1 hcarry1 => ?_
  refine Safe.bind (checkWindowTok_safe ((cols.drop 6).take 28) (true :: squareK33TokRestFlags) carry1
    (readsBuckets_mono (fun y hy => hc y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      (le_trans hk hk')) hcarry1) fun k'' hk'' carry2 hcarry2 => ?_
  exact Safe.pure _ (fun k3 hk3 =>
    ⟨readsList_mono hout.1 (le_trans hk' (le_trans hk'' hk3)),
     readsList_mono hcarry2 hk3⟩)

theorem emitSquareWindowK33_cost (cols : List (List Wire))
    (hchecked : ∃ col rest, ((cols.drop 6).take 28) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest squareK33TokRestFlags ∧
      rest.length = 27) :
    CostIs (emitSquareWindowK33 cols) (squareWindowK33Count (cols.map List.length)) := by
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : squareK33TokRestFlags.length = rest.length := by
    rw [squareK33TokRestFlags_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = ((cols.map List.length).drop 6).take 28 := by
    have hmap := congrArg (List.map List.length) hcs
    simp only [List.map_take, List.map_drop, List.map_cons] at hmap
    exact hmap.symm
  unfold emitSquareWindowK33
  rw [hcs]
  intro n
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    emitBucketsOne_cost _ squareFlags [] n]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append,
    checkBuckets_cost ((cols.drop 5).take 1) ((emitBucketsOne cols squareFlags []).output n).2]
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append]
  rw [checkWindowTok_cost col rest squareK33TokRestFlags _ hrestlen' hcol hflagsTok]
  simp only [Circuit.pure_operations_eq, operationCount, Count.add_zero,
    emitBucketsOne_carry_length, checkBuckets_carry_length, List.length_nil]
  unfold squareWindowK33Count
  simp only [List.map_take, List.map_drop, hmapTok]
  rw [Count.add_assoc]

theorem emitSquareWindowK33_elab (cols : List (List Wire))
    (hshape : cols.map List.length = squareNZK33ColShape)
    (hchecked : ∃ col rest, ((cols.drop 6).take 28) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest squareK33TokRestFlags ∧
      rest.length = 27) :
    ElabSpec (emitSquareWindowK33 cols) (squareWindowK33Elab (cols.map List.length)) := by
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : squareK33TokRestFlags.length = rest.length := by
    rw [squareK33TokRestFlags_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = ((cols.map List.length).drop 6).take 28 := by
    have hmap := congrArg (List.map List.length) hcs
    simp only [List.map_take, List.map_drop, List.map_cons] at hmap
    exact hmap.symm
  have hdrop5shape : ((cols.map List.length).drop 5).take 1 = [24] := by
    rw [hshape]; decide
  have hdrop5 : ((cols.drop 5).take 1).map List.length = [24] := by
    rw [List.map_take, List.map_drop, hdrop5shape]
  unfold emitSquareWindowK33
  rw [hcs]
  have houtlen : ∀ n, (((emitBucketsOne cols squareFlags []).output n).2).length = 26 := by
    intro n
    rw [emitBucketsOne_carry_length, hshape]
    exact squareK33EmitCarryNumeric
  refine ElabSpec.eq (ElabSpec.bind_pair_len
    (β := List Wire × List Wire)
    (l1 := emittedBucketElabOne (List.map List.length cols) squareFlags 0)
    (L := 26)
    (l2 := (checkedBucketCount [24] 26).allocations +
      checkWindowTokElab (col.length :: rest.map List.length)
        (true :: squareK33TokRestFlags) 25)
    (c := emitBucketsOne cols squareFlags [])
    (f := fun out => do
      let carry1 ← checkBuckets ((cols.drop 5).take 1) out.2
      let carry2 ← checkWindowTok (col :: rest) (true :: squareK33TokRestFlags) carry1
      pure (out.1, carry2))
    (emitBucketsOne_elab cols squareFlags []) houtlen ?_) ?_
  · intro out hout
    have houtlen1 : ∀ n, ((checkBuckets ((cols.drop 5).take 1) out.2).output n).length = 25 := by
      intro n
      rw [checkBuckets_carry_length, hdrop5, hout]
      exact squareK33PlainCarryNumeric
    refine ElabSpec.eq (ElabSpec.bind_list_len
      (l1 := (checkedBucketCount (((cols.drop 5).take 1).map List.length) out.2.length).allocations)
      (L := 25)
      (l2 := checkWindowTokElab (col.length :: rest.map List.length)
        (true :: squareK33TokRestFlags) 25)
      (c := checkBuckets ((cols.drop 5).take 1) out.2)
      (f := fun carry1 => do
        let carry2 ← checkWindowTok (col :: rest) (true :: squareK33TokRestFlags) carry1
        pure (out.1, carry2))
      (checkBuckets_elab _ _) houtlen1 ?_) ?_
    · intro carry1 hcarry1
      have hcw := checkWindowTok_elab col rest squareK33TokRestFlags carry1 hrestlen' hcol hflagsTok
      have hcw' : ElabSpec (checkWindowTok (col :: rest) (true :: squareK33TokRestFlags) carry1)
          (checkWindowTokElab (col.length :: rest.map List.length)
            (true :: squareK33TokRestFlags) 25) := by
        refine ElabSpec.eq hcw ?_
        rw [hcarry1]
      refine ElabSpec.eq (ElabSpec.bind
        (l₁ := checkWindowTokElab (col.length :: rest.map List.length)
          (true :: squareK33TokRestFlags) 25) (l₂ := 0)
        hcw' (fun carry2 => ElabSpec.pure (out.1, carry2))) ?_
      simp
    · rw [hout, hdrop5]
  · simp only [squareWindowK33Elab, hmapTok, hshape,
      squareK33EmitCarryNumeric, Nat.add_assoc]
    have hd5 : (squareNZK33ColShape.drop 5).take 1 = [24] := by decide
    rw [hd5, squareK33PlainCarryNumeric]

theorem squareWindowNZ1K33_cost (x k : Word 33) :
    CostIs (squareWindowNZ1K33 x.toList k.toList 33)
      (squareWindowK33Count ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).map List.length)) := by
  unfold squareWindowNZ1K33
  apply emitSquareWindowK33_cost
  rcases squareK33Checked_cons x.toList k.toList 33 with ⟨col, rest, hcs, hcol, hflags, hrest⟩
  exact ⟨col, rest, hcs, hcol, hflags, hrest⟩

theorem squareWindowNZ1K33_elab (x k : Word 33) :
    ElabSpec (squareWindowNZ1K33 x.toList k.toList 33)
      (squareWindowK33Elab ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).map List.length)) := by
  unfold squareWindowNZ1K33
  apply emitSquareWindowK33_elab
  · exact squareK33_shape x k
  · rcases squareK33Checked_cons x.toList k.toList 33 with ⟨col, rest, hcs, hcol, hflags, hrest⟩
    exact ⟨col, rest, hcs, hcol, hflags, hrest⟩

def squareWindowNZ1K33CostConst : Count := ⟨459, 488⟩

theorem squareWindowNZ1K33_cost_const (x k : Word 33) :
    CostIs (squareWindowNZ1K33 x.toList k.toList 33) squareWindowNZ1K33CostConst := by
  have hc := squareWindowNZ1K33_cost x k
  rw [squareK33_shape x k, squareWindowK33CountNumeric] at hc
  exact hc

def squareWindowNZ1K33ElabConst : ℕ := 459

theorem squareWindowNZ1K33_elab_eq (x k : Word 33) :
    ElabSpec (squareWindowNZ1K33 x.toList k.toList 33) squareWindowNZ1K33ElabConst := by
  have he := squareWindowNZ1K33_elab x k
  rw [squareK33_shape x k, squareWindowK33ElabNumeric] at he
  exact he


private theorem tokenEnd_len_one_k33 {xs : List Wire} (hlen : xs.length = 1)
    (htok : TokenEnd xs) : xs = [(1 : Wire)] := by
  cases xs with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil =>
      have h := htok
      simp [TokenEnd] at h
      exact congrArg (fun x => [x]) h.symm
    | cons b u => simp at hlen

theorem emitSquareWindowK33_sound (env : Environment K) (cols : List (List Wire))
    (hlen : 5 ≤ cols.length) (hflags : FlagsLastOne cols squareFlags)
    (hshape : cols.map List.length = squareNZK33ColShape)
    (htail : cols.drop 34 = List.replicate 8 [(1 : Wire)])
    (hchecked : ∃ col rest, ((cols.drop 6).take 28) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest squareK33TokRestFlags ∧
      rest.length = 27) :
    soundJudge env (emitSquareWindowK33 cols) (fun out =>
      bucketValue env cols = lowValue env out.1 + 2^cols.length * wireSum env out.2 ∧
      out.1.length = (cols.take 5).length ∧ out.2 = [(1 : Wire)]) := by
  unfold emitSquareWindowK33
  refine soundJudge.bind (emitBucketsOne_sound_len env cols squareFlags [] hlen hflags) fun out0 h0 => ?_
  have hout0len : out0.2.length = 26 := by
    have := h0.2.2
    rw [hshape] at this
    simpa [squareK33EmitCarryNumeric] using this
  have hslice : (((cols.drop 5).take 1).map List.length) = [24] := by
    rw [List.map_take, List.map_drop, hshape]; decide
  have hsliceLen : ∀ n, ((checkBuckets ((cols.drop 5).take 1) out0.2).output n).length = 25 := by
    intro n
    rw [checkBuckets_carry_length, hslice, hout0len]
    exact squareK33PlainCarryNumeric
  refine soundJudge.bind (checkBuckets_sound_len env ((cols.drop 5).take 1) out0.2 25 hsliceLen) fun carry1 hc1 => ?_
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : squareK33TokRestFlags.length = rest.length := by
    rw [squareK33TokRestFlags_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = ((cols.map List.length).drop 6).take 28 := by
    have hmap := congrArg (List.map List.length) hcs
    simp only [List.map_take, List.map_drop, List.map_cons] at hmap
    exact hmap.symm
  have hcolslen : cols.length = 42 := by
    have := congrArg List.length hshape
    simp only [List.length_map] at this
    rw [this]; decide
  have htakeLen : (cols.take 5).length = 5 := by rw [List.length_take]; omega
  have hdrop_len : (cols.drop 5).length = 37 := by simp [List.length_drop, hcolslen]
  have htake1len : ((cols.drop 5).take 1).length = 1 := by simp [List.length_take, hdrop_len]
  have hdrop6_len : (cols.drop 6).length = 36 := by simp [List.length_drop, hcolslen]
  have htake28len : ((cols.drop 6).take 28).length = 28 := by simp [List.length_take, hdrop6_len]
  have hcarry1len : carry1.length = 25 := hc1.1
  have hcarryLenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: squareK33TokRestFlags) carry1.length = 1 := by
    rw [hcarry1len, hmapTok, hshape]
    exact squareK33TokCarryNumeric
  rw [hcs]
  refine soundJudge.bind (checkWindowTok_sound_len env col rest squareK33TokRestFlags carry1
    hrestlen' hcol hflagsTok 1 hcarryLenL) fun carry2 hc2 => ?_
  refine soundJudge.pure (out0.1, carry2) ?_
  dsimp only
  have hcarry2eq : carry2 = [(1 : Wire)] := tokenEnd_len_one_k33 hc2.2.2 hc2.2.1
  have hcarry2val : wireSum env carry2 = 1 := by rw [hcarry2eq, wireSum_oneWire]
  have hzero : wireSum env [] = 0 := by simp [wireSum]
  have h0' := h0.1
  rw [hzero, Nat.zero_add] at h0'
  have htflen : squareFlags.length = 5 := rfl
  rw [htflen] at h0'
  have hpart1 : wireSum env out0.2 + bucketValue env ((cols.drop 5).take 1) =
      2 * wireSum env carry1 := by
    have := hc1.2
    rw [htake1len] at this
    simpa using this
  have hpart2 : wireSum env carry1 + bucketValue env ((cols.drop 6).take 28) =
      2^28 * wireSum env carry2 := by
    have h := hc2.1
    rw [show rest.length + 1 = 28 by omega] at h
    rw [hcs]; exact h
  have htailval : bucketValue env (cols.drop 34) = 255 := by
    rw [htail]
    have := bucketValue_replicate_one env 8
    norm_num at this ⊢
    exact this
  have hdecomp5 : bucketValue env (cols.drop 5) =
      bucketValue env ((cols.drop 5).take 1) + 2^1 * bucketValue env (cols.drop 6) := by
    have hdrop : (cols.drop 5).drop 1 = cols.drop 6 := by
      simp [List.drop_drop]
    have hsplit : ((cols.drop 5).take 1) ++ (cols.drop 5).drop 1 = cols.drop 5 :=
      List.take_append_drop 1 _
    rw [hdrop] at hsplit
    have hbv := congrArg (bucketValue env) hsplit
    rw [bucketValue_append, htake1len] at hbv
    norm_num at hbv
    exact hbv.symm
  have hdecomp6 : bucketValue env (cols.drop 6) =
      bucketValue env ((cols.drop 6).take 28) + 2^28 * bucketValue env (cols.drop 34) := by
    have hdrop : (cols.drop 6).drop 28 = cols.drop 34 := by
      simp [List.drop_drop]
    have hsplit : ((cols.drop 6).take 28) ++ (cols.drop 6).drop 28 = cols.drop 6 :=
      List.take_append_drop 28 _
    rw [hdrop] at hsplit
    have hbv := congrArg (bucketValue env) hsplit
    rw [bucketValue_append, htake28len] at hbv
    norm_num at hbv
    exact hbv.symm
  have hsum2 : wireSum env carry1 + bucketValue env (cols.drop 6) = 2^28 * 256 := by
    rw [hdecomp6, ← Nat.add_assoc, hpart2, hcarry2val, htailval]
    norm_num
  have hsum1 : wireSum env out0.2 + bucketValue env (cols.drop 5) = 2^37 := by
    rw [hdecomp5, ← Nat.add_assoc, hpart1]
    rw [show (2 : ℕ)^1 = 2 by norm_num, ← Nat.mul_add, hsum2]
    norm_num
  constructor
  · calc bucketValue env cols
        = bucketValue env (cols.take 5) + 2^(cols.take 5).length * bucketValue env (cols.drop 5) :=
            bucketValue_take_drop env cols 5
      _ = (lowValue env out0.1 + 2^5 * wireSum env out0.2) +
            2^5 * bucketValue env (cols.drop 5) := by rw [h0', htakeLen]
      _ = lowValue env out0.1 + 2^5 * (wireSum env out0.2 + bucketValue env (cols.drop 5)) := by ring
      _ = lowValue env out0.1 + 2^cols.length * wireSum env carry2 := by
            rw [hsum1, hcolslen, hcarry2val]; norm_num
  · exact ⟨by rw [h0.2.1, htakeLen]; rfl, hcarry2eq⟩

theorem emitSquareWindowK33_complete (env : ProverEnvironment K) (cols : List (List Wire))
    (hlen : 5 ≤ cols.length) (hflags : FlagsLastOne cols squareFlags)
    (hshape : cols.map List.length = squareNZK33ColShape)
    (htail : cols.drop 34 = List.replicate 8 [(1 : Wire)])
    (hchecked : ∃ col rest, ((cols.drop 6).take 28) = col :: rest ∧
      col.dropLast ++ [(1 : Wire)] = col ∧ TokFlagsLastOne rest squareK33TokRestFlags ∧
      rest.length = 27)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] + bucketValue env.toEnvironment (cols.take 5) =
        lowValue env.toEnvironment low + 2^(cols.take 5).length * wireSum env.toEnvironment carry →
      low.length = (cols.take 5).length →
      2^(cols.drop 5).length ∣
        wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.drop 5)) :
    completeJudge env (emitSquareWindowK33 cols) (fun out =>
      bucketValue env.toEnvironment cols =
        lowValue env.toEnvironment out.1 + 2^cols.length * wireSum env.toEnvironment out.2 ∧
      out.1.length = (cols.take 5).length ∧ out.2 = [(1 : Wire)]) := by
  unfold emitSquareWindowK33
  refine completeJudge.bind (emitBucketsOne_complete_len env cols squareFlags [] hlen hflags) fun out0 h0 => ?_
  have hout0len : out0.2.length = 26 := by
    have := h0.2.2
    rw [hshape] at this
    simpa [squareK33EmitCarryNumeric] using this
  rcases hchecked with ⟨col, rest, hcs, hcol, hflagsTok, hrestlen⟩
  have hrestlen' : squareK33TokRestFlags.length = rest.length := by
    rw [squareK33TokRestFlags_length, hrestlen]
  have hmapTok : (col.length :: rest.map List.length) = ((cols.map List.length).drop 6).take 28 := by
    have hmap := congrArg (List.map List.length) hcs
    simp only [List.map_take, List.map_drop, List.map_cons] at hmap
    exact hmap.symm
  have hcolslen : cols.length = 42 := by
    have := congrArg List.length hshape
    simp only [List.length_map] at this
    rw [this]; decide
  have htakeLen : (cols.take 5).length = 5 := by rw [List.length_take]; omega
  have hdrop_len : (cols.drop 5).length = 37 := by simp [List.length_drop, hcolslen]
  have htake1len : ((cols.drop 5).take 1).length = 1 := by simp [List.length_take, hdrop_len]
  have hdrop6_len : (cols.drop 6).length = 36 := by simp [List.length_drop, hcolslen]
  have htake28len : ((cols.drop 6).take 28).length = 28 := by simp [List.length_take, hdrop6_len]
  have hslice : (((cols.drop 5).take 1).map List.length) = [24] := by
    rw [List.map_take, List.map_drop, hshape]; decide
  have hzero : wireSum env.toEnvironment [] = 0 := by simp [wireSum]
  have htflen : squareFlags.length = 5 := rfl
  have h01 : wireSum env.toEnvironment [] + bucketValue env.toEnvironment (cols.take 5) =
      lowValue env.toEnvironment out0.1 + 2^(cols.take 5).length * wireSum env.toEnvironment out0.2 := by
    rw [htakeLen]
    have h := h0.1
    rw [htflen] at h
    exact h
  have hdiv_full : 2^37 ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment (cols.drop 5) := by
    have hd := hdiv out0.1 out0.2 h01 (by rw [h0.2.1, htflen, htakeLen])
    simpa [hdrop_len] using hd
  have hsliceLen : ∀ n, ((checkBuckets ((cols.drop 5).take 1) out0.2).output n).length = 25 := by
    intro n
    rw [checkBuckets_carry_length, hslice, hout0len]
    exact squareK33PlainCarryNumeric
  have hdecomp5 : bucketValue env.toEnvironment (cols.drop 5) =
      bucketValue env.toEnvironment ((cols.drop 5).take 1) + 2^1 * bucketValue env.toEnvironment (cols.drop 6) := by
    have hdrop : (cols.drop 5).drop 1 = cols.drop 6 := by simp [List.drop_drop]
    have hsplit : ((cols.drop 5).take 1) ++ (cols.drop 5).drop 1 = cols.drop 5 :=
      List.take_append_drop 1 _
    rw [hdrop] at hsplit
    have hbv := congrArg (bucketValue env.toEnvironment) hsplit
    rw [bucketValue_append, htake1len] at hbv
    norm_num at hbv
    exact hbv.symm
  have hdecomp6 : bucketValue env.toEnvironment (cols.drop 6) =
      bucketValue env.toEnvironment ((cols.drop 6).take 28) + 2^28 * bucketValue env.toEnvironment (cols.drop 34) := by
    have hdrop : (cols.drop 6).drop 28 = cols.drop 34 := by simp [List.drop_drop]
    have hsplit : ((cols.drop 6).take 28) ++ (cols.drop 6).drop 28 = cols.drop 6 :=
      List.take_append_drop 28 _
    rw [hdrop] at hsplit
    have hbv := congrArg (bucketValue env.toEnvironment) hsplit
    rw [bucketValue_append, htake28len] at hbv
    norm_num at hbv
    exact hbv.symm
  have htailval : bucketValue env.toEnvironment (cols.drop 34) = 255 := by
    rw [htail]
    have := bucketValue_replicate_one env.toEnvironment 8
    norm_num at this ⊢
    exact this
  have hdiv_slice : 2 ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 5).take 1) := by
    obtain ⟨q, hq⟩ := hdiv_full
    have hq' : (wireSum env.toEnvironment out0.2 +
        bucketValue env.toEnvironment ((cols.drop 5).take 1)) +
        2^1 * bucketValue env.toEnvironment (cols.drop 6) = 2^37 * q := by
      rw [Nat.add_assoc, ← hdecomp5]; exact hq
    let B := bucketValue env.toEnvironment (cols.drop 6)
    have hXeq : wireSum env.toEnvironment out0.2 +
        bucketValue env.toEnvironment ((cols.drop 5).take 1) = 2^37 * q - 2^1 * B := by
      omega
    have h2 : (2:ℕ) ∣ 2^1 * B := ⟨B, by norm_num⟩
    have h2' : (2:ℕ) ∣ 2^37 * q := ⟨2^36 * q, by norm_num; ring⟩
    rw [hXeq]
    exact Nat.dvd_sub h2' h2
  have hdiv_slice' : 2^((cols.drop 5).take 1).length ∣ wireSum env.toEnvironment out0.2 +
      bucketValue env.toEnvironment ((cols.drop 5).take 1) := by
    rw [htake1len]; exact hdiv_slice
  refine completeJudge.bind (checkBuckets_complete_len env ((cols.drop 5).take 1) out0.2 25
    hsliceLen hdiv_slice') fun carry1 hc1 => ?_
  have hcarry1len : carry1.length = 25 := hc1.1
  have hpart1 : wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment ((cols.drop 5).take 1) =
      2 * wireSum env.toEnvironment carry1 := by
    have := hc1.2
    rw [htake1len] at this
    simpa using this
  have hcarryLenL : checkWindowTokCarryLen (col.length :: rest.map List.length)
      (true :: squareK33TokRestFlags) carry1.length = 1 := by
    rw [hcarry1len, hmapTok, hshape]
    exact squareK33TokCarryNumeric
  have hdiv_tok : 2^28 ∣ wireSum env.toEnvironment carry1 +
      bucketValue env.toEnvironment ((cols.drop 6).take 28) := by
    obtain ⟨q, hq⟩ := hdiv_full
    have hsumEq : 2 * (wireSum env.toEnvironment carry1 +
        bucketValue env.toEnvironment (cols.drop 6)) = 2^37 * q := by
      have htmp : wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 5) =
          2 * (wireSum env.toEnvironment carry1 + bucketValue env.toEnvironment (cols.drop 6)) := by
        rw [hdecomp5, ← Nat.add_assoc, hpart1]; ring
      rw [← htmp]; exact hq
    have hcancel : wireSum env.toEnvironment carry1 +
        bucketValue env.toEnvironment (cols.drop 6) = 2^36 * q := by
      have h2 : 2 * (wireSum env.toEnvironment carry1 +
          bucketValue env.toEnvironment (cols.drop 6)) = 2 * (2^36 * q) := by
        rw [hsumEq]; ring
      exact Nat.mul_left_cancel (by decide) h2
    have hX : (wireSum env.toEnvironment carry1 +
        bucketValue env.toEnvironment ((cols.drop 6).take 28)) +
        2^28 * 255 = 2^28 * (2^8 * q) := by
      rw [hdecomp6, htailval] at hcancel
      rw [← Nat.add_assoc] at hcancel
      rw [hcancel]
      rw [show (2:ℕ)^36 = 2^28 * 2^8 by norm_num]; ring
    have hXeq : wireSum env.toEnvironment carry1 +
        bucketValue env.toEnvironment ((cols.drop 6).take 28) =
        2^28 * (2^8 * q) - 2^28 * 255 := by omega
    rw [hXeq]
    exact Nat.dvd_sub ⟨2^8 * q, rfl⟩ ⟨255, rfl⟩
  rw [hcs]
  have hdiv_tok' : 2^(rest.length + 1) ∣ wireSum env.toEnvironment carry1 +
      bucketValue env.toEnvironment (col :: rest) := by
    have h := hdiv_tok
    rw [hcs] at h
    rw [show rest.length + 1 = 28 by omega]
    exact h
  refine completeJudge.bind (checkWindowTok_complete_len env col rest squareK33TokRestFlags carry1
    hrestlen' hcol hflagsTok 1 hcarryLenL hdiv_tok') fun carry2 hc2 => ?_
  refine completeJudge.pure (out0.1, carry2) ?_
  dsimp only
  have hcarry2eq : carry2 = [(1 : Wire)] := tokenEnd_len_one_k33 hc2.2.2 hc2.2.1
  have hcarry2val : wireSum env.toEnvironment carry2 = 1 := by rw [hcarry2eq, wireSum_oneWire]
  have hpart2 : wireSum env.toEnvironment carry1 + bucketValue env.toEnvironment ((cols.drop 6).take 28) =
      2^28 * wireSum env.toEnvironment carry2 := by
    have h := hc2.1
    rw [show rest.length + 1 = 28 by omega] at h
    rw [hcs]; exact h
  have hsum2 : wireSum env.toEnvironment carry1 + bucketValue env.toEnvironment (cols.drop 6) = 2^28 * 256 := by
    rw [hdecomp6, ← Nat.add_assoc, hpart2, hcarry2val, htailval]
    norm_num
  have hsum1 : wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 5) = 2^37 := by
    rw [hdecomp5, ← Nat.add_assoc, hpart1]
    rw [show (2 : ℕ)^1 = 2 by norm_num, ← Nat.mul_add, hsum2]
    norm_num
  have h0' : bucketValue env.toEnvironment (cols.take 5) =
      lowValue env.toEnvironment out0.1 + 2^5 * wireSum env.toEnvironment out0.2 := by
    have h := h01
    rw [hzero, Nat.zero_add, htakeLen] at h
    exact h
  constructor
  · calc bucketValue env.toEnvironment cols
        = bucketValue env.toEnvironment (cols.take 5) +
            2^(cols.take 5).length * bucketValue env.toEnvironment (cols.drop 5) :=
            bucketValue_take_drop env.toEnvironment cols 5
      _ = (lowValue env.toEnvironment out0.1 + 2^5 * wireSum env.toEnvironment out0.2) +
            2^5 * bucketValue env.toEnvironment (cols.drop 5) := by rw [h0', htakeLen]
      _ = lowValue env.toEnvironment out0.1 +
            2^5 * (wireSum env.toEnvironment out0.2 + bucketValue env.toEnvironment (cols.drop 5)) := by ring
      _ = lowValue env.toEnvironment out0.1 + 2^cols.length * wireSum env.toEnvironment carry2 := by
            rw [hsum1, hcolslen, hcarry2val]; norm_num
  · exact ⟨by rw [h0.2.1, htakeLen]; rfl, hcarry2eq⟩

theorem squareWindowNZ1K33_sound (env : Environment K) (x k : Word 33) :
    soundJudge env (squareWindowNZ1K33 x.toList k.toList 33) (fun out =>
      bucketValue env (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets) =
        lowValue env out.1 + 2^42 * wireSum env out.2 ∧
      out.1.length = 5 ∧ out.2 = [(1 : Wire)]) := by
  unfold squareWindowNZ1K33
  have hshape := squareK33_shape x k
  have hcolslen := squareK33_bucket_length x.toList k.toList 33
  rcases squareK33Checked_cons x.toList k.toList 33 with ⟨col, rest, hcs, hcol, hflags, hrest⟩
  have hsound := emitSquareWindowK33_sound env _ (by omega) (squareK33_flagsLastOne x.toList k.toList 33)
    hshape (squareK33_tail_after34 x k) ⟨col, rest, hcs, hcol, hflags, hrest⟩
  refine soundJudge.weaken hsound fun out hout => ?_
  have htakeLen : ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).take 5).length = 5 := by
    rw [List.length_take, hcolslen]; omega
  refine ⟨?_, ?_, hout.2.2⟩
  · rw [← hcolslen] at hout
    exact hout.1
  · rw [← htakeLen]
    exact hout.2.1

theorem squareWindowNZ1K33_complete (env : ProverEnvironment K) (x k : Word 33)
    (hdiv : ∀ low carry,
      wireSum env.toEnvironment [] +
        bucketValue env.toEnvironment ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
          (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).take 5) =
        lowValue env.toEnvironment low +
          2^((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).take 5).length *
            wireSum env.toEnvironment carry →
      low.length = ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).take 5).length →
      2^((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).drop 5).length ∣
        wireSum env.toEnvironment carry +
          bucketValue env.toEnvironment ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
            (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).drop 5)) :
    completeJudge env (squareWindowNZ1K33 x.toList k.toList 33) (fun out =>
      bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets) =
        lowValue env.toEnvironment out.1 +
          2^42 * wireSum env.toEnvironment out.2 ∧
      out.1.length = 5 ∧ out.2 = [(1 : Wire)]) := by
  unfold squareWindowNZ1K33
  have hshape := squareK33_shape x k
  have hcolslen := squareK33_bucket_length x.toList k.toList 33
  rcases squareK33Checked_cons x.toList k.toList 33 with ⟨col, rest, hcs, hcol, hflags, hrest⟩
  have hcomplete := emitSquareWindowK33_complete env _ (by omega) (squareK33_flagsLastOne x.toList k.toList 33)
    hshape (squareK33_tail_after34 x k) ⟨col, rest, hcs, hcol, hflags, hrest⟩ hdiv
  refine completeJudge.weaken hcomplete fun out hout => ?_
  have htakeLen : ((signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets).take 5).length = 5 := by
    rw [List.length_take, hcolslen]; omega
  refine ⟨?_, ?_, hout.2.2⟩
  · rw [← hcolslen] at hout
    exact hout.1
  · rw [← htakeLen]
    exact hout.2.1

theorem squareWindowNZ1K33_complete_of_window (env : ProverEnvironment K)
    (x : Word 33) (k : Word 33)
    (hwin : bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
      (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets) % (2^42) < 2^5) :
    completeJudge env (squareWindowNZ1K33 x.toList k.toList 33) (fun out =>
      bucketValue env.toEnvironment (signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
        (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets) =
        lowValue env.toEnvironment out.1 + 2^42 * wireSum env.toEnvironment out.2 ∧
      out.1.length = 5 ∧ out.2 = [(1 : Wire)]) := by
  apply squareWindowNZ1K33_complete env x k
  intro low carry heq hlowlen
  let cols := signedWindowBuckets (squareWindowPositive x.toList k.toList 33 42)
    (squareWindowNegative x.toList k.toList 33 42) squareBiasK33Buckets
  have hlen : cols.length = 42 := squareK33_bucket_length x.toList k.toList 33
  have htake : (cols.take 5).length = 5 := by simp [List.length_take, hlen]
  have hdrop : (cols.drop 5).length = 37 := by simp [List.length_drop, hlen]
  have hlow : lowValue env.toEnvironment low < 2^5 := by
    have h := lowValue_lt env.toEnvironment low
    rw [hlowlen, htake] at h
    exact h
  have hdecomp : bucketValue env.toEnvironment cols =
      lowValue env.toEnvironment low + 2^5 *
        (wireSum env.toEnvironment carry + bucketValue env.toEnvironment (cols.drop 5)) := by
    rw [bucketValue_take_drop env.toEnvironment cols 5, htake]
    simp only [wireSum, List.map_nil, List.sum_nil, Nat.zero_add] at heq
    rw [htake] at heq
    rw [heq, Nat.mul_add, Nat.add_assoc]
    rfl
  rw [hdrop]
  exact windowHighDivisibility 5 _ _ _ (Or.inl rfl) hlow hdecomp hwin


end GF2BatchTileTree.HighWindow

end
