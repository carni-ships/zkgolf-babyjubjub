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
import Solution.BabyJubJubScalarMulGF2.TangentWindowOne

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

/-! ## Ten-adder tangent tail for columns 33, 34 and 35

Same inputs and weighted equation as `checkTailFused`, but the fifteen weight-1
wires are reduced by two `splitThreeAdders` calls (six adders) instead of
`compressColumn`, then the eight weight-2 wires by three full adders, then the
four weight-4 wires by one full adder.  The remaining eight weighted bits have
weights `[1,1,1,2,2,4,4,8]` and are constrained by four sparse R1CS rows with
one product each.  Cost is `⟨10, 14⟩`, elaboration `10`. -/

private def ctAssertZeroH (e : Wire) : Circuit K Unit := Circuit.assertZero e

private theorem ctAssertZeroH_cost (e : Wire) : CostIs (ctAssertZeroH e) ⟨0, 1⟩ := fun _ => rfl

private theorem ctAssertZeroH_elab (e : Wire) : ElabSpec (ctAssertZeroH e) 0 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

private theorem ctAssertZeroH_checked {aff : Prop} (e : Wire) (hrow : aff → isR1CSRow e) :
    Checked aff (ctAssertZeroH e) (fun _ => True) where
  rank h := fun _ => ⟨hrow h, trivial⟩
  ir _ := trivial
  output _ _ := trivial

private theorem ctAssertZeroH_safe (n : ℕ) (e : Wire) :
    Safe n (ctAssertZeroH e) (fun _ _ => True) :=
  fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩

private theorem ctAssertZeroH_sound (env : Environment K) (e : Wire) :
    soundJudge env (ctAssertZeroH e) (fun _ => e.eval env = 0) := by
  intro n hs
  exact ⟨hs.1, ⟨trivial, trivial⟩⟩

private theorem ctAssertZeroH_complete (env : ProverEnvironment K) (e : Wire)
    (h : e.eval env.toEnvironment = 0) :
    completeJudge env (ctAssertZeroH e) (fun _ => True) := by
  intro n _
  exact ⟨trivial, h, trivial⟩

private theorem wireSum_getD_sumH (env : Environment K) (xs : List Wire) :
    wireSum env xs =
      ∑ i ∈ Finset.range xs.length, ((xs.getD i (0 : Wire)).eval env).val := by
  induction xs with
  | nil => simp [wireSum]
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp only [wireSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    omega

-- The eight-bit row lemma for the ten-adder tail.

private theorem fused10_bits (x0 x1 x2 x3 x4 x5 x6 x7 : K)
    (h0 : x5 * x6 + ((1 : K) + x7) = 0)
    (h1 : (x1 + x2) * (x5 + x7) + x0 = 0)
    (h2 : x1 * x2 + (x1 + x2 + x3 + x4) = 0)
    (h3 : x3 * x4 + ((1 : K) + x3 + x4 + x5 + x6) = 0) :
    x0.val + x1.val + x2.val + 2 * (x3.val + x4.val) +
      4 * (x5.val + x6.val) + 8 * x7.val = 12 := by
  rcases f2_cases x0 with rfl | rfl <;>
    rcases f2_cases x1 with rfl | rfl <;>
    rcases f2_cases x2 with rfl | rfl <;>
    rcases f2_cases x3 with rfl | rfl <;>
    rcases f2_cases x4 with rfl | rfl <;>
    rcases f2_cases x5 with rfl | rfl <;>
    rcases f2_cases x6 with rfl | rfl <;>
    rcases f2_cases x7 with rfl | rfl <;>
    revert h0 h1 h2 h3
  all_goals
    intro h0 h1 h2 h3
    simp only [ZMod.val_zero, ZMod.val_one]
    try norm_num at h0 h1 h2 h3 ⊢
    try omega
    try exact absurd h0 (by decide)
    try exact absurd h1 (by decide)
    try exact absurd h2 (by decide)
    try exact absurd h3 (by decide)

private theorem fused10_bits_rev (x0 x1 x2 x3 x4 x5 x6 x7 : K)
    (h : x0.val + x1.val + x2.val + 2 * (x3.val + x4.val) +
      4 * (x5.val + x6.val) + 8 * x7.val = 12) :
    x5 * x6 + ((1 : K) + x7) = 0 ∧
    (x1 + x2) * (x5 + x7) + x0 = 0 ∧
    x1 * x2 + (x1 + x2 + x3 + x4) = 0 ∧
    x3 * x4 + ((1 : K) + x3 + x4 + x5 + x6) = 0 := by
  rcases f2_cases x0 with rfl | rfl <;>
    rcases f2_cases x1 with rfl | rfl <;>
    rcases f2_cases x2 with rfl | rfl <;>
    rcases f2_cases x3 with rfl | rfl <;>
    rcases f2_cases x4 with rfl | rfl <;>
    rcases f2_cases x5 with rfl | rfl <;>
    rcases f2_cases x6 with rfl | rfl <;>
    rcases f2_cases x7 with rfl | rfl <;>
    revert h
  all_goals
    intro h
    simp only [ZMod.val_zero, ZMod.val_one] at h ⊢
    try norm_num at h
    try exact absurd h (by decide)
    all_goals decide

private theorem columnRemainder_15H : columnRemainder 15 = 1 := by decide +kernel
private theorem columnCount_15H : columnCount 15 = 7 := by decide +kernel

def tailU15 (col33 carry : List Wire) : List Wire :=
  [carry.getD 0 (0 : Wire), carry.getD 1 (0 : Wire), carry.getD 2 (0 : Wire),
   carry.getD 3 (0 : Wire), carry.getD 4 (0 : Wire), carry.getD 5 (0 : Wire),
   carry.getD 6 (0 : Wire), carry.getD 7 (0 : Wire), carry.getD 8 (0 : Wire),
   col33.getD 0 (0 : Wire), col33.getD 1 (0 : Wire), col33.getD 2 (0 : Wire),
   col33.getD 3 (0 : Wire), col33.getD 4 (0 : Wire), col33.getD 5 (0 : Wire)]

def tailFirst9 (col33 carry : List Wire) : List Wire :=
  [carry.getD 0 (0 : Wire), carry.getD 1 (0 : Wire), carry.getD 2 (0 : Wire),
   carry.getD 3 (0 : Wire), carry.getD 4 (0 : Wire), carry.getD 5 (0 : Wire),
   carry.getD 6 (0 : Wire), carry.getD 7 (0 : Wire), carry.getD 8 (0 : Wire)]

def tailLast6 (col33 carry : List Wire) : List Wire :=
  [col33.getD 0 (0 : Wire), col33.getD 1 (0 : Wire), col33.getD 2 (0 : Wire),
   col33.getD 3 (0 : Wire), col33.getD 4 (0 : Wire), col33.getD 5 (0 : Wire)]

theorem tailFirst9_length (col33 carry : List Wire) : (tailFirst9 col33 carry).length = 9 := rfl
theorem tailLast6_length (col33 carry : List Wire) : (tailLast6 col33 carry).length = 6 := rfl

def checkTailFused10 (col33 col34 col35 carry : List Wire) : Circuit K (List Wire) := do
  let s1 ← splitThreeAdders (tailFirst9 col33 carry)
  let u2 : List Wire := [s1.1, s1.2.1, s1.2.2.1] ++ tailLast6 col33 carry
  let s2 ← splitThreeAdders u2
  let x0 := s2.1
  let x1 := s2.2.1
  let x2 := s2.2.2.1
  let e0 := col34.getD 0 (0 : Wire)
  let e1 := col34.getD 1 (0 : Wire)
  let fa0 ← fullAdder s1.2.2.2.1 s1.2.2.2.2.1 s1.2.2.2.2.2
  let fa1 ← fullAdder s2.2.2.2.1 s2.2.2.2.2.1 s2.2.2.2.2.2
  let fa2 ← fullAdder e0 e1 fa0.1
  let x3 := fa1.1
  let x4 := fa2.1
  let w := col35.getD 0 (0 : Wire)
  let fa3 ← fullAdder w fa0.2 fa1.2
  let x5 := fa3.1
  let x6 := fa2.2
  let x7 := fa3.2
  ctAssertZeroH (x5 * x6 + ((1 : Wire) + x7))
  ctAssertZeroH ((x1 + x2) * (x5 + x7) + x0)
  ctAssertZeroH (x1 * x2 + (x1 + x2 + x3 + x4))
  ctAssertZeroH (x3 * x4 + ((1 : Wire) + x3 + x4 + x5 + x6))
  pure [(1 : Wire)]

theorem checkTailFused10_cost (col33 col34 col35 carry : List Wire) :
    CostIs (checkTailFused10 col33 col34 col35 carry) ⟨10, 14⟩ := by
  unfold checkTailFused10
  refine costIs_eq (CostIs.bind (splitThreeAdders_cost _) fun s1 =>
    CostIs.bind (splitThreeAdders_cost _) fun s2 =>
    CostIs.bind (fullAdder_cost _ _ _) fun fa0 =>
    CostIs.bind (fullAdder_cost _ _ _) fun fa1 =>
    CostIs.bind (fullAdder_cost _ _ _) fun fa2 =>
    CostIs.bind (fullAdder_cost _ _ _) fun fa3 =>
    CostIs.bind (ctAssertZeroH_cost _) fun _ =>
    CostIs.bind (ctAssertZeroH_cost _) fun _ =>
    CostIs.bind (ctAssertZeroH_cost _) fun _ =>
    CostIs.bind (ctAssertZeroH_cost _) fun _ => CostIs.pure _) ?_
  decide

theorem checkTailFused10_elab (col33 col34 col35 carry : List Wire) :
    ElabSpec (checkTailFused10 col33 col34 col35 carry) 10 := by
  unfold checkTailFused10
  refine ElabSpec.eq (l₂ := 10) (ElabSpec.bind (splitThreeAdders_elab _) fun s1 =>
    ElabSpec.bind (splitThreeAdders_elab _) fun s2 =>
    ElabSpec.bind (fullAdder_elab _ _ _) fun fa0 =>
    ElabSpec.bind (fullAdder_elab _ _ _) fun fa1 =>
    ElabSpec.bind (fullAdder_elab _ _ _) fun fa2 =>
    ElabSpec.bind (fullAdder_elab _ _ _) fun fa3 =>
    ElabSpec.bind (ctAssertZeroH_elab _) fun _ =>
    ElabSpec.bind (ctAssertZeroH_elab _) fun _ =>
    ElabSpec.bind (ctAssertZeroH_elab _) fun _ =>
    ElabSpec.bind (ctAssertZeroH_elab _) fun _ => ElabSpec.pure _) ?_
  norm_num

theorem checkTailFused10_output (col33 col34 col35 carry : List Wire) (n : ℕ) :
    ((checkTailFused10 col33 col34 col35 carry).output n) = [(1 : Wire)] := by
  unfold checkTailFused10
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq]



private theorem getD_dropLast_ltH {xs : List Wire} {i : ℕ} (hi : i < xs.length - 1) :
    xs.dropLast.getD i (0 : Wire) = xs.getD i (0 : Wire) := by
  have hlt : i < xs.dropLast.length := by rw [List.length_dropLast]; omega
  have hlt' : i < xs.length := by omega
  rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt']
  simp

private theorem wireSum_dropLast_eqH (env : Environment K) (xs : List Wire) (n : ℕ)
    (hlen : xs.length = n + 1) :
    wireSum env xs.dropLast =
      ∑ i ∈ Finset.range n, ((xs.getD i (0 : Wire)).eval env).val := by
  rw [wireSum_getD_sumH env xs.dropLast, List.length_dropLast, hlen]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  rw [getD_dropLast_ltH (by omega)]

private theorem wireSum_len_oneH (env : Environment K) {xs : List Wire} (h : xs.length = 1) :
    wireSum env xs = ((xs.getD 0 (0 : Wire)).eval env).val := by
  cases xs with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp [wireSum]
    | cons _ _ => simp at h

private theorem wireSum_token_getDH (env : Environment K) (xs : List Wire) (n : ℕ)
    (hlen : xs.length = n + 1) (htok : TokenEnd xs) :
    wireSum env xs =
      (∑ i ∈ Finset.range n, ((xs.getD i (0 : Wire)).eval env).val) + 1 := by
  rw [wireSum_token env xs htok, wireSum_dropLast_eqH env xs n hlen]

private theorem wireSum_first9_eqH (env : Environment K) (col33 carry : List Wire)
    (hc : carry.length = 10) :
    wireSum env (tailFirst9 col33 carry) = wireSum env carry.dropLast := by
  rw [wireSum_dropLast_eqH env carry 9 (by omega)]
  simp only [tailFirst9, wireSum, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    Nat.add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

private theorem wireSum_last6_eqH (env : Environment K) (col33 carry : List Wire)
    (h33 : col33.length = 7) :
    wireSum env (tailLast6 col33 carry) = wireSum env col33.dropLast := by
  rw [wireSum_dropLast_eqH env col33 6 (by omega)]
  simp only [tailLast6, wireSum, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
    Nat.add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  omega

private theorem wireSum_tailU15_eqH (env : Environment K) (col33 carry : List Wire)
    (hc : carry.length = 10) (h33 : col33.length = 7) :
    wireSum env (tailU15 col33 carry) =
      wireSum env carry.dropLast + wireSum env col33.dropLast := by
  have hsplit : tailU15 col33 carry = tailFirst9 col33 carry ++ tailLast6 col33 carry := by
    unfold tailU15 tailFirst9 tailLast6; rfl
  rw [hsplit, wireSum_append, wireSum_first9_eqH env col33 carry hc,
    wireSum_last6_eqH env col33 carry h33]

private theorem affineList_appendH {xs ys : List Wire} (hx : AffineList xs)
    (hy : AffineList ys) : AffineList (xs ++ ys) := by
  intro x hxmem
  rw [List.mem_append] at hxmem
  rcases hxmem with h | h
  · exact hx x h
  · exact hy x h

private theorem readsList_appendH {n : ℕ} {xs ys : List Wire} (hx : ReadsList n xs)
    (hy : ReadsList n ys) : ReadsList n (xs ++ ys) := by
  intro x hxmem
  rw [List.mem_append] at hxmem
  rcases hxmem with h | h
  · exact hx x h
  · exact hy x h

private theorem affineList_singletonH {x : Wire} (hx : Affine x) : AffineList [x] := by
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx

private theorem readsList_singletonH {n : ℕ} {x : Wire} (hx : Reads n x) : ReadsList n [x] := by
  intro y hy
  simp only [List.mem_singleton] at hy
  subst hy
  exact hx

private theorem affineList_getDH {xs : List Wire} (h : AffineList xs) (i : ℕ) :
    Affine (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact affine_const 0

private theorem readsList_getDH {n : ℕ} {xs : List Wire} (h : ReadsList n xs) (i : ℕ) :
    Reads n (xs.getD i (0 : Wire)) := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Reads.const n 0

private theorem affineList_literal9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Wire)
    (h0 : Affine a0) (h1 : Affine a1) (h2 : Affine a2) (h3 : Affine a3)
    (h4 : Affine a4) (h5 : Affine a5) (h6 : Affine a6) (h7 : Affine a7)
    (h8 : Affine a8) :
    AffineList [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

private theorem readsList_literal9 {n : ℕ} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Wire)
    (h0 : Reads n a0) (h1 : Reads n a1) (h2 : Reads n a2) (h3 : Reads n a3)
    (h4 : Reads n a4) (h5 : Reads n a5) (h6 : Reads n a6) (h7 : Reads n a7)
    (h8 : Reads n a8) :
    ReadsList n [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

private theorem affineList_literal6H (a0 a1 a2 a3 a4 a5 : Wire)
    (h0 : Affine a0) (h1 : Affine a1) (h2 : Affine a2) (h3 : Affine a3)
    (h4 : Affine a4) (h5 : Affine a5) :
    AffineList [a0, a1, a2, a3, a4, a5] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

private theorem readsList_literal6H {n : ℕ} (a0 a1 a2 a3 a4 a5 : Wire)
    (h0 : Reads n a0) (h1 : Reads n a1) (h2 : Reads n a2) (h3 : Reads n a3)
    (h4 : Reads n a4) (h5 : Reads n a5) :
    ReadsList n [a0, a1, a2, a3, a4, a5] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

private theorem affineList_tailFirst9 {aff : Prop} (col33 carry : List Wire)
    (hc : aff → AffineList carry) :
    aff → AffineList (tailFirst9 col33 carry) := by
  intro h
  unfold tailFirst9
  exact affineList_literal9 _ _ _ _ _ _ _ _ _
    (affineList_getDH (hc h) 0) (affineList_getDH (hc h) 1) (affineList_getDH (hc h) 2)
    (affineList_getDH (hc h) 3) (affineList_getDH (hc h) 4) (affineList_getDH (hc h) 5)
    (affineList_getDH (hc h) 6) (affineList_getDH (hc h) 7) (affineList_getDH (hc h) 8)

private theorem readsList_tailFirst9 {n : ℕ} (col33 carry : List Wire)
    (hc : ReadsList n carry) :
    ReadsList n (tailFirst9 col33 carry) := by
  unfold tailFirst9
  exact readsList_literal9 _ _ _ _ _ _ _ _ _
    (readsList_getDH hc 0) (readsList_getDH hc 1) (readsList_getDH hc 2)
    (readsList_getDH hc 3) (readsList_getDH hc 4) (readsList_getDH hc 5)
    (readsList_getDH hc 6) (readsList_getDH hc 7) (readsList_getDH hc 8)

private theorem affineList_tailLast6 {aff : Prop} (col33 carry : List Wire)
    (h33 : aff → AffineList col33) :
    aff → AffineList (tailLast6 col33 carry) := by
  intro h
  unfold tailLast6
  exact affineList_literal6H _ _ _ _ _ _
    (affineList_getDH (h33 h) 0) (affineList_getDH (h33 h) 1) (affineList_getDH (h33 h) 2)
    (affineList_getDH (h33 h) 3) (affineList_getDH (h33 h) 4) (affineList_getDH (h33 h) 5)

private theorem readsList_tailLast6 {n : ℕ} (col33 carry : List Wire)
    (h33 : ReadsList n col33) :
    ReadsList n (tailLast6 col33 carry) := by
  unfold tailLast6
  exact readsList_literal6H _ _ _ _ _ _
    (readsList_getDH h33 0) (readsList_getDH h33 1) (readsList_getDH h33 2)
    (readsList_getDH h33 3) (readsList_getDH h33 4) (readsList_getDH h33 5)

private theorem readsList_consH {n : ℕ} {x : Wire} {xs : List Wire} (hx : Reads n x)
    (hxs : ReadsList n xs) : ReadsList n (x :: xs) := by
  intro y hy
  simp only [List.mem_cons] at hy
  rcases hy with rfl | h
  · exact hx
  · exact hxs y h

private theorem affineList_literal3 (a0 a1 a2 : Wire)
    (h0 : Affine a0) (h1 : Affine a1) (h2 : Affine a2) :
    AffineList [a0, a1, a2] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals assumption

private theorem readsList_literal3 {n : ℕ} (a0 a1 a2 : Wire)
    (h0 : Reads n a0) (h1 : Reads n a1) (h2 : Reads n a2) :
    ReadsList n [a0, a1, a2] := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals assumption

theorem checkTailFused10_checked {aff : Prop} (col33 col34 col35 carry : List Wire)
    (h33 : aff → AffineList col33) (h34 : aff → AffineList col34)
    (h35 : aff → AffineList col35) (hc : aff → AffineList carry) :
    Checked aff (checkTailFused10 col33 col34 col35 carry) (fun out => AffineList out) := by
  unfold checkTailFused10
  refine Checked.bind (splitThreeAdders_checked _ (affineList_tailFirst9 col33 carry hc))
    fun s1 hs1 => ?_
  have hu2 : aff → AffineList ([s1.1, s1.2.1, s1.2.2.1] ++ tailLast6 col33 carry) := by
    intro h
    exact affineList_appendH
      (affineList_literal3 _ _ _
        (hs1 h).1 (hs1 h).2.1 (hs1 h).2.2.1)
      (affineList_tailLast6 col33 carry h33 h)
  refine Checked.bind (splitThreeAdders_checked _ hu2) fun s2 hs2 => ?_
  refine Checked.bind (fullAdder_checked _ _ _
    (fun h => (hs1 h).2.2.2.1) (fun h => (hs1 h).2.2.2.2.1)
    (fun h => (hs1 h).2.2.2.2.2)) fun fa0 hfa0 => ?_
  refine Checked.bind (fullAdder_checked _ _ _
    (fun h => (hs2 h).2.2.2.1) (fun h => (hs2 h).2.2.2.2.1)
    (fun h => (hs2 h).2.2.2.2.2)) fun fa1 hfa1 => ?_
  refine Checked.bind (fullAdder_checked _ _ _
    (fun h => affineList_getDH (h34 h) 0) (fun h => affineList_getDH (h34 h) 1)
    (fun h => (hfa0 h).1)) fun fa2 hfa2 => ?_
  refine Checked.bind (fullAdder_checked _ _ _
    (fun h => affineList_getDH (h35 h) 0)
    (fun h => (hfa0 h).2) (fun h => (hfa1 h).2)) fun fa3 hfa3 => ?_
  refine Checked.bind (ctAssertZeroH_checked _
    (fun h => isR1CSRow_mul_add (hfa3 h).1 (hfa2 h).2
      (affine_add (affine_const 1) (hfa3 h).2))) fun _ _ => ?_
  refine Checked.bind (ctAssertZeroH_checked _
    (fun h => isR1CSRow_mul_add
      (affine_add ((hs2 h).2.1) ((hs2 h).2.2.1))
      (affine_add ((hfa3 h).1) ((hfa3 h).2))
      ((hs2 h).1))) fun _ _ => ?_
  refine Checked.bind (ctAssertZeroH_checked _
    (fun h => isR1CSRow_mul_add ((hs2 h).2.1) ((hs2 h).2.2.1)
      (affine_add (affine_add (affine_add ((hs2 h).2.1) ((hs2 h).2.2.1))
        ((hfa1 h).1)) ((hfa2 h).1)))) fun _ _ => ?_
  refine Checked.bind (ctAssertZeroH_checked _
    (fun h => isR1CSRow_mul_add ((hfa1 h).1) ((hfa2 h).1)
      (affine_add (affine_add (affine_add (affine_add (affine_const 1) ((hfa1 h).1))
        ((hfa2 h).1)) ((hfa3 h).1)) ((hfa2 h).2)))) fun _ _ => ?_
  exact Checked.pure _ (fun h => affineList_singletonH (affine_const 1))

theorem checkTailFused10_safe {n : ℕ} (col33 col34 col35 carry : List Wire)
    (h33 : ReadsList n col33) (h34 : ReadsList n col34)
    (h35 : ReadsList n col35) (hc : ReadsList n carry) :
    Safe n (checkTailFused10 col33 col34 col35 carry) (fun k out => ReadsList k out) := by
  unfold checkTailFused10
  refine Safe.bind (splitThreeAdders_safe _ (readsList_tailFirst9 col33 carry hc))
    fun k hk s1 hs1 => ?_
  have hlastk : ReadsList k (tailLast6 col33 carry) :=
    readsList_tailLast6 col33 carry (readsList_mono h33 hk)
  have hu2k : ReadsList k ([s1.1, s1.2.1, s1.2.2.1] ++ tailLast6 col33 carry) :=
    readsList_appendH
      (readsList_literal3 _ _ _ hs1.1 hs1.2.1 hs1.2.2.1)
      hlastk
  refine Safe.bind (splitThreeAdders_safe _ hu2k) fun k' hk' s2 hs2 => ?_
  have hc' : ReadsList k' carry := readsList_mono (readsList_mono hc hk) hk'
  have h34' : ReadsList k' col34 := readsList_mono (readsList_mono h34 hk) hk'
  have h35' : ReadsList k' col35 := readsList_mono (readsList_mono h35 hk) hk'
  have h1 : Reads k' s1.2.2.2.1 := (hs1.2.2.2.1).mono hk'
  have h2 : Reads k' s1.2.2.2.2.1 := (hs1.2.2.2.2.1).mono hk'
  have h3 : Reads k' s1.2.2.2.2.2 := (hs1.2.2.2.2.2).mono hk'
  refine Safe.bind (fullAdder_safe _ _ _ h1 h2 h3) fun k2 hk2 fa0 hfa0 => ?_
  have hd0 : Reads k2 s2.2.2.2.1 := (hs2.2.2.2.1).mono hk2
  have hd1 : Reads k2 s2.2.2.2.2.1 := (hs2.2.2.2.2.1).mono hk2
  have hd2 : Reads k2 s2.2.2.2.2.2 := (hs2.2.2.2.2.2).mono hk2
  refine Safe.bind (fullAdder_safe _ _ _ hd0 hd1 hd2) fun k3 hk3 fa1 hfa1 => ?_
  have h34k3 : ReadsList k3 col34 := readsList_mono h34' (le_trans hk2 hk3)
  refine Safe.bind (fullAdder_safe _ _ _
    (readsList_getDH h34k3 0) (readsList_getDH h34k3 1)
    ((hfa0.1).mono hk3)) fun k4 hk4 fa2 hfa2 => ?_
  have h35k4 : ReadsList k4 col35 :=
    readsList_mono h35' (le_trans hk2 (le_trans hk3 hk4))
  refine Safe.bind (fullAdder_safe _ _ _
    (readsList_getDH h35k4 0)
    ((hfa0.2).mono (le_trans hk3 hk4))
    ((hfa1.2).mono hk4)) fun k5 hk5 fa3 hfa3 => ?_
  refine Safe.bind (ctAssertZeroH_safe k5 _) fun k6 hk6 _ _ => ?_
  refine Safe.bind (ctAssertZeroH_safe k6 _) fun k7 hk7 _ _ => ?_
  refine Safe.bind (ctAssertZeroH_safe k7 _) fun k8 hk8 _ _ => ?_
  refine Safe.bind (ctAssertZeroH_safe k8 _) fun k9 hk9 _ _ => ?_
  exact Safe.pure _ (fun k10 _ => readsList_singletonH (Reads.const k10 1))

theorem checkTailFused10_sound (env : Environment K)
    (col33 col34 col35 carry : List Wire)
    (h33 : col33.length = 7) (h34 : col34.length = 3) (h35 : col35.length = 1)
    (hc : carry.length = 10)
    (ht33 : TokenEnd col33) (ht34 : TokenEnd col34) (htc : TokenEnd carry) :
    soundJudge env (checkTailFused10 col33 col34 col35 carry) (fun out =>
      out = [(1 : Wire)] ∧
      wireSum env carry + wireSum env col33 + 2 * wireSum env col34 +
        4 * wireSum env col35 = 16) := by
  unfold checkTailFused10
  refine soundJudge.bind (splitThreeAdders_sound env (tailFirst9 col33 carry)
    (by rw [tailFirst9_length])) fun s1 hs1 => ?_
  refine soundJudge.bind (splitThreeAdders_sound env
    ([s1.1, s1.2.1, s1.2.2.1] ++ tailLast6 col33 carry)
    (by simp [tailLast6_length])) fun s2 hs2 => ?_
  refine soundJudge.bind (fullAdder_sound env
    s1.2.2.2.1 s1.2.2.2.2.1 s1.2.2.2.2.2) fun fa0 hfa0 => ?_
  refine soundJudge.bind (fullAdder_sound env
    s2.2.2.2.1 s2.2.2.2.2.1 s2.2.2.2.2.2) fun fa1 hfa1 => ?_
  refine soundJudge.bind (fullAdder_sound env
    (col34.getD 0 (0 : Wire)) (col34.getD 1 (0 : Wire)) fa0.1) fun fa2 hfa2 => ?_
  refine soundJudge.bind (fullAdder_sound env
    (col35.getD 0 (0 : Wire)) fa0.2 fa1.2) fun fa3 hfa3 => ?_
  refine soundJudge.bind (ctAssertZeroH_sound env
    (fa3.1 * fa2.2 + ((1 : Wire) + fa3.2))) fun _ hz0 => ?_
  refine soundJudge.bind (ctAssertZeroH_sound env
    ((s2.2.1 + s2.2.2.1) * (fa3.1 + fa3.2) + s2.1)) fun _ hz1 => ?_
  refine soundJudge.bind (ctAssertZeroH_sound env
    (s2.2.1 * s2.2.2.1 + (s2.2.1 + s2.2.2.1 + fa1.1 + fa2.1))) fun _ hz2 => ?_
  refine soundJudge.bind (ctAssertZeroH_sound env
    (fa1.1 * fa2.1 + ((1 : Wire) + fa1.1 + fa2.1 + fa3.1 + fa2.2))) fun _ hz3 => ?_
  apply soundJudge.pure
  constructor
  · rfl
  · let x0 : K := (s2.1.eval env)
    let x1 : K := (s2.2.1.eval env)
    let x2 : K := (s2.2.2.1.eval env)
    let x3 : K := (fa1.1.eval env)
    let x4 : K := (fa2.1.eval env)
    let x5 : K := (fa3.1.eval env)
    let x6 : K := (fa2.2.eval env)
    let x7 : K := (fa3.2.eval env)
    have h0 : x5 * x6 + ((1 : K) + x7) = 0 := by
      simpa [x5, x6, x7, Expression.eval] using hz0
    have h1 : (x1 + x2) * (x5 + x7) + x0 = 0 := by
      simpa [x0, x1, x2, x5, x7, Expression.eval] using hz1
    have h2 : x1 * x2 + (x1 + x2 + x3 + x4) = 0 := by
      simpa [x1, x2, x3, x4, Expression.eval] using hz2
    have h3 : x3 * x4 + ((1 : K) + x3 + x4 + x5 + x6) = 0 := by
      simpa [x3, x4, x5, x6, Expression.eval] using hz3
    have hbits := fused10_bits x0 x1 x2 x3 x4 x5 x6 x7 h0 h1 h2 h3
    -- weight-1 input total
    have hcarry_exp : wireSum env carry =
        ((carry.getD 0 (0 : Wire)).eval env).val +
        ((carry.getD 1 (0 : Wire)).eval env).val +
        ((carry.getD 2 (0 : Wire)).eval env).val +
        ((carry.getD 3 (0 : Wire)).eval env).val +
        ((carry.getD 4 (0 : Wire)).eval env).val +
        ((carry.getD 5 (0 : Wire)).eval env).val +
        ((carry.getD 6 (0 : Wire)).eval env).val +
        ((carry.getD 7 (0 : Wire)).eval env).val +
        ((carry.getD 8 (0 : Wire)).eval env).val + 1 := by
      rw [wireSum_token_getDH env carry 9 (by omega) htc]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h33_exp : wireSum env col33 =
        ((col33.getD 0 (0 : Wire)).eval env).val +
        ((col33.getD 1 (0 : Wire)).eval env).val +
        ((col33.getD 2 (0 : Wire)).eval env).val +
        ((col33.getD 3 (0 : Wire)).eval env).val +
        ((col33.getD 4 (0 : Wire)).eval env).val +
        ((col33.getD 5 (0 : Wire)).eval env).val + 1 := by
      rw [wireSum_token_getDH env col33 6 (by omega) ht33]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h34_exp : wireSum env col34 =
        ((col34.getD 0 (0 : Wire)).eval env).val +
        ((col34.getD 1 (0 : Wire)).eval env).val + 1 := by
      rw [wireSum_token_getDH env col34 2 (by omega) ht34]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h35_exp : wireSum env col35 = ((col35.getD 0 (0 : Wire)).eval env).val :=
      wireSum_len_oneH env h35
    -- first split relation
    have hfirst := hs1
    have hsplit1 : ((carry.getD 0 (0 : Wire)).eval env).val +
        ((carry.getD 1 (0 : Wire)).eval env).val +
        ((carry.getD 2 (0 : Wire)).eval env).val +
        ((carry.getD 3 (0 : Wire)).eval env).val +
        ((carry.getD 4 (0 : Wire)).eval env).val +
        ((carry.getD 5 (0 : Wire)).eval env).val +
        ((carry.getD 6 (0 : Wire)).eval env).val +
        ((carry.getD 7 (0 : Wire)).eval env).val +
        ((carry.getD 8 (0 : Wire)).eval env).val =
        (s1.1.eval env).val + (s1.2.1.eval env).val + (s1.2.2.1.eval env).val +
          2 * ((s1.2.2.2.1.eval env).val + (s1.2.2.2.2.1.eval env).val +
            (s1.2.2.2.2.2.eval env).val) := by
      have hw := wireSum_first9_eqH env col33 carry hc
      have hsum := hfirst
      rw [hw] at hsum
      have hlast : wireSum env carry.dropLast =
          ((carry.getD 0 (0 : Wire)).eval env).val +
          ((carry.getD 1 (0 : Wire)).eval env).val +
          ((carry.getD 2 (0 : Wire)).eval env).val +
          ((carry.getD 3 (0 : Wire)).eval env).val +
          ((carry.getD 4 (0 : Wire)).eval env).val +
          ((carry.getD 5 (0 : Wire)).eval env).val +
          ((carry.getD 6 (0 : Wire)).eval env).val +
          ((carry.getD 7 (0 : Wire)).eval env).val +
          ((carry.getD 8 (0 : Wire)).eval env).val := by
        rw [wireSum_dropLast_eqH env carry 9 (by omega)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hlast] at hsum
      exact hsum
    have hsplit2 : (s1.1.eval env).val + (s1.2.1.eval env).val + (s1.2.2.1.eval env).val +
        (((col33.getD 0 (0 : Wire)).eval env).val +
        ((col33.getD 1 (0 : Wire)).eval env).val +
        ((col33.getD 2 (0 : Wire)).eval env).val +
        ((col33.getD 3 (0 : Wire)).eval env).val +
        ((col33.getD 4 (0 : Wire)).eval env).val +
        ((col33.getD 5 (0 : Wire)).eval env).val) =
        (s2.1.eval env).val + (s2.2.1.eval env).val + (s2.2.2.1.eval env).val +
          2 * ((s2.2.2.2.1.eval env).val + (s2.2.2.2.2.1.eval env).val +
            (s2.2.2.2.2.2.eval env).val) := by
      have hw := wireSum_last6_eqH env col33 carry h33
      have hsum := hs2
      have hu : wireSum env ([s1.1, s1.2.1, s1.2.2.1] ++ tailLast6 col33 carry) =
          (s1.1.eval env).val + (s1.2.1.eval env).val + (s1.2.2.1.eval env).val +
            wireSum env (tailLast6 col33 carry) := by
        rw [wireSum_append]; simp [wireSum]; ring
      rw [hu, hw] at hsum
      have hlast : wireSum env col33.dropLast =
          ((col33.getD 0 (0 : Wire)).eval env).val +
          ((col33.getD 1 (0 : Wire)).eval env).val +
          ((col33.getD 2 (0 : Wire)).eval env).val +
          ((col33.getD 3 (0 : Wire)).eval env).val +
          ((col33.getD 4 (0 : Wire)).eval env).val +
          ((col33.getD 5 (0 : Wire)).eval env).val := by
        rw [wireSum_dropLast_eqH env col33 6 (by omega)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [hlast] at hsum
      exact hsum
    have hfa0' := hfa0
    have hfa1' := hfa1
    have hfa2' := hfa2
    have hfa3' := hfa3
    have hfa2e : ((col34.getD 0 (0 : Wire)).eval env).val +
        ((col34.getD 1 (0 : Wire)).eval env).val + (fa0.1.eval env).val =
        (fa2.1.eval env).val + 2 * (fa2.2.eval env).val := hfa2'
    have hfa0e : (s1.2.2.2.1.eval env).val + (s1.2.2.2.2.1.eval env).val +
        (s1.2.2.2.2.2.eval env).val =
        (fa0.1.eval env).val + 2 * (fa0.2.eval env).val := hfa0'
    have hfa1e : (s2.2.2.2.1.eval env).val + (s2.2.2.2.2.1.eval env).val +
        (s2.2.2.2.2.2.eval env).val =
        (fa1.1.eval env).val + 2 * (fa1.2.eval env).val := hfa1'
    have hfa3e : ((col35.getD 0 (0 : Wire)).eval env).val +
        (fa0.2.eval env).val + (fa1.2.eval env).val =
        (fa3.1.eval env).val + 2 * (fa3.2.eval env).val := hfa3'
    have hx0 : x0.val = (s2.1.eval env).val := rfl
    have hx1 : x1.val = (s2.2.1.eval env).val := rfl
    have hx2 : x2.val = (s2.2.2.1.eval env).val := rfl
    have hx3 : x3.val = (fa1.1.eval env).val := rfl
    have hx4 : x4.val = (fa2.1.eval env).val := rfl
    have hx5 : x5.val = (fa3.1.eval env).val := rfl
    have hx6 : x6.val = (fa2.2.eval env).val := rfl
    have hx7 : x7.val = (fa3.2.eval env).val := rfl
    rw [hcarry_exp, h33_exp, h34_exp, h35_exp]
    omega

theorem checkTailFused10_complete (env : ProverEnvironment K)
    (col33 col34 col35 carry : List Wire)
    (h33 : col33.length = 7) (h34 : col34.length = 3) (h35 : col35.length = 1)
    (hc : carry.length = 10)
    (ht33 : TokenEnd col33) (ht34 : TokenEnd col34) (htc : TokenEnd carry)
    (hsum : wireSum env.toEnvironment carry + wireSum env.toEnvironment col33 +
      2 * wireSum env.toEnvironment col34 + 4 * wireSum env.toEnvironment col35 = 16) :
    completeJudge env (checkTailFused10 col33 col34 col35 carry)
      (fun out => out = [(1 : Wire)]) := by
  unfold checkTailFused10
  refine completeJudge.bind (splitThreeAdders_complete env (tailFirst9 col33 carry)
    (by rw [tailFirst9_length])) fun s1 hs1 => ?_
  refine completeJudge.bind (splitThreeAdders_complete env
    ([s1.1, s1.2.1, s1.2.2.1] ++ tailLast6 col33 carry)
    (by simp [tailLast6_length])) fun s2 hs2 => ?_
  refine completeJudge.bind (fullAdder_complete env
    s1.2.2.2.1 s1.2.2.2.2.1 s1.2.2.2.2.2) fun fa0 hfa0 => ?_
  refine completeJudge.bind (fullAdder_complete env
    s2.2.2.2.1 s2.2.2.2.2.1 s2.2.2.2.2.2) fun fa1 hfa1 => ?_
  refine completeJudge.bind (fullAdder_complete env
    (col34.getD 0 (0 : Wire)) (col34.getD 1 (0 : Wire)) fa0.1) fun fa2 hfa2 => ?_
  refine completeJudge.bind (fullAdder_complete env
    (col35.getD 0 (0 : Wire)) fa0.2 fa1.2) fun fa3 hfa3 => ?_
  let x0 : K := (s2.1.eval env.toEnvironment)
  let x1 : K := (s2.2.1.eval env.toEnvironment)
  let x2 : K := (s2.2.2.1.eval env.toEnvironment)
  let x3 : K := (fa1.1.eval env.toEnvironment)
  let x4 : K := (fa2.1.eval env.toEnvironment)
  let x5 : K := (fa3.1.eval env.toEnvironment)
  let x6 : K := (fa2.2.eval env.toEnvironment)
  let x7 : K := (fa3.2.eval env.toEnvironment)
  have hcarry_exp : wireSum env.toEnvironment carry =
      ((carry.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 1 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 2 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 3 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 4 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 5 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 6 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 7 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 8 (0 : Wire)).eval env.toEnvironment).val + 1 := by
    rw [wireSum_token_getDH env.toEnvironment carry 9 (by omega) htc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h33_exp : wireSum env.toEnvironment col33 =
      ((col33.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 1 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 2 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 3 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 4 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 5 (0 : Wire)).eval env.toEnvironment).val + 1 := by
    rw [wireSum_token_getDH env.toEnvironment col33 6 (by omega) ht33]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h34_exp : wireSum env.toEnvironment col34 =
      ((col34.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((col34.getD 1 (0 : Wire)).eval env.toEnvironment).val + 1 := by
    rw [wireSum_token_getDH env.toEnvironment col34 2 (by omega) ht34]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h35_exp : wireSum env.toEnvironment col35 =
      ((col35.getD 0 (0 : Wire)).eval env.toEnvironment).val :=
    wireSum_len_oneH env.toEnvironment h35
  have hfirst := hs1
  have hsplit1 : ((carry.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 1 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 2 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 3 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 4 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 5 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 6 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 7 (0 : Wire)).eval env.toEnvironment).val +
      ((carry.getD 8 (0 : Wire)).eval env.toEnvironment).val =
      (s1.1.eval env.toEnvironment).val + (s1.2.1.eval env.toEnvironment).val +
        (s1.2.2.1.eval env.toEnvironment).val +
        2 * ((s1.2.2.2.1.eval env.toEnvironment).val +
          (s1.2.2.2.2.1.eval env.toEnvironment).val +
          (s1.2.2.2.2.2.eval env.toEnvironment).val) := by
    have hw := wireSum_first9_eqH env.toEnvironment col33 carry hc
    have hsum := hfirst
    rw [hw] at hsum
    have hlast : wireSum env.toEnvironment carry.dropLast =
        ((carry.getD 0 (0 : Wire)).eval env.toEnvironment).val +
        ((carry.getD 1 (0 : Wire)).eval env.toEnvironment).val +
        ((carry.getD 2 (0 : Wire)).eval env.toEnvironment).val +
        ((carry.getD 3 (0 : Wire)).eval env.toEnvironment).val +
        ((carry.getD 4 (0 : Wire)).eval env.toEnvironment).val +
        ((carry.getD 5 (0 : Wire)).eval env.toEnvironment).val +
        ((carry.getD 6 (0 : Wire)).eval env.toEnvironment).val +
        ((carry.getD 7 (0 : Wire)).eval env.toEnvironment).val +
        ((carry.getD 8 (0 : Wire)).eval env.toEnvironment).val := by
      rw [wireSum_dropLast_eqH env.toEnvironment carry 9 (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hlast] at hsum
    exact hsum
  have hsplit2 : (s1.1.eval env.toEnvironment).val + (s1.2.1.eval env.toEnvironment).val +
      (s1.2.2.1.eval env.toEnvironment).val +
      (((col33.getD 0 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 1 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 2 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 3 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 4 (0 : Wire)).eval env.toEnvironment).val +
      ((col33.getD 5 (0 : Wire)).eval env.toEnvironment).val) =
      (s2.1.eval env.toEnvironment).val + (s2.2.1.eval env.toEnvironment).val +
        (s2.2.2.1.eval env.toEnvironment).val +
        2 * ((s2.2.2.2.1.eval env.toEnvironment).val +
          (s2.2.2.2.2.1.eval env.toEnvironment).val +
          (s2.2.2.2.2.2.eval env.toEnvironment).val) := by
    have hw := wireSum_last6_eqH env.toEnvironment col33 carry h33
    have hsum := hs2
    have hu : wireSum env.toEnvironment ([s1.1, s1.2.1, s1.2.2.1] ++ tailLast6 col33 carry) =
        (s1.1.eval env.toEnvironment).val + (s1.2.1.eval env.toEnvironment).val +
          (s1.2.2.1.eval env.toEnvironment).val +
          wireSum env.toEnvironment (tailLast6 col33 carry) := by
      rw [wireSum_append]; simp [wireSum]; ring
    rw [hu, hw] at hsum
    have hlast : wireSum env.toEnvironment col33.dropLast =
        ((col33.getD 0 (0 : Wire)).eval env.toEnvironment).val +
        ((col33.getD 1 (0 : Wire)).eval env.toEnvironment).val +
        ((col33.getD 2 (0 : Wire)).eval env.toEnvironment).val +
        ((col33.getD 3 (0 : Wire)).eval env.toEnvironment).val +
        ((col33.getD 4 (0 : Wire)).eval env.toEnvironment).val +
        ((col33.getD 5 (0 : Wire)).eval env.toEnvironment).val := by
      rw [wireSum_dropLast_eqH env.toEnvironment col33 6 (by omega)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hlast] at hsum
    exact hsum
  have hfa0e := hfa0
  have hfa1e := hfa1
  have hfa2e := hfa2
  have hfa3e := hfa3
  have hx0 : x0.val = (s2.1.eval env.toEnvironment).val := rfl
  have hx1 : x1.val = (s2.2.1.eval env.toEnvironment).val := rfl
  have hx2 : x2.val = (s2.2.2.1.eval env.toEnvironment).val := rfl
  have hx3 : x3.val = (fa1.1.eval env.toEnvironment).val := rfl
  have hx4 : x4.val = (fa2.1.eval env.toEnvironment).val := rfl
  have hx5 : x5.val = (fa3.1.eval env.toEnvironment).val := rfl
  have hx6 : x6.val = (fa2.2.eval env.toEnvironment).val := rfl
  have hx7 : x7.val = (fa3.2.eval env.toEnvironment).val := rfl
  have hV : x0.val + x1.val + x2.val + 2 * (x3.val + x4.val) +
      4 * (x5.val + x6.val) + 8 * x7.val = 12 := by
    have hS := hsum
    rw [hcarry_exp, h33_exp, h34_exp, h35_exp] at hS
    omega
  obtain ⟨h0, h1, h2, h3⟩ := fused10_bits_rev x0 x1 x2 x3 x4 x5 x6 x7 hV
  have hz0 : (fa3.1 * fa2.2 + ((1 : Wire) + fa3.2)).eval env.toEnvironment = 0 := by
    simpa [x5, x6, x7, Expression.eval] using h0
  have hz1 : ((s2.2.1 + s2.2.2.1) * (fa3.1 + fa3.2) + s2.1).eval env.toEnvironment = 0 := by
    simpa [x0, x1, x2, x5, x7, Expression.eval] using h1
  have hz2 : (s2.2.1 * s2.2.2.1 + (s2.2.1 + s2.2.2.1 + fa1.1 + fa2.1)).eval env.toEnvironment = 0 := by
    simpa [x1, x2, x3, x4, Expression.eval] using h2
  have hz3 : (fa1.1 * fa2.1 + ((1 : Wire) + fa1.1 + fa2.1 + fa3.1 + fa2.2)).eval env.toEnvironment = 0 := by
    simpa [x3, x4, x5, x6, Expression.eval] using h3
  refine completeJudge.bind (ctAssertZeroH_complete env _ hz0) fun _ _ => ?_
  refine completeJudge.bind (ctAssertZeroH_complete env _ hz1) fun _ _ => ?_
  refine completeJudge.bind (ctAssertZeroH_complete env _ hz2) fun _ _ => ?_
  refine completeJudge.bind (ctAssertZeroH_complete env _ hz3) fun _ _ => ?_
  exact completeJudge.pure _ rfl

end GF2BatchTileTree.HighWindow
