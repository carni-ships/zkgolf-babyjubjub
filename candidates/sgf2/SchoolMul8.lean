import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

/-!
# Optimal-column 8x8 schoolbook multiplier

A base-8 leaf multiplier for the base-8 Karatsuba family.  Partial products
are generated column by column and compressed by a column-greedy full/half
adder network: the total cost is `64 + 56 = 120` allocations/constraints
instead of `133` for the Wallace-tree leaf.
-/

namespace OptKaratsuba8

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Challenge.CostR1CS.Lemmas
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba

private theorem count_add_mk (a b c d : ℕ) :
    (⟨a, b⟩ : Count) + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; rfl

private theorem count_zero_eq : Count.zero = (⟨0, 0⟩ : Count) := rfl

/-- Value of bit `j` of a word, or 0 outside its width. -/
def bitVal (env : Environment K) {n : ℕ} (w : Word n) (j : ℕ) : ℕ :=
  if h : j < n then ((w[j]'h).eval env).val else 0

theorem wordVal_eq_sum_range (env : Environment K) {n : ℕ} (w : Word n) :
    wordVal env w = ∑ j ∈ Finset.range n, bitVal env w j * 2 ^ j := by
  induction n with
  | zero => simp [wordVal_zero_n]
  | succ m ih =>
      rw [wordVal_pop, ih w.pop, Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        have hjms : j < m + 1 := Nat.lt_succ_of_lt hjm
        simp only [bitVal, hjm, hjms, dif_pos]
        congr 2
        simp [Vector.getElem_pop]
      · simp only [bitVal, Nat.lt_succ_self, dif_pos]
        ring

/-- Convert a list of wires of known length to a word. -/
def listToWord {n : ℕ} (xs : List Wire) (h : xs.length = n) : Word n :=
  Vector.ofFn fun i => xs.get ⟨i.val, by rw [h]; exact i.isLt⟩

theorem wordVal_listToWord (env : Environment K) {n : ℕ} (xs : List Wire) (h : xs.length = n) :
    wordVal env (listToWord xs h) =
      ∑ j ∈ Finset.range n,
        (if hj : j < n then ((xs.get ⟨j, by rw [h]; exact hj⟩).eval env).val else 0) * 2 ^ j := by
  rw [wordVal_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  simp only [bitVal, hjn, dif_pos]
  congr 2
  simp [listToWord]

/-- Generate the partial-product wires of column `i`. -/
def makeColBits (a b : Word 8) (i : ℕ) : (r : ℕ) → r ≤ 8 → Circuit K (List Wire)
  | 0, _ => pure []
  | r + 1, hr => do
      let rest ← makeColBits a b i r (by omega)
      if h : r ≤ i ∧ i < r + 8 then do
        let bit ← andGate a[r] (b[i - r]'(by omega))
        pure (bit :: rest)
      else
        pure rest

/-- Cost of generating the partial-product wires of column `i`. -/
def makeColBitsCost (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => makeColBitsCost i r + (if r ≤ i ∧ i < r + 8 then 1 else 0)

def colCount (i : ℕ) : ℕ := makeColBitsCost i 8

theorem makeColBits_length (a b : Word 8) (i : ℕ) :
    ∀ (n : ℕ) (r : ℕ) (hr : r ≤ 8),
      ((makeColBits a b i r hr).output n).length = makeColBitsCost i r
  | n, 0, _ => by simp [makeColBits, makeColBitsCost, Circuit.output, Circuit.pure_def]
  | n, r + 1, hr => by
      unfold makeColBits
      simp only [Circuit.bind_def]
      by_cases h : r ≤ i ∧ i < r + 8
      · simp only [dif_pos h]
        change ((andGate a[r] (b[i - r]'(by omega)) n).1 ::
          ((makeColBits a b i r (by omega)).output _)).length = _
        simp only [List.length_cons]
        rw [makeColBits_length a b i _ r (by omega)]
        simp only [makeColBitsCost]
        rw [if_pos h]
      · simp only [dif_neg h]
        change ((makeColBits a b i r (by omega)).output _).length = _
        rw [makeColBits_length a b i _ r (by omega)]
        simp only [makeColBitsCost]
        rw [if_neg h, Nat.add_zero]

/-- Sum of the values of a list of wires. -/
def wireSum (env : Environment K) : List Wire → ℕ
  | [] => 0
  | x :: xs => (x.eval env).val + wireSum env xs

@[simp] theorem wireSum_nil (env : Environment K) : wireSum env [] = 0 := rfl

@[simp] theorem wireSum_cons (env : Environment K) (x : Wire) (xs : List Wire) :
    wireSum env (x :: xs) = (x.eval env).val + wireSum env xs := rfl

private theorem wireVal_zero (env : Environment K) : ((0 : Wire).eval env).val = 0 := by
  simp only [Expression.eval, ZMod.val_zero]

theorem wireSum_append (env : Environment K) (xs ys : List Wire) :
    wireSum env (xs ++ ys) = wireSum env xs + wireSum env ys := by
  induction xs with
  | nil => simp [wireSum]
  | cons x xs ih => simp [wireSum, ih, Nat.add_assoc]

theorem makeColBits_cost (a b : Word 8) (i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ 8),
      CostIs (makeColBits a b i r hr) ⟨makeColBitsCost i r, makeColBitsCost i r⟩
  | 0, _ => CostIs.pure _
  | r + 1, hr => by
      unfold makeColBits
      by_cases h : r ≤ i ∧ i < r + 8
      · simp only [dif_pos h]
        exact costIs_eq
          (CostIs.bind (makeColBits_cost a b i r (by omega)) fun _ =>
            CostIs.bind (andGate_cost a[r] (b[i - r]'(by omega))) fun _ => CostIs.pure _)
          (by simp [makeColBitsCost, h, count_add_mk, count_add_zero, Nat.add_assoc])
      · simp only [dif_neg h]
        exact costIs_eq
          (CostIs.bind (makeColBits_cost a b i r (by omega)) fun _ => CostIs.pure _)
          (by simp [makeColBitsCost, h, Nat.add_zero, count_add_zero])

theorem makeColBits_elab (a b : Word 8) (i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ 8),
      ElabSpec (makeColBits a b i r hr) (makeColBitsCost i r)
  | 0, _ => ElabSpec.pure _
  | r + 1, hr => by
      unfold makeColBits
      by_cases h : r ≤ i ∧ i < r + 8
      · simp only [dif_pos h]
        exact ElabSpec.eq
          (ElabSpec.bind (makeColBits_elab a b i r (by omega)) fun _ =>
            ElabSpec.bind (andGate_elab a[r] (b[i - r]'(by omega))) fun _ => ElabSpec.pure _)
          (by simp [makeColBitsCost, h, Nat.add_zero, count_add_zero])
      · simp only [dif_neg h]
        exact ElabSpec.eq
          (ElabSpec.bind (makeColBits_elab a b i r (by omega)) fun _ => ElabSpec.pure _)
          (by simp [makeColBitsCost, h, Nat.add_zero, count_add_zero])

theorem makeColBits_checked {aff : Prop} (a b : Word 8) (i : ℕ)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    ∀ (r : ℕ) (hr : r ≤ 8),
      Checked aff (makeColBits a b i r hr) (fun out => ∀ w ∈ out, Affine w)
  | 0, _ => Checked.pure _ fun _ w hw => by simp at hw
  | r + 1, hr => by
      unfold makeColBits
      by_cases h : r ≤ i ∧ i < r + 8
      · simp only [dif_pos h]
        exact Checked.bind (makeColBits_checked a b i ha hb r (by omega)) fun rest hrest =>
          Checked.bind (andGate_checked a[r] (b[i - r]'(by omega))
            (fun hh => ha hh r (by omega)) (fun hh => hb hh (i - r) (by omega))) fun bit hbit =>
          Checked.pure _ fun hh w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact hbit hh
            · exact hrest hh w hw
      · simp only [dif_neg h]
        exact Checked.bind (makeColBits_checked a b i ha hb r (by omega)) fun rest hrest =>
          Checked.pure _ fun hh w hw => hrest hh w hw

theorem makeColBits_safe {k : ℕ} (a b : Word 8) (i : ℕ)
    (ha : ReadsW k a) (hb : ReadsW k b) :
    ∀ (r : ℕ) (hr : r ≤ 8),
      Safe k (makeColBits a b i r hr) (fun k' out => ∀ w ∈ out, Reads k' w)
  | 0, _ => Safe.pure _ fun _ _ w hw => by simp at hw
  | r + 1, hr => by
      unfold makeColBits
      by_cases h : r ≤ i ∧ i < r + 8
      · simp only [dif_pos h]
        exact Safe.bind (makeColBits_safe a b i ha hb r (by omega)) fun k1 hk1 rest hrest =>
          Safe.bind (andGate_safe a[r] (b[i - r]'(by omega))
            ((ha r (by omega)).mono hk1) ((hb (i - r) (by omega)).mono hk1)) fun _ hk2 bit hbit =>
          Safe.pure _ fun _ hk3 w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact hbit.mono hk3
            · exact (hrest w hw).mono (le_trans hk2 hk3)
      · simp only [dif_neg h]
        exact Safe.bind (makeColBits_safe a b i ha hb r (by omega)) fun _ hk1 rest hrest =>
          Safe.pure _ fun _ hk2 w hw => (hrest w hw).mono hk2

private theorem sum_colbits_step (i : ℕ) (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), if j ≤ i ∧ i < j + 8 then 1 else 0) =
      (∑ j ∈ Finset.range r, if j ≤ i ∧ i < j + 8 then 1 else 0) +
        (if r ≤ i ∧ i < r + 8 then 1 else 0) := by
  rw [Finset.sum_range_succ]

theorem makeColBits_sound (env : Environment K) (a b : Word 8) (i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ 8),
      soundJudge env (makeColBits a b i r hr) (fun out =>
        out.length = makeColBitsCost i r ∧
        wireSum env out =
          ∑ j ∈ Finset.range r,
            if h : j < 8 ∧ j ≤ i ∧ i < j + 8 then
              ((a[j]'h.1).eval env).val * ((b[i - j]'(by omega)).eval env).val
            else 0)
  | 0, _ => soundJudge.pure _ (by simp [makeColBitsCost, wireSum])
  | r + 1, hr => by
      unfold makeColBits
      by_cases h : r ≤ i ∧ i < r + 8
      · simp only [dif_pos h]
        exact soundJudge.bind (makeColBits_sound env a b i r (by omega)) fun rest hrest =>
          soundJudge.bind (andGate_sound env a[r] (b[i - r]'(by omega))) fun bit hbit =>
          soundJudge.pure _ (by
            have hcond : r < 8 ∧ r ≤ i ∧ i < r + 8 := ⟨by omega, h.1, h.2⟩
            refine ⟨?_, ?_⟩
            · simp only [List.length_cons]
              rw [hrest.1]
              simp only [makeColBitsCost]
              rw [if_pos h]
            · rw [wireSum, Finset.sum_range_succ, hrest.2, dif_pos hcond]
              simp only [hbit, f2_and_val]
              ring)
      · simp only [dif_neg h]
        exact soundJudge.bind (makeColBits_sound env a b i r (by omega)) fun rest hrest =>
          soundJudge.pure _ (by
            have hcond : ¬ (r < 8 ∧ r ≤ i ∧ i < r + 8) := by
              rintro ⟨_, h1, h2⟩; exact h ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · rw [hrest.1]
              simp only [makeColBitsCost]
              rw [if_neg h, Nat.add_zero]
            · rw [Finset.sum_range_succ, dif_neg hcond, Nat.add_zero]
              exact hrest.2)

theorem makeColBits_complete (env : ProverEnvironment K) (a b : Word 8) (i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ 8),
      completeJudge env (makeColBits a b i r hr) (fun out =>
        out.length = makeColBitsCost i r ∧
        wireSum env.toEnvironment out =
          ∑ j ∈ Finset.range r,
            if h : j < 8 ∧ j ≤ i ∧ i < j + 8 then
              ((a[j]'h.1).eval env.toEnvironment).val *
                ((b[i - j]'(by omega)).eval env.toEnvironment).val
            else 0)
  | 0, _ => completeJudge.pure _ (by simp [makeColBitsCost, wireSum])
  | r + 1, hr => by
      unfold makeColBits
      by_cases h : r ≤ i ∧ i < r + 8
      · simp only [dif_pos h]
        exact completeJudge.bind (makeColBits_complete env a b i r (by omega)) fun rest hrest =>
          completeJudge.bind (andGate_complete env a[r] (b[i - r]'(by omega))) fun bit hbit =>
          completeJudge.pure _ (by
            have hcond : r < 8 ∧ r ≤ i ∧ i < r + 8 := ⟨by omega, h.1, h.2⟩
            refine ⟨?_, ?_⟩
            · simp only [List.length_cons]
              rw [hrest.1]
              simp only [makeColBitsCost]
              rw [if_pos h]
            · rw [wireSum, Finset.sum_range_succ, hrest.2, dif_pos hcond]
              simp only [hbit, f2_and_val]
              ring)
      · simp only [dif_neg h]
        exact completeJudge.bind (makeColBits_complete env a b i r (by omega)) fun rest hrest =>
          completeJudge.pure _ (by
            have hcond : ¬ (r < 8 ∧ r ≤ i ∧ i < r + 8) := by
              rintro ⟨_, h1, h2⟩; exact h ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · rw [hrest.1]
              simp only [makeColBitsCost]
              rw [if_neg h, Nat.add_zero]
            · rw [Finset.sum_range_succ, dif_neg hcond, Nat.add_zero]
              exact hrest.2)

/-- Greedily compress a list of same-weight bits to one sum bit and carries. -/
def reduceCol : List Wire → Circuit K (Wire × List Wire)
  | [] => pure (0, [])
  | [x] => pure (x, [])
  | [x, y] => do
      let (s, c) ← halfAdder x y
      pure (s, [c])
  | x :: y :: z :: rest => do
      let (s, c) ← fullAdder x y z
      let (b, cs) ← reduceCol (s :: rest)
      pure (b, c :: cs)
termination_by xs => xs.length
decreasing_by all_goals (simp_wf; try omega)

theorem reduceCol_carryLen (n : ℕ) : ∀ xs : List Wire,
    ((reduceCol xs).output n).2.length = xs.length / 2
  | [] => by simp [reduceCol, Circuit.output, Circuit.pure_def]
  | [x] => by simp [reduceCol, Circuit.output, Circuit.pure_def]
  | [x, y] => by
      simp only [reduceCol, halfAdder]
      simp [Circuit.bind_def, Circuit.output, Circuit.pure_def, andGate]
  | x :: y :: z :: rest => by
      simp only [reduceCol, Circuit.bind_def, Circuit.output, Circuit.pure_def]
      simp only [Circuit.output, List.length_cons]
      rw [reduceCol_carryLen _ ((fullAdder x y z n).1.1 :: rest)]
      simp
      omega
termination_by xs => xs.length
decreasing_by all_goals (simp_wf; try omega)

theorem reduceCol_cost : ∀ xs : List Wire,
    CostIs (reduceCol xs) ⟨xs.length / 2, xs.length / 2⟩
  | [] => by
      simp only [reduceCol]
      exact costIs_eq (CostIs.pure (0, ([] : List Wire)))
        (by simp [count_zero_eq])
  | [x] => by
      simp only [reduceCol]
      exact costIs_eq (CostIs.pure (x, ([] : List Wire)))
        (by simp [count_zero_eq])
  | [x, y] => by
      simp only [reduceCol]
      exact costIs_eq
        (CostIs.bind (halfAdder_cost x y) fun r => CostIs.pure (r.1, [r.2]))
        (by simp [count_add_zero, count_add_mk])
  | x :: y :: z :: rest => by
      simp only [reduceCol]
      exact costIs_eq
        (CostIs.bind (K₂ := (⟨(rest.length + 1) / 2, (rest.length + 1) / 2⟩ : Count) + Count.zero)
          (fullAdder_cost x y z) fun r =>
          CostIs.bind (K₂ := Count.zero)
            (reduceCol_cost (r.1 :: rest)) fun res =>
            CostIs.pure (res.1, r.2 :: res.2))
        (by
          simp only [List.length_cons, count_add_mk, count_add_zero,
            Count.add_allocations, Count.add_constraints]
          rw [Count.mk.injEq]
          constructor <;> omega)
termination_by xs => xs.length
decreasing_by all_goals (simp_wf; try omega)

theorem reduceCol_elab : ∀ xs : List Wire,
    ElabSpec (reduceCol xs) (xs.length / 2)
  | [] => by
      simp only [reduceCol]
      exact ElabSpec.eq (ElabSpec.pure (0, ([] : List Wire))) (by simp)
  | [x] => by
      simp only [reduceCol]
      exact ElabSpec.eq (ElabSpec.pure (x, ([] : List Wire))) (by simp)
  | [x, y] => by
      simp only [reduceCol]
      exact ElabSpec.eq
        (ElabSpec.bind (halfAdder_elab x y) fun r => ElabSpec.pure (r.1, [r.2]))
        (by simp)
  | x :: y :: z :: rest => by
      simp only [reduceCol]
      exact ElabSpec.eq
        (ElabSpec.bind (l₂ := (rest.length + 1) / 2 + 0)
          (fullAdder_elab x y z) fun r =>
          ElabSpec.bind (l₂ := 0)
            (reduceCol_elab (r.1 :: rest)) fun res =>
            ElabSpec.pure (res.1, r.2 :: res.2))
        (by
          simp only [List.length_cons]
          omega)
termination_by xs => xs.length
decreasing_by all_goals (simp_wf; try omega)

theorem reduceCol_checked {aff : Prop} : ∀ xs : List Wire,
    (aff → ∀ w ∈ xs, Affine w) →
    Checked aff (reduceCol xs) (fun r => Affine r.1 ∧ ∀ w ∈ r.2, Affine w)
  | [], _ => by
      simp only [reduceCol]
      exact Checked.pure (0, ([] : List Wire)) fun _ =>
        ⟨affine_const 0, fun _ h => by simp at h⟩
  | [x], hxs => by
      simp only [reduceCol]
      exact Checked.pure (x, ([] : List Wire)) fun h =>
        ⟨hxs h x (by simp), fun _ hw => by simp at hw⟩
  | [x, y], hxs => by
      simp only [reduceCol]
      exact Checked.bind (halfAdder_checked x y (fun h => hxs h x (by simp))
        (fun h => hxs h y (by simp))) fun r hr =>
        Checked.pure (r.1, [r.2]) fun h => ⟨(hr h).1, fun w hw => by
          simp only [List.mem_singleton] at hw; subst hw; exact (hr h).2⟩
  | x :: y :: z :: rest, hxs => by
      simp only [reduceCol]
      exact Checked.bind (fullAdder_checked x y z
        (fun h => hxs h x (by simp)) (fun h => hxs h y (by simp))
        (fun h => hxs h z (by simp))) fun r hr =>
        Checked.bind (reduceCol_checked (r.1 :: rest) fun h w hw => by
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact (hr h).1
          · exact hxs h w (by simp [hw])) fun res hres =>
        Checked.pure (res.1, r.2 :: res.2) fun h => ⟨(hres h).1, fun w hw => by
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact (hr h).2
          · exact (hres h).2 w hw⟩
termination_by xs => xs.length
decreasing_by all_goals (simp_wf; try omega)

theorem reduceCol_safe {k : ℕ} : ∀ xs : List Wire,
    (∀ w ∈ xs, Reads k w) →
    Safe k (reduceCol xs) (fun k' r => Reads k' r.1 ∧ ∀ w ∈ r.2, Reads k' w)
  | [], _ => by
      simp only [reduceCol]
      exact Safe.pure (0, ([] : List Wire)) fun k' _ =>
        ⟨Reads.const k' 0, fun _ h => by simp at h⟩
  | [x], hxs => by
      simp only [reduceCol]
      exact Safe.pure (x, ([] : List Wire)) fun k' hk' =>
        ⟨(hxs x (by simp)).mono hk', fun _ hw => by simp at hw⟩
  | [x, y], hxs => by
      simp only [reduceCol]
      exact Safe.bind (halfAdder_safe x y (hxs x (by simp)) (hxs y (by simp)))
        fun k1 hk1 r hr =>
        Safe.pure (r.1, [r.2]) fun k2 hk2 => ⟨(hr.1).mono hk2, fun w hw => by
          simp only [List.mem_singleton] at hw; subst hw; exact (hr.2).mono hk2⟩
  | x :: y :: z :: rest, hxs => by
      simp only [reduceCol]
      exact Safe.bind (fullAdder_safe x y z (hxs x (by simp)) (hxs y (by simp))
        (hxs z (by simp))) fun k1 hk1 r hr =>
        Safe.bind (reduceCol_safe (r.1 :: rest) fun w hw => by
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hr.1
          · exact (hxs w (by simp [hw])).mono hk1) fun k2 hk2 res hres =>
        Safe.pure (res.1, r.2 :: res.2) fun k3 hk3 =>
          ⟨(hres.1).mono hk3, fun w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact (hr.2).mono (le_trans hk2 hk3)
            · exact ((hres.2 w hw)).mono hk3⟩
termination_by xs => xs.length
decreasing_by all_goals (simp_wf; try omega)

theorem reduceCol_sound (env : Environment K) : ∀ xs : List Wire,
    soundJudge env (reduceCol xs) (fun r =>
      r.2.length = xs.length / 2 ∧
      wireSum env xs = (r.1.eval env).val + 2 * wireSum env r.2)
  | [] => by
      simp only [reduceCol]
      exact soundJudge.pure _ (by simp [wireSum, wireVal_zero])
  | [x] => by
      simp only [reduceCol]
      exact soundJudge.pure _ (by simp [wireSum])
  | [x, y] => by
      simp only [reduceCol]
      exact soundJudge.bind (halfAdder_sound env x y) fun r hr =>
        soundJudge.pure _ (by
          refine ⟨?_, ?_⟩
          · simp
          · simpa only [wireSum_cons, wireSum_nil, Nat.add_zero] using hr)
  | x :: y :: z :: rest => by
      simp only [reduceCol]
      exact soundJudge.bind (fullAdder_sound env x y z) fun r hr =>
        soundJudge.bind (reduceCol_sound env (r.1 :: rest)) fun res hres =>
        soundJudge.pure _ (by
          refine ⟨?_, ?_⟩
          · simp only [List.length_cons]
            rw [hres.1]
            simp only [List.length_cons]
            omega
          · have hr' : (x.eval env).val + (y.eval env).val + (z.eval env).val =
                (r.1.eval env).val + 2 * (r.2.eval env).val := hr
            have hL : wireSum env (x :: y :: z :: rest) =
                wireSum env (r.1 :: rest) + 2 * (r.2.eval env).val := by
              simp only [wireSum_cons]
              omega
            have hR : wireSum env (r.2 :: res.2) =
                (r.2.eval env).val + wireSum env res.2 := wireSum_cons env r.2 res.2
            rw [hL, hres.2, hR]
            ring)
termination_by xs => xs.length
decreasing_by all_goals (simp_wf; try omega)

theorem reduceCol_complete (env : ProverEnvironment K) : ∀ xs : List Wire,
    completeJudge env (reduceCol xs) (fun r =>
      r.2.length = xs.length / 2 ∧
      wireSum env.toEnvironment xs =
        (r.1.eval env.toEnvironment).val + 2 * wireSum env.toEnvironment r.2)
  | [] => by
      simp only [reduceCol]
      exact completeJudge.pure _ (by simp [wireSum, wireVal_zero])
  | [x] => by
      simp only [reduceCol]
      exact completeJudge.pure _ (by simp [wireSum])
  | [x, y] => by
      simp only [reduceCol]
      exact completeJudge.bind (halfAdder_complete env x y) fun r hr =>
        completeJudge.pure _ (by
          refine ⟨?_, ?_⟩
          · simp
          · simpa only [wireSum_cons, wireSum_nil, Nat.add_zero] using hr)
  | x :: y :: z :: rest => by
      simp only [reduceCol]
      exact completeJudge.bind (fullAdder_complete env x y z) fun r hr =>
        completeJudge.bind (reduceCol_complete env (r.1 :: rest)) fun res hres =>
        completeJudge.pure _ (by
          refine ⟨?_, ?_⟩
          · simp only [List.length_cons]
            rw [hres.1]
            simp only [List.length_cons]
            omega
          · have hr' : (x.eval env.toEnvironment).val + (y.eval env.toEnvironment).val +
                (z.eval env.toEnvironment).val =
                (r.1.eval env.toEnvironment).val + 2 * (r.2.eval env.toEnvironment).val := hr
            have hL : wireSum env.toEnvironment (x :: y :: z :: rest) =
                wireSum env.toEnvironment (r.1 :: rest) + 2 * (r.2.eval env.toEnvironment).val := by
              simp only [wireSum_cons]
              omega
            have hR : wireSum env.toEnvironment (r.2 :: res.2) =
                (r.2.eval env.toEnvironment).val + wireSum env.toEnvironment res.2 :=
              wireSum_cons env.toEnvironment r.2 res.2
            rw [hL, hres.2, hR]
            ring)
termination_by xs => xs.length
decreasing_by all_goals (simp_wf; try omega)

/-- Number of carries entering the next column after `k` columns. -/
def colCarryLen : ℕ → ℕ → ℕ → ℕ
  | 0, _, cl => cl
  | k + 1, i, cl => colCarryLen k (i + 1) ((colCount i + cl) / 2)

/-- Exact cost of `colsRec` for `k` columns starting at `i` with `cl` carries. -/
def colsCost : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, i, cl =>
      colCount i + (colCount i + cl) / 2 + colsCost k (i + 1) ((colCount i + cl) / 2)

/-- Process `k` consecutive columns, returning the output bits and final carries. -/
def colsRec (a b : Word 8) : (k i : ℕ) → List Wire →
    Circuit K ({ outs : List Wire // outs.length = k } × List Wire)
  | 0, _, cs => pure (⟨[], rfl⟩, cs)
  | k + 1, i, cs =>
      makeColBits a b i 8 (le_refl 8) >>= fun bits =>
      reduceCol (bits ++ cs) >>= fun red =>
      colsRec a b k (i + 1) red.2 >>= fun res =>
      pure (⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩, res.2)


theorem colsRec_finalLen (a b : Word 8) :
    ∀ (k i : ℕ) (cs : List Wire) (n : ℕ),
      ((colsRec a b k i cs).output n).2.length = colCarryLen k i cs.length
  | 0, i, cs, n => by simp [colsRec, colCarryLen, Circuit.output, Circuit.pure_def]
  | k + 1, i, cs, n => by
      simp only [colsRec, Circuit.bind_def, Circuit.pure_def]
      let off1 := n + Operations.localLength (makeColBits a b i 8 colsRec._proof_2 n).2
      let bits := (makeColBits a b i 8 colsRec._proof_2 n).1
      let cs' := (reduceCol (bits ++ cs) off1).1.2
      let off2 := off1 + Operations.localLength (reduceCol (bits ++ cs) off1).2
      change (colsRec a b k (i + 1) cs' off2).1.2.length = colCarryLen (k + 1) i cs.length
      rw [colsRec_finalLen a b k (i + 1) cs' off2]
      have hbits : bits.length = colCount i :=
        makeColBits_length a b i n 8 (le_refl 8)
      have hcs' : cs'.length = (colCount i + cs.length) / 2 := by
        have h := reduceCol_carryLen off1 (bits ++ cs)
        rw [show ((reduceCol (bits ++ cs)).output off1).2 = cs' from rfl] at h
        rw [h, List.length_append, hbits]
      rw [hcs']
      rfl


theorem costIs_bind_dep {α β : Type} {f : Circuit K α} {g : α → Circuit K β}
    {K₁ : Count} {K₂ : α → Count} {Kc : Count}
    (hf : CostIs f K₁) (hg : ∀ a, CostIs (g a) (K₂ a))
    (hK : ∀ n, K₂ (f.output n) = Kc) :
    CostIs (f >>= g) (K₁ + Kc) := by
  intro n
  rw [Circuit.bind_operations_eq, operationCount_append, hf n]
  congr 1
  rw [hg (f.output n) (n + f.localLength n), hK n]

theorem elabSpec_bind_dep {α β : Type} {f : Circuit K α} {g : α → Circuit K β}
    {l₁ : ℕ} {l₂ : α → ℕ} {L : ℕ}
    (hf : ElabSpec f l₁) (hg : ∀ a, ElabSpec (g a) (l₂ a))
    (hL : ∀ n, l₂ (f.output n) = L) :
    ElabSpec (f >>= g) (l₁ + L) where
  length_eq n := by
    rw [Circuit.bind_localLength_eq, hf.length_eq n, (hg (f.output n)).length_eq, hL n]
  plain n := by
    rw [Circuit.bind_operations_eq, plainOps_append]
    exact ⟨hf.plain n, (hg (f.output n)).plain _⟩

theorem colsRec_cost (a b : Word 8) :
    ∀ (k i : ℕ) (cs : List Wire),
      CostIs (colsRec a b k i cs) ⟨colsCost k i cs.length, colsCost k i cs.length⟩
  | 0, i, cs => by
      simp only [colsRec, colsCost]
      exact costIs_eq
        (CostIs.pure ((⟨[], rfl⟩ : { outs : List Wire // outs.length = 0 }), cs))
        (by simp [count_zero_eq])
  | k + 1, i, cs => by
      simp only [colsRec, colsCost]
      refine costIs_eq (c₁ := (⟨colCount i, colCount i⟩ : Count) +
        ⟨(colCount i + cs.length) / 2 +
            colsCost k (i + 1) ((colCount i + cs.length) / 2),
          (colCount i + cs.length) / 2 +
            colsCost k (i + 1) ((colCount i + cs.length) / 2)⟩) ?_ ?_
      · let K₂ : List Wire → Count := fun bits =>
          let cl := (bits.length + cs.length) / 2
          ⟨cl + colsCost k (i + 1) cl, cl + colsCost k (i + 1) cl⟩
        refine costIs_bind_dep
          (f := makeColBits a b i 8 (le_refl 8))
          (g := fun bits =>
            reduceCol (bits ++ cs) >>= fun red =>
            colsRec a b k (i + 1) red.2 >>= fun res =>
            pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
              { outs : List Wire // outs.length = k + 1 }), res.2))
          (K₁ := (⟨colCount i, colCount i⟩ : Count))
          (K₂ := K₂)
          (Kc := ⟨(colCount i + cs.length) / 2 +
              colsCost k (i + 1) ((colCount i + cs.length) / 2),
            (colCount i + cs.length) / 2 +
              colsCost k (i + 1) ((colCount i + cs.length) / 2)⟩)
          (makeColBits_cost a b i 8 (le_refl 8)) ?_ ?_
        · intro bits
          dsimp only [K₂]
          refine costIs_bind_dep
            (f := reduceCol (bits ++ cs))
            (g := fun red =>
              colsRec a b k (i + 1) red.2 >>= fun res =>
              pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
                { outs : List Wire // outs.length = k + 1 }), res.2))
            (K₁ := (⟨(bits.length + cs.length) / 2,
              (bits.length + cs.length) / 2⟩ : Count))
            (K₂ := fun red => (⟨colsCost k (i + 1) red.2.length,
              colsCost k (i + 1) red.2.length⟩ : Count))
            (Kc := (⟨colsCost k (i + 1) ((bits.length + cs.length) / 2),
              colsCost k (i + 1) ((bits.length + cs.length) / 2)⟩ : Count))
            (costIs_eq (reduceCol_cost (bits ++ cs)) (by rw [List.length_append])) ?_ ?_
          · intro red
            exact costIs_eq
              (CostIs.bind (colsRec_cost a b k (i + 1) red.2) fun res =>
                CostIs.pure ((⟨red.1 :: res.1.1,
                  by rw [List.length_cons, res.1.2]⟩ :
                  { outs : List Wire // outs.length = k + 1 }), res.2))
              (by simp [count_add_zero])
          · intro n
            rw [reduceCol_carryLen, List.length_append]
        · intro n
          dsimp only [K₂]
          rw [makeColBits_length a b i n 8 (le_refl 8)]
          rfl
      · rw [Count.mk.injEq]
        simp only [Count.add_allocations, Count.add_constraints]
        constructor <;> omega

theorem colsRec_elab (a b : Word 8) :
    ∀ (k i : ℕ) (cs : List Wire),
      ElabSpec (colsRec a b k i cs) (colsCost k i cs.length)
  | 0, i, cs => by
      simp only [colsRec, colsCost]
      exact ElabSpec.eq
        (ElabSpec.pure ((⟨[], rfl⟩ : { outs : List Wire // outs.length = 0 }), cs)) (by simp)
  | k + 1, i, cs => by
      simp only [colsRec, colsCost]
      let l₂ : List Wire → ℕ := fun bits =>
        let cl := (bits.length + cs.length) / 2
        cl + colsCost k (i + 1) cl
      refine ElabSpec.eq
        (l₁ := colCount i + ((colCount i + cs.length) / 2 +
          colsCost k (i + 1) ((colCount i + cs.length) / 2))) ?_ (by omega)
      refine elabSpec_bind_dep
        (f := makeColBits a b i 8 (le_refl 8))
        (g := fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRec a b k (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = k + 1 }), res.2))
        (l₁ := colCount i)
        (l₂ := l₂)
        (L := (colCount i + cs.length) / 2 +
          colsCost k (i + 1) ((colCount i + cs.length) / 2))
        (makeColBits_elab a b i 8 (le_refl 8)) ?_ ?_
      · intro bits
        dsimp only [l₂]
        refine elabSpec_bind_dep
          (f := reduceCol (bits ++ cs))
          (g := fun red =>
            colsRec a b k (i + 1) red.2 >>= fun res =>
            pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
              { outs : List Wire // outs.length = k + 1 }), res.2))
          (l₁ := (bits.length + cs.length) / 2)
          (l₂ := fun red => colsCost k (i + 1) red.2.length)
          (L := colsCost k (i + 1) ((bits.length + cs.length) / 2))
          (ElabSpec.eq (reduceCol_elab (bits ++ cs)) (by rw [List.length_append])) ?_ ?_
        · intro red
          exact ElabSpec.eq
            (ElabSpec.bind (colsRec_elab a b k (i + 1) red.2) fun res =>
              ElabSpec.pure ((⟨red.1 :: res.1.1,
                by rw [List.length_cons, res.1.2]⟩ :
                { outs : List Wire // outs.length = k + 1 }), res.2))
            (by simp)
        · intro n
          rw [reduceCol_carryLen, List.length_append]
      · intro n
        dsimp only [l₂]
        rw [makeColBits_length a b i n 8 (le_refl 8)]
        rfl

theorem colsRec_checked {aff : Prop} (a b : Word 8)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    ∀ (k i : ℕ) (cs : List Wire),
      (aff → ∀ w ∈ cs, Affine w) →
      Checked aff (colsRec a b k i cs)
        (fun out => (∀ w ∈ out.1.1, Affine w) ∧ (∀ w ∈ out.2, Affine w))
  | 0, i, cs, hcs => by
      simp only [colsRec]
      exact Checked.pure ((⟨[], rfl⟩ : { outs : List Wire // outs.length = 0 }), cs)
        fun h => ⟨fun w hw => by simp at hw, hcs h⟩
  | k + 1, i, cs, hcs => by
      simp only [colsRec]
      change Checked aff
        (makeColBits a b i 8 (le_refl 8) >>= fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRec a b k (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = k + 1 }), res.2))
        (fun out => (∀ w ∈ out.1.1, Affine w) ∧ (∀ w ∈ out.2, Affine w))
      refine Checked.bind (makeColBits_checked a b i ha hb 8 (le_refl 8)) fun bits hbits =>
        Checked.bind (reduceCol_checked (bits ++ cs) fun h w hw => by
          simp only [List.mem_append] at hw
          rcases hw with hw | hw
          · exact hbits h w hw
          · exact hcs h w hw) fun red hred =>
        Checked.bind (colsRec_checked a b ha hb k (i + 1) red.2
          (fun h => (hred h).2)) fun res hres =>
        Checked.pure _ fun h => ⟨fun w hw => by
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact (hred h).1
          · exact (hres h).1 w hw, (hres h).2⟩

theorem colsRec_safe (a b : Word 8) {k : ℕ}
    (ha : ReadsW k a) (hb : ReadsW k b) :
    ∀ (cols i : ℕ) (cs : List Wire),
      (∀ w ∈ cs, Reads k w) →
      Safe k (colsRec a b cols i cs)
        (fun k'' out => (∀ w ∈ out.1.1, Reads k'' w) ∧ (∀ w ∈ out.2, Reads k'' w))
  | 0, i, cs, hcs => by
      simp only [colsRec]
      exact Safe.pure ((⟨[], rfl⟩ : { outs : List Wire // outs.length = 0 }), cs)
        fun k'' hk'' => ⟨fun w hw => by simp at hw, fun w hw => (hcs w hw).mono hk''⟩
  | cols + 1, i, cs, hcs => by
      simp only [colsRec]
      change Safe k
        (makeColBits a b i 8 (le_refl 8) >>= fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRec a b cols (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = cols + 1 }), res.2))
        (fun k'' out => (∀ w ∈ out.1.1, Reads k'' w) ∧ (∀ w ∈ out.2, Reads k'' w))
      refine Safe.bind (makeColBits_safe a b i ha hb 8 (le_refl 8)) fun k1 hk1 bits hbits =>
        Safe.bind (reduceCol_safe (bits ++ cs) fun w hw => by
          simp only [List.mem_append] at hw
          rcases hw with hw | hw
          · exact hbits w hw
          · exact (hcs w hw).mono hk1) fun k2 hk2 red hred =>
        Safe.bind (colsRec_safe a b (ha.mono (le_trans hk1 hk2)) (hb.mono (le_trans hk1 hk2))
          cols (i + 1) red.2 fun w hw => (hred.2 w hw)) fun k3 hk3 res hres =>
        Safe.pure _ fun k4 hk4 => ⟨fun w hw => by
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact (hred.1).mono (le_trans hk3 hk4)
          · exact ((hres.1 w hw)).mono hk4, fun w hw => ((hres.2 w hw)).mono hk4⟩

def colWireSum (env : Environment K) (a b : Word 8) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 8,
    if h : j < 8 ∧ j ≤ i ∧ i < j + 8 then
      ((a[j]'h.1).eval env).val * ((b[i - j]'(by omega)).eval env).val
    else 0

def weightedList (env : Environment K) : ℕ → List Wire → ℕ
  | _, [] => 0
  | i, x :: xs => 2 ^ i * (x.eval env).val + weightedList env (i + 1) xs

@[simp] theorem weightedList_nil (env : Environment K) (i : ℕ) :
    weightedList env i [] = 0 := rfl

@[simp] theorem weightedList_cons (env : Environment K) (i : ℕ) (x : Wire) (xs : List Wire) :
    weightedList env i (x :: xs) =
      2 ^ i * (x.eval env).val + weightedList env (i + 1) xs := rfl

def colWeighted (env : Environment K) (a b : Word 8) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => 2 ^ i * colWireSum env a b i + colWeighted env a b k (i + 1)

@[simp] theorem colWeighted_zero (env : Environment K) (a b : Word 8) (i : ℕ) :
    colWeighted env a b 0 i = 0 := rfl

@[simp] theorem colWeighted_succ (env : Environment K) (a b : Word 8) (k i : ℕ) :
    colWeighted env a b (k + 1) i =
      2 ^ i * colWireSum env a b i + colWeighted env a b k (i + 1) := rfl

theorem colsRec_sound (env : Environment K) (a b : Word 8) :
    ∀ (k i : ℕ) (cs : List Wire),
      soundJudge env (colsRec a b k i cs) (fun out =>
        out.2.length = colCarryLen k i cs.length ∧
        2 ^ i * wireSum env cs + colWeighted env a b k i =
          weightedList env i out.1.1 + 2 ^ (i + k) * wireSum env out.2)
  | 0, i, cs => by
      simp only [colsRec]
      exact soundJudge.pure _ (by
        constructor
        · rfl
        · simp [weightedList, colWeighted, wireSum])
  | k + 1, i, cs => by
      simp only [colsRec]
      change soundJudge env
        (makeColBits a b i 8 (le_refl 8) >>= fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRec a b k (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = k + 1 }), res.2))
        (fun out =>
          out.2.length = colCarryLen (k + 1) i cs.length ∧
          2 ^ i * wireSum env cs + colWeighted env a b (k + 1) i =
            weightedList env i out.1.1 + 2 ^ (i + (k + 1)) * wireSum env out.2)
      refine soundJudge.bind (makeColBits_sound env a b i 8 (le_refl 8)) fun bits hbits =>
        soundJudge.bind (reduceCol_sound env (bits ++ cs)) fun red hred =>
        soundJudge.bind (colsRec_sound env a b k (i + 1) red.2) fun res hres =>
        soundJudge.pure _ (by
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [hres.1, hred.1, List.length_append, hbits.1]
            rfl
          · have hbits' : wireSum env bits = colWireSum env a b i := hbits.2
            have hred' : wireSum env (bits ++ cs) =
                (red.1.eval env).val + 2 * wireSum env red.2 := hred.2
            have hres' : 2 ^ (i + 1) * wireSum env red.2 +
                colWeighted env a b k (i + 1) =
                weightedList env (i + 1) res.1.1 +
                  2 ^ (i + 1 + k) * wireSum env res.2 := hres.2
            rw [weightedList_cons, colWeighted_succ]
            have hL : 2 ^ i * wireSum env cs +
                (2 ^ i * colWireSum env a b i + colWeighted env a b k (i + 1)) =
                2 ^ i * wireSum env (bits ++ cs) +
                  colWeighted env a b k (i + 1) := by
              rw [wireSum_append, hbits']
              ring
            rw [hL, hred']
            rw [show 2 ^ i * ((red.1.eval env).val + 2 * wireSum env red.2) =
                2 ^ i * (red.1.eval env).val + 2 ^ (i + 1) * wireSum env red.2 by
              rw [pow_succ]; ring]
            rw [Nat.add_assoc]
            rw [show i + 1 + k = i + (k + 1) by omega] at hres'
            rw [hres']
            ring)

theorem colsRec_complete (env : ProverEnvironment K) (a b : Word 8) :
    ∀ (k i : ℕ) (cs : List Wire),
      completeJudge env (colsRec a b k i cs) (fun out =>
        out.2.length = colCarryLen k i cs.length ∧
        2 ^ i * wireSum env.toEnvironment cs + colWeighted env.toEnvironment a b k i =
          weightedList env.toEnvironment i out.1.1 + 2 ^ (i + k) * wireSum env.toEnvironment out.2)
  | 0, i, cs => by
      simp only [colsRec]
      exact completeJudge.pure _ (by
        constructor
        · rfl
        · simp [weightedList, colWeighted, wireSum])
  | k + 1, i, cs => by
      simp only [colsRec]
      change completeJudge env
        (makeColBits a b i 8 (le_refl 8) >>= fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRec a b k (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = k + 1 }), res.2))
        (fun out =>
          out.2.length = colCarryLen (k + 1) i cs.length ∧
          2 ^ i * wireSum env.toEnvironment cs + colWeighted env.toEnvironment a b (k + 1) i =
            weightedList env.toEnvironment i out.1.1 +
              2 ^ (i + (k + 1)) * wireSum env.toEnvironment out.2)
      refine completeJudge.bind (makeColBits_complete env a b i 8 (le_refl 8)) fun bits hbits =>
        completeJudge.bind (reduceCol_complete env (bits ++ cs)) fun red hred =>
        completeJudge.bind (colsRec_complete env a b k (i + 1) red.2) fun res hres =>
        completeJudge.pure _ (by
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [hres.1, hred.1, List.length_append, hbits.1]
            rfl
          · have hbits' : wireSum env.toEnvironment bits = colWireSum env.toEnvironment a b i := hbits.2
            have hred' : wireSum env.toEnvironment (bits ++ cs) =
                (red.1.eval env.toEnvironment).val + 2 * wireSum env.toEnvironment red.2 := hred.2
            have hres' : 2 ^ (i + 1) * wireSum env.toEnvironment red.2 +
                colWeighted env.toEnvironment a b k (i + 1) =
                weightedList env.toEnvironment (i + 1) res.1.1 +
                  2 ^ (i + 1 + k) * wireSum env.toEnvironment res.2 := hres.2
            rw [weightedList_cons, colWeighted_succ]
            have hL : 2 ^ i * wireSum env.toEnvironment cs +
                (2 ^ i * colWireSum env.toEnvironment a b i +
                  colWeighted env.toEnvironment a b k (i + 1)) =
                2 ^ i * wireSum env.toEnvironment (bits ++ cs) +
                  colWeighted env.toEnvironment a b k (i + 1) := by
              rw [wireSum_append, hbits']
              ring
            rw [hL, hred']
            rw [show 2 ^ i * ((red.1.eval env.toEnvironment).val +
                2 * wireSum env.toEnvironment red.2) =
                2 ^ i * (red.1.eval env.toEnvironment).val +
                  2 ^ (i + 1) * wireSum env.toEnvironment red.2 by
              rw [pow_succ]; ring]
            rw [Nat.add_assoc]
            rw [show i + 1 + k = i + (k + 1) by omega] at hres'
            rw [hres']
            ring)

theorem affine_listToWord {aff : Prop} {n : ℕ} (xs : List Wire) (h : xs.length = n)
    (hxs : aff → ∀ w ∈ xs, Affine w) : aff → GF2Core.AffineW (listToWord xs h) := by
  intro hh i hi
  simp only [listToWord]
  rw [Vector.getElem_ofFn]
  exact hxs hh _ (List.get_mem _ _)

theorem reads_listToWord {k n : ℕ} (xs : List Wire) (h : xs.length = n)
    (hxs : ∀ w ∈ xs, Reads k w) : ReadsW k (listToWord xs h) := by
  intro i hi
  simp only [listToWord]
  rw [Vector.getElem_ofFn]
  exact hxs _ (List.get_mem _ _)

theorem weightedList_eq_sum (env : Environment K) (i : ℕ) (xs : List Wire) :
    weightedList env i xs =
      ∑ j ∈ Finset.range xs.length,
        2 ^ (i + j) *
          (if hj : j < xs.length then ((xs.get ⟨j, hj⟩).eval env).val else 0) := by
  induction xs generalizing i with
  | nil => simp [weightedList]
  | cons x xs ih =>
      rw [weightedList_cons, ih (i + 1)]
      simp only [List.length_cons]
      rw [Finset.sum_range_succ']
      have hT0 : 2 ^ (i + 0) *
          (if h : 0 < xs.length + 1 then
            (((x :: xs).get ⟨0, h⟩).eval env).val else 0) =
          2 ^ i * (x.eval env).val := by
        simp [List.get_eq_getElem]
      rw [hT0]
      rw [show (∑ j ∈ Finset.range xs.length,
            2 ^ (i + 1 + j) *
              (if hj : j < xs.length then ((xs.get ⟨j, hj⟩).eval env).val else 0)) =
          (∑ k ∈ Finset.range xs.length,
            2 ^ (i + (k + 1)) *
              (if h : k + 1 < xs.length + 1 then
                (((x :: xs).get ⟨k + 1, h⟩).eval env).val else 0)) by
        apply Finset.sum_congr rfl
        intro j hj
        have hjlt : j < xs.length := Finset.mem_range.mp hj
        have hlt : j + 1 < xs.length + 1 := by omega
        simp only [hjlt, hlt, dif_pos]
        rw [show i + 1 + j = i + (j + 1) by omega]
        simp [List.get_eq_getElem]]
      exact Nat.add_comm _ _

theorem weightedList_eq_wordVal (env : Environment K) (xs : List Wire) :
    weightedList env 0 xs = wordVal env (listToWord xs rfl) := by
  rw [weightedList_eq_sum, wordVal_listToWord]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < xs.length := Finset.mem_range.mp hj
  simp only [hjn, dif_pos, Nat.zero_add]
  ring

theorem colWeighted_eq_sum (env : Environment K) (a b : Word 8) (k i : ℕ) :
    colWeighted env a b k i =
      ∑ j ∈ Finset.range k, 2 ^ (i + j) * colWireSum env a b (i + j) := by
  induction k generalizing i with
  | zero => simp [colWeighted]
  | succ k ih =>
      rw [colWeighted_succ, ih (i + 1)]
      have hsum : (∑ j ∈ Finset.range k,
          2 ^ (i + 1 + j) * colWireSum env a b (i + 1 + j)) =
          (∑ j ∈ Finset.range k,
            2 ^ (i + (j + 1)) * colWireSum env a b (i + (j + 1))) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [show i + 1 + j = i + (j + 1) by omega]
      rw [hsum]
      rw [show (∑ j ∈ Finset.range (k + 1),
          2 ^ (i + j) * colWireSum env a b (i + j)) =
          (∑ j ∈ Finset.range k,
            2 ^ (i + (j + 1)) * colWireSum env a b (i + (j + 1))) +
          2 ^ (i + 0) * colWireSum env a b (i + 0) from
          Finset.sum_range_succ' (fun j =>
            2 ^ (i + j) * colWireSum env a b (i + j)) k]
      simp only [Nat.add_zero]
      rw [Nat.add_comm]

private theorem conv_identity (A B : ℕ → ℕ) :
    (∑ i ∈ Finset.range 16, 2 ^ i * (∑ r ∈ Finset.range 8,
      if r ≤ i ∧ i < r + 8 then A r * B (i - r) else 0))
    = (∑ r ∈ Finset.range 8, A r * 2 ^ r) * (∑ s ∈ Finset.range 8, B s * 2 ^ s) := by
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp
  ring_nf

theorem colWeighted_eq_mul (env : Environment K) (a b : Word 8) :
    colWeighted env a b 16 0 = wordVal env a * wordVal env b := by
  rw [colWeighted_eq_sum]
  simp only [Nat.add_zero, Nat.zero_add]
  have hcol : ∀ i,
      colWireSum env a b i =
        ∑ r ∈ Finset.range 8,
          if r ≤ i ∧ i < r + 8 then bitVal env a r * bitVal env b (i - r) else 0 := by
    intro i
    apply Finset.sum_congr rfl
    intro r hr
    have hr8 : r < 8 := Finset.mem_range.mp hr
    by_cases h : r ≤ i ∧ i < r + 8
    · have hlt : i - r < 8 := by omega
      have hcond : r < 8 ∧ r ≤ i ∧ i < r + 8 := ⟨hr8, h⟩
      simp only [colWireSum, hcond, dif_pos, bitVal, hr8, hlt, h, true_and]
      simp
    · have hcond : ¬ (r < 8 ∧ r ≤ i ∧ i < r + 8) := by
        rintro ⟨_, h1, h2⟩; exact h ⟨h1, h2⟩
      simp only [colWireSum, hcond, dif_neg, bitVal, hr8, h, false_and, ↓reduceIte]
      simp [bitVal, hr8]
  simp only [hcol]
  rw [show (∑ i ∈ Finset.range 16, 2 ^ i * ∑ r ∈ Finset.range 8,
      if r ≤ i ∧ i < r + 8 then bitVal env a r * bitVal env b (i - r) else 0)
      = _ from conv_identity (bitVal env a) (bitVal env b)]
  rw [wordVal_eq_sum_range env a, wordVal_eq_sum_range env b]


theorem wordVal_listToWord_eq (env : Environment K) {n : ℕ} (xs : List Wire)
    (h : xs.length = n) :
    wordVal env (listToWord xs h) = weightedList env 0 xs := by
  rw [weightedList_eq_sum, wordVal_listToWord]
  subst h
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < xs.length := Finset.mem_range.mp hj
  simp only [hjn, dif_pos, Nat.zero_add]
  ring

def schoolMul8Cost : ℕ := colsCost 16 0 0

theorem schoolMul8Cost_eq : schoolMul8Cost = 120 := by decide

def schoolMul8 (a b : Word 8) : Circuit K (Word 16) := do
  let res ← colsRec a b 16 0 []
  pure (listToWord res.1.1 res.1.2)

theorem schoolMul8_cost (a b : Word 8) :
    CostIs (schoolMul8 a b) ⟨schoolMul8Cost, schoolMul8Cost⟩ := by
  simp only [schoolMul8]
  change CostIs (colsRec a b 16 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  refine costIs_eq (c₁ := (⟨colsCost 16 0 ([] : List Wire).length,
      colsCost 16 0 ([] : List Wire).length⟩ : Count) + Count.zero) ?_ ?_
  · exact CostIs.bind (colsRec_cost a b 16 0 []) fun res =>
      CostIs.pure (listToWord res.1.1 res.1.2)
  · simp [schoolMul8Cost, count_add_zero]

theorem schoolMul8_elab (a b : Word 8) :
    ElabSpec (schoolMul8 a b) schoolMul8Cost := by
  simp only [schoolMul8]
  change ElabSpec (colsRec a b 16 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  exact ElabSpec.eq
    (ElabSpec.bind (colsRec_elab a b 16 0 []) fun res =>
      ElabSpec.pure (listToWord res.1.1 res.1.2))
    (by simp [schoolMul8Cost])

theorem schoolMul8_checked {aff : Prop} (a b : Word 8)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (schoolMul8 a b) GF2Core.AffineW := by
  simp only [schoolMul8]
  change Checked aff (colsRec a b 16 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) GF2Core.AffineW
  refine Checked.bind (colsRec_checked a b ha hb 16 0 []
    (fun _ => fun _ hw => by simp at hw)) fun res hres =>
    Checked.pure _ fun h => affine_listToWord res.1.1 res.1.2 (fun hh => (hres hh).1) h

theorem schoolMul8_safe {k : ℕ} (a b : Word 8) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (schoolMul8 a b) (fun k' out => ReadsW k' out) := by
  simp only [schoolMul8]
  change Safe k (colsRec a b 16 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  refine Safe.bind (colsRec_safe a b ha hb 16 0 []
    (fun _ hw => by simp at hw)) fun k1 hk1 res hres =>
    Safe.pure _ fun k2 hk2 =>
      reads_listToWord res.1.1 res.1.2 (fun w hw => (hres.1 w hw).mono hk2)

theorem schoolMul8_sound (env : Environment K) (a b : Word 8) :
    soundJudge env (schoolMul8 a b) (fun out =>
      wordVal env out = wordVal env a * wordVal env b) := by
  simp only [schoolMul8]
  change soundJudge env (colsRec a b 16 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  refine soundJudge.bind (colsRec_sound env a b 16 0 []) fun res hres =>
    soundJudge.pure _ (by
      have hlen0 : colCarryLen 16 0 ([] : List Wire).length = 0 := by decide
      have hfinal : res.2 = [] := by
        cases h : res.2 with
        | nil => rfl
        | cons x xs =>
            have hlen := hres.1
            rw [h, hlen0] at hlen
            simp at hlen
      have hv := hres.2
      rw [hfinal, wireSum_nil, Nat.mul_zero, Nat.add_zero] at hv
      simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hv
      rw [wordVal_listToWord_eq, ← hv, colWeighted_eq_mul])

theorem schoolMul8_complete (env : ProverEnvironment K) (a b : Word 8) :
    completeJudge env (schoolMul8 a b) (fun out =>
      wordVal env.toEnvironment out = wordVal env.toEnvironment a * wordVal env.toEnvironment b) := by
  simp only [schoolMul8]
  change completeJudge env (colsRec a b 16 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  refine completeJudge.bind (colsRec_complete env a b 16 0 []) fun res hres =>
    completeJudge.pure _ (by
      have hlen0 : colCarryLen 16 0 ([] : List Wire).length = 0 := by decide
      have hfinal : res.2 = [] := by
        cases h : res.2 with
        | nil => rfl
        | cons x xs =>
            have hlen := hres.1
            rw [h, hlen0] at hlen
            simp at hlen
      have hv := hres.2
      rw [hfinal, wireSum_nil, Nat.mul_zero, Nat.add_zero] at hv
      simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hv
      rw [wordVal_listToWord_eq, ← hv, colWeighted_eq_mul])


end OptKaratsuba8
