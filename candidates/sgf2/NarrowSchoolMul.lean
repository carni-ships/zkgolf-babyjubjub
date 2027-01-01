import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SchoolMul8

/-!
# Zero-aware narrow column-greedy schoolbook leaf

`schoolMulNarrow m n` multiplies an `m`-bit word by an `n`-bit word using only
the `m * n` partial products that can be nonzero.  It is the zero-aware
generalization of `schoolMul8`, reusing `reduceCol` and its proofs.  For the
sparse rightmost leaves of the paired Karatsuba tree it costs 88 for `8x6`
and 30 for `3x6`, versus 103 and 48 for the shift-add leaves.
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

/-- Partial products of column `i` for an `m`-bit by `n`-bit product. -/
def makeColBitsN (m n : ℕ) (a : Word m) (b : Word n) (i : ℕ) :
    (r : ℕ) → r ≤ m → Circuit K (List Wire)
  | 0, _ => pure []
  | r + 1, hr => do
      let rest ← makeColBitsN m n a b i r (by omega)
      if h : r ≤ i ∧ i < r + n then do
        let bit ← andGate a[r] (b[i - r]'(by omega))
        pure (bit :: rest)
      else
        pure rest

/-- Cost of generating the partial-product wires of column `i`. -/
def makeColBitsNCost (n i : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => makeColBitsNCost n i r + (if r ≤ i ∧ i < r + n then 1 else 0)

def colCountN (m n : ℕ) (i : ℕ) : ℕ := makeColBitsNCost n i m

theorem makeColBitsN_length (m n : ℕ) (a : Word m) (b : Word n) (i : ℕ) :
    ∀ (q : ℕ) (r : ℕ) (hr : r ≤ m),
      ((makeColBitsN m n a b i r hr).output q).length = makeColBitsNCost n i r
  | q, 0, _ => by simp [makeColBitsN, makeColBitsNCost, Circuit.output, Circuit.pure_def]
  | q, r + 1, hr => by
      unfold makeColBitsN
      simp only [Circuit.bind_def]
      by_cases h : r ≤ i ∧ i < r + n
      · simp only [dif_pos h]
        change ((andGate a[r] (b[i - r]'(by omega)) q).1 ::
          ((makeColBitsN m n a b i r (by omega)).output _)).length = _
        simp only [List.length_cons]
        rw [makeColBitsN_length m n a b i _ r (by omega)]
        simp only [makeColBitsNCost]
        rw [if_pos h]
      · simp only [dif_neg h]
        change ((makeColBitsN m n a b i r (by omega)).output _).length = _
        rw [makeColBitsN_length m n a b i _ r (by omega)]
        simp only [makeColBitsNCost]
        rw [if_neg h, Nat.add_zero]

theorem makeColBitsN_cost (m n : ℕ) (a : Word m) (b : Word n) (i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ m),
      CostIs (makeColBitsN m n a b i r hr)
        ⟨makeColBitsNCost n i r, makeColBitsNCost n i r⟩
  | 0, _ => CostIs.pure _
  | r + 1, hr => by
      unfold makeColBitsN
      by_cases h : r ≤ i ∧ i < r + n
      · simp only [dif_pos h]
        exact costIs_eq
          (CostIs.bind (makeColBitsN_cost m n a b i r (by omega)) fun _ =>
            CostIs.bind (andGate_cost a[r] (b[i - r]'(by omega))) fun _ => CostIs.pure _)
          (by simp [makeColBitsNCost, h, count_add_mk, count_add_zero, Nat.add_assoc])
      · simp only [dif_neg h]
        exact costIs_eq
          (CostIs.bind (makeColBitsN_cost m n a b i r (by omega)) fun _ => CostIs.pure _)
          (by simp [makeColBitsNCost, h, Nat.add_zero, count_add_zero])

theorem makeColBitsN_elab (m n : ℕ) (a : Word m) (b : Word n) (i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ m),
      ElabSpec (makeColBitsN m n a b i r hr) (makeColBitsNCost n i r)
  | 0, _ => ElabSpec.pure _
  | r + 1, hr => by
      unfold makeColBitsN
      by_cases h : r ≤ i ∧ i < r + n
      · simp only [dif_pos h]
        exact ElabSpec.eq
          (ElabSpec.bind (makeColBitsN_elab m n a b i r (by omega)) fun _ =>
            ElabSpec.bind (andGate_elab a[r] (b[i - r]'(by omega))) fun _ => ElabSpec.pure _)
          (by simp [makeColBitsNCost, h, Nat.add_zero, count_add_zero])
      · simp only [dif_neg h]
        exact ElabSpec.eq
          (ElabSpec.bind (makeColBitsN_elab m n a b i r (by omega)) fun _ => ElabSpec.pure _)
          (by simp [makeColBitsNCost, h, Nat.add_zero, count_add_zero])

theorem makeColBitsN_checked {aff : Prop} (m n : ℕ) (a : Word m) (b : Word n) (i : ℕ)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    ∀ (r : ℕ) (hr : r ≤ m),
      Checked aff (makeColBitsN m n a b i r hr) (fun out => ∀ w ∈ out, Affine w)
  | 0, _ => Checked.pure _ fun _ w hw => by simp at hw
  | r + 1, hr => by
      unfold makeColBitsN
      by_cases h : r ≤ i ∧ i < r + n
      · simp only [dif_pos h]
        exact Checked.bind (makeColBitsN_checked m n a b i ha hb r (by omega)) fun rest hrest =>
          Checked.bind (andGate_checked a[r] (b[i - r]'(by omega))
            (fun hh => ha hh r (by omega)) (fun hh => hb hh (i - r) (by omega))) fun bit hbit =>
          Checked.pure _ fun hh w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact hbit hh
            · exact hrest hh w hw
      · simp only [dif_neg h]
        exact Checked.bind (makeColBitsN_checked m n a b i ha hb r (by omega)) fun rest hrest =>
          Checked.pure _ fun hh w hw => hrest hh w hw

theorem makeColBitsN_safe {k : ℕ} (m n : ℕ) (a : Word m) (b : Word n) (i : ℕ)
    (ha : ReadsW k a) (hb : ReadsW k b) :
    ∀ (r : ℕ) (hr : r ≤ m),
      Safe k (makeColBitsN m n a b i r hr) (fun k' out => ∀ w ∈ out, Reads k' w)
  | 0, _ => Safe.pure _ fun _ _ w hw => by simp at hw
  | r + 1, hr => by
      unfold makeColBitsN
      by_cases h : r ≤ i ∧ i < r + n
      · simp only [dif_pos h]
        exact Safe.bind (makeColBitsN_safe m n a b i ha hb r (by omega)) fun k1 hk1 rest hrest =>
          Safe.bind (andGate_safe a[r] (b[i - r]'(by omega))
            ((ha r (by omega)).mono hk1) ((hb (i - r) (by omega)).mono hk1)) fun _ hk2 bit hbit =>
          Safe.pure _ fun _ hk3 w hw => by
            simp only [List.mem_cons] at hw
            rcases hw with rfl | hw
            · exact hbit.mono hk3
            · exact (hrest w hw).mono (le_trans hk2 hk3)
      · simp only [dif_neg h]
        exact Safe.bind (makeColBitsN_safe m n a b i ha hb r (by omega)) fun _ hk1 rest hrest =>
          Safe.pure _ fun _ hk2 w hw => (hrest w hw).mono hk2

private theorem sum_colbits_step (n i r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), if j ≤ i ∧ i < j + n then 1 else 0) =
      (∑ j ∈ Finset.range r, if j ≤ i ∧ i < j + n then 1 else 0) +
        (if r ≤ i ∧ i < r + n then 1 else 0) := by
  rw [Finset.sum_range_succ]

theorem makeColBitsN_sound (env : Environment K) (m n : ℕ) (a : Word m) (b : Word n) (i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ m),
      soundJudge env (makeColBitsN m n a b i r hr) (fun out =>
        out.length = makeColBitsNCost n i r ∧
        wireSum env out =
          ∑ j ∈ Finset.range r,
            if h : j < m ∧ j ≤ i ∧ i < j + n then
              ((a[j]'h.1).eval env).val * ((b[i - j]'(by omega)).eval env).val
            else 0)
  | 0, _ => soundJudge.pure _ (by simp [makeColBitsNCost, wireSum])
  | r + 1, hr => by
      unfold makeColBitsN
      by_cases h : r ≤ i ∧ i < r + n
      · simp only [dif_pos h]
        exact soundJudge.bind (makeColBitsN_sound env m n a b i r (by omega)) fun rest hrest =>
          soundJudge.bind (andGate_sound env a[r] (b[i - r]'(by omega))) fun bit hbit =>
          soundJudge.pure _ (by
            have hcond : r < m ∧ r ≤ i ∧ i < r + n := ⟨by omega, h.1, h.2⟩
            refine ⟨?_, ?_⟩
            · simp only [List.length_cons]
              rw [hrest.1]
              simp only [makeColBitsNCost]
              rw [if_pos h]
            · rw [wireSum, Finset.sum_range_succ, hrest.2, dif_pos hcond]
              simp only [hbit, f2_and_val]
              ring)
      · simp only [dif_neg h]
        exact soundJudge.bind (makeColBitsN_sound env m n a b i r (by omega)) fun rest hrest =>
          soundJudge.pure _ (by
            have hcond : ¬ (r < m ∧ r ≤ i ∧ i < r + n) := by
              rintro ⟨_, h1, h2⟩; exact h ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · rw [hrest.1]
              simp only [makeColBitsNCost]
              rw [if_neg h, Nat.add_zero]
            · rw [Finset.sum_range_succ, dif_neg hcond, Nat.add_zero]
              exact hrest.2)

theorem makeColBitsN_complete (env : ProverEnvironment K) (m n : ℕ) (a : Word m) (b : Word n)
    (i : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ m),
      completeJudge env (makeColBitsN m n a b i r hr) (fun out =>
        out.length = makeColBitsNCost n i r ∧
        wireSum env.toEnvironment out =
          ∑ j ∈ Finset.range r,
            if h : j < m ∧ j ≤ i ∧ i < j + n then
              ((a[j]'h.1).eval env.toEnvironment).val *
                ((b[i - j]'(by omega)).eval env.toEnvironment).val
            else 0)
  | 0, _ => completeJudge.pure _ (by simp [makeColBitsNCost, wireSum])
  | r + 1, hr => by
      unfold makeColBitsN
      by_cases h : r ≤ i ∧ i < r + n
      · simp only [dif_pos h]
        exact completeJudge.bind (makeColBitsN_complete env m n a b i r (by omega)) fun rest hrest =>
          completeJudge.bind (andGate_complete env a[r] (b[i - r]'(by omega))) fun bit hbit =>
          completeJudge.pure _ (by
            have hcond : r < m ∧ r ≤ i ∧ i < r + n := ⟨by omega, h.1, h.2⟩
            refine ⟨?_, ?_⟩
            · simp only [List.length_cons]
              rw [hrest.1]
              simp only [makeColBitsNCost]
              rw [if_pos h]
            · rw [wireSum, Finset.sum_range_succ, hrest.2, dif_pos hcond]
              simp only [hbit, f2_and_val]
              ring)
      · simp only [dif_neg h]
        exact completeJudge.bind (makeColBitsN_complete env m n a b i r (by omega)) fun rest hrest =>
          completeJudge.pure _ (by
            have hcond : ¬ (r < m ∧ r ≤ i ∧ i < r + n) := by
              rintro ⟨_, h1, h2⟩; exact h ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · rw [hrest.1]
              simp only [makeColBitsNCost]
              rw [if_neg h, Nat.add_zero]
            · rw [Finset.sum_range_succ, dif_neg hcond, Nat.add_zero]
              exact hrest.2)

def colCarryLenN (m n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, cl => cl
  | k + 1, i, cl => colCarryLenN m n k (i + 1) ((colCountN m n i + cl) / 2)

/-- Exact cost of `colsRecN` for `k` columns starting at `i` with `cl` carries. -/
def colsCostN (m n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, i, cl =>
      colCountN m n i + (colCountN m n i + cl) / 2 +
        colsCostN m n k (i + 1) ((colCountN m n i + cl) / 2)

/-- Process `k` consecutive columns, returning the output bits and final carries. -/
def colsRecN (m n : ℕ) (a : Word m) (b : Word n) : (k i : ℕ) → List Wire →
    Circuit K ({ outs : List Wire // outs.length = k } × List Wire)
  | 0, _, cs => pure (⟨[], rfl⟩, cs)
  | k + 1, i, cs =>
      makeColBitsN m n a b i m (le_refl m) >>= fun bits =>
      reduceCol (bits ++ cs) >>= fun red =>
      colsRecN m n a b k (i + 1) red.2 >>= fun res =>
      pure (⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩, res.2)

theorem colsRecN_finalLen (m n : ℕ) (a : Word m) (b : Word n) :
    ∀ (k i : ℕ) (cs : List Wire) (q : ℕ),
      ((colsRecN m n a b k i cs).output q).2.length = colCarryLenN m n k i cs.length
  | 0, i, cs, q => by simp [colsRecN, colCarryLenN, Circuit.output, Circuit.pure_def]
  | k + 1, i, cs, q => by
      simp only [colsRecN, Circuit.bind_def, Circuit.pure_def]
      let off1 := q + Operations.localLength (makeColBitsN m n a b i m (le_refl m) q).2
      let bits := (makeColBitsN m n a b i m (le_refl m) q).1
      let cs' := (reduceCol (bits ++ cs) off1).1.2
      let off2 := off1 + Operations.localLength (reduceCol (bits ++ cs) off1).2
      change (colsRecN m n a b k (i + 1) cs' off2).1.2.length =
        colCarryLenN m n (k + 1) i cs.length
      rw [colsRecN_finalLen m n a b k (i + 1) cs' off2]
      have hbits : bits.length = colCountN m n i :=
        makeColBitsN_length m n a b i q m (le_refl m)
      have hcs' : cs'.length = (colCountN m n i + cs.length) / 2 := by
        have h := reduceCol_carryLen off1 (bits ++ cs)
        rw [show ((reduceCol (bits ++ cs)).output off1).2 = cs' from rfl] at h
        rw [h, List.length_append, hbits]
      rw [hcs']
      rfl

theorem colsRecN_cost (m n : ℕ) (a : Word m) (b : Word n) :
    ∀ (k i : ℕ) (cs : List Wire),
      CostIs (colsRecN m n a b k i cs)
        ⟨colsCostN m n k i cs.length, colsCostN m n k i cs.length⟩
  | 0, i, cs => by
      simp only [colsRecN, colsCostN]
      exact costIs_eq
        (CostIs.pure ((⟨[], rfl⟩ : { outs : List Wire // outs.length = 0 }), cs))
        (by simp [count_zero_eq])
  | k + 1, i, cs => by
      simp only [colsRecN, colsCostN]
      refine costIs_eq (c₁ := (⟨colCountN m n i, colCountN m n i⟩ : Count) +
        ⟨(colCountN m n i + cs.length) / 2 +
            colsCostN m n k (i + 1) ((colCountN m n i + cs.length) / 2),
          (colCountN m n i + cs.length) / 2 +
            colsCostN m n k (i + 1) ((colCountN m n i + cs.length) / 2)⟩) ?_ ?_
      · let K₂ : List Wire → Count := fun bits =>
          let cl := (bits.length + cs.length) / 2
          ⟨cl + colsCostN m n k (i + 1) cl, cl + colsCostN m n k (i + 1) cl⟩
        refine costIs_bind_dep
          (f := makeColBitsN m n a b i m (le_refl m))
          (g := fun bits =>
            reduceCol (bits ++ cs) >>= fun red =>
            colsRecN m n a b k (i + 1) red.2 >>= fun res =>
            pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
              { outs : List Wire // outs.length = k + 1 }), res.2))
          (K₁ := (⟨colCountN m n i, colCountN m n i⟩ : Count))
          (K₂ := K₂)
          (Kc := ⟨(colCountN m n i + cs.length) / 2 +
              colsCostN m n k (i + 1) ((colCountN m n i + cs.length) / 2),
            (colCountN m n i + cs.length) / 2 +
              colsCostN m n k (i + 1) ((colCountN m n i + cs.length) / 2)⟩)
          (makeColBitsN_cost m n a b i m (le_refl m)) ?_ ?_
        · intro bits
          dsimp only [K₂]
          refine costIs_bind_dep
            (f := reduceCol (bits ++ cs))
            (g := fun red =>
              colsRecN m n a b k (i + 1) red.2 >>= fun res =>
              pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
                { outs : List Wire // outs.length = k + 1 }), res.2))
            (K₁ := (⟨(bits.length + cs.length) / 2,
              (bits.length + cs.length) / 2⟩ : Count))
            (K₂ := fun red => (⟨colsCostN m n k (i + 1) red.2.length,
              colsCostN m n k (i + 1) red.2.length⟩ : Count))
            (Kc := (⟨colsCostN m n k (i + 1) ((bits.length + cs.length) / 2),
              colsCostN m n k (i + 1) ((bits.length + cs.length) / 2)⟩ : Count))
            (costIs_eq (reduceCol_cost (bits ++ cs)) (by rw [List.length_append])) ?_ ?_
          · intro red
            exact costIs_eq
              (CostIs.bind (colsRecN_cost m n a b k (i + 1) red.2) fun res =>
                CostIs.pure ((⟨red.1 :: res.1.1,
                  by rw [List.length_cons, res.1.2]⟩ :
                  { outs : List Wire // outs.length = k + 1 }), res.2))
              (by simp [count_add_zero])
          · intro q
            rw [reduceCol_carryLen, List.length_append]
        · intro q
          dsimp only [K₂]
          rw [makeColBitsN_length m n a b i q m (le_refl m)]
          rfl
      · rw [Count.mk.injEq]
        simp only [Count.add_allocations, Count.add_constraints]
        constructor <;> omega

theorem colsRecN_elab (m n : ℕ) (a : Word m) (b : Word n) :
    ∀ (k i : ℕ) (cs : List Wire),
      ElabSpec (colsRecN m n a b k i cs) (colsCostN m n k i cs.length)
  | 0, i, cs => by
      simp only [colsRecN, colsCostN]
      exact ElabSpec.eq
        (ElabSpec.pure ((⟨[], rfl⟩ : { outs : List Wire // outs.length = 0 }), cs)) (by simp)
  | k + 1, i, cs => by
      simp only [colsRecN, colsCostN]
      let l₂ : List Wire → ℕ := fun bits =>
        let cl := (bits.length + cs.length) / 2
        cl + colsCostN m n k (i + 1) cl
      refine ElabSpec.eq
        (l₁ := colCountN m n i + ((colCountN m n i + cs.length) / 2 +
          colsCostN m n k (i + 1) ((colCountN m n i + cs.length) / 2))) ?_ (by omega)
      refine elabSpec_bind_dep
        (f := makeColBitsN m n a b i m (le_refl m))
        (g := fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRecN m n a b k (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = k + 1 }), res.2))
        (l₁ := colCountN m n i)
        (l₂ := l₂)
        (L := (colCountN m n i + cs.length) / 2 +
          colsCostN m n k (i + 1) ((colCountN m n i + cs.length) / 2))
        (makeColBitsN_elab m n a b i m (le_refl m)) ?_ ?_
      · intro bits
        dsimp only [l₂]
        refine elabSpec_bind_dep
          (f := reduceCol (bits ++ cs))
          (g := fun red =>
            colsRecN m n a b k (i + 1) red.2 >>= fun res =>
            pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
              { outs : List Wire // outs.length = k + 1 }), res.2))
          (l₁ := (bits.length + cs.length) / 2)
          (l₂ := fun red => colsCostN m n k (i + 1) red.2.length)
          (L := colsCostN m n k (i + 1) ((bits.length + cs.length) / 2))
          (ElabSpec.eq (reduceCol_elab (bits ++ cs)) (by rw [List.length_append])) ?_ ?_
        · intro red
          exact ElabSpec.eq
            (ElabSpec.bind (colsRecN_elab m n a b k (i + 1) red.2) fun res =>
              ElabSpec.pure ((⟨red.1 :: res.1.1,
                by rw [List.length_cons, res.1.2]⟩ :
                { outs : List Wire // outs.length = k + 1 }), res.2))
            (by simp)
        · intro q
          rw [reduceCol_carryLen, List.length_append]
      · intro q
        dsimp only [l₂]
        rw [makeColBitsN_length m n a b i q m (le_refl m)]
        rfl

theorem colsRecN_checked {aff : Prop} (m n : ℕ) (a : Word m) (b : Word n)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    ∀ (k i : ℕ) (cs : List Wire),
      (aff → ∀ w ∈ cs, Affine w) →
      Checked aff (colsRecN m n a b k i cs)
        (fun out => (∀ w ∈ out.1.1, Affine w) ∧ (∀ w ∈ out.2, Affine w))
  | 0, i, cs, hcs => by
      simp only [colsRecN]
      exact Checked.pure ((⟨[], rfl⟩ : { outs : List Wire // outs.length = 0 }), cs)
        fun h => ⟨fun w hw => by simp at hw, hcs h⟩
  | k + 1, i, cs, hcs => by
      simp only [colsRecN]
      change Checked aff
        (makeColBitsN m n a b i m (le_refl m) >>= fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRecN m n a b k (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = k + 1 }), res.2))
        (fun out => (∀ w ∈ out.1.1, Affine w) ∧ (∀ w ∈ out.2, Affine w))
      refine Checked.bind (makeColBitsN_checked m n a b i ha hb m (le_refl m)) fun bits hbits =>
        Checked.bind (reduceCol_checked (bits ++ cs) fun h w hw => by
          simp only [List.mem_append] at hw
          rcases hw with hw | hw
          · exact hbits h w hw
          · exact hcs h w hw) fun red hred =>
        Checked.bind (colsRecN_checked m n a b ha hb k (i + 1) red.2
          (fun h => (hred h).2)) fun res hres =>
        Checked.pure _ fun h => ⟨fun w hw => by
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact (hred h).1
          · exact (hres h).1 w hw, (hres h).2⟩

theorem colsRecN_safe (m n : ℕ) (a : Word m) (b : Word n) {k : ℕ}
    (ha : ReadsW k a) (hb : ReadsW k b) :
    ∀ (cols i : ℕ) (cs : List Wire),
      (∀ w ∈ cs, Reads k w) →
      Safe k (colsRecN m n a b cols i cs)
        (fun k'' out => (∀ w ∈ out.1.1, Reads k'' w) ∧ (∀ w ∈ out.2, Reads k'' w))
  | 0, i, cs, hcs => by
      simp only [colsRecN]
      exact Safe.pure ((⟨[], rfl⟩ : { outs : List Wire // outs.length = 0 }), cs)
        fun k'' hk'' => ⟨fun w hw => by simp at hw, fun w hw => (hcs w hw).mono hk''⟩
  | cols + 1, i, cs, hcs => by
      simp only [colsRecN]
      change Safe k
        (makeColBitsN m n a b i m (le_refl m) >>= fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRecN m n a b cols (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = cols + 1 }), res.2))
        (fun k'' out => (∀ w ∈ out.1.1, Reads k'' w) ∧ (∀ w ∈ out.2, Reads k'' w))
      refine Safe.bind (makeColBitsN_safe m n a b i ha hb m (le_refl m)) fun k1 hk1 bits hbits =>
        Safe.bind (reduceCol_safe (bits ++ cs) fun w hw => by
          simp only [List.mem_append] at hw
          rcases hw with hw | hw
          · exact hbits w hw
          · exact (hcs w hw).mono hk1) fun k2 hk2 red hred =>
        Safe.bind (colsRecN_safe m n a b (ha.mono (le_trans hk1 hk2))
          (hb.mono (le_trans hk1 hk2)) cols (i + 1) red.2 fun w hw => (hred.2 w hw)) fun k3 hk3 res hres =>
        Safe.pure _ fun k4 hk4 => ⟨fun w hw => by
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact (hred.1).mono (le_trans hk3 hk4)
          · exact ((hres.1 w hw)).mono hk4, fun w hw => ((hres.2 w hw)).mono hk4⟩

def colWireSumN (env : Environment K) (m n : ℕ) (a : Word m) (b : Word n) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m,
    if h : j < m ∧ j ≤ i ∧ i < j + n then
      ((a[j]'h.1).eval env).val * ((b[i - j]'(by omega)).eval env).val
    else 0

def colWeightedN (env : Environment K) (m n : ℕ) (a : Word m) (b : Word n) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, i => 2 ^ i * colWireSumN env m n a b i + colWeightedN env m n a b k (i + 1)

@[simp] theorem colWeightedN_zero (env : Environment K) (m n : ℕ) (a : Word m) (b : Word n)
    (i : ℕ) : colWeightedN env m n a b 0 i = 0 := rfl

@[simp] theorem colWeightedN_succ (env : Environment K) (m n : ℕ) (a : Word m) (b : Word n)
    (k i : ℕ) : colWeightedN env m n a b (k + 1) i =
      2 ^ i * colWireSumN env m n a b i + colWeightedN env m n a b k (i + 1) := rfl

theorem colsRecN_sound (env : Environment K) (m n : ℕ) (a : Word m) (b : Word n) :
    ∀ (k i : ℕ) (cs : List Wire),
      soundJudge env (colsRecN m n a b k i cs) (fun out =>
        out.2.length = colCarryLenN m n k i cs.length ∧
        2 ^ i * wireSum env cs + colWeightedN env m n a b k i =
          weightedList env i out.1.1 + 2 ^ (i + k) * wireSum env out.2)
  | 0, i, cs => by
      simp only [colsRecN]
      exact soundJudge.pure _ (by
        constructor
        · rfl
        · simp [weightedList, colWeightedN, wireSum])
  | k + 1, i, cs => by
      simp only [colsRecN]
      change soundJudge env
        (makeColBitsN m n a b i m (le_refl m) >>= fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRecN m n a b k (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = k + 1 }), res.2))
        (fun out =>
          out.2.length = colCarryLenN m n (k + 1) i cs.length ∧
          2 ^ i * wireSum env cs + colWeightedN env m n a b (k + 1) i =
            weightedList env i out.1.1 + 2 ^ (i + (k + 1)) * wireSum env out.2)
      refine soundJudge.bind (makeColBitsN_sound env m n a b i m (le_refl m)) fun bits hbits =>
        soundJudge.bind (reduceCol_sound env (bits ++ cs)) fun red hred =>
        soundJudge.bind (colsRecN_sound env m n a b k (i + 1) red.2) fun res hres =>
        soundJudge.pure _ (by
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [hres.1, hred.1, List.length_append, hbits.1]
            rfl
          · have hbits' : wireSum env bits = colWireSumN env m n a b i := hbits.2
            have hred' : wireSum env (bits ++ cs) =
                (red.1.eval env).val + 2 * wireSum env red.2 := hred.2
            have hres' : 2 ^ (i + 1) * wireSum env red.2 +
                colWeightedN env m n a b k (i + 1) =
                weightedList env (i + 1) res.1.1 +
                  2 ^ (i + 1 + k) * wireSum env res.2 := hres.2
            rw [weightedList_cons, colWeightedN_succ]
            have hL : 2 ^ i * wireSum env cs +
                (2 ^ i * colWireSumN env m n a b i +
                  colWeightedN env m n a b k (i + 1)) =
                2 ^ i * wireSum env (bits ++ cs) +
                  colWeightedN env m n a b k (i + 1) := by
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

theorem colsRecN_complete (env : ProverEnvironment K) (m n : ℕ) (a : Word m) (b : Word n) :
    ∀ (k i : ℕ) (cs : List Wire),
      completeJudge env (colsRecN m n a b k i cs) (fun out =>
        out.2.length = colCarryLenN m n k i cs.length ∧
        2 ^ i * wireSum env.toEnvironment cs + colWeightedN env.toEnvironment m n a b k i =
          weightedList env.toEnvironment i out.1.1 +
            2 ^ (i + k) * wireSum env.toEnvironment out.2)
  | 0, i, cs => by
      simp only [colsRecN]
      exact completeJudge.pure _ (by
        constructor
        · rfl
        · simp [weightedList, colWeightedN, wireSum])
  | k + 1, i, cs => by
      simp only [colsRecN]
      change completeJudge env
        (makeColBitsN m n a b i m (le_refl m) >>= fun bits =>
          reduceCol (bits ++ cs) >>= fun red =>
          colsRecN m n a b k (i + 1) red.2 >>= fun res =>
          pure ((⟨red.1 :: res.1.1, by rw [List.length_cons, res.1.2]⟩ :
            { outs : List Wire // outs.length = k + 1 }), res.2))
        (fun out =>
          out.2.length = colCarryLenN m n (k + 1) i cs.length ∧
          2 ^ i * wireSum env.toEnvironment cs + colWeightedN env.toEnvironment m n a b (k + 1) i =
            weightedList env.toEnvironment i out.1.1 +
              2 ^ (i + (k + 1)) * wireSum env.toEnvironment out.2)
      refine completeJudge.bind (makeColBitsN_complete env m n a b i m (le_refl m)) fun bits hbits =>
        completeJudge.bind (reduceCol_complete env (bits ++ cs)) fun red hred =>
        completeJudge.bind (colsRecN_complete env m n a b k (i + 1) red.2) fun res hres =>
        completeJudge.pure _ (by
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [hres.1, hred.1, List.length_append, hbits.1]
            rfl
          · have hbits' : wireSum env.toEnvironment bits =
                colWireSumN env.toEnvironment m n a b i := hbits.2
            have hred' : wireSum env.toEnvironment (bits ++ cs) =
                (red.1.eval env.toEnvironment).val +
                  2 * wireSum env.toEnvironment red.2 := hred.2
            have hres' : 2 ^ (i + 1) * wireSum env.toEnvironment red.2 +
                colWeightedN env.toEnvironment m n a b k (i + 1) =
                weightedList env.toEnvironment (i + 1) res.1.1 +
                  2 ^ (i + 1 + k) * wireSum env.toEnvironment res.2 := hres.2
            rw [weightedList_cons, colWeightedN_succ]
            have hL : 2 ^ i * wireSum env.toEnvironment cs +
                (2 ^ i * colWireSumN env.toEnvironment m n a b i +
                  colWeightedN env.toEnvironment m n a b k (i + 1)) =
                2 ^ i * wireSum env.toEnvironment (bits ++ cs) +
                  colWeightedN env.toEnvironment m n a b k (i + 1) := by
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

theorem weightedListN_eq_sum (env : Environment K) (i : ℕ) (xs : List Wire) :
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

theorem colWeightedN_eq_sum (env : Environment K) (m n : ℕ) (a : Word m) (b : Word n)
    (k i : ℕ) :
    colWeightedN env m n a b k i =
      ∑ j ∈ Finset.range k, 2 ^ (i + j) * colWireSumN env m n a b (i + j) := by
  induction k generalizing i with
  | zero => simp [colWeightedN]
  | succ k ih =>
      rw [colWeightedN_succ, ih (i + 1)]
      have hsum : (∑ j ∈ Finset.range k,
          2 ^ (i + 1 + j) * colWireSumN env m n a b (i + 1 + j)) =
          (∑ j ∈ Finset.range k,
            2 ^ (i + (j + 1)) * colWireSumN env m n a b (i + (j + 1))) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [show i + 1 + j = i + (j + 1) by omega]
      rw [hsum]
      rw [show (∑ j ∈ Finset.range (k + 1),
          2 ^ (i + j) * colWireSumN env m n a b (i + j)) =
          (∑ j ∈ Finset.range k,
            2 ^ (i + (j + 1)) * colWireSumN env m n a b (i + (j + 1))) +
          2 ^ (i + 0) * colWireSumN env m n a b (i + 0) from
          Finset.sum_range_succ' (fun j =>
            2 ^ (i + j) * colWireSumN env m n a b (i + j)) k]
      simp only [Nat.add_zero]
      rw [Nat.add_comm]

theorem conv_identity_narrow (m n : ℕ) (A B : ℕ → ℕ) :
    (∑ i ∈ Finset.range (m + n), 2 ^ i * (∑ r ∈ Finset.range m,
      if r ≤ i ∧ i < r + n then A r * B (i - r) else 0))
    = (∑ r ∈ Finset.range m, A r * 2 ^ r) * (∑ s ∈ Finset.range n, B s * 2 ^ s) := by
  have hstep1 : ∀ i, 2 ^ i * (∑ r ∈ Finset.range m,
        if r ≤ i ∧ i < r + n then A r * B (i - r) else 0)
      = ∑ r ∈ Finset.range m,
        (if r ≤ i ∧ i < r + n then A r * (2 ^ i * B (i - r)) else 0) := by
    intro i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases h : r ≤ i ∧ i < r + n
    · simp only [h, true_and, ↓reduceIte]; ring
    · simp [h]
  have hinner : ∀ r ∈ Finset.range m,
      (∑ i ∈ Finset.range (m + n),
        (if r ≤ i ∧ i < r + n then A r * (2 ^ i * B (i - r)) else 0))
      = ∑ s ∈ Finset.range n, (A r * 2 ^ r) * (B s * 2 ^ s) := by
    intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    have hL : (∑ i ∈ Finset.range (m + n),
          (if r ≤ i ∧ i < r + n then A r * (2 ^ i * B (i - r)) else 0))
        = ∑ i ∈ (Finset.range (m + n)).filter (fun i => r ≤ i ∧ i < r + n),
            A r * (2 ^ i * B (i - r)) := by
      rw [Finset.sum_filter]
    rw [hL]
    refine Finset.sum_bij (fun i _ => i - r) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_range]
      omega
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
      omega
    · intro s hs
      simp only [Finset.mem_range] at hs
      refine ⟨r + s, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hpow : 2 ^ i = 2 ^ r * 2 ^ (i - r) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
  calc (∑ i ∈ Finset.range (m + n), 2 ^ i * (∑ r ∈ Finset.range m,
          if r ≤ i ∧ i < r + n then A r * B (i - r) else 0))
      = ∑ i ∈ Finset.range (m + n), ∑ r ∈ Finset.range m,
          (if r ≤ i ∧ i < r + n then A r * (2 ^ i * B (i - r)) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hstep1 i
    _ = ∑ r ∈ Finset.range m, ∑ i ∈ Finset.range (m + n),
          (if r ≤ i ∧ i < r + n then A r * (2 ^ i * B (i - r)) else 0) :=
        Finset.sum_comm
    _ = ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range n,
          (A r * 2 ^ r) * (B s * 2 ^ s) := Finset.sum_congr rfl hinner
    _ = (∑ r ∈ Finset.range m, A r * 2 ^ r) *
          (∑ s ∈ Finset.range n, B s * 2 ^ s) := by
        rw [Finset.sum_mul_sum]

theorem colWeightedN_eq_mul (env : Environment K) (m n : ℕ) (a : Word m) (b : Word n) :
    colWeightedN env m n a b (m + n) 0 = wordVal env a * wordVal env b := by
  rw [colWeightedN_eq_sum]
  simp only [Nat.add_zero, Nat.zero_add]
  have hcol : ∀ i,
      colWireSumN env m n a b i =
        ∑ r ∈ Finset.range m,
          if r ≤ i ∧ i < r + n then bitVal env a r * bitVal env b (i - r) else 0 := by
    intro i
    apply Finset.sum_congr rfl
    intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    by_cases h : r ≤ i ∧ i < r + n
    · have hlt : i - r < n := by omega
      have hcond : r < m ∧ r ≤ i ∧ i < r + n := ⟨hrm, h⟩
      simp only [colWireSumN, hcond, dif_pos, bitVal, hrm, hlt, h, true_and]
      simp
    · have hcond : ¬ (r < m ∧ r ≤ i ∧ i < r + n) := by
        rintro ⟨_, h1, h2⟩; exact h ⟨h1, h2⟩
      simp only [colWireSumN, hcond, dif_neg, bitVal, hrm, h, false_and, ↓reduceIte]
      simp [bitVal, hrm]
  simp only [hcol]
  rw [show (∑ i ∈ Finset.range (m + n), 2 ^ i * ∑ r ∈ Finset.range m,
      if r ≤ i ∧ i < r + n then bitVal env a r * bitVal env b (i - r) else 0)
      = _ from conv_identity_narrow m n (bitVal env a) (bitVal env b)]
  rw [wordVal_eq_sum_range env a, wordVal_eq_sum_range env b]

def schoolMulNarrowCost (m n : ℕ) : ℕ := colsCostN m n (m + n) 0 0

theorem schoolMulNarrowCost_8_6 : schoolMulNarrowCost 8 6 = 88 := by decide

theorem schoolMulNarrowCost_3_6 : schoolMulNarrowCost 3 6 = 30 := by decide

def schoolMulNarrow (m n : ℕ) (a : Word m) (b : Word n) : Circuit K (Word (m + n)) := do
  let res ← colsRecN m n a b (m + n) 0 []
  pure (listToWord res.1.1 res.1.2)

theorem schoolMulNarrow_cost (m n : ℕ) (a : Word m) (b : Word n) :
    CostIs (schoolMulNarrow m n a b) ⟨schoolMulNarrowCost m n, schoolMulNarrowCost m n⟩ := by
  simp only [schoolMulNarrow]
  change CostIs (colsRecN m n a b (m + n) 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  refine costIs_eq (c₁ := (⟨colsCostN m n (m + n) 0 ([] : List Wire).length,
      colsCostN m n (m + n) 0 ([] : List Wire).length⟩ : Count) + Count.zero) ?_ ?_
  · exact CostIs.bind (colsRecN_cost m n a b (m + n) 0 []) fun res =>
      CostIs.pure (listToWord res.1.1 res.1.2)
  · simp [schoolMulNarrowCost, count_add_zero]

theorem schoolMulNarrow_elab (m n : ℕ) (a : Word m) (b : Word n) :
    ElabSpec (schoolMulNarrow m n a b) (schoolMulNarrowCost m n) := by
  simp only [schoolMulNarrow]
  change ElabSpec (colsRecN m n a b (m + n) 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  exact ElabSpec.eq
    (ElabSpec.bind (colsRecN_elab m n a b (m + n) 0 []) fun res =>
      ElabSpec.pure (listToWord res.1.1 res.1.2))
    (by simp [schoolMulNarrowCost])

theorem schoolMulNarrow_checked {aff : Prop} (m n : ℕ) (a : Word m) (b : Word n)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (schoolMulNarrow m n a b) GF2Core.AffineW := by
  simp only [schoolMulNarrow]
  change Checked aff (colsRecN m n a b (m + n) 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) GF2Core.AffineW
  refine Checked.bind (colsRecN_checked m n a b ha hb (m + n) 0 []
    (fun _ => fun _ hw => by simp at hw)) fun res hres =>
    Checked.pure _ fun h => affine_listToWord res.1.1 res.1.2 (fun hh => (hres hh).1) h

theorem schoolMulNarrow_safe {k : ℕ} (m n : ℕ) (a : Word m) (b : Word n)
    (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (schoolMulNarrow m n a b) (fun k' out => ReadsW k' out) := by
  simp only [schoolMulNarrow]
  change Safe k (colsRecN m n a b (m + n) 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  refine Safe.bind (colsRecN_safe m n a b ha hb (m + n) 0 []
    (fun _ hw => by simp at hw)) fun k1 hk1 res hres =>
    Safe.pure _ fun k2 hk2 =>
      reads_listToWord res.1.1 res.1.2 (fun w hw => (hres.1 w hw).mono hk2)

theorem schoolMulNarrow_sound (env : Environment K) (m n : ℕ) (a : Word m) (b : Word n)
    (hfinal : colCarryLenN m n (m + n) 0 0 = 0) :
    soundJudge env (schoolMulNarrow m n a b) (fun out =>
      wordVal env out = wordVal env a * wordVal env b) := by
  simp only [schoolMulNarrow]
  change soundJudge env (colsRecN m n a b (m + n) 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  refine soundJudge.bind (colsRecN_sound env m n a b (m + n) 0 []) fun res hres =>
    soundJudge.pure _ (by
      have hfinal' : res.2.length = 0 := by
        rw [hres.1]
        simp [hfinal]
      have hfinal'' : res.2 = [] := List.eq_nil_of_length_eq_zero hfinal'
      have hv := hres.2
      rw [hfinal'', wireSum_nil, Nat.mul_zero] at hv
      simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hv
      rw [wordVal_listToWord_eq, ← hv, colWeightedN_eq_mul])

theorem schoolMulNarrow_complete (env : ProverEnvironment K) (m n : ℕ) (a : Word m) (b : Word n)
    (hfinal : colCarryLenN m n (m + n) 0 0 = 0) :
    completeJudge env (schoolMulNarrow m n a b) (fun out =>
      wordVal env.toEnvironment out = wordVal env.toEnvironment a * wordVal env.toEnvironment b) := by
  simp only [schoolMulNarrow]
  change completeJudge env (colsRecN m n a b (m + n) 0 [] >>= fun res =>
    pure (listToWord res.1.1 res.1.2)) _
  refine completeJudge.bind (colsRecN_complete env m n a b (m + n) 0 []) fun res hres =>
    completeJudge.pure _ (by
      have hfinal' : res.2.length = 0 := by
        rw [hres.1]
        simp [hfinal]
      have hfinal'' : res.2 = [] := List.eq_nil_of_length_eq_zero hfinal'
      have hv := hres.2
      rw [hfinal'', wireSum_nil, Nat.mul_zero] at hv
      simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hv
      rw [wordVal_listToWord_eq, ← hv, colWeightedN_eq_mul])

theorem colCarryLenN_8_6 : colCarryLenN 8 6 14 0 0 = 0 := by decide

theorem colCarryLenN_3_6 : colCarryLenN 3 6 9 0 0 = 0 := by decide

end OptKaratsuba8
