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
# Truncated 8x8 schoolbook leaf (low 15 bits)

`schoolMul8Trunc a b` computes the low 15 bits of `a * b` at cost 119: the
first 14 columns use the same column-greedy network as `schoolMul8`, and the
top column (one partial product plus two incoming carries) is reduced to its
sum bit with the free affine expression `x + y + z`, dropping the full-adder
carry gate.  All six cost/elab/checked/safe/sound/complete theorems are proved.
-/

namespace OptKaratsuba8

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Challenge.CostR1CS.Lemmas
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem count_add_mk (a b c d : ℕ) :
    (⟨a, b⟩ : Count) + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; rfl

private theorem count_zero_eq : Count.zero = (⟨0, 0⟩ : Count) := rfl

private theorem f2_add_val_mod (a b : K) : (a + b).val = (a.val + b.val) % 2 := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;> decide

/-- Affine (gate-free) sum of the values of a list of wires, modulo 2. -/
def listSumWire : List Wire → Wire
  | [] => 0
  | x :: xs => x + listSumWire xs

theorem listSumWire_val (env : Environment K) : ∀ xs : List Wire,
    ((listSumWire xs).eval env).val = wireSum env xs % 2
  | [] => by simp [listSumWire, wireSum, Expression.eval]
  | x :: xs => by
      have ih := listSumWire_val env xs
      have hx := f2_val_lt (x.eval env)
      have hb : wireSum env xs % 2 < 2 := Nat.mod_lt _ (by decide)
      change ((x + listSumWire xs).eval env).val = _
      rw [show ((x + listSumWire xs).eval env).val =
          ((x.eval env).val + ((listSumWire xs).eval env).val) % 2 from f2_add_val_mod _ _]
      rw [ih]
      simp only [wireSum_cons]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem listSumWire_affine {aff : Prop} : ∀ xs : List Wire,
    (aff → ∀ w ∈ xs, Affine w) → aff → Affine (listSumWire xs)
  | [], _, _ => affine_const 0
  | x :: xs, hxs, h => by
      have hx : Affine x := hxs h x (by simp)
      have hr : Affine (listSumWire xs) := listSumWire_affine xs (fun hh w hw => hxs hh w (by simp [hw])) h
      exact affine_add hx hr

theorem listSumWire_reads {k : ℕ} : ∀ xs : List Wire,
    (∀ w ∈ xs, Reads k w) → Reads k (listSumWire xs)
  | [], _ => Reads.const k 0
  | x :: xs, hxs => by
      have hx : Reads k x := hxs x (by simp)
      have hr : Reads k (listSumWire xs) :=
        listSumWire_reads xs (fun w hw => hxs w (by simp [hw]))
      exact hx.add hr

theorem listSumWire_sound (env : Environment K) : ∀ xs : List Wire,
    soundJudge env (pure (listSumWire xs) : Circuit K Wire)
      (fun out => (out.eval env).val = wireSum env xs % 2)
  | xs => soundJudge.pure _ (listSumWire_val env xs)

theorem listSumWire_complete (env : ProverEnvironment K) : ∀ xs : List Wire,
    completeJudge env (pure (listSumWire xs) : Circuit K Wire)
      (fun out => (out.eval env.toEnvironment).val = wireSum env.toEnvironment xs % 2)
  | xs => completeJudge.pure _ (listSumWire_val env.toEnvironment xs)

theorem weightedList_append_single (env : Environment K) (i : ℕ) :
    ∀ (xs : List Wire) (x : Wire),
      weightedList env i (xs ++ [x]) =
        weightedList env i xs + 2 ^ (i + xs.length) * (x.eval env).val
  | [], x => by simp [weightedList]
  | y :: ys, x => by
      simp only [List.cons_append, weightedList_cons, List.length_cons]
      rw [weightedList_append_single env (i + 1) ys x]
      have hpow : i + (ys.length + 1) = i + 1 + ys.length := by omega
      rw [hpow]
      ring

theorem colWireSum_15 (env : Environment K) (a b : Word 8) :
    colWireSum env a b 15 = 0 := by
  unfold colWireSum
  apply Finset.sum_eq_zero
  intro j hj
  have hj8 : j < 8 := Finset.mem_range.mp hj
  have hcond : ¬ (j < 8 ∧ j ≤ 15 ∧ 15 < j + 8) := by omega
  simp [hcond]

def schoolMul8TruncCost : ℕ := colsCost 14 0 0 + colCount 14

theorem schoolMul8TruncCost_eq : schoolMul8TruncCost = 119 := by decide

/-- Low 15 bits of an 8x8 product. -/
def schoolMul8Trunc (a b : Word 8) : Circuit K (Word 15) := do
  let res ← colsRec a b 14 0 []
  let bits ← makeColBits a b 14 8 (le_refl 8)
  let top := listSumWire (bits ++ res.2)
  pure (listToWord (res.1.1 ++ [top])
    (by simp only [List.length_append, List.length_cons, List.length_nil]
        have := res.1.2; omega))

theorem schoolMul8Trunc_cost (a b : Word 8) :
    CostIs (schoolMul8Trunc a b) ⟨schoolMul8TruncCost, schoolMul8TruncCost⟩ := by
  simp only [schoolMul8Trunc]
  change CostIs (colsRec a b 14 0 [] >>= fun res =>
    makeColBits a b 14 8 (le_refl 8) >>= fun bits =>
    pure (listToWord (res.1.1 ++ [listSumWire (bits ++ res.2)])
      (by simp only [List.length_append, List.length_cons, List.length_nil]
          have := res.1.2; omega))) _
  refine costIs_eq
    (CostIs.bind (colsRec_cost a b 14 0 []) fun res =>
     CostIs.bind (makeColBits_cost a b 14 8 (le_refl 8)) fun bits =>
     CostIs.pure _)
    ?_
  simp only [schoolMul8TruncCost, colCount, colsCost, count_add_mk, count_add_zero,
    List.length_nil]

theorem schoolMul8Trunc_elab (a b : Word 8) :
    ElabSpec (schoolMul8Trunc a b) schoolMul8TruncCost := by
  simp only [schoolMul8Trunc]
  change ElabSpec (colsRec a b 14 0 [] >>= fun res =>
    makeColBits a b 14 8 (le_refl 8) >>= fun bits =>
    pure (listToWord (res.1.1 ++ [listSumWire (bits ++ res.2)])
      (by simp only [List.length_append, List.length_cons, List.length_nil]
          have := res.1.2; omega))) _
  refine ElabSpec.eq
    (ElabSpec.bind (colsRec_elab a b 14 0 []) fun res =>
     ElabSpec.bind (makeColBits_elab a b 14 8 (le_refl 8)) fun bits =>
     ElabSpec.pure _) ?_
  simp only [schoolMul8TruncCost, colCount, colsCost, List.length_nil]
  omega

theorem schoolMul8Trunc_checked {aff : Prop} (a b : Word 8)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (schoolMul8Trunc a b) GF2Core.AffineW := by
  simp only [schoolMul8Trunc]
  change Checked aff (colsRec a b 14 0 [] >>= fun res =>
    makeColBits a b 14 8 (le_refl 8) >>= fun bits =>
    pure (listToWord (res.1.1 ++ [listSumWire (bits ++ res.2)])
      (by simp only [List.length_append, List.length_cons, List.length_nil]
          have := res.1.2; omega))) GF2Core.AffineW
  refine Checked.bind (colsRec_checked a b ha hb 14 0 []
    (fun _ => fun _ hw => by simp at hw)) fun res hres =>
    Checked.bind (makeColBits_checked a b 14 ha hb 8 (le_refl 8)) fun bits hbits =>
    Checked.pure _ fun h =>
      affine_listToWord (res.1.1 ++ [listSumWire (bits ++ res.2)]) _
        (fun hh w hw => by
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact (hres hh).1 w hw
          · exact listSumWire_affine (bits ++ res.2) (fun hh' w' hw' => by
              simp only [List.mem_append] at hw'
              rcases hw' with hw' | hw'
              · exact hbits hh' w' hw'
              · exact (hres hh').2 w' hw') hh) h

theorem schoolMul8Trunc_safe {k : ℕ} (a b : Word 8)
    (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (schoolMul8Trunc a b) (fun k' out => ReadsW k' out) := by
  simp only [schoolMul8Trunc]
  change Safe k (colsRec a b 14 0 [] >>= fun res =>
    makeColBits a b 14 8 (le_refl 8) >>= fun bits =>
    pure (listToWord (res.1.1 ++ [listSumWire (bits ++ res.2)])
      (by simp only [List.length_append, List.length_cons, List.length_nil]
          have := res.1.2; omega))) _
  refine Safe.bind (colsRec_safe a b ha hb 14 0 []
    (fun _ hw => by simp at hw)) fun k1 hk1 res hres =>
    Safe.bind (makeColBits_safe a b 14 (ha.mono hk1) (hb.mono hk1) 8 (le_refl 8))
      fun k2 hk2 bits hbits =>
    Safe.pure _ fun k3 hk3 =>
      reads_listToWord (res.1.1 ++ [listSumWire (bits ++ res.2)]) _
        (fun w hw => by
          simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact (hres.1 w hw).mono (le_trans hk2 hk3)
          · exact (listSumWire_reads (bits ++ res.2) (fun w' hw' => by
              simp only [List.mem_append] at hw'
              rcases hw' with hw' | hw'
              · exact hbits w' hw'
              · exact ((hres.2 w' hw').mono hk2))).mono hk3)

private theorem schoolMul8Trunc_val (env : Environment K) (a b : Word 8)
    (res : { outs : List Wire // outs.length = 14 } × List Wire)
    (bits : List Wire)
    (houtlen : (res.1.1 ++ [listSumWire (bits ++ res.2)]).length = 15)
    (hres_len : res.2.length = colCarryLen 14 0 0)
    (hres_val : colWeighted env a b 14 0 =
      weightedList env 0 res.1.1 + 2 ^ 14 * wireSum env res.2)
    (hbits_len : bits.length = colCount 14)
    (hbits_val : wireSum env bits = colWireSum env a b 14) :
    wordVal env (listToWord (n := 15) (res.1.1 ++ [listSumWire (bits ++ res.2)])
      houtlen) =
      (wordVal env a * wordVal env b) % 2 ^ 15 := by
  have hcol15 := colWireSum_15 env a b
  have hcw16 : colWeighted env a b 16 0 =
      colWeighted env a b 14 0 + 2 ^ 14 * colWireSum env a b 14 +
        2 ^ 15 * colWireSum env a b 15 := by
    rw [colWeighted_eq_sum, colWeighted_eq_sum]
    simp only [Nat.zero_add]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have htop : ((listSumWire (bits ++ res.2)).eval env).val =
      (colWireSum env a b 14 + wireSum env res.2) % 2 := by
    rw [listSumWire_val env (bits ++ res.2), wireSum_append, hbits_val]
  have hw := wordVal_listToWord_eq env (n := 15)
    (res.1.1 ++ [listSumWire (bits ++ res.2)]) houtlen
  have hweighted : wordVal env (listToWord (n := 15) (res.1.1 ++ [listSumWire (bits ++ res.2)])
      houtlen) =
      weightedList env 0 res.1.1 + 2 ^ 14 * ((colWireSum env a b 14 + wireSum env res.2) % 2) := by
    rw [hw, weightedList_append_single]
    have hlen : res.1.1.length = 14 := res.1.2
    rw [hlen, htop]
  let S := colWireSum env a b 14 + wireSum env res.2
  let q := S / 2
  have hS : S = 2 * q + S % 2 := by omega
  have hout_eq : weightedList env 0 res.1.1 + 2 ^ 14 * (S % 2) + 2 ^ 15 * q =
      colWeighted env a b 16 0 := by
    have hS' : S % 2 + 2 * q = S := by omega
    have h1 : 2 ^ 15 * q = 2 ^ 14 * (2 * q) := by ring
    have hcomb : 2 ^ 14 * (S % 2) + 2 ^ 14 * (2 * q) = 2 ^ 14 * S := by
      rw [← Nat.mul_add, hS']
    rw [h1, Nat.add_assoc, hcomb]
    dsimp only [S]
    rw [hcw16, hcol15, hres_val]
    ring
  have hlt : weightedList env 0 res.1.1 + 2 ^ 14 * (S % 2) < 2 ^ 15 := by
    rw [← hweighted]
    exact wordVal_lt env _
  rw [hweighted, ← colWeighted_eq_mul env a b]
  symm
  calc colWeighted env a b 16 0 % 2 ^ 15
      = (weightedList env 0 res.1.1 + 2 ^ 14 * (S % 2) + 2 ^ 15 * q) % 2 ^ 15 := by
          rw [hout_eq]
    _ = weightedList env 0 res.1.1 + 2 ^ 14 * (S % 2) := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem schoolMul8Trunc_sound (env : Environment K) (a b : Word 8) :
    soundJudge env (schoolMul8Trunc a b) (fun out =>
      wordVal env out = (wordVal env a * wordVal env b) % 2 ^ 15) := by
  simp only [schoolMul8Trunc]
  change soundJudge env (colsRec a b 14 0 [] >>= fun res =>
    makeColBits a b 14 8 (le_refl 8) >>= fun bits =>
    pure (listToWord (res.1.1 ++ [listSumWire (bits ++ res.2)])
      (by simp only [List.length_append, List.length_cons, List.length_nil]
          have := res.1.2; omega))) _
  refine soundJudge.bind (colsRec_sound env a b 14 0 []) fun res hres =>
    soundJudge.bind (makeColBits_sound env a b 14 8 (le_refl 8)) fun bits hbits =>
    soundJudge.pure _ ?_
  have hres_val : colWeighted env a b 14 0 =
      weightedList env 0 res.1.1 + 2 ^ 14 * wireSum env res.2 := by
    simpa [wireSum, weightedList] using hres.2
  exact schoolMul8Trunc_val env a b res bits (by simp [res.1.2]) hres.1 hres_val hbits.1 hbits.2

theorem schoolMul8Trunc_complete (env : ProverEnvironment K) (a b : Word 8) :
    completeJudge env (schoolMul8Trunc a b) (fun out =>
      wordVal env.toEnvironment out =
        (wordVal env.toEnvironment a * wordVal env.toEnvironment b) % 2 ^ 15) := by
  simp only [schoolMul8Trunc]
  change completeJudge env (colsRec a b 14 0 [] >>= fun res =>
    makeColBits a b 14 8 (le_refl 8) >>= fun bits =>
    pure (listToWord (res.1.1 ++ [listSumWire (bits ++ res.2)])
      (by simp only [List.length_append, List.length_cons, List.length_nil]
          have := res.1.2; omega))) _
  refine completeJudge.bind (colsRec_complete env a b 14 0 []) fun res hres =>
    completeJudge.bind (makeColBits_complete env a b 14 8 (le_refl 8)) fun bits hbits =>
    completeJudge.pure _ ?_
  have hres_val : colWeighted env.toEnvironment a b 14 0 =
      weightedList env.toEnvironment 0 res.1.1 +
        2 ^ 14 * wireSum env.toEnvironment res.2 := by
    simpa [wireSum, weightedList] using hres.2
  exact schoolMul8Trunc_val env.toEnvironment a b res bits (by simp [res.1.2]) hres.1 hres_val hbits.1 hbits.2

end OptKaratsuba8
