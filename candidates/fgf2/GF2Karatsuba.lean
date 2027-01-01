import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2ConstMulQ

/-!
# GF(2) R1CS Karatsuba Multiplier & Squarer (Base 16 → 256 → 254 bits)

- `schoolMul16`: 16×16 → 32-bit Wallace-tree schoolbook multiplier (~466 ANDs).
- `schoolSqr16`: 16 → 32-bit Wallace-tree diagonal+upper-triangle squarer (~230 ANDs).
- `karatsubaMul d`: recursive Karatsuba for `16 * 2^d`-bit operands (`d = 4` gives 256×256 in ~52k ANDs).
- `karatsubaSqr d`: recursive Karatsuba squarer for `16 * 2^d`-bit operands (`d = 4` gives 256² in ~31k ANDs).
- `mul254`, `sqr254`: exact 254-bit wrappers returning `Word 508`.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Karatsuba

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2ConstMulQ

private theorem count_add_mk (a b c d : ℕ) :
    (⟨a, b⟩ : Count) + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; rfl

private theorem wordVal_cast (env : Environment K) {n m : ℕ} (w : Word n) (h : n = m) :
    wordVal env (w.cast h) = wordVal env w := by
  subst h; rfl

private theorem wordVal_slice_lt (env : Environment K) {n m : ℕ} (w : Word n) (hm : m ≤ n)
    (hlt : wordVal env w < 2 ^ m) :
    wordVal env (sliceWord w 0 m (by omega)) = wordVal env w := by
  have hsp := wordVal_slice_split env w 0 m (n - m) (by omega)
  have hfull : wordVal env (sliceWord w 0 (m + (n - m)) (by omega)) = wordVal env w := by
    have heq : m + (n - m) = n := by omega
    calc wordVal env (sliceWord w 0 (m + (n - m)) (by omega))
        = wordVal env ((sliceWord w 0 (m + (n - m)) (by omega)).cast heq) :=
            (wordVal_cast env _ heq).symm
      _ = wordVal env w := by
            apply wordVal_ext; intro i hi; simp [sliceWord]
  rw [hfull] at hsp
  have hhi : wordVal env (sliceWord w (0 + m) (n - m) (by omega)) = 0 := by
    by_contra hne
    have hge : 1 ≤ wordVal env (sliceWord w (0 + m) (n - m) (by omega)) := by omega
    have : 2 ^ m ≤ 2 ^ m * wordVal env (sliceWord w (0 + m) (n - m) (by omega)) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hhi, Nat.mul_zero, add_zero] at hsp
  exact hsp.symm

/-! ## 1. `schoolMul16`: 16×16 → 32-bit Wallace-tree multiplier -/

def mul16Masks : List RangeMask :=
  (List.range 16).map (fun j => placeMask j 16)

def mul16Rows (a b : Word 16) : (j : ℕ) → j ≤ 16 →
    Circuit K (WordListFor (n := 31) ((List.range j).map (fun i => placeMask i 16)))
  | 0, _ => pure ⟨[], rfl⟩
  | j + 1, hj => do
    let prev ← mul16Rows a b j (by omega)
    let row ← maskWord a[j] b
    let placed := placeWord 32 j row (by omega)
    pure ⟨prev.1 ++ [placed], by
      have hp := prev.2
      simp only [List.range_succ, List.map_append, List.length_append, List.length_map,
        List.length_singleton, List.length_range] at hp ⊢
      omega⟩

def schoolMul16Cost : ℕ := 256 + wallaceCost 32 7 mul16Masks

def schoolMul16 (a b : Word 16) : Circuit K (Word 32) := do
  let rows ← mul16Rows a b 16 (le_refl 16)
  wallaceReduce 7 mul16Masks rows

theorem mul16Rows_cost (a b : Word 16) :
    ∀ (j : ℕ) (hj : j ≤ 16), CostIs (mul16Rows a b j hj) ⟨j * 16, j * 16⟩
  | 0, _ => CostIs.pure _
  | j + 1, hj =>
    costIs_eq (CostIs.bind (mul16Rows_cost a b j (by omega)) fun _ =>
      CostIs.bind (maskWord_cost a[j] b) fun _ => CostIs.pure _)
      (by simp [count_add_zero, count_add_mk]; ring)

theorem mul16Rows_elab (a b : Word 16) :
    ∀ (j : ℕ) (hj : j ≤ 16), ElabSpec (mul16Rows a b j hj) (j * 16)
  | 0, _ => ElabSpec.pure _
  | j + 1, hj =>
    ElabSpec.eq (ElabSpec.bind (mul16Rows_elab a b j (by omega)) fun _ =>
      ElabSpec.bind (maskWord_elab a[j] b) fun _ => ElabSpec.pure _) (by omega)

theorem mul16Rows_checked {aff : Prop} (a b : Word 16)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    ∀ (j : ℕ) (hj : j ≤ 16),
      Checked aff (mul16Rows a b j hj) (fun out => ∀ w ∈ out.1, GF2Core.AffineW w)
  | 0, _ => Checked.pure _ fun _ _ h => by simp at h
  | j + 1, hj =>
    Checked.bind (mul16Rows_checked a b ha hb j (by omega)) fun prev hprev =>
    Checked.bind (maskWord_checked a[j] b (fun h => ha h j (by omega)) hb) fun row hrow =>
    Checked.pure _ fun h w hmem => by
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact hprev h w h1
      · exact affine_placeWord 32 j (hrow h) (by omega)

theorem mul16Rows_safe {k : ℕ} (a b : Word 16) (ha : ReadsW k a) (hb : ReadsW k b) :
    ∀ (j : ℕ) (hj : j ≤ 16),
      Safe k (mul16Rows a b j hj) (fun k' out => ∀ w ∈ out.1, ReadsW k' w)
  | 0, _ => Safe.pure _ fun _ _ _ h => by simp at h
  | j + 1, hj =>
    Safe.bind (mul16Rows_safe a b ha hb j (by omega)) fun k1 hk1 prev hprev =>
    Safe.bind (maskWord_safe a[j] b ((ha j (by omega)).mono hk1)
      (fun i hi => (hb i hi).mono hk1)) fun _ hk2 row hrow =>
    Safe.pure _ fun _ hk3 w hmem => by
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact fun i hi => (hprev w h1 i hi).mono (le_trans hk2 hk3)
      · exact fun i hi => (reads_placeWord 32 j hrow (by omega) i hi).mono hk3

private theorem listWordVal_append (env : Environment K) {n : ℕ} (x y : List (Word n)) :
    listWordVal env (x ++ y) = listWordVal env x + listWordVal env y := by
  induction x with
  | nil => simp [listWordVal]
  | cons a as ih => simp [listWordVal, ih, Nat.add_assoc]

private theorem listMasked_append (env : Environment K) {n : ℕ}
    (m1 m2 : List RangeMask) (w1 w2 : List (Word n))
    (h1 : ListMasked env m1 w1) (h2 : ListMasked env m2 w2) :
    ListMasked env (m1 ++ m2) (w1 ++ w2) := by
  induction m1 generalizing w1 with
  | nil => cases w1 with | nil => exact h2 | cons _ _ => exact False.elim h1
  | cons ma ms ih => cases w1 with | nil => exact False.elim h1 | cons wa ws => exact ⟨h1.1, ih ws h1.2⟩

theorem mul16Rows_sound (env : Environment K) (a b : Word 16) :
    ∀ (j : ℕ) (hj : j ≤ 16),
      soundJudge env (mul16Rows a b j hj) (fun out =>
        listWordVal env out.1 = wordVal env (sliceWord a 0 j (by omega)) * wordVal env b ∧
        ListMasked env ((List.range j).map (fun i => placeMask i 16)) out.1)
  | 0, _ => soundJudge.pure _ ⟨by simp [listWordVal, wordVal_zero_n], trivial⟩
  | j + 1, hj =>
    soundJudge.bind (mul16Rows_sound env a b j (by omega)) fun prev hprev =>
    soundJudge.bind (maskWord_sound env a[j] b) fun row hrow =>
    soundJudge.pure _ ⟨by
      rw [listWordVal_append, hprev.1]
      simp only [listWordVal, add_zero, wordVal_placeWord, hrow]
      have hsp := wordVal_slice_split env a 0 j 1 (by omega)
      have h1bit : wordVal env (sliceWord a (0 + j) 1 (by omega)) = (a[j].eval env).val := by
        rw [wordVal_pop]; simp [wordVal_zero_n, sliceWord]
      rw [hsp, h1bit]; ring,
      by
        dsimp only
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact listMasked_append env _ _ _ _ hprev.2 ⟨masked_placeWord env 32 j row (by omega), trivial⟩⟩

theorem mul16Rows_complete (env : ProverEnvironment K) (a b : Word 16) :
    ∀ (j : ℕ) (hj : j ≤ 16),
      completeJudge env (mul16Rows a b j hj) (fun out =>
        listWordVal env.toEnvironment out.1 =
          wordVal env.toEnvironment (sliceWord a 0 j (by omega)) * wordVal env.toEnvironment b ∧
        ListMasked env.toEnvironment ((List.range j).map (fun i => placeMask i 16)) out.1)
  | 0, _ => completeJudge.pure _ ⟨by simp [listWordVal, wordVal_zero_n], trivial⟩
  | j + 1, hj =>
    completeJudge.bind (mul16Rows_complete env a b j (by omega)) fun prev hprev =>
    completeJudge.bind (maskWord_complete env a[j] b) fun row hrow =>
    completeJudge.pure _ ⟨by
      rw [listWordVal_append, hprev.1]
      simp only [listWordVal, add_zero, wordVal_placeWord, hrow]
      have hsp := wordVal_slice_split env.toEnvironment a 0 j 1 (by omega)
      have h1bit : wordVal env.toEnvironment (sliceWord a (0 + j) 1 (by omega)) =
          (a[j].eval env.toEnvironment).val := by
        rw [wordVal_pop]; simp [wordVal_zero_n, sliceWord]
      rw [hsp, h1bit]; ring,
      by
        dsimp only
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact listMasked_append env.toEnvironment _ _ _ _ hprev.2
          ⟨masked_placeWord env.toEnvironment 32 j row (by omega), trivial⟩⟩

private theorem wallaceReachesEnd_mul16 : wallaceReachesEnd 32 7 mul16Masks = true := by decide

theorem schoolMul16_cost (a b : Word 16) :
    CostIs (schoolMul16 a b) ⟨schoolMul16Cost, schoolMul16Cost⟩ :=
  costIs_eq (CostIs.bind (mul16Rows_cost a b 16 (le_refl 16)) fun rows =>
    wallaceReduce_cost 7 mul16Masks rows) (by simp [schoolMul16Cost, count_add_mk])

theorem schoolMul16_elab (a b : Word 16) :
    ElabSpec (schoolMul16 a b) schoolMul16Cost :=
  ElabSpec.bind (mul16Rows_elab a b 16 (le_refl 16)) fun rows =>
    wallaceReduce_elab 7 mul16Masks rows

theorem schoolMul16_checked {aff : Prop} (a b : Word 16)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (schoolMul16 a b) GF2Core.AffineW :=
  Checked.bind (mul16Rows_checked a b ha hb 16 (le_refl 16)) fun rows hrows =>
    wallaceReduce_checked 7 mul16Masks rows hrows

theorem schoolMul16_safe {k : ℕ} (a b : Word 16) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (schoolMul16 a b) (fun k' out => ReadsW k' out) :=
  Safe.bind (mul16Rows_safe a b ha hb 16 (le_refl 16)) fun _ _ rows hrows =>
    wallaceReduce_safe 7 mul16Masks rows hrows

theorem schoolMul16_sound (env : Environment K) (a b : Word 16) :
    soundJudge env (schoolMul16 a b) (fun out =>
      wordVal env out = wordVal env a * wordVal env b) :=
  soundJudge.bind (mul16Rows_sound env a b 16 (le_refl 16)) fun rows hrows =>
    soundJudge.weaken (wallaceReduce_sound env 7 mul16Masks rows wallaceReachesEnd_mul16 hrows.2 (by
      rw [hrows.1, wordVal_slice_full]
      calc wordVal env a * wordVal env b < 2 ^ 16 * 2 ^ 16 :=
            Nat.mul_lt_mul'' (wordVal_lt env a) (wordVal_lt env b)
        _ = 2 ^ 32 := by norm_num))
      fun out hout => by rw [hout, hrows.1, wordVal_slice_full]

theorem schoolMul16_complete (env : ProverEnvironment K) (a b : Word 16) :
    completeJudge env (schoolMul16 a b) (fun out =>
      wordVal env.toEnvironment out = wordVal env.toEnvironment a * wordVal env.toEnvironment b) :=
  completeJudge.bind (mul16Rows_complete env a b 16 (le_refl 16)) fun rows hrows =>
    completeJudge.weaken (wallaceReduce_complete env 7 mul16Masks rows wallaceReachesEnd_mul16
      hrows.2 (by
        rw [hrows.1, wordVal_slice_full]
        calc wordVal env.toEnvironment a * wordVal env.toEnvironment b < 2 ^ 16 * 2 ^ 16 :=
              Nat.mul_lt_mul'' (wordVal_lt env.toEnvironment a) (wordVal_lt env.toEnvironment b)
          _ = 2 ^ 32 := by norm_num))
      fun out hout => by rw [hout, hrows.1, wordVal_slice_full]

/-! ## 2. `schoolSqr16`: 16 → 32-bit diagonal + upper-triangle squarer (~230 ANDs) -/

/-- Diagonal word: bit `2*i` is `a[i]`, odd bits are `0` (0 ANDs). -/
def sqrDiagWord {n : ℕ} (a : Word n) : Word (2 * n) :=
  Vector.ofFn fun i : Fin (2 * n) =>
    if h : i.val % 2 = 0 then a[i.val / 2]'(by omega) else 0

theorem affine_sqrDiagWord {n : ℕ} {a : Word n} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (sqrDiagWord a) := by
  intro i hi; simp only [sqrDiagWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact ha (i / 2) (by omega)
  · exact affine_const 0

theorem reads_sqrDiagWord {k n : ℕ} {a : Word n} (ha : ReadsW k a) :
    ReadsW k (sqrDiagWord a) := by
  intro i hi; simp only [sqrDiagWord, Vector.getElem_ofFn]
  split_ifs with h
  · exact ha (i / 2) (by omega)
  · exact Reads.const k 0

theorem masked_sqrDiagWord (env : Environment K) {n : ℕ} (a : Word n) :
    Masked env (placeMask 0 (2 * n)) (sqrDiagWord a) := by
  intro i hi hm
  rw [RangeMask.has_eq_false] at hm; dsimp only [placeMask] at hm
  omega

/-- Value of `sqrDiagWord a`: `∑_{i < n} a[i] * 2^(2*i)`. -/
def sqrDiagVal (env : Environment K) {n : ℕ} (a : Word n) : ℕ :=
  ∑ i : Fin n, 2 ^ (2 * i.val) * (a[i.val].eval env).val

theorem wordVal_sqrDiagWord (env : Environment K) :
    ∀ {n : ℕ} (a : Word n), wordVal env (sqrDiagWord a) = sqrDiagVal env a
  | 0, a => by simp [wordVal_zero_n, sqrDiagVal]
  | m + 1, a => by
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [← wordVal_cast env (sqrDiagWord a) h2, wordVal_pop, wordVal_pop]
    have htop : ((sqrDiagWord a).cast h2)[2 * m + 1].eval env = 0 := by
      simp [sqrDiagWord, Vector.getElem_cast, Expression.eval]
    have hmid : (((sqrDiagWord a).cast h2).pop)[2 * m].eval env = a[m].eval env := by
      simp [sqrDiagWord, Vector.getElem_cast]
    have hpop : (((sqrDiagWord a).cast h2).pop).pop = sqrDiagWord (vpop a) := by
      ext i hi
      simp only [sqrDiagWord, Vector.getElem_pop, Vector.getElem_cast, Vector.getElem_ofFn]
      split_ifs with h
      · simp
      · rfl
    rw [hpop, wordVal_sqrDiagWord env (vpop a), htop, hmid]
    simp only [ZMod.val_zero, Nat.mul_zero, add_zero, sqrDiagVal, Fin.sum_univ_castSucc,
      Fin.val_castSucc, Fin.val_last]
    congr 1
    apply Finset.sum_congr rfl; intro i _; simp

/-- Upper-triangle cross-product masks for `j = 0..14`: `a[j] * slice a (j+1) (15-j)` shifted by `2*j+2`. -/
def sqr16Masks : List RangeMask :=
  placeMask 0 32 :: (List.range 15).map (fun j => placeMask (2 * j + 2) (15 - j))

def sqr16CrossCost : ℕ → ℕ
  | 0 => 0
  | j + 1 => sqr16CrossCost j + (15 - j)

def sqr16CrossRows (a : Word 16) : (j : ℕ) → j ≤ 15 →
    Circuit K (WordListFor (n := 31) ((List.range j).map (fun i => placeMask (2 * i + 2) (15 - i))))
  | 0, _ => pure ⟨[], rfl⟩
  | j + 1, hj => do
    let prev ← sqr16CrossRows a j (by omega)
    let row ← maskWord a[j] (sliceWord a (j + 1) (15 - j) (by omega))
    let placed := placeWord 32 (2 * j + 2) row (by omega)
    pure ⟨prev.1 ++ [placed], by
      have hp := prev.2
      simp only [List.range_succ, List.map_append, List.length_append, List.length_map,
        List.length_singleton, List.length_range] at hp ⊢
      omega⟩

def schoolSqr16Cost : ℕ := sqr16CrossCost 15 + wallaceCost 32 7 sqr16Masks

def schoolSqr16 (a : Word 16) : Circuit K (Word 32) := do
  let cross ← sqr16CrossRows a 15 (le_refl 15)
  let all : WordListFor (n := 31) sqr16Masks :=
    ⟨sqrDiagWord a :: cross.1, by simp [sqr16Masks, cross.2]⟩
  wallaceReduce 7 sqr16Masks all

theorem sqr16CrossRows_cost (a : Word 16) :
    ∀ (j : ℕ) (hj : j ≤ 15), CostIs (sqr16CrossRows a j hj) ⟨sqr16CrossCost j, sqr16CrossCost j⟩
  | 0, _ => CostIs.pure _
  | j + 1, hj =>
    costIs_eq (CostIs.bind (sqr16CrossRows_cost a j (by omega)) fun _ =>
      CostIs.bind (maskWord_cost a[j] (sliceWord a (j + 1) (15 - j) (by omega))) fun _ =>
      CostIs.pure _) (by simp [sqr16CrossCost, count_add_zero, count_add_mk])

theorem sqr16CrossRows_elab (a : Word 16) :
    ∀ (j : ℕ) (hj : j ≤ 15), ElabSpec (sqr16CrossRows a j hj) (sqr16CrossCost j)
  | 0, _ => ElabSpec.pure _
  | j + 1, hj =>
    ElabSpec.eq (ElabSpec.bind (sqr16CrossRows_elab a j (by omega)) fun _ =>
      ElabSpec.bind (maskWord_elab a[j] (sliceWord a (j + 1) (15 - j) (by omega))) fun _ =>
      ElabSpec.pure _) (by simp [sqr16CrossCost])

theorem sqr16CrossRows_checked {aff : Prop} (a : Word 16) (ha : aff → GF2Core.AffineW a) :
    ∀ (j : ℕ) (hj : j ≤ 15),
      Checked aff (sqr16CrossRows a j hj) (fun out => ∀ w ∈ out.1, GF2Core.AffineW w)
  | 0, _ => Checked.pure _ fun _ _ h => by simp at h
  | j + 1, hj =>
    Checked.bind (sqr16CrossRows_checked a ha j (by omega)) fun prev hprev =>
    Checked.bind (maskWord_checked a[j] (sliceWord a (j + 1) (15 - j) (by omega))
      (fun h => ha h j (by omega)) (fun h => affine_sliceWord (ha h) (j + 1) (15 - j) (by omega)))
      fun row hrow =>
    Checked.pure _ fun h w hmem => by
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact hprev h w h1
      · exact affine_placeWord 32 (2 * j + 2) (hrow h) (by omega)

theorem sqr16CrossRows_safe {k : ℕ} (a : Word 16) (ha : ReadsW k a) :
    ∀ (j : ℕ) (hj : j ≤ 15),
      Safe k (sqr16CrossRows a j hj) (fun k' out => ∀ w ∈ out.1, ReadsW k' w)
  | 0, _ => Safe.pure _ fun _ _ _ h => by simp at h
  | j + 1, hj =>
    Safe.bind (sqr16CrossRows_safe a ha j (by omega)) fun k1 hk1 prev hprev =>
    Safe.bind (maskWord_safe a[j] (sliceWord a (j + 1) (15 - j) (by omega))
      ((ha j (by omega)).mono hk1)
      (reads_sliceWord (fun i hi => (ha i hi).mono hk1) (j + 1) (15 - j) (by omega)))
      fun _ hk2 row hrow =>
    Safe.pure _ fun _ hk3 w hmem => by
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with h1 | rfl
      · exact fun i hi => (hprev w h1 i hi).mono (le_trans hk2 hk3)
      · exact fun i hi => (reads_placeWord 32 (2 * j + 2) hrow (by omega) i hi).mono hk3

/-- Algebraic identity: `(∑_{i < n} a_i 2^i)^2 = ∑_{i < n} a_i 2^(2i) + ∑_{j < n-1} 2^(2j+2) * a_j * (∑_{k < n-1-j} a_{j+1+k} 2^k)`
    for binary `a_i ∈ {0, 1}`. -/
private theorem sqr_decomp (env : Environment K) (a : Word 16) :
    ∀ (j : ℕ) (hj : j ≤ 15),
      (wordVal env (sliceWord a 0 16 (by omega))) ^ 2 =
        (wordVal env (sliceWord a j (16 - j) (by omega))) ^ 2 * 2 ^ (2 * j) +
        (∑ i : Fin j, 2 ^ (2 * i.val) * (a[i.val].eval env).val) +
        (∑ i : Fin j, 2 ^ (2 * i.val + 2) *
          ((a[i.val].eval env).val * wordVal env (sliceWord a (i.val + 1) (15 - i.val) (by omega)))) := by
  intro j hj
  induction j with
  | zero => simp
  | succ m ih =>
    have hprev := ih (by omega)
    have hsp := wordVal_slice_split env a m 1 (15 - m) (by omega)
    have hcast : wordVal env (sliceWord a m (1 + (15 - m)) (by omega)) =
        wordVal env (sliceWord a m (16 - m) (by omega)) := by
      have heq : 1 + (15 - m) = 16 - m := by omega
      calc wordVal env (sliceWord a m (1 + (15 - m)) (by omega))
          = wordVal env ((sliceWord a m (1 + (15 - m)) (by omega)).cast heq) :=
              (wordVal_cast env _ heq).symm
        _ = wordVal env (sliceWord a m (16 - m) (by omega)) := by
              apply wordVal_ext; intro i hi; simp [sliceWord]
    have h1bit : wordVal env (sliceWord a m 1 (by omega)) = (a[m].eval env).val := by
      rw [wordVal_pop]; simp [wordVal_zero_n, sliceWord]
    have hbit_sq : ((a[m].eval env).val) ^ 2 = (a[m].eval env).val := by
      rcases f2_cases (a[m].eval env) with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
    have hrem : wordVal env (sliceWord a (m + 1) (15 - m) (by omega)) =
        wordVal env (sliceWord a (m + 1) (16 - (m + 1)) (by omega)) := by
      have heq : 15 - m = 16 - (m + 1) := by omega
      calc wordVal env (sliceWord a (m + 1) (15 - m) (by omega))
          = wordVal env ((sliceWord a (m + 1) (15 - m) (by omega)).cast heq) :=
              (wordVal_cast env _ heq).symm
        _ = wordVal env (sliceWord a (m + 1) (16 - (m + 1)) (by omega)) := by
              apply wordVal_ext; intro i hi; simp [sliceWord]
    rw [hcast] at hsp
    rw [hprev, hsp, h1bit]
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [hrem]
    have hpow1 : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    have hpow2 : 2 ^ (2 * m + 2) = 4 * 2 ^ (2 * m) := by rw [pow_add]; ring
    rw [hpow1, hpow2]
    have hsq : ((a[m].eval env).val + 2 ^ 1 * wordVal env (sliceWord a (m + 1) (16 - (m + 1)) (by omega))) ^ 2 =
        (a[m].eval env).val ^ 2 +
        4 * ((a[m].eval env).val * wordVal env (sliceWord a (m + 1) (16 - (m + 1)) (by omega))) +
        4 * (wordVal env (sliceWord a (m + 1) (16 - (m + 1)) (by omega))) ^ 2 := by ring
    rw [hsq, hbit_sq]
    ring

theorem sqr16CrossRows_sound (env : Environment K) (a : Word 16) :
    ∀ (j : ℕ) (hj : j ≤ 15),
      soundJudge env (sqr16CrossRows a j hj) (fun out =>
        listWordVal env out.1 =
          (∑ i : Fin j, 2 ^ (2 * i.val + 2) *
            ((a[i.val].eval env).val * wordVal env (sliceWord a (i.val + 1) (15 - i.val) (by omega)))) ∧
        ListMasked env ((List.range j).map (fun i => placeMask (2 * i + 2) (15 - i))) out.1)
  | 0, _ => soundJudge.pure _ ⟨by simp [listWordVal], trivial⟩
  | j + 1, hj =>
    soundJudge.bind (sqr16CrossRows_sound env a j (by omega)) fun prev hprev =>
    soundJudge.bind (maskWord_sound env a[j] (sliceWord a (j + 1) (15 - j) (by omega))) fun row hrow =>
    soundJudge.pure _ ⟨by
      rw [listWordVal_append, hprev.1]
      simp only [listWordVal, add_zero, wordVal_placeWord, hrow, Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last],
      by
        dsimp only
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact listMasked_append env _ _ _ _ hprev.2
          ⟨masked_placeWord env 32 (2 * j + 2) row (by omega), trivial⟩⟩

theorem sqr16CrossRows_complete (env : ProverEnvironment K) (a : Word 16) :
    ∀ (j : ℕ) (hj : j ≤ 15),
      completeJudge env (sqr16CrossRows a j hj) (fun out =>
        listWordVal env.toEnvironment out.1 =
          (∑ i : Fin j, 2 ^ (2 * i.val + 2) *
            ((a[i.val].eval env.toEnvironment).val *
              wordVal env.toEnvironment (sliceWord a (i.val + 1) (15 - i.val) (by omega)))) ∧
        ListMasked env.toEnvironment
          ((List.range j).map (fun i => placeMask (2 * i + 2) (15 - i))) out.1)
  | 0, _ => completeJudge.pure _ ⟨by simp [listWordVal], trivial⟩
  | j + 1, hj =>
    completeJudge.bind (sqr16CrossRows_complete env a j (by omega)) fun prev hprev =>
    completeJudge.bind (maskWord_complete env a[j] (sliceWord a (j + 1) (15 - j) (by omega)))
      fun row hrow =>
    completeJudge.pure _ ⟨by
      rw [listWordVal_append, hprev.1]
      simp only [listWordVal, add_zero, wordVal_placeWord, hrow, Fin.sum_univ_castSucc,
        Fin.val_castSucc, Fin.val_last],
      by
        dsimp only
        rw [List.range_succ, List.map_append, List.map_singleton]
        exact listMasked_append env.toEnvironment _ _ _ _ hprev.2
          ⟨masked_placeWord env.toEnvironment 32 (2 * j + 2) row (by omega), trivial⟩⟩

private theorem sqr16_sum_eq (env : Environment K) (a : Word 16) :
    wordVal env (sqrDiagWord a) +
      (∑ i : Fin 15, 2 ^ (2 * i.val + 2) *
        ((a[i.val].eval env).val * wordVal env (sliceWord a (i.val + 1) (15 - i.val) (by omega)))) =
      wordVal env a * wordVal env a := by
  have h := sqr_decomp env a 15 (le_refl 15)
  rw [wordVal_slice_full, sq] at h
  have h15 : wordVal env (sliceWord a 15 (16 - 15) (by omega)) = (a[15].eval env).val := by
    rw [wordVal_pop]; simp [wordVal_zero_n, sliceWord]
  have hbit15 : ((a[15].eval env).val) ^ 2 = (a[15].eval env).val := by
    rcases f2_cases (a[15].eval env) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [h15, hbit15] at h
  rw [wordVal_sqrDiagWord, sqrDiagVal, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  linarith

private theorem wallaceReachesEnd_sqr16 : wallaceReachesEnd 32 7 sqr16Masks = true := by decide

theorem schoolSqr16_cost (a : Word 16) :
    CostIs (schoolSqr16 a) ⟨schoolSqr16Cost, schoolSqr16Cost⟩ :=
  costIs_eq (CostIs.bind (sqr16CrossRows_cost a 15 (le_refl 15)) fun cross =>
    wallaceReduce_cost 7 sqr16Masks ⟨sqrDiagWord a :: cross.1, by simp [sqr16Masks, cross.2]⟩)
    (by simp [schoolSqr16Cost, count_add_mk])

theorem schoolSqr16_elab (a : Word 16) :
    ElabSpec (schoolSqr16 a) schoolSqr16Cost :=
  ElabSpec.bind (sqr16CrossRows_elab a 15 (le_refl 15)) fun cross =>
    wallaceReduce_elab 7 sqr16Masks ⟨sqrDiagWord a :: cross.1, by simp [sqr16Masks, cross.2]⟩

theorem schoolSqr16_checked {aff : Prop} (a : Word 16) (ha : aff → GF2Core.AffineW a) :
    Checked aff (schoolSqr16 a) GF2Core.AffineW :=
  Checked.bind (sqr16CrossRows_checked a ha 15 (le_refl 15)) fun cross hcross =>
    wallaceReduce_checked 7 sqr16Masks ⟨sqrDiagWord a :: cross.1, by simp [sqr16Masks, cross.2]⟩
      fun h w hmem => by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h1
        · exact affine_sqrDiagWord (ha h)
        · exact hcross h w h1

theorem schoolSqr16_safe {k : ℕ} (a : Word 16) (ha : ReadsW k a) :
    Safe k (schoolSqr16 a) (fun k' out => ReadsW k' out) :=
  Safe.bind (sqr16CrossRows_safe a ha 15 (le_refl 15)) fun k1 hk1 cross hcross =>
    wallaceReduce_safe 7 sqr16Masks ⟨sqrDiagWord a :: cross.1, by simp [sqr16Masks, cross.2]⟩
      fun w hmem => by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | h1
        · exact reads_sqrDiagWord (fun i hi => (ha i hi).mono hk1)
        · exact hcross w h1

theorem schoolSqr16_sound (env : Environment K) (a : Word 16) :
    soundJudge env (schoolSqr16 a) (fun out => wordVal env out = wordVal env a * wordVal env a) :=
  soundJudge.bind (sqr16CrossRows_sound env a 15 (le_refl 15)) fun cross hcross =>
    soundJudge.weaken (wallaceReduce_sound env 7 sqr16Masks
      ⟨sqrDiagWord a :: cross.1, by simp [sqr16Masks, cross.2]⟩
      wallaceReachesEnd_sqr16 ⟨masked_sqrDiagWord env a, hcross.2⟩ (by
        simp only [listWordVal, hcross.1, sqr16_sum_eq]
        calc wordVal env a * wordVal env a < 2 ^ 16 * 2 ^ 16 :=
              Nat.mul_lt_mul'' (wordVal_lt env a) (wordVal_lt env a)
          _ = 2 ^ 32 := by norm_num))
      fun out hout => by
        simp only [listWordVal, hcross.1, sqr16_sum_eq] at hout
        exact hout

theorem schoolSqr16_complete (env : ProverEnvironment K) (a : Word 16) :
    completeJudge env (schoolSqr16 a) (fun out =>
      wordVal env.toEnvironment out = wordVal env.toEnvironment a * wordVal env.toEnvironment a) :=
  completeJudge.bind (sqr16CrossRows_complete env a 15 (le_refl 15)) fun cross hcross =>
    completeJudge.weaken (wallaceReduce_complete env 7 sqr16Masks
      ⟨sqrDiagWord a :: cross.1, by simp [sqr16Masks, cross.2]⟩
      wallaceReachesEnd_sqr16 ⟨masked_sqrDiagWord env.toEnvironment a, hcross.2⟩ (by
        simp only [listWordVal, hcross.1, sqr16_sum_eq]
        calc wordVal env.toEnvironment a * wordVal env.toEnvironment a < 2 ^ 16 * 2 ^ 16 :=
              Nat.mul_lt_mul'' (wordVal_lt env.toEnvironment a) (wordVal_lt env.toEnvironment a)
          _ = 2 ^ 32 := by norm_num))
      fun out hout => by
        simp only [listWordVal, hcross.1, sqr16_sum_eq] at hout
        exact hout

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Karatsuba
