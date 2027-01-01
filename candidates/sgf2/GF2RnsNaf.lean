import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.GF2RnsMul
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section


/-!
# NAF Constant Multiplication Rows for `pow2` and `mers` (`GF2RnsNaf`)

Provides Non-Adjacent Form (NAF) constant-multiplication row generators:
- `nafPow2Rows`: reduces `negModConst .pow2 48 q` from `34` rows to `7` rows.
- `nafMersRows`: reduces `negModConst .mers w q` across the 11 Mersenne moduli from `118` rows to `75` rows.
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsNaf

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul

set_option linter.unusedVariables false

/-! ## 1. Pure NAF Digit Decomposition -/

def nafDigitsAux : ℕ → ℕ → ℕ → List (ℕ × Bool) × ℕ
  | 0, _, n => ([], n)
  | k + 1, bit, n =>
    if n % 2 = 1 then
      if n % 4 = 3 then
        let res := nafDigitsAux k (bit + 1) ((n + 1) / 2)
        ((bit, true) :: res.1, res.2)
      else
        let res := nafDigitsAux k (bit + 1) ((n - 1) / 2)
        ((bit, false) :: res.1, res.2)
    else
      nafDigitsAux k (bit + 1) (n / 2)

def nafVal : List (ℕ × Bool) → ℤ
  | [] => 0
  | (b, neg) :: l => (if neg then -(2 ^ b : ℤ) else (2 ^ b : ℤ)) + nafVal l

theorem nafDigitsAux_bounds :
    ∀ (k bit n : ℕ) (p : ℕ × Bool), p ∈ (nafDigitsAux k bit n).1 → bit ≤ p.1 ∧ p.1 < bit + k
  | 0, _, _, _, hp => by simp [nafDigitsAux] at hp
  | k + 1, bit, n, p, hp => by
    simp only [nafDigitsAux] at hp
    split_ifs at hp with h1 h2
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨le_rfl, by omega⟩
      · have h := nafDigitsAux_bounds k (bit + 1) ((n + 1) / 2) p hp
        omega
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨le_rfl, by omega⟩
      · have h := nafDigitsAux_bounds k (bit + 1) ((n - 1) / 2) p hp
        omega
    · have h := nafDigitsAux_bounds k (bit + 1) (n / 2) p hp
      omega

theorem nafDigitsAux_val :
    ∀ (k bit n : ℕ),
      nafVal (nafDigitsAux k bit n).1 + ((nafDigitsAux k bit n).2 : ℤ) * (2 ^ (bit + k) : ℤ) =
        (n : ℤ) * (2 ^ bit : ℤ)
  | 0, bit, n => by simp [nafDigitsAux, nafVal]
  | k + 1, bit, n => by
    simp only [nafDigitsAux]
    split_ifs with h1 h2
    · have ih := nafDigitsAux_val k (bit + 1) ((n + 1) / 2)
      simp only [nafVal]
      have hdiv : 2 * ((n + 1) / 2) = n + 1 := by omega
      have hpow1 : (2 ^ (bit + (k + 1)) : ℤ) = (2 ^ (bit + 1 + k) : ℤ) := by ring_nf
      have hpow2 : (2 ^ (bit + 1) : ℤ) = 2 * (2 ^ bit : ℤ) := by rw [pow_succ]; ring
      rw [hpow1]
      have hdivZ : (2 : ℤ) * (((n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) + 1 := by exact_mod_cast hdiv
      calc -(2 ^ bit : ℤ) + nafVal (nafDigitsAux k (bit + 1) ((n + 1) / 2)).1 +
            ((nafDigitsAux k (bit + 1) ((n + 1) / 2)).2 : ℤ) * (2 ^ (bit + 1 + k) : ℤ)
          = -(2 ^ bit : ℤ) + (((n + 1) / 2 : ℕ) : ℤ) * (2 ^ (bit + 1) : ℤ) := by linarith
        _ = -(2 ^ bit : ℤ) + (2 * (((n + 1) / 2 : ℕ) : ℤ)) * (2 ^ bit : ℤ) := by rw [hpow2]; ring
        _ = (n : ℤ) * (2 ^ bit : ℤ) := by rw [hdivZ]; ring
    · have ih := nafDigitsAux_val k (bit + 1) ((n - 1) / 2)
      simp only [nafVal]
      have hdiv : 2 * ((n - 1) / 2) = n - 1 := by omega
      have hpow1 : (2 ^ (bit + (k + 1)) : ℤ) = (2 ^ (bit + 1 + k) : ℤ) := by ring_nf
      have hpow2 : (2 ^ (bit + 1) : ℤ) = 2 * (2 ^ bit : ℤ) := by rw [pow_succ]; ring
      rw [hpow1]
      have hdivZ : (2 : ℤ) * (((n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) - 1 := by
        have h1 : 2 * ((n - 1) / 2) + 1 = n := by omega
        have h2 : (2 : ℤ) * (((n - 1) / 2 : ℕ) : ℤ) + 1 = (n : ℤ) := by exact_mod_cast h1
        linarith
      calc (2 ^ bit : ℤ) + nafVal (nafDigitsAux k (bit + 1) ((n - 1) / 2)).1 +
            ((nafDigitsAux k (bit + 1) ((n - 1) / 2)).2 : ℤ) * (2 ^ (bit + 1 + k) : ℤ)
          = (2 ^ bit : ℤ) + (((n - 1) / 2 : ℕ) : ℤ) * (2 ^ (bit + 1) : ℤ) := by linarith
        _ = (2 ^ bit : ℤ) + (2 * (((n - 1) / 2 : ℕ) : ℤ)) * (2 ^ bit : ℤ) := by rw [hpow2]; ring
        _ = (n : ℤ) * (2 ^ bit : ℤ) := by rw [hdivZ]; ring
    · have ih := nafDigitsAux_val k (bit + 1) (n / 2)
      have hdiv : 2 * (n / 2) = n := by omega
      have hpow1 : (2 ^ (bit + (k + 1)) : ℤ) = (2 ^ (bit + 1 + k) : ℤ) := by ring_nf
      have hpow2 : (2 ^ (bit + 1) : ℤ) = 2 * (2 ^ bit : ℤ) := by rw [pow_succ]; ring
      rw [hpow1]
      have hdivZ : (2 : ℤ) * ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
      calc nafVal (nafDigitsAux k (bit + 1) (n / 2)).1 +
            ((nafDigitsAux k (bit + 1) (n / 2)).2 : ℤ) * (2 ^ (bit + 1 + k) : ℤ)
          = ((n / 2 : ℕ) : ℤ) * (2 ^ (bit + 1) : ℤ) := ih
        _ = (2 * ((n / 2 : ℕ) : ℤ)) * (2 ^ bit : ℤ) := by rw [hpow2]; ring
        _ = (n : ℤ) * (2 ^ bit : ℤ) := by rw [hdivZ]

theorem nafDigitsAux_rem_le :
    ∀ (k bit n : ℕ), n ≤ 2 ^ k → (nafDigitsAux k bit n).2 ≤ 1
  | 0, _, n, hn => by simp [nafDigitsAux]; omega
  | k + 1, bit, n, hn => by
    simp only [nafDigitsAux]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    split_ifs with h1 h2
    · exact nafDigitsAux_rem_le k (bit + 1) ((n + 1) / 2) (by omega)
    · exact nafDigitsAux_rem_le k (bit + 1) ((n - 1) / 2) (by omega)
    · exact nafDigitsAux_rem_le k (bit + 1) (n / 2) (by omega)

private theorem wordVal_notWord_pow2 (env : Environment K) {w : ℕ} (x : Word w) :
    (wordVal env (notWord x) : ℤ) ≡ -(wordVal env x : ℤ) - 1 [ZMOD (2 ^ w : ℤ)] := by
  have hn : (wordVal env (notWord x) : ℤ) + (wordVal env x : ℤ) + 1 = (2 ^ w : ℤ) := by
    exact_mod_cast wordVal_notWord env x
  rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩; linarith


private theorem wordVal_notWord_mers (env : Environment K) {w : ℕ} (x : Word w) :
    (wordVal env (notWord x) : ℤ) ≡ -(wordVal env x : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hn : (wordVal env (notWord x) : ℤ) + (wordVal env x : ℤ) + 1 = (2 ^ w : ℤ) := by
    exact_mod_cast wordVal_notWord env x
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have hm : ((2 ^ w - 1 : ℕ) : ℤ) = (2 ^ w : ℤ) - 1 := by zify [h1]
  rw [Int.modEq_iff_dvd]; refine ⟨-1, ?_⟩; simp only [modVal, hm]; linarith

/-! ## 2. `nafPow2Rows` -/

def nafPow2Row {w : ℕ} (a : Word w) : ℕ × Bool → Word w
  | (b, false) => shlTruncWord b a
  | (b, true) => notWord (shlTruncWord b a)

def nafPow2Rows (c : ℕ) {w : ℕ} (a : Word w) : List (Word w) :=
  (nafDigitsAux w 0 c).1.map (nafPow2Row a)

def nafPow2RowCount (w c : ℕ) : ℕ :=
  (nafDigitsAux w 0 c).1.length

def nafPow2Bias (w c : ℕ) : ℤ :=
  -((nafDigitsAux w 0 c).1.countP (·.2) : ℤ)

theorem nafPow2Rows_len (c : ℕ) {w : ℕ} (a : Word w) :
    (nafPow2Rows c a).length = nafPow2RowCount w c := by
  simp [nafPow2Rows, nafPow2RowCount]

theorem affine_nafPow2Rows (c : ℕ) {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) :
    ∀ x ∈ nafPow2Rows c a, GF2Core.AffineW x := by
  intro x hx
  simp only [nafPow2Rows, List.mem_map] at hx
  rcases hx with ⟨⟨b, neg⟩, _, rfl⟩
  cases neg
  · exact affine_shlTruncWord b ha
  · exact affine_notWord (affine_shlTruncWord b ha)

theorem reads_nafPow2Rows {m : ℕ} (c : ℕ) {w : ℕ} {a : Word w} (ha : ReadsW m a) :
    ∀ x ∈ nafPow2Rows c a, ReadsW m x := by
  intro x hx
  simp only [nafPow2Rows, List.mem_map] at hx
  rcases hx with ⟨⟨b, neg⟩, _, rfl⟩
  cases neg
  · exact reads_shlTruncWord b ha
  · exact reads_notWord (reads_shlTruncWord b ha)

private theorem listWordSum_nafPow2_map (env : Environment K) {w : ℕ} (a : Word w) :
    ∀ (ds : List (ℕ × Bool)), (∀ p ∈ ds, p.1 < w) →
      listWordSum env (ds.map (nafPow2Row a)) + (ds.countP (·.2) : ℤ) ≡
        nafVal ds * (wordVal env a : ℤ) [ZMOD (2 ^ w : ℤ)]
  | [], _ => by simp [listWordSum, nafVal]
  | (b, neg) :: ds, hds => by
    have hb : b < w := hds (b, neg) (List.mem_cons_self ..)
    have ih := listWordSum_nafPow2_map env a ds (fun p hp => hds p (List.mem_cons_of_mem _ hp))
    have hsh := wordVal_shlTruncWord_mod env b (le_of_lt hb) a
    cases neg
    · simp only [List.map_cons, nafPow2Row, listWordSum, List.countP_cons, Bool.false_eq_true,
        ↓reduceIte, Nat.add_zero, nafVal]
      have hcomb := hsh.add ih
      convert hcomb using 1 <;> ring
    · simp only [List.map_cons, nafPow2Row, listWordSum, List.countP_cons, ↓reduceIte,
        Nat.cast_add, Nat.cast_one, nafVal]
      have hnot := (wordVal_notWord_pow2 env (shlTruncWord b a)).trans (hsh.neg.sub_right 1)
      have hcomb := hnot.add ih
      have hl : (wordVal env (notWord (shlTruncWord b a)) : ℤ) + listWordSum env (ds.map (nafPow2Row a)) +
          ((ds.countP (·.2) : ℤ) + 1) =
          (wordVal env (notWord (shlTruncWord b a)) : ℤ) + (listWordSum env (ds.map (nafPow2Row a)) +
          (ds.countP (·.2) : ℤ)) + 1 := by ring
      have hr : -(2 ^ b * (wordVal env a : ℤ)) - 1 + nafVal ds * (wordVal env a : ℤ) =
          (-(2 ^ b : ℤ) + nafVal ds) * (wordVal env a : ℤ) - 1 := by ring
      have hcomb2 := hcomb.add_right 1
      have hr2 : (-(2 ^ b : ℤ) + nafVal ds) * (wordVal env a : ℤ) =
          -(2 ^ b * (wordVal env a : ℤ)) - 1 + nafVal ds * (wordVal env a : ℤ) + 1 := by ring
      rw [← hl] at hcomb2
      simpa [hr2] using hcomb2

theorem listWordSum_nafPow2Rows (env : Environment K) {w : ℕ} (c : ℕ) (a : Word w) :
    listWordSum env (nafPow2Rows c a) - nafPow2Bias w c ≡
      (c : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
  have hmap := listWordSum_nafPow2_map env a (nafDigitsAux w 0 c).1
    (fun p hp => by simpa using (nafDigitsAux_bounds w 0 c p hp).2)
  have hval := nafDigitsAux_val w 0 c
  simp only [zero_add, pow_zero, mul_one] at hval
  have hmod : nafVal (nafDigitsAux w 0 c).1 ≡ (c : ℤ) [ZMOD (2 ^ w : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨((nafDigitsAux w 0 c).2 : ℤ), ?_⟩
    linarith
  have hres := hmap.trans (hmod.mul_right (wordVal env a : ℤ))
  simpa [nafPow2Rows, nafPow2Bias, modVal, sub_neg_eq_add] using hres

/-! ## 3. `nafMersRows` -/

def nafMersRow {w : ℕ} (a : Word w) : ℕ × Bool → Word w
  | (b, false) => if h : b < w then rotlWord b h a else a
  | (b, true) => notWord (if h : b < w then rotlWord b h a else a)

def nafMersRowsRaw {w : ℕ} (r : ℕ) (a : Word w) : List (Word w) :=
  let res := nafDigitsAux w 0 r
  let rows := res.1.map (nafMersRow a)
  if res.2 = 0 then rows else a :: rows

def nafMersRowCountRaw (w r : ℕ) : ℕ :=
  let res := nafDigitsAux w 0 r
  res.1.length + (if res.2 = 0 then 0 else 1)

def nafMersRows {w : ℕ} (c : ℕ) (a : Word w) : List (Word w) :=
  let m := 2 ^ w - 1
  let r := c % m
  let negR := m - r
  if nafMersRowCountRaw w r ≤ nafMersRowCountRaw w negR then
    nafMersRowsRaw r a
  else
    nafMersRowsRaw negR (notWord a)

def nafMersRowCount (w c : ℕ) : ℕ :=
  let m := 2 ^ w - 1
  let r := c % m
  let negR := m - r
  min (nafMersRowCountRaw w r) (nafMersRowCountRaw w negR)

private theorem nafMersRowsRaw_len {w : ℕ} (r : ℕ) (a : Word w) :
    (nafMersRowsRaw r a).length = nafMersRowCountRaw w r := by
  unfold nafMersRowsRaw nafMersRowCountRaw
  dsimp only []
  split_ifs <;> simp [List.length_map]

theorem nafMersRows_len {w : ℕ} (c : ℕ) (a : Word w) :
    (nafMersRows c a).length = nafMersRowCount w c := by
  unfold nafMersRows nafMersRowCount
  dsimp only []
  split_ifs with h
  · rw [nafMersRowsRaw_len, Nat.min_eq_left h]
  · rw [nafMersRowsRaw_len, Nat.min_eq_right (by omega)]

private theorem affine_nafMersRowsRaw {w : ℕ} (r : ℕ) {a : Word w} (ha : GF2Core.AffineW a) :
    ∀ x ∈ nafMersRowsRaw r a, GF2Core.AffineW x := by
  intro x hx
  unfold nafMersRowsRaw at hx
  dsimp only [] at hx
  have hmap : ∀ y ∈ (nafDigitsAux w 0 r).1.map (nafMersRow a), GF2Core.AffineW y := by
    intro y hy
    simp only [List.mem_map] at hy
    rcases hy with ⟨⟨b, neg⟩, _, rfl⟩
    cases neg <;> simp only [nafMersRow]
    · split_ifs with h
      · exact affine_rotlWord b h ha
      · exact ha
    · apply affine_notWord
      split_ifs with h
      · exact affine_rotlWord b h ha
      · exact ha
  split_ifs at hx
  · exact hmap x hx
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact hmap x hx

theorem affine_nafMersRows {w : ℕ} (c : ℕ) {a : Word w} (ha : GF2Core.AffineW a) :
    ∀ x ∈ nafMersRows c a, GF2Core.AffineW x := by
  unfold nafMersRows
  dsimp only []
  split_ifs
  · exact affine_nafMersRowsRaw _ ha
  · exact affine_nafMersRowsRaw _ (affine_notWord ha)

private theorem reads_nafMersRowsRaw {m w : ℕ} (r : ℕ) {a : Word w} (ha : ReadsW m a) :
    ∀ x ∈ nafMersRowsRaw r a, ReadsW m x := by
  intro x hx
  unfold nafMersRowsRaw at hx
  dsimp only [] at hx
  have hmap : ∀ y ∈ (nafDigitsAux w 0 r).1.map (nafMersRow a), ReadsW m y := by
    intro y hy
    simp only [List.mem_map] at hy
    rcases hy with ⟨⟨b, neg⟩, _, rfl⟩
    cases neg <;> simp only [nafMersRow]
    · split_ifs with h
      · exact reads_rotlWord b h ha
      · exact ha
    · apply reads_notWord
      split_ifs with h
      · exact reads_rotlWord b h ha
      · exact ha
  split_ifs at hx
  · exact hmap x hx
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact hmap x hx

theorem reads_nafMersRows {m w : ℕ} (c : ℕ) {a : Word w} (ha : ReadsW m a) :
    ∀ x ∈ nafMersRows c a, ReadsW m x := by
  unfold nafMersRows
  dsimp only []
  split_ifs
  · exact reads_nafMersRowsRaw _ ha
  · exact reads_nafMersRowsRaw _ (reads_notWord ha)

private theorem listWordSum_nafMers_map (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    ∀ (ds : List (ℕ × Bool)), (∀ p ∈ ds, p.1 < w) →
      listWordSum env (ds.map (nafMersRow a)) ≡
        nafVal ds * (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)]
  | [], _ => by simp [listWordSum, nafVal]
  | (b, neg) :: ds, hds => by
    have hb : b < w := hds (b, neg) (List.mem_cons_self ..)
    have ih := listWordSum_nafMers_map env hw a ds (fun p hp => hds p (List.mem_cons_of_mem _ hp))
    have hrot : (wordVal env (rotlWord b hb a) : ℤ) ≡ (2 ^ b : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] :=
      by simpa [modVal] using wordVal_rotlWord_mod env b hb a
    cases neg
    · simp only [List.map_cons, nafMersRow, dif_pos hb, listWordSum, nafVal]
      have hcomb := hrot.add ih
      have hr : ((if false = true then -(2 ^ b : ℤ) else (2 ^ b : ℤ)) + nafVal ds) * (wordVal env a : ℤ) =
        2 ^ b * (wordVal env a : ℤ) + nafVal ds * (wordVal env a : ℤ) := by simp; ring
      rw [hr]; exact hcomb
    · simp only [List.map_cons, nafMersRow, dif_pos hb, listWordSum, nafVal]
      have hnot := (wordVal_notWord_mers env _).trans hrot.neg
      have hcomb := hnot.add ih
      have hr : ((if True then -(2 ^ b : ℤ) else (2 ^ b : ℤ)) + nafVal ds) * (wordVal env a : ℤ) =
        -(2 ^ b * (wordVal env a : ℤ)) + nafVal ds * (wordVal env a : ℤ) := by simp; ring
      rw [hr]; exact hcomb

private theorem listWordSum_nafMersRowsRaw (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (r : ℕ) (hr_le : r ≤ 2 ^ w) (a : Word w) :
    listWordSum env (nafMersRowsRaw r a) ≡
      (r : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  unfold nafMersRowsRaw
  dsimp only []
  have hrem_le := nafDigitsAux_rem_le w 0 r hr_le
  have hmap := listWordSum_nafMers_map env hw a (nafDigitsAux w 0 r).1
    (fun p hp => by simpa using (nafDigitsAux_bounds w 0 r p hp).2)
  have hval := nafDigitsAux_val w 0 r
  simp only [zero_add, pow_zero, mul_one] at hval
  have hpow2_mers : (2 ^ w : ℤ) ≡ 1 [ZMOD (modVal .mers w : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    simp only [modVal]
    have hcast : ((2 ^ w - 1 : ℕ) : ℤ) = (2 ^ w : ℤ) - 1 := by zify [h1]
    rw [hcast]; ring
  split_ifs with hrem
  · have hmod : nafVal (nafDigitsAux w 0 r).1 ≡ (r : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
      rw [hrem] at hval; simp only [Nat.cast_zero, zero_mul, add_zero] at hval
      rw [hval]
    exact hmap.trans (hmod.mul_right (wordVal env a : ℤ))
  · have hrem1 : (nafDigitsAux w 0 r).2 = 1 := by omega
    rw [hrem1] at hval
    have hmod : (1 : ℤ) + nafVal (nafDigitsAux w 0 r).1 ≡ (r : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
      have h2 := hpow2_mers.symm.add_right (nafVal (nafDigitsAux w 0 r).1)
      calc (1 : ℤ) + nafVal (nafDigitsAux w 0 r).1
          ≡ (2 ^ w : ℤ) + nafVal (nafDigitsAux w 0 r).1 [ZMOD (modVal .mers w : ℤ)] := h2
        _ = (r : ℤ) := by rw [← hval]; simp only [Nat.cast_one, one_mul]; ring
    simp only [listWordSum]
    have hcomb := (Int.ModEq.refl (wordVal env a : ℤ)).add hmap
    have hcomb2 : (wordVal env a : ℤ) + nafVal (nafDigitsAux w 0 r).1 * (wordVal env a : ℤ) =
        ((1 : ℤ) + nafVal (nafDigitsAux w 0 r).1) * (wordVal env a : ℤ) := by ring
    rw [hcomb2] at hcomb
    exact hcomb.trans (hmod.mul_right (wordVal env a : ℤ))

theorem listWordSum_nafMersRows (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a : Word w) :
    listWordSum env (nafMersRows c a) ≡
      (c : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  unfold nafMersRows
  dsimp only []
  set m := 2 ^ w - 1
  set r := c % m
  set negR := m - r
  have hm_pos : 0 < m := modVal_pos .mers hw
  have hr_lt : r < m := Nat.mod_lt c hm_pos
  have hr_le : r ≤ 2 ^ w := by omega
  have hnegR_le : negR ≤ 2 ^ w := by omega
  have hc_mod : (r : ℤ) ≡ (c : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨((c / m : ℕ) : ℤ), ?_⟩
    have hd := Nat.div_add_mod c m
    have hz : ((c / m : ℕ) : ℤ) * (m : ℤ) + (r : ℤ) = (c : ℤ) := by
      exact_mod_cast (by simpa [r, m, mul_comm] using hd)
    simp only [modVal]; linarith
  split_ifs
  · exact (listWordSum_nafMersRowsRaw env hw r hr_le a).trans (hc_mod.mul_right _)
  · have hraw := listWordSum_nafMersRowsRaw env hw negR hnegR_le (notWord a)
    have hnot := wordVal_notWord_mers env a
    have hneg_mod : (negR : ℤ) ≡ -(r : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      have hsum : (negR : ℤ) + (r : ℤ) = (m : ℤ) := by exact_mod_cast (show negR + r = m by omega)
      have hcast : (negR : ℤ) = (m : ℤ) - (r : ℤ) := by linarith
      have hmz : (m : ℤ) = (modVal .mers w : ℤ) := rfl
      linarith
    have hmul := hraw.trans (hneg_mod.mul hnot)
    have hneg_mul : (-(r : ℤ)) * (-(wordVal env a : ℤ)) = (r : ℤ) * (wordVal env a : ℤ) := by ring
    rw [hneg_mul] at hmul
    exact hmul.trans (hc_mod.mul_right _)


/-! ## 4. `nafFermRows` -/

private theorem wordVal_notWord_ferm (env : Environment K) {w : ℕ} (x : Word w) :
    (wordVal env (notWord x) : ℤ) ≡ -(wordVal env x : ℤ) - 2 [ZMOD (modVal .ferm w : ℤ)] := by
  have hnw := wordVal_notWord env x
  rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
  exact ⟨-1, by zify at hnw; linarith⟩

def nafFermLoRow {w : ℕ} (lo : Word w) : ℕ × Bool → Word w
  | (b, false) => if hb : b < w then negRotlWord b hb lo else lo
  | (b, true) => if hb : b < w then negRotlWord b hb (notWord lo) else notWord lo

def nafFermLoRows {w : ℕ} (d : ℕ) (lo : Word w) : List (Word w) :=
  let res := nafDigitsAux w 0 d
  if res.2 = 0 then res.1.map (nafFermLoRow lo)
  else notWord lo :: res.1.map (nafFermLoRow lo)

def nafFermLoRowCount (w d : ℕ) : ℕ :=
  let res := nafDigitsAux w 0 d
  res.1.length + (if res.2 = 0 then 0 else 1)

theorem nafFermLoRows_len {w : ℕ} (d : ℕ) (lo : Word w) :
    (nafFermLoRows d lo).length = nafFermLoRowCount w d := by
  unfold nafFermLoRows nafFermLoRowCount
  dsimp only []
  split_ifs <;> simp [List.length_map]

def nafFermLoMapBias : List (ℕ × Bool) → ℤ
  | [] => 0
  | (b, false) :: l => ((2 ^ b : ℤ) - 1) + nafFermLoMapBias l
  | (b, true) :: l => (-(2 ^ b : ℤ) - 1) + nafFermLoMapBias l

def nafFermLoBias (w d : ℕ) : ℤ :=
  let res := nafDigitsAux w 0 d
  nafFermLoMapBias res.1 + (if res.2 = 0 then 0 else -2)

theorem affine_nafFermLoRows {w : ℕ} (d : ℕ) {lo : Word w} (ha : GF2Core.AffineW lo) :
    ∀ x ∈ nafFermLoRows d lo, GF2Core.AffineW x := by
  intro x hx
  unfold nafFermLoRows at hx
  dsimp only [] at hx
  have hmap : ∀ y ∈ (nafDigitsAux w 0 d).1.map (nafFermLoRow lo), GF2Core.AffineW y := by
    intro y hy
    simp only [List.mem_map] at hy
    rcases hy with ⟨⟨b, neg⟩, _, rfl⟩
    cases neg <;> simp only [nafFermLoRow]
    · split_ifs with h
      · exact affine_negRotlWord b h ha
      · exact ha
    · split_ifs with h
      · exact affine_negRotlWord b h (affine_notWord ha)
      · exact affine_notWord ha
  split_ifs at hx
  · exact hmap x hx
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact affine_notWord ha
    · exact hmap x hx

theorem reads_nafFermLoRows {m w : ℕ} (d : ℕ) {lo : Word w} (ha : ReadsW m lo) :
    ∀ x ∈ nafFermLoRows d lo, ReadsW m x := by
  intro x hx
  unfold nafFermLoRows at hx
  dsimp only [] at hx
  have hmap : ∀ y ∈ (nafDigitsAux w 0 d).1.map (nafFermLoRow lo), ReadsW m y := by
    intro y hy
    simp only [List.mem_map] at hy
    rcases hy with ⟨⟨b, neg⟩, _, rfl⟩
    cases neg <;> simp only [nafFermLoRow]
    · split_ifs with h
      · exact reads_negRotlWord b h ha
      · exact ha
    · split_ifs with h
      · exact reads_negRotlWord b h (reads_notWord ha)
      · exact reads_notWord ha
  split_ifs at hx
  · exact hmap x hx
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact reads_notWord ha
    · exact hmap x hx

private theorem listWordSum_nafFermLo_map (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (lo : Word w) :
    ∀ (ds : List (ℕ × Bool)), (∀ p ∈ ds, p.1 < w) →
      listWordSum env (ds.map (nafFermLoRow lo)) ≡
        nafVal ds * (wordVal env lo : ℤ) + nafFermLoMapBias ds [ZMOD (modVal .ferm w : ℤ)]
  | [], _ => by simp [listWordSum, nafVal, nafFermLoMapBias]
  | (b, neg) :: ds, hds => by
    have hb : b < w := hds (b, neg) (List.mem_cons_self ..)
    have ih := listWordSum_nafFermLo_map env hw lo ds (fun p hp => hds p (List.mem_cons_of_mem _ hp))
    cases neg
    · simp only [List.map_cons, nafFermLoRow, dif_pos hb, listWordSum, nafVal, nafFermLoMapBias]
      have hrot := wordVal_negRotlWord_mod env b hb lo
      have hcomb := hrot.add ih
      convert hcomb using 1; simp; ring
    · simp only [List.map_cons, nafFermLoRow, dif_pos hb, listWordSum, nafVal, nafFermLoMapBias]
      have hrot := wordVal_negRotlWord_mod env b hb (notWord lo)
      have hnot := wordVal_notWord_ferm env lo
      have hmul : (2 ^ b : ℤ) * (wordVal env (notWord lo) : ℤ) + ((2 ^ b : ℤ) - 1) ≡
          -(2 ^ b : ℤ) * (wordVal env lo : ℤ) + (-(2 ^ b : ℤ) - 1) [ZMOD (modVal .ferm w : ℤ)] := by
        have h1 := (hnot.mul_left (2 ^ b : ℤ)).add_right ((2 ^ b : ℤ) - 1)
        convert h1 using 1; ring
      have hstep := hrot.trans hmul
      have hcomb := hstep.add ih
      convert hcomb using 1; simp; ring

theorem listWordSum_nafFermLoRows (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (d : ℕ) (hd : d ≤ 2 ^ w) (lo : Word w) :
    listWordSum env (nafFermLoRows d lo) ≡
      (d : ℤ) * (wordVal env lo : ℤ) + nafFermLoBias w d [ZMOD (modVal .ferm w : ℤ)] := by
  unfold nafFermLoRows nafFermLoBias
  dsimp only []
  have hrem_le := nafDigitsAux_rem_le w 0 d hd
  have hmap := listWordSum_nafFermLo_map env hw lo (nafDigitsAux w 0 d).1
    (fun p hp => by simpa using (nafDigitsAux_bounds w 0 d p hp).2)
  have hval := nafDigitsAux_val w 0 d
  simp only [zero_add, pow_zero, mul_one] at hval
  have hpow2_ferm : (2 ^ w : ℤ) ≡ -1 [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-1, by ring⟩
  split_ifs with hrem
  · rw [hrem] at hval; simp only [Nat.cast_zero, zero_mul, add_zero, add_zero] at hval ⊢
    rw [← hval]; exact hmap
  · have hrem1 : (nafDigitsAux w 0 d).2 = 1 := by omega
    rw [hrem1] at hval
    have hnot := wordVal_notWord_ferm env lo
    have hneg_lo : (wordVal env (notWord lo) : ℤ) ≡
        (2 ^ w : ℤ) * (wordVal env lo : ℤ) - 2 [ZMOD (modVal .ferm w : ℤ)] := by
      have h1 := (hpow2_ferm.symm.mul_right (wordVal env lo : ℤ)).sub_right 2
      exact hnot.trans (by convert h1 using 1; ring)
    simp only [listWordSum]
    have hcomb := hneg_lo.add hmap
    convert hcomb using 1
    rw [← hval]; simp only [Nat.cast_one, one_mul]; ring

def nafFermBias (w c : ℕ) : ℤ :=
  let m := 2 ^ w + 1
  let r := c % m
  if r = 0 then 0
  else if r = 2 ^ w then -2
  else
    let negR := m - r
    if r = 1 ∨ nafFermLoRowCount w r ≤ nafFermLoRowCount w negR then
      nafFermLoBias w r + (if negR = 2 ^ w then 1 else 0)
    else
      nafFermLoBias w negR - 2 * (negR : ℤ)

def nafFermRows {w : ℕ} (c : ℕ) (a : Word (w + 1)) : List (Word w) :=
  let m := 2 ^ w + 1
  let r := c % m
  let lo := vpop a
  let hi := a[w]
  if r = 0 then []
  else if r = 2 ^ w then
    [notWord lo, bit0Word w hi]
  else
    let negR := m - r
    if r = 1 ∨ nafFermLoRowCount w r ≤ nafFermLoRowCount w negR then
      let hiRow := if negR = 2 ^ w then bit0Word w ((1 : Wire) + hi) else bitScaleWord w hi negR
      hiRow :: nafFermLoRows r lo
    else
      bitScaleWord w hi negR :: nafFermLoRows negR (notWord lo)

def nafFermRowCount (w c : ℕ) : ℕ :=
  let m := 2 ^ w + 1
  let r := c % m
  if r = 0 then 0
  else if r = 2 ^ w then 2
  else
    let negR := m - r
    if r = 1 ∨ nafFermLoRowCount w r ≤ nafFermLoRowCount w negR then
      1 + nafFermLoRowCount w r
    else
      1 + nafFermLoRowCount w negR

theorem nafFermRows_len {w : ℕ} (c : ℕ) (a : Word (w + 1)) :
    (nafFermRows c a).length = nafFermRowCount w c := by
  unfold nafFermRows nafFermRowCount
  dsimp only []
  split_ifs <;> simp [nafFermLoRows_len, Nat.add_comm]

theorem affine_nafFermRows {w : ℕ} (c : ℕ) {a : Word (w + 1)} (ha : GF2Core.AffineW a) :
    ∀ x ∈ nafFermRows c a, GF2Core.AffineW x := by
  have hlo : GF2Core.AffineW (vpop a) := fun i hi => by simpa [vpop] using ha i (by omega)
  have hhi : Affine a[w] := ha w (by omega)
  unfold nafFermRows; dsimp only []
  by_cases h0 : c % (2 ^ w + 1) = 0
  · simp only [if_pos h0]; intro x hx; cases hx
  · simp only [if_neg h0]
    by_cases h2w : c % (2 ^ w + 1) = 2 ^ w
    · simp only [if_pos h2w]; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact affine_notWord hlo
      · exact affine_bitScaleWord w hhi 1
    · simp only [if_neg h2w]
      by_cases hpop : c % (2 ^ w + 1) = 1 ∨ nafFermLoRowCount w (c % (2 ^ w + 1)) ≤ nafFermLoRowCount w (2 ^ w + 1 - c % (2 ^ w + 1))
      · simp only [if_pos hpop]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · split_ifs
          · exact affine_bitScaleWord w (affine_add (affine_const 1) hhi) 1
          · exact affine_bitScaleWord w hhi _
        · exact affine_nafFermLoRows _ hlo x hx
      · simp only [if_neg hpop]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact affine_bitScaleWord w hhi _
        · exact affine_nafFermLoRows _ (affine_notWord hlo) x hx

theorem reads_nafFermRows {m w : ℕ} (c : ℕ) {a : Word (w + 1)} (ha : ReadsW m a) :
    ∀ x ∈ nafFermRows c a, ReadsW m x := by
  have hlo : ReadsW m (vpop a) := fun i hi => by simpa [vpop] using ha i (by omega)
  have hhi : Reads m a[w] := ha w (by omega)
  unfold nafFermRows; dsimp only []
  by_cases h0 : c % (2 ^ w + 1) = 0
  · simp only [if_pos h0]; intro x hx; cases hx
  · simp only [if_neg h0]
    by_cases h2w : c % (2 ^ w + 1) = 2 ^ w
    · simp only [if_pos h2w]; intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact reads_notWord hlo
      · exact reads_bitScaleWord w hhi 1
    · simp only [if_neg h2w]
      by_cases hpop : c % (2 ^ w + 1) = 1 ∨ nafFermLoRowCount w (c % (2 ^ w + 1)) ≤ nafFermLoRowCount w (2 ^ w + 1 - c % (2 ^ w + 1))
      · simp only [if_pos hpop]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · split_ifs
          · exact reads_bitScaleWord w (Reads.add (Reads.const m 1) hhi) 1
          · exact reads_bitScaleWord w hhi _
        · exact reads_nafFermLoRows _ hlo x hx
      · simp only [if_neg hpop]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact reads_bitScaleWord w hhi _
        · exact reads_nafFermLoRows _ (reads_notWord hlo) x hx

theorem listWordSum_nafFermRows (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a : Word (w + 1)) :
    listWordSum env (nafFermRows c a) ≡
      (c : ℤ) * (wordVal env a : ℤ) + nafFermBias w c [ZMOD (modVal .ferm w : ℤ)] := by
  have hm_pos : 0 < 2 ^ w + 1 := by positivity
  set r := c % (2 ^ w + 1)
  have hr_mod : (r : ℤ) ≡ (c : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast Nat.mod_mod c (2 ^ w + 1)
  have ha_eq : (wordVal env a : ℤ) ≡ (wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    have hv : wordVal env (vpop a) = wordVal env (Vector.pop a) := by unfold vpop; simp [wordVal]
    rw [wordVal_pop env a, ← hv, Int.modEq_iff_dvd,
        show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-((a[w].eval env).val : ℤ), by push_cast; ring⟩
  have hca : (r : ℤ) * ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) ≡
      (c : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .ferm w : ℤ)] := hr_mod.mul ha_eq.symm
  unfold nafFermRows nafFermBias
  dsimp only []
  change listWordSum env (if r = 0 then [] else if r = 2 ^ w then [notWord (vpop a), bit0Word w a[w]] else
    if r = 1 ∨ nafFermLoRowCount w r ≤ nafFermLoRowCount w (2 ^ w + 1 - r) then
      (if 2 ^ w + 1 - r = 2 ^ w then bit0Word w ((1 : Wire) + a[w]) else bitScaleWord w a[w] (2 ^ w + 1 - r)) :: nafFermLoRows r (vpop a)
    else
      bitScaleWord w a[w] (2 ^ w + 1 - r) :: nafFermLoRows (2 ^ w + 1 - r) (notWord (vpop a))) ≡
    (c : ℤ) * (wordVal env a : ℤ) + (if r = 0 then 0 else if r = 2 ^ w then -2 else
    if r = 1 ∨ nafFermLoRowCount w r ≤ nafFermLoRowCount w (2 ^ w + 1 - r) then
      nafFermLoBias w r + (if 2 ^ w + 1 - r = 2 ^ w then 1 else 0)
    else
      nafFermLoBias w (2 ^ w + 1 - r) - 2 * ((2 ^ w + 1 - r : ℕ) : ℤ)) [ZMOD (modVal .ferm w : ℤ)]
  by_cases hr0 : r = 0
  · simp only [if_pos hr0, listWordSum, add_zero]
    have h0 : (0 : ℤ) = (r : ℤ) * ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) := by simp [hr0]
    rw [h0]; exact hca
  · simp only [if_neg hr0]
    by_cases hr2w : r = 2 ^ w
    · simp only [if_pos hr2w, listWordSum, add_zero]
      have hn := wordVal_notWord_ferm env (vpop a)
      have h2w : (2 ^ w : ℤ) ≡ -1 [ZMOD (modVal .ferm w : ℤ)] := by
        rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
        exact ⟨-1, by ring⟩
      have hstep : (wordVal env (notWord (vpop a)) : ℤ) + (wordVal env (bit0Word w a[w]) : ℤ) ≡
          (r : ℤ) * ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) + (-2)
            [ZMOD (modVal .ferm w : ℤ)] := by
        rw [wordVal_bit0Word env hw, hr2w]
        have h1 := hn.add_right ((a[w].eval env).val : ℤ)
        have h2 := (h2w.symm.mul_right ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ))).add_right (-2)
        exact h1.trans (by convert h2 using 1 <;> (push_cast; ring))
      exact hstep.trans (hca.add_right (-2))
    · simp only [if_neg hr2w]
      have hr_lt : r < 2 ^ w := by have := Nat.mod_lt c hm_pos; omega
      have hneg_mod : ((2 ^ w + 1 - r : ℕ) : ℤ) ≡ -(r : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
        have hle : r ≤ 2 ^ w + 1 := by omega
        rw [Int.modEq_iff_dvd, Nat.cast_sub hle]
        exact ⟨-1, by simp [modVal]; ring⟩
      by_cases hpop : r = 1 ∨ nafFermLoRowCount w r ≤ nafFermLoRowCount w (2 ^ w + 1 - r)
      · simp only [if_pos hpop, listWordSum]
        have hlo := listWordSum_nafFermLoRows env hw r (le_of_lt hr_lt) (vpop a)
        by_cases hneg2w : 2 ^ w + 1 - r = 2 ^ w
        · simp only [if_pos hneg2w]
          have hr1 : r = 1 := by omega
          have hhi_val : (wordVal env (bit0Word w ((1 : Wire) + a[w])) : ℤ) = 1 - ((a[w].eval env).val : ℤ) := by
            rw [wordVal_bit0Word env hw]
            simp only [Expression.eval, f2_not_val]
            have hle : (a[w].eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
            rw [Nat.cast_sub hle, Nat.cast_one]
          rw [hhi_val]
          have hcomb := hlo.add_left (1 - ((a[w].eval env).val : ℤ))
          refine (hcomb.trans ?_).trans (hca.add_right _)
          rw [hr1]; simp only [Nat.cast_one, one_mul]; ring_nf; rfl
        · simp only [if_neg hneg2w]
          have hneg_lt : 2 ^ w + 1 - r < 2 ^ w := by omega
          have hhi_val : (wordVal env (bitScaleWord w a[w] (2 ^ w + 1 - r)) : ℤ) =
              ((a[w].eval env).val : ℤ) * ((2 ^ w + 1 - r : ℕ) : ℤ) := by
            rw [wordVal_bitScaleWord, Nat.mod_eq_of_lt hneg_lt, Nat.cast_mul]
          rw [hhi_val]
          have hhi_mod : ((a[w].eval env).val : ℤ) * ((2 ^ w + 1 - r : ℕ) : ℤ) ≡
              -(r : ℤ) * ((a[w].eval env).val : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
            convert hneg_mod.mul_left ((a[w].eval env).val : ℤ) using 1; ring
          have hcomb := hhi_mod.add hlo
          refine (hcomb.trans ?_).trans (hca.add_right _)
          have : -(r : ℤ) * ((a[w].eval env).val : ℤ) + ((r : ℤ) * (wordVal env (vpop a) : ℤ) + nafFermLoBias w r) =
              (r : ℤ) * ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) + (nafFermLoBias w r + 0) := by ring
          rw [this]
      · simp only [if_neg hpop, listWordSum]
        have hneg_lt : 2 ^ w + 1 - r < 2 ^ w := by omega
        have hlo := listWordSum_nafFermLoRows env hw (2 ^ w + 1 - r) (le_of_lt hneg_lt) (notWord (vpop a))
        have hnot := wordVal_notWord_ferm env (vpop a)
        have hlo_mod : ((2 ^ w + 1 - r : ℕ) : ℤ) * (wordVal env (notWord (vpop a)) : ℤ) ≡
            ((2 ^ w + 1 - r : ℕ) : ℤ) * (-(wordVal env (vpop a) : ℤ) - 2) [ZMOD (modVal .ferm w : ℤ)] :=
          hnot.mul_left _
        have hlo2 : ((2 ^ w + 1 - r : ℕ) : ℤ) * (-(wordVal env (vpop a) : ℤ)) ≡
            (r : ℤ) * (wordVal env (vpop a) : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
          convert hneg_mod.mul_right (-(wordVal env (vpop a) : ℤ)) using 1; ring
        have hlo_all : listWordSum env (nafFermLoRows (2 ^ w + 1 - r) (notWord (vpop a))) ≡
            (r : ℤ) * (wordVal env (vpop a) : ℤ) + (nafFermLoBias w (2 ^ w + 1 - r) - 2 * ((2 ^ w + 1 - r : ℕ) : ℤ))
              [ZMOD (modVal .ferm w : ℤ)] := by
          have h1 := hlo.trans (hlo_mod.add_right _)
          have h2 := h1.trans (by
            have hsub := hlo2.sub_right (2 * ((2 ^ w + 1 - r : ℕ) : ℤ))
            have hadd := hsub.add_right (nafFermLoBias w (2 ^ w + 1 - r))
            convert hadd using 1 <;> ring)
          convert h2 using 1; ring
        have hhi_val : (wordVal env (bitScaleWord w a[w] (2 ^ w + 1 - r)) : ℤ) =
            ((a[w].eval env).val : ℤ) * ((2 ^ w + 1 - r : ℕ) : ℤ) := by
          rw [wordVal_bitScaleWord, Nat.mod_eq_of_lt hneg_lt, Nat.cast_mul]
        rw [hhi_val]
        have hhi_mod : ((a[w].eval env).val : ℤ) * ((2 ^ w + 1 - r : ℕ) : ℤ) ≡
            -(r : ℤ) * ((a[w].eval env).val : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
          convert hneg_mod.mul_left ((a[w].eval env).val : ℤ) using 1; ring
        have hcomb := hhi_mod.add hlo_all
        refine (hcomb.trans ?_).trans (hca.add_right _)
        ring_nf; rfl

end Solution.BabyJubJubScalarMulGF2.GF2RnsNaf


end

section


namespace Solution.BabyJubJubScalarMulGF2.GF2RnsVec

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf

/- For k = lo - hi over Z/(2^w+1), evaluate the low part of
   (a*p+b)*lo - c*hi with a biased intermediate z for p*lo.
   Its Wallace-tree and signed-rotation constants pass to the final
   assertion. It does not need a correction row of its own. -/
namespace SplitFerm

structure Plan where
  p : ℕ
  a : ℕ
  b : ℕ
  h : ℕ

def fullPlan : ℕ → Plan
  | 19 => ⟨5, 394237, 8064, 117907⟩
  | 22 => ⟨257, 3936321, 256, 3387057⟩
  | 23 => ⟨529, 8128547, 0, 3355054⟩
  | 26 => ⟨2097147, 17039504, 0, 52175572⟩
  | 29 => ⟨3, 18839553, 32, 480352222⟩
  | 31 => ⟨2147467262, 300941313, 512, 902837515⟩
  | _ => ⟨0, 0, 0, 0⟩

def halfPlan : ℕ → Plan
  | 19 => ⟨5, 459263, 4032, 321098⟩
  | 22 => ⟨257, 4065313, 128, 3790681⟩
  | 23 => ⟨529, 8258578, 0, 1677527⟩
  | 26 => ⟨2097147, 8519752, 0, 26087786⟩
  | 29 => ⟨536870910, 259015680, 16, 240176111⟩
  | 31 => ⟨2147467262, 1224212481, 256, 1525160582⟩
  | _ => ⟨0, 0, 0, 0⟩

def plan (w c : ℕ) : Plan :=
  if (halfPlan w).h + c = 2^w + 1 then halfPlan w else fullPlan w

abbrev good (w c : ℕ) : Prop :=
  (plan w c).p ≠ 0 ∧ (plan w c).p ≤ 2^w ∧ (plan w c).b ≤ 2^w ∧ (plan w c).h < 2^w ∧
    ((plan w c).a : ℤ) * (plan w c).p + (plan w c).b ≡ (c : ℤ) [ZMOD (modVal .ferm w : ℤ)] ∧
    ((plan w c).h : ℤ) ≡ -(c : ℤ) [ZMOD (modVal .ferm w : ℤ)]

def raw {w : ℕ} (rs : List (Word w)) : Circuit K (Word (w+1)) := do
  let r ← wallaceMod .ferm rs
  let q ← rippleAddCin r.1 r.2 (0 : Wire)
  pure (q.1.push q.2)

def rawCount (w n : ℕ) : ℕ := (n - 2)*w + w

theorem raw_cost {w : ℕ} (rs : List (Word w)) :
    CostIs (raw rs) ⟨rawCount w rs.length, rawCount w rs.length⟩ :=
  costIs_eq
    (CostIs.bind (wallaceMod_cost .ferm _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _) (by rfl)

theorem raw_elab {w : ℕ} (rs : List (Word w)) :
    ElabSpec (raw rs) (rawCount w rs.length) :=
  ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .ferm _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _) (by rfl)

theorem raw_checked {aff : Prop} {w : ℕ} (rows : List (Word w))
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) :
    Checked aff (raw rows) (fun out => GF2Core.AffineW out) := by
  refine Checked.bind (wallaceMod_checked .ferm rows hrows) fun r hr => ?_
  refine Checked.bind (rippleAddCin_checked r.1 r.2 (0 : Wire) (fun h => (hr h).1) (fun h => (hr h).2) (fun _ => affine_const 0)) fun q hq => Checked.pure _ fun h => ?_
  intro i hi
  by_cases hlt : i < w
  · simpa [Vector.getElem_push_lt hlt] using (hq h).1 i hlt
  · have heq : i = w := by omega
    subst heq; simpa [Vector.getElem_push_eq] using (hq h).2

theorem raw_safe {n w : ℕ} (rows : List (Word w))
    (hrows : ∀ x ∈ rows, ReadsW n x) :
    Safe n (raw rows) (fun m out => ReadsW m out) := by
  refine Safe.bind (wallaceMod_safe .ferm rows hrows) fun _ _ r hr => ?_
  refine Safe.bind (rippleAddCin_safe r.1 r.2 (0 : Wire) hr.1 hr.2 (Reads.const _ 0)) fun _ _ q hq => Safe.pure _ fun _ hm => ?_
  intro i hi
  by_cases hlt : i < w
  · simpa [Vector.getElem_push_lt hlt] using (hq.1 i hlt).mono hm
  · have heq : i = w := by omega
    subst heq; simpa [Vector.getElem_push_eq] using hq.2.mono hm

theorem raw_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) :
    soundJudge env (raw rows) (fun out =>
      (wordVal env out : ℤ) ≡ listWordSum env rows + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine soundJudge.bind (wallaceMod_sound .ferm env hw rows) fun r hr => ?_
  refine soundJudge.bind (rippleAddCin_sound env r.1 r.2 (0 : Wire)) fun q hq => ?_
  refine soundJudge.pure _ ?_
  have hsum : (wordVal env (q.1.push q.2) : ℤ) = (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) := by
    rw [wordVal_push]
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    exact_mod_cast hq.symm
  rw [hsum]
  exact hr

theorem raw_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) :
    completeJudge env (raw rows) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ listWordSum env.toEnvironment rows + (((rows.length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine completeJudge.bind (wallaceMod_complete .ferm env hw rows) fun r hr => ?_
  refine completeJudge.bind (rippleAddCin_complete env r.1 r.2 (0 : Wire)) fun q hq => ?_
  refine completeJudge.pure _ ?_
  have hsum : (wordVal env.toEnvironment (q.1.push q.2) : ℤ) =
      (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) := by
    rw [wordVal_push]
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    exact_mod_cast hq.symm
  rw [hsum]
  exact hr

def first (c : ℕ) {w : ℕ} (k : Word (w+1)) := nafFermLoRows (plan w c).p (vpop k)

def remaining (c : ℕ) {w : ℕ} (k z : Word (w+1)) :=
  bitScaleWord w k[w] (plan w c).h ::
    (nafFermRows (plan w c).a z ++ nafFermLoRows (plan w c).b (vpop k))

def size (w c : ℕ) := nafFermLoRowCount w (plan w c).p
def length (w c : ℕ) := nafFermRowCount w (plan w c).a + nafFermLoRowCount w (plan w c).b + 1

def correction (w c : ℕ) : ℤ :=
  (plan w c).a * (nafFermLoBias w (plan w c).p + (((size w c - 2) * csaBias .ferm : ℕ) : ℤ)) +
    nafFermBias w (plan w c).a + nafFermLoBias w (plan w c).b - nafFermBias w c

theorem first_len (c : ℕ) {w : ℕ} (k : Word (w+1)) : (first c k).length = size w c :=
  nafFermLoRows_len _ _

theorem remaining_len (c : ℕ) {w : ℕ} (k z : Word (w+1)) : (remaining c k z).length = length w c := by
  simp only [remaining, length, List.length_cons, List.length_append, nafFermRows_len, nafFermLoRows_len]

private theorem low_affine {w : ℕ} {x : Word (w + 1)} (hx : GF2Core.AffineW x) : GF2Core.AffineW (vpop x) :=
  fun i hi => by simpa [vpop, Vector.getElem_ofFn, Vector.getElem_pop] using hx i (by omega)

private theorem low_reads {n w : ℕ} {x : Word (w + 1)} (hx : ReadsW n x) : ReadsW n (vpop x) :=
  fun i hi => by simpa [vpop, Vector.getElem_ofFn, Vector.getElem_pop] using hx i (by omega)

theorem first_affine (c : ℕ) {w : ℕ} {k : Word (w+1)} (hk : GF2Core.AffineW k) :
    ∀ x ∈ first c k, GF2Core.AffineW x :=
  affine_nafFermLoRows _ (low_affine hk)

theorem first_reads (c : ℕ) {w n : ℕ} {k : Word (w+1)} (hk : ReadsW n k) :
    ∀ x ∈ first c k, ReadsW n x :=
  reads_nafFermLoRows _ (low_reads hk)

theorem remaining_affine (c : ℕ) {w : ℕ} {k z : Word (w+1)}
    (hk : GF2Core.AffineW k) (hz : GF2Core.AffineW z) :
    ∀ x ∈ remaining c k z, GF2Core.AffineW x := by
  intro x hx
  simp only [remaining, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx
  · exact affine_bitScaleWord w (hk w (by omega)) _
  · exact affine_nafFermRows _ hz x hx
  · exact affine_nafFermLoRows _ (low_affine hk) x hx

theorem remaining_reads (c : ℕ) {w n : ℕ} {k z : Word (w+1)}
    (hk : ReadsW n k) (hz : ReadsW n z) :
    ∀ x ∈ remaining c k z, ReadsW n x := by
  intro x hx
  simp only [remaining, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | hx | hx
  · exact reads_bitScaleWord w (hk w (by omega)) _
  · exact reads_nafFermRows _ hz x hx
  · exact reads_nafFermLoRows _ (low_reads hk) x hx

theorem congr_rows (env : Environment K) {w c : ℕ} (hw : 1 ≤ w) (hg : good w c)
    (k z : Word (w + 1))
    (hz : (wordVal env z : ℤ) ≡ listWordSum env (first c k) +
      ((((first c k).length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (remaining c k z) ≡ listWordSum env (nafFermRows c k) + correction w c
      [ZMOD (modVal .ferm w : ℤ)] := by
  obtain ⟨_, hpb, hbb, hhb, hpab, hhi⟩ := hg
  have hk : (wordVal env k : ℤ) ≡ (wordVal env (vpop k) : ℤ) - ((k[w].eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    have hv : wordVal env (vpop k) = wordVal env (Vector.pop k) := by unfold vpop; simp [wordVal]
    rw [wordVal_pop env k, ← hv, Int.modEq_iff_dvd,
        show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-((k[w].eval env).val : ℤ), by push_cast; ring⟩
  rw [first_len] at hz
  have hp := hz.trans ((listWordSum_nafFermLoRows env hw (plan w c).p hpb (vpop k)).add_right _)
  have ha := (listWordSum_nafFermRows env hw (plan w c).a z).trans
    ((hp.mul_left ((plan w c).a : ℤ)).add_right (nafFermBias w (plan w c).a))
  have hb := listWordSum_nafFermLoRows env hw (plan w c).b hbb (vpop k)
  have hc := (listWordSum_nafFermRows env hw c k).trans
    ((hk.mul_left (c : ℤ)).add_right (nafFermBias w c))
  have hsign := hhi.mul_right ((k[w].eval env).val : ℤ)
  have hlo := hpab.mul_right (wordVal env (vpop k) : ℤ)
  simp only [remaining, listWordSum, listWordSum_append, wordVal_bitScaleWord,
    Nat.mod_eq_of_lt hhb, Nat.cast_mul]
  rw [mul_comm _ ((plan w c).h : ℤ)]
  refine (hsign.add (ha.add hb)).trans (?_ : _ ≡ _ [ZMOD (modVal .ferm w : ℤ)])
  refine Int.ModEq.trans ?_ ((hc.add_right (correction w c)).symm)
  have h := hlo.add_right (-(c : ℤ) * ((k[w].eval env).val : ℤ) + nafFermBias w c + correction w c)
  unfold correction at *
  convert h using 1 <;> ring

end SplitFerm

end Solution.BabyJubJubScalarMulGF2.GF2RnsVec

end
