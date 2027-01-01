import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.Cyclic
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ReverseTargets


section



/-!
# GF(2) RNS Per-Modulus Multiplication, Squaring, Constant-Mul, and Row Evaluation

Provides verified per-modulus row builders and evaluators for `pow2`, `mers`, and `ferm`:
- `andBitWord`: `b * a` (`w` AND gates)
- `mulPow2Rows`, `mulMersRows`, `mulFermRows`: exact modular multiplication rows
- `sqrPow2Rows`, `sqrMersRows`, `sqrFermRows`: half-cost modular squaring rows
- `cmulPow2Rows`, `cmulMersRows`, `cmulFermRows`: zero-AND-gate constant multiplication rows
- `evalPow2Rows`, `evalMersRows`, `evalFermRows`: materialize a residue from rows + static bias
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsMul

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps

/-! ## 1. Bit-by-word AND (`andBitWord`) and zero-gate single-bit scaling (`bitScaleWord`) -/

def andBitWord (b : Wire) : {w : ℕ} → Word w → Circuit K (Word w)
  | 0, _ => pure #v[]
  | m + 1, a => do
    let lo ← andBitWord b (vpop a)
    let hi ← andGate b a[m]
    return lo.push hi

theorem andBitWord_cost (b : Wire) : ∀ {w : ℕ} (a : Word w), CostIs (andBitWord b a) ⟨w, w⟩
  | 0, _ => CostIs.pure _
  | m + 1, a =>
    costIs_eq
      (CostIs.bind (andBitWord_cost b (vpop a)) fun _ =>
       CostIs.bind (andGate_cost b a[m]) fun _ => CostIs.pure _)
      (by change (⟨m, m⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) = ⟨m + 1, m + 1⟩; rfl)

theorem andBitWord_elab (b : Wire) : ∀ {w : ℕ} (a : Word w), ElabSpec (andBitWord b a) w
  | 0, _ => ElabSpec.pure _
  | m + 1, a =>
    ElabSpec.eq
      (ElabSpec.bind (andBitWord_elab b (vpop a)) fun _ =>
       ElabSpec.bind (andGate_elab b a[m]) fun _ => ElabSpec.pure _)
      (by omega)

theorem andBitWord_checked {aff : Prop} (b : Wire) (hb : aff → Affine b) :
    ∀ {w : ℕ} (a : Word w), (aff → GF2Core.AffineW a) →
      Checked aff (andBitWord b a) GF2Core.AffineW
  | 0, _, _ => Checked.pure _ fun _ _ h => by omega
  | m + 1, a, ha =>
    Checked.bind (andBitWord_checked b hb (vpop a) fun h i hi => by simpa [vpop] using ha h i (by omega)) fun _ hlo =>
    Checked.bind (andGate_checked b a[m] hb fun h => ha h m (by omega)) fun _ hhi =>
    Checked.pure _ fun h i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact hlo h i hlt
      · exact hhi h

theorem andBitWord_safe {n : ℕ} (b : Wire) (hb : Reads n b) :
    ∀ {w : ℕ} (a : Word w), ReadsW n a →
      Safe n (andBitWord b a) (fun m r => ReadsW m r)
  | 0, _, _ => Safe.pure _ fun _ _ _ h => by omega
  | m + 1, a, ha =>
    Safe.bind (andBitWord_safe b hb (vpop a) fun i hi => by simpa [vpop] using ha i (by omega)) fun _ hk1 _ hlo =>
    Safe.bind (andGate_safe b a[m] (hb.mono hk1) ((ha m (by omega)).mono hk1)) fun _ hk2 _ hhi =>
    Safe.pure _ fun _ hn i hi => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact (hlo i hlt).mono (hk2.trans hn)
      · exact hhi.mono hn

private theorem wordVal_vpop' (env : Environment K) {m : ℕ} (u : Word (m + 1)) :
    wordVal env (vpop u) = wordVal env u.pop :=
  wordVal_ext env fun i hi => by simp [vpop]

theorem andBitWord_sound (env : Environment K) (b : Wire) :
    ∀ {w : ℕ} (a : Word w),
      soundJudge env (andBitWord b a) (fun r => wordVal env r = (b.eval env).val * wordVal env a)
  | 0, a => soundJudge.pure _ (by simp [wordVal_zero_n])
  | m + 1, a =>
    soundJudge.bind (andBitWord_sound env b (vpop a)) fun lo hlo =>
    soundJudge.bind (andGate_sound env b a[m]) fun hi hhi =>
    soundJudge.pure _ (by
      rw [wordVal_vpop'] at hlo
      rw [wordVal_push, wordVal_pop env a, hlo, hhi, f2_and_val]
      ring)

theorem andBitWord_complete (env : ProverEnvironment K) (b : Wire) :
    ∀ {w : ℕ} (a : Word w),
      completeJudge env (andBitWord b a) (fun r =>
        wordVal env.toEnvironment r = (b.eval env.toEnvironment).val * wordVal env.toEnvironment a)
  | 0, a => completeJudge.pure _ (by simp [wordVal_zero_n])
  | m + 1, a =>
    completeJudge.bind (andBitWord_complete env b (vpop a)) fun lo hlo =>
    completeJudge.bind (andGate_complete env b a[m]) fun hi hhi =>
    completeJudge.pure _ (by
      rw [wordVal_vpop'] at hlo
      rw [wordVal_push, wordVal_pop env.toEnvironment a, hlo, hhi, f2_and_val]
      ring)

/-- Zero-gate word representing `b * c` for a single wire `b` and constant `c < 2^w`. -/
def bitScaleWord (w : ℕ) (b : Wire) (c : ℕ) : Word w :=
  Vector.ofFn fun i : Fin w => if c.testBit i.val then b else (0 : Wire)

theorem affine_bitScaleWord (w : ℕ) {b : Wire} (hb : Affine b) (c : ℕ) :
    GF2Core.AffineW (bitScaleWord w b c) := by
  intro i hi; simp only [bitScaleWord, Vector.getElem_ofFn]
  split_ifs
  · exact hb
  · exact affine_const 0

theorem reads_bitScaleWord {m : ℕ} (w : ℕ) {b : Wire} (hb : Reads m b) (c : ℕ) :
    ReadsW m (bitScaleWord w b c) := by
  intro i hi; simp only [bitScaleWord, Vector.getElem_ofFn]
  split_ifs
  · exact hb
  · exact Reads.const m 0

private theorem nat_mod_pow_succ (c k : ℕ) :
    c % 2 ^ (k + 1) = c % 2 ^ k + if c.testBit k then 2 ^ k else 0 := by
  have hdiv := Nat.div_add_mod (c % 2 ^ (k + 1)) (2 ^ k)
  have h1 : (c % 2 ^ (k + 1)) % 2 ^ k = c % 2 ^ k := by
    rw [Nat.mod_mod_of_dvd]; exact Nat.pow_dvd_pow 2 (Nat.le_succ k)
  have h2 : (c % 2 ^ (k + 1)) / 2 ^ k = (c / 2 ^ k) % 2 := by
    rw [pow_succ, mul_comm, Nat.mod_mul_left_div_self]
  have htb : c.testBit k = decide ((c / 2 ^ k) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ k) with h0 | h1'
    · rw [h0]; rfl
    · rw [h1']; rfl
  rw [h1, h2] at hdiv
  rw [htb]
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ k) with h0 | h1'
  · rw [h0] at hdiv ⊢; simp at hdiv ⊢; omega
  · rw [h1'] at hdiv ⊢; simp at hdiv ⊢; omega

theorem wordVal_bitScaleWord (env : Environment K) (w : ℕ) (b : Wire) (c : ℕ) :
    wordVal env (bitScaleWord w b c) = (b.eval env).val * (c % 2 ^ w) := by
  have hc : c % 2 ^ w = ∑ i ∈ Finset.range w, (if c.testBit i then 1 else 0) * 2 ^ i := by
    induction w with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, nat_mod_pow_succ]
      split_ifs <;> simp
  rw [wordVal_eq_sum, hc, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi' : i < w := Finset.mem_range.mp hi
  simp only [bitScaleWord, Vector.getElem?_eq_getElem, hi', Option.getD_some, Vector.getElem_ofFn]
  split_ifs <;> simp [Expression.eval]

/-- Zero-gate `Word w` with wire `b` at bit 0 and 0 elsewhere (`1 ≤ w`). -/
def bit0Word (w : ℕ) (b : Wire) : Word w :=
  bitScaleWord w b 1

theorem wordVal_bit0Word (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (b : Wire) :
    wordVal env (bit0Word w b) = (b.eval env).val := by
  rw [bit0Word, wordVal_bitScaleWord]
  have h1 : 1 < 2 ^ w := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
  rw [Nat.mod_eq_of_lt h1, mul_one]

/-! ## 2. Multiplication Row Builders: `mulPow2Rows`, `mulMersRows`, `mulFermRows` -/

/-- Partial products for `a * b mod 2^w`: `i` ranges `0 .. k-1`, each row has `w - i` AND gates. -/
def mulPow2RowsAux {w : ℕ} (a b : Word w) : (k : ℕ) → k ≤ w → Circuit K (List (Word w))
  | 0, _ => pure []
  | k + 1, hk => do
    let rest ← mulPow2RowsAux a b k (by omega)
    let prod ← andBitWord a[k] (sliceWord 0 (w - k) b)
    let row : Word w := Vector.ofFn fun i : Fin w =>
      if h : i.val < k then (0 : Wire) else prod[i.val - k]'(by omega)
    return row :: rest

def mulPow2Ands (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mulPow2Ands w k + (w - k)

theorem mulPow2RowsAux_cost {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      CostIs (mulPow2RowsAux a b k hk) ⟨mulPow2Ands w k, mulPow2Ands w k⟩
  | 0, _ => costIs_eq (CostIs.pure _) (by simp [mulPow2Ands, Count.zero])
  | k + 1, hk =>
    costIs_eq
      (CostIs.bind (mulPow2RowsAux_cost a b k (by omega)) fun _ =>
       CostIs.bind (andBitWord_cost a[k] (sliceWord 0 (w - k) b)) fun _ => CostIs.pure _)
      (by simp only [mulPow2Ands]; change (⟨mulPow2Ands w k + ((w - k) + 0), mulPow2Ands w k + ((w - k) + 0)⟩ : Count) = _; simp)

theorem mulPow2RowsAux_elab {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), ElabSpec (mulPow2RowsAux a b k hk) (mulPow2Ands w k)
  | 0, _ => ElabSpec.eq (ElabSpec.pure _) (by simp [mulPow2Ands])
  | k + 1, hk =>
    ElabSpec.eq
      (ElabSpec.bind (mulPow2RowsAux_elab a b k (by omega)) fun _ =>
       ElabSpec.bind (andBitWord_elab a[k] (sliceWord 0 (w - k) b)) fun _ => ElabSpec.pure _)
      (by simp [mulPow2Ands])

theorem mulPow2RowsAux_checked {aff : Prop} {w : ℕ} (a b : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    ∀ (k : ℕ) (hk : k ≤ w),
      Checked aff (mulPow2RowsAux a b k hk) (fun rs => rs.length = k ∧ ∀ x ∈ rs, GF2Core.AffineW x)
  | 0, _ => Checked.pure _ fun _ => ⟨rfl, fun _ h => by cases h⟩
  | k + 1, hk =>
    Checked.bind (mulPow2RowsAux_checked a b ha hb k (by omega)) fun _ hrest =>
    Checked.bind (andBitWord_checked a[k] (fun h => ha h k (by omega)) (sliceWord 0 (w - k) b)
      (fun h => affine_sliceWord 0 (w - k) (hb h))) fun _ hprod =>
    Checked.pure _ fun h =>
      ⟨by simp [(hrest h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · intro i hi; simp only [Vector.getElem_ofFn]
          split_ifs with hlt
          · exact affine_const 0
          · exact hprod h (i - k) (by omega)
        · exact (hrest h).2 x hx⟩

theorem mulPow2RowsAux_safe {w n : ℕ} (a b : Word w) (ha : ReadsW n a) (hb : ReadsW n b) :
    ∀ (k : ℕ) (hk : k ≤ w),
      Safe n (mulPow2RowsAux a b k hk) (fun m rs => rs.length = k ∧ ∀ x ∈ rs, ReadsW m x)
  | 0, _ => Safe.pure _ fun _ _ => ⟨rfl, fun _ h => by cases h⟩
  | k + 1, hk =>
    Safe.bind (mulPow2RowsAux_safe a b ha hb k (by omega)) fun _ hk1 _ hrest =>
    Safe.bind (andBitWord_safe a[k] ((ha k (by omega)).mono hk1) (sliceWord 0 (w - k) b)
      ((reads_sliceWord 0 (w - k) hb).mono hk1)) fun _ hk2 _ hprod =>
    Safe.pure _ fun _ hn =>
      ⟨by simp [hrest.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · intro i hi; simp only [Vector.getElem_ofFn]
          split_ifs with hlt
          · exact Reads.const _ 0
          · exact (hprod (i - k) (by omega)).mono hn
        · exact (hrest.2 x hx).mono (hk2.trans hn)⟩

private theorem wordVal_shiftPad (env : Environment K) {w k : ℕ} (hk : k ≤ w) (prod : Word (w - k)) :
    wordVal env (Vector.ofFn fun i : Fin w => if h : i.val < k then (0 : Wire) else prod[i.val - k]'(by omega)) =
      2 ^ k * wordVal env prod := by
  rw [wordVal_eq_sum, wordVal_eq_sum]
  have hw : w = k + (w - k) := by omega
  conv_lhs => arg 1; rw [hw]
  rw [Finset.sum_range_add]
  have hlo : ∑ x ∈ Finset.range k,
      (((Vector.ofFn fun i : Fin w => if h : i.val < k then (0 : Wire) else prod[i.val - k]'(by omega))[x]?.getD 0).eval env).val * 2 ^ x = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hx' : x < k := Finset.mem_range.mp hx
    have hxw : x < w := by omega
    simp [hx', hxw, Expression.eval]
  rw [hlo, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hj' : j < w - k := Finset.mem_range.mp hj
  have hns : ¬ (k + j < k) := by omega
  have hkjw : k + j < w := by omega
  simp only [Vector.getElem?_eq_getElem, hkjw, hj', ↓reduceDIte, Option.getD_some,
    Vector.getElem_ofFn, hns, Nat.add_sub_cancel_left]
  rw [pow_add]; ring

theorem mulPow2RowsAux_sound (env : Environment K) {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      soundJudge env (mulPow2RowsAux a b k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env rs ≡
          (∑ j ∈ Finset.range k, ((a[j]?.getD 0).eval env).val * 2 ^ j : ℕ) * (wordVal env b : ℤ)
            [ZMOD (2 ^ w : ℤ)])
  | 0, _ => soundJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | k + 1, hk =>
    soundJudge.bind (mulPow2RowsAux_sound env a b k (by omega)) fun rest ⟨hlen, hrest⟩ =>
    soundJudge.bind (andBitWord_sound env a[k] (sliceWord 0 (w - k) b)) fun prod hprod =>
    soundJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [wordVal_shiftPad env (by omega), hprod]
      have hsl := wordVal_sliceWord_zero env (w - k) b (by omega)
      have hmul2k : (2 ^ k : ℤ) * (wordVal env (sliceWord 0 (w - k) b) : ℤ) ≡
          (2 ^ k : ℤ) * (wordVal env b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
        rw [Int.modEq_iff_dvd] at hsl ⊢
        obtain ⟨t, ht⟩ := hsl
        refine ⟨t, ?_⟩
        have hp : (2 ^ w : ℤ) = (2 ^ k : ℤ) * (2 ^ (w - k) : ℤ) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hp, ← mul_sub, ht]; ring
      have hterm : ((2 ^ k * ((a[k].eval env).val * wordVal env (sliceWord 0 (w - k) b)) : ℕ) : ℤ) ≡
          ((a[k].eval env).val : ℤ) * 2 ^ k * (wordVal env b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
        have h1 := hmul2k.mul_left ((a[k].eval env).val : ℤ)
        convert h1 using 1 <;> (push_cast; ring)
      have hkw : k < w := by omega
      have hcomb := hterm.add hrest
      convert hcomb using 1
      simp only [Vector.getElem?_eq_getElem, hkw, ↓reduceDIte, Option.getD_some]; ring⟩

theorem mulPow2RowsAux_complete (env : ProverEnvironment K) {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      completeJudge env (mulPow2RowsAux a b k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env.toEnvironment rs ≡
          (∑ j ∈ Finset.range k, ((a[j]?.getD 0).eval env.toEnvironment).val * 2 ^ j : ℕ) *
            (wordVal env.toEnvironment b : ℤ) [ZMOD (2 ^ w : ℤ)])
  | 0, _ => completeJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | k + 1, hk =>
    completeJudge.bind (mulPow2RowsAux_complete env a b k (by omega)) fun rest ⟨hlen, hrest⟩ =>
    completeJudge.bind (andBitWord_complete env a[k] (sliceWord 0 (w - k) b)) fun prod hprod =>
    completeJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [wordVal_shiftPad env.toEnvironment (by omega), hprod]
      have hsl := wordVal_sliceWord_zero env.toEnvironment (w - k) b (by omega)
      have hmul2k : (2 ^ k : ℤ) * (wordVal env.toEnvironment (sliceWord 0 (w - k) b) : ℤ) ≡
          (2 ^ k : ℤ) * (wordVal env.toEnvironment b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
        rw [Int.modEq_iff_dvd] at hsl ⊢
        obtain ⟨t, ht⟩ := hsl
        refine ⟨t, ?_⟩
        have hp : (2 ^ w : ℤ) = (2 ^ k : ℤ) * (2 ^ (w - k) : ℤ) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hp, ← mul_sub, ht]; ring
      have hterm : ((2 ^ k * ((a[k].eval env.toEnvironment).val * wordVal env.toEnvironment (sliceWord 0 (w - k) b)) : ℕ) : ℤ) ≡
          ((a[k].eval env.toEnvironment).val : ℤ) * 2 ^ k * (wordVal env.toEnvironment b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
        have h1 := hmul2k.mul_left ((a[k].eval env.toEnvironment).val : ℤ)
        convert h1 using 1 <;> (push_cast; ring)
      have hkw : k < w := by omega
      have hcomb := hterm.add hrest
      convert hcomb using 1
      simp only [Vector.getElem?_eq_getElem, hkw, ↓reduceDIte, Option.getD_some]; ring⟩

/-- Zero-pad `prod : Word (w - k)` by `k` low zero bits to `Word w` (0 gates). -/
def shiftPadWord {w : ℕ} (k : ℕ) (hk : k ≤ w) (prod : Word (w - k)) : Word w :=
  Vector.ofFn fun i : Fin w => if h : i.val < k then (0 : Wire) else prod[i.val - k]'(by omega)

theorem affine_shiftPadWord {w k : ℕ} (hk : k ≤ w) {prod : Word (w - k)}
    (hp : GF2Core.AffineW prod) : GF2Core.AffineW (shiftPadWord k hk prod) := by
  intro i hi; simp only [shiftPadWord, Vector.getElem_ofFn]; split_ifs with hlt
  · exact affine_const 0
  · exact hp (i - k) (by omega)

theorem reads_shiftPadWord {m w k : ℕ} (hk : k ≤ w) {prod : Word (w - k)}
    (hp : ReadsW m prod) : ReadsW m (shiftPadWord k hk prod) := by
  intro i hi; simp only [shiftPadWord, Vector.getElem_ofFn]; split_ifs with hlt
  · exact Reads.const m 0
  · exact hp (i - k) (by omega)

/-- Triangular carry-save addition `a + b + 2^shift * c (mod 2^w)` using `w - 1 - shift` full adders:
    bits `0 .. shift - 1` pass through untouched, bits `shift .. w - 2` use `csaRaw`,
    and bit `w - 1` is pure XOR (carry out of bit `w - 1` vanishes `mod 2^w`). -/
def csaPow2Shift {w : ℕ} (shift : ℕ) (hsh : shift < w)
    (a b : Word w) (c : Word (w - shift)) : Circuit K (Word w × Word w) := do
  let n := w - 1 - shift
  let (sMid, cyMid) ← csaRaw (sliceWord shift n a) (sliceWord shift n b) (sliceWord 0 n c)
  let topSum : Wire := a[w - 1]'(by omega) + b[w - 1]'(by omega) + c[n]'(by omega)
  let sOut : Word w := Vector.ofFn fun i : Fin w =>
    if h1 : i.val < shift then a[i.val]
    else if h2 : i.val < w - 1 then sMid[i.val - shift]'(by omega)
    else topSum
  let cOut : Word w := Vector.ofFn fun i : Fin w =>
    if h1 : i.val < shift then b[i.val]
    else if h2 : i.val = shift then (0 : Wire)
    else cyMid[i.val - 1 - shift]'(by omega)
  return (sOut, cOut)

theorem csaPow2Shift_cost {w : ℕ} (shift : ℕ) (hsh : shift < w)
    (a b : Word w) (c : Word (w - shift)) :
    CostIs (csaPow2Shift shift hsh a b c) ⟨w - 1 - shift, w - 1 - shift⟩ :=
  costIs_eq
    (CostIs.bind (csaRaw_cost (sliceWord shift (w - 1 - shift) a)
      (sliceWord shift (w - 1 - shift) b) (sliceWord 0 (w - 1 - shift) c)) fun _ => CostIs.pure _)
    (by change (⟨(w - 1 - shift) + 0, (w - 1 - shift) + 0⟩ : Count) = _; simp)

theorem csaPow2Shift_elab {w : ℕ} (shift : ℕ) (hsh : shift < w)
    (a b : Word w) (c : Word (w - shift)) :
    ElabSpec (csaPow2Shift shift hsh a b c) (w - 1 - shift) :=
  ElabSpec.eq
    (ElabSpec.bind (csaRaw_elab (sliceWord shift (w - 1 - shift) a)
      (sliceWord shift (w - 1 - shift) b) (sliceWord 0 (w - 1 - shift) c)) fun _ => ElabSpec.pure _)
    (by omega)

theorem csaPow2Shift_checked {aff : Prop} {w : ℕ} (shift : ℕ) (hsh : shift < w)
    (a b : Word w) (c : Word (w - shift))
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hc : aff → GF2Core.AffineW c) :
    Checked aff (csaPow2Shift shift hsh a b c) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (csaRaw_checked _ _ _
    (fun h => affine_sliceWord shift (w - 1 - shift) (ha h))
    (fun h => affine_sliceWord shift (w - 1 - shift) (hb h))
    (fun h => affine_sliceWord 0 (w - 1 - shift) (hc h))) fun _ hr =>
  Checked.pure _ fun h =>
    ⟨fun i hi => by
      simp only [Vector.getElem_ofFn]; split_ifs with h1 h2
      · exact ha h i hi
      · exact (hr h).1 (i - shift) (by omega)
      · exact affine_add (affine_add (ha h (w - 1) (by omega)) (hb h (w - 1) (by omega)))
          (hc h (w - 1 - shift) (by omega)),
     fun i hi => by
      simp only [Vector.getElem_ofFn]; split_ifs with h1 h2
      · exact hb h i hi
      · exact affine_const 0
      · exact (hr h).2 (i - 1 - shift) (by omega)⟩

theorem csaPow2Shift_safe {w n : ℕ} (shift : ℕ) (hsh : shift < w)
    (a b : Word w) (c : Word (w - shift))
    (ha : ReadsW n a) (hb : ReadsW n b) (hc : ReadsW n c) :
    Safe n (csaPow2Shift shift hsh a b c) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) :=
  Safe.bind (csaRaw_safe _ _ _
    (reads_sliceWord shift (w - 1 - shift) ha)
    (reads_sliceWord shift (w - 1 - shift) hb)
    (reads_sliceWord 0 (w - 1 - shift) hc)) fun _ hk1 _ hr =>
  Safe.pure _ fun _ hm =>
    ⟨fun i hi => by
      simp only [Vector.getElem_ofFn]; split_ifs with h1 h2
      · exact (ha i hi).mono (hk1.trans hm)
      · exact (hr.1 (i - shift) (by omega)).mono hm
      · exact Reads.add (Reads.add ((ha (w - 1) (by omega)).mono (hk1.trans hm))
          ((hb (w - 1) (by omega)).mono (hk1.trans hm)))
          ((hc (w - 1 - shift) (by omega)).mono (hk1.trans hm)),
     fun i hi => by
      simp only [Vector.getElem_ofFn]; split_ifs with h1 h2
      · exact (hb i hi).mono (hk1.trans hm)
      · exact Reads.const _ 0
      · exact (hr.2 (i - 1 - shift) (by omega)).mono hm⟩

private theorem wordVal_split_three (env : Environment K) {w : ℕ} (shift : ℕ) (hsh : shift < w)
    (x : Word w) :
    wordVal env x =
      (∑ i ∈ Finset.range shift, ((x[i]?.getD 0).eval env).val * 2 ^ i) +
      2 ^ shift * wordVal env (sliceWord shift (w - 1 - shift) x) +
      ((x[w - 1]'(by omega)).eval env).val * 2 ^ (w - 1) := by
  rw [wordVal_eq_sum]
  have hw1 : w = (w - 1) + 1 := by omega
  conv_lhs => arg 1; rw [hw1]
  rw [Finset.sum_range_succ]
  have hw2 : w - 1 = shift + (w - 1 - shift) := by omega
  conv_lhs => arg 1; arg 1; rw [hw2]
  rw [Finset.sum_range_add]
  have htop : (((x[w - 1]?.getD 0).eval env).val) = ((x[w - 1]'(by omega)).eval env).val := by
    simp [show w - 1 < w by omega]
  rw [htop]
  congr 1; congr 1
  rw [wordVal_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hj' : j < w - 1 - shift := Finset.mem_range.mp hj
  have hlt : shift + j < w := by omega
  simp only [GF2RnsOps.sliceWord, Vector.getElem?_eq_getElem, hj', hlt, ↓reduceDIte,
    Option.getD_some, Vector.getElem_ofFn]
  rw [pow_add]; ring

private theorem wordVal_split_top (env : Environment K) {m : ℕ} (hm : 1 ≤ m) (c : Word m) :
    wordVal env c =
      wordVal env (sliceWord 0 (m - 1) c) + ((c[m - 1]'(by omega)).eval env).val * 2 ^ (m - 1) := by
  rw [wordVal_eq_sum]
  have hm1 : m = (m - 1) + 1 := by omega
  conv_lhs => arg 1; rw [hm1]
  rw [Finset.sum_range_succ]
  have htop : (((c[m - 1]?.getD 0).eval env).val) = ((c[m - 1]'(by omega)).eval env).val := by
    simp [show m - 1 < m by omega]
  rw [htop]
  congr 1
  rw [wordVal_eq_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hj' : j < m - 1 := Finset.mem_range.mp hj
  have hlt : j < m := by omega
  simp only [GF2RnsOps.sliceWord, Vector.getElem?_eq_getElem, hj', hlt, ↓reduceDIte,
    Option.getD_some, Vector.getElem_ofFn, Nat.zero_add]

private theorem zmod2_add3_modEq (u v t : K) :
    ((u + v + t).val : ℤ) ≡ (u.val : ℤ) + (v.val : ℤ) + (t.val : ℤ) [ZMOD 2] := by
  fin_cases u <;> fin_cases v <;> fin_cases t <;> decide

private theorem csaPow2Shift_val_mod (env : Environment K) {w : ℕ} (shift : ℕ) (hsh : shift < w)
    (a b : Word w) (c : Word (w - shift))
    (sMid cyMid : Word (w - 1 - shift))
    (hcsa : wordVal env sMid + 2 * wordVal env cyMid =
      wordVal env (sliceWord shift (w - 1 - shift) a) +
      wordVal env (sliceWord shift (w - 1 - shift) b) +
      wordVal env (sliceWord 0 (w - 1 - shift) c)) :
    let topSum : Wire := a[w - 1]'(by omega) + b[w - 1]'(by omega) + c[w - 1 - shift]'(by omega)
    let sOut : Word w := Vector.ofFn fun i : Fin w =>
      if h1 : i.val < shift then a[i.val]
      else if h2 : i.val < w - 1 then sMid[i.val - shift]'(by omega)
      else topSum
    let cOut : Word w := Vector.ofFn fun i : Fin w =>
      if h1 : i.val < shift then b[i.val]
      else if h2 : i.val = shift then (0 : Wire)
      else cyMid[i.val - 1 - shift]'(by omega)
    (wordVal env sOut : ℤ) + (wordVal env cOut : ℤ) ≡
      (wordVal env a : ℤ) + (wordVal env b : ℤ) + (2 ^ shift : ℤ) * (wordVal env c : ℤ)
        [ZMOD (2 ^ w : ℤ)] := by
  intro topSum sOut cOut
  have hsOut : wordVal env sOut =
      (∑ i ∈ Finset.range shift, ((a[i]?.getD 0).eval env).val * 2 ^ i) +
      2 ^ shift * wordVal env sMid +
      (topSum.eval env).val * 2 ^ (w - 1) := by
    rw [wordVal_eq_sum]
    have hw1 : w = (w - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hw1]
    rw [Finset.sum_range_succ]
    have hw2 : w - 1 = shift + (w - 1 - shift) := by omega
    conv_lhs => arg 1; arg 1; rw [hw2]
    rw [Finset.sum_range_add]
    have hlo : ∑ i ∈ Finset.range shift, (((sOut[i]?.getD 0).eval env).val) * 2 ^ i =
        ∑ i ∈ Finset.range shift, ((a[i]?.getD 0).eval env).val * 2 ^ i := by
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < shift := Finset.mem_range.mp hi
      have hiw : i < w := by omega
      simp [sOut, hi', hiw]
    have hmid : ∑ j ∈ Finset.range (w - 1 - shift),
        (((sOut[shift + j]?.getD 0).eval env).val) * 2 ^ (shift + j) =
        2 ^ shift * wordVal env sMid := by
      rw [wordVal_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j < w - 1 - shift := Finset.mem_range.mp hj
      have hlt : shift + j < w := by omega
      have h1 : ¬ (shift + j < shift) := by omega
      have h2 : shift + j < w - 1 := by omega
      simp only [sOut, Vector.getElem?_eq_getElem, hlt, hj', ↓reduceDIte, Option.getD_some,
        Vector.getElem_ofFn, h1, h2, Nat.add_sub_cancel_left]
      rw [pow_add]; ring
    have htop : (((sOut[w - 1]?.getD 0).eval env).val) = (topSum.eval env).val := by
      have hlt : w - 1 < w := by omega
      have h1 : ¬ (w - 1 < shift) := by omega
      have h2 : ¬ (w - 1 < w - 1) := by omega
      simp [sOut, hlt, h1, h2]
    rw [hlo, hmid, htop]
  have hcOut : wordVal env cOut =
      (∑ i ∈ Finset.range shift, ((b[i]?.getD 0).eval env).val * 2 ^ i) +
      2 ^ shift * (2 * wordVal env cyMid) := by
    rw [wordVal_eq_sum]
    have hw1 : w = shift + (1 + (w - 1 - shift)) := by omega
    conv_lhs => arg 1; rw [hw1]
    rw [Finset.sum_range_add]
    have hlo : ∑ i ∈ Finset.range shift, (((cOut[i]?.getD 0).eval env).val) * 2 ^ i =
        ∑ i ∈ Finset.range shift, ((b[i]?.getD 0).eval env).val * 2 ^ i := by
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < shift := Finset.mem_range.mp hi
      have hiw : i < w := by omega
      simp [cOut, hi', hiw]
    rw [hlo]; congr 1
    rw [show 1 + (w - 1 - shift) = (w - 1 - shift) + 1 by omega]
    rw [Finset.sum_range_succ']
    have hzero : (((cOut[shift + 0]?.getD 0).eval env).val) * 2 ^ (shift + 0) = 0 := by
      have hlt : shift < w := hsh
      have h1 : ¬ (shift < shift) := by omega
      simp [cOut, hlt, h1, Expression.eval]
    rw [hzero, add_zero, wordVal_eq_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    have hj' : j < w - 1 - shift := Finset.mem_range.mp hj
    have hlt : shift + (j + 1) < w := by omega
    have h1 : ¬ (shift + (j + 1) < shift) := by omega
    have h2 : ¬ (shift + (j + 1) = shift) := by omega
    have hidx : shift + (j + 1) - 1 - shift = j := by omega
    simp only [cOut, Vector.getElem?_eq_getElem, hlt, hj', ↓reduceDIte, Option.getD_some,
      Vector.getElem_ofFn, h1, h2, hidx]
    rw [pow_add, pow_succ]; ring
  have ha_sp := wordVal_split_three env shift hsh a
  have hb_sp := wordVal_split_three env shift hsh b
  have hc_sp := wordVal_split_top env (by omega : 1 ≤ w - shift) c
  have htop_mod : ((topSum.eval env).val : ℤ) ≡
      (((a[w - 1]'(by omega)).eval env).val : ℤ) +
      (((b[w - 1]'(by omega)).eval env).val : ℤ) +
      (((c[w - 1 - shift]'(by omega)).eval env).val : ℤ) [ZMOD 2] := by
    simpa [topSum, Expression.eval] using
      zmod2_add3_modEq ((a[w - 1]'(by omega)).eval env)
        ((b[w - 1]'(by omega)).eval env) ((c[w - 1 - shift]'(by omega)).eval env)
  have htop_pow : ((topSum.eval env).val : ℤ) * (2 ^ (w - 1) : ℤ) ≡
      ((((a[w - 1]'(by omega)).eval env).val : ℤ) +
       (((b[w - 1]'(by omega)).eval env).val : ℤ) +
       (((c[w - 1 - shift]'(by omega)).eval env).val : ℤ)) * (2 ^ (w - 1) : ℤ)
        [ZMOD (2 ^ w : ℤ)] := by
    rw [Int.modEq_iff_dvd] at htop_mod ⊢
    obtain ⟨t, ht⟩ := htop_mod
    refine ⟨t, ?_⟩
    have hp : (2 ^ w : ℤ) = (2 ^ (w - 1) : ℤ) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hp, ← sub_mul, ht]; ring
  have hp_sh : (2 ^ shift : ℤ) * (2 ^ (w - 1 - shift) : ℤ) = (2 ^ (w - 1) : ℤ) := by
    rw [← pow_add]; congr 1; omega
  have hcsa_z : (wordVal env sMid : ℤ) + 2 * (wordVal env cyMid : ℤ) =
      (wordVal env (sliceWord shift (w - 1 - shift) a) : ℤ) +
      (wordVal env (sliceWord shift (w - 1 - shift) b) : ℤ) +
      (wordVal env (sliceWord 0 (w - 1 - shift) c) : ℤ) := by exact_mod_cast hcsa
  have hsub_eq : w - shift - 1 = w - 1 - shift := by omega
  have hcsa_c : (wordVal env (sliceWord 0 (w - shift - 1) c) : ℤ) =
      (wordVal env (sliceWord 0 (w - 1 - shift) c) : ℤ) := by
    rw [wordVal_eq_sum, wordVal_eq_sum, hsub_eq]
  have htop_c : (((c[w - shift - 1]'(by omega)).eval env).val : ℤ) =
      (((c[w - 1 - shift]'(by omega)).eval env).val : ℤ) := by
    have hgetc : c[w - shift - 1]'(by omega) = c[w - 1 - shift]'(by omega) := by
      have h1 : c[w - shift - 1]? = some (c[w - shift - 1]'(by omega)) :=
        Vector.getElem?_eq_getElem (by omega)
      have h2 : c[w - 1 - shift]? = some (c[w - 1 - shift]'(by omega)) :=
        Vector.getElem?_eq_getElem (by omega)
      exact Option.some.inj ((h1.symm.trans (congrArg (fun k => c[k]?) hsub_eq)).trans h2)
    rw [hgetc]
  rw [Int.modEq_iff_dvd] at htop_pow ⊢
  obtain ⟨t, ht⟩ := htop_pow
  refine ⟨t, ?_⟩
  rw [hsOut, hcOut, ha_sp, hb_sp, hc_sp]
  push_cast
  rw [hcsa_c, htop_c]
  have h1 : (2 ^ shift : ℤ) * ((wordVal env sMid : ℤ) + 2 * (wordVal env cyMid : ℤ)) =
      (2 ^ shift : ℤ) * ((wordVal env (sliceWord shift (w - 1 - shift) a) : ℤ) +
        (wordVal env (sliceWord shift (w - 1 - shift) b) : ℤ) +
        (wordVal env (sliceWord 0 (w - 1 - shift) c) : ℤ)) := congrArg ((2 ^ shift : ℤ) * ·) hcsa_z
  have h2 : (2 ^ shift : ℤ) * ((((c[w - 1 - shift]'(by omega)).eval env).val : ℤ) * (2 ^ (w - shift - 1) : ℤ)) =
      (((c[w - 1 - shift]'(by omega)).eval env).val : ℤ) * (2 ^ (w - 1) : ℤ) := by
    rw [hsub_eq]; calc (2 ^ shift : ℤ) * ((((c[w - 1 - shift]'(by omega)).eval env).val : ℤ) * (2 ^ (w - 1 - shift) : ℤ))
        = (((c[w - 1 - shift]'(by omega)).eval env).val : ℤ) * ((2 ^ shift : ℤ) * (2 ^ (w - 1 - shift) : ℤ)) := by ring
      _ = _ := by rw [hp_sh]
  linarith

theorem csaPow2Shift_sound (env : Environment K) {w : ℕ} (shift : ℕ) (hsh : shift < w)
    (a b : Word w) (c : Word (w - shift)) :
    soundJudge env (csaPow2Shift shift hsh a b c) (fun r =>
      (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
        (wordVal env a : ℤ) + (wordVal env b : ℤ) + (2 ^ shift : ℤ) * (wordVal env c : ℤ)
          [ZMOD (2 ^ w : ℤ)]) :=
  soundJudge.bind (csaRaw_sound env _ _ _) fun r hr =>
  soundJudge.pure _ (csaPow2Shift_val_mod env shift hsh a b c r.1 r.2 hr)

theorem csaPow2Shift_complete (env : ProverEnvironment K) {w : ℕ} (shift : ℕ) (hsh : shift < w)
    (a b : Word w) (c : Word (w - shift)) :
    completeJudge env (csaPow2Shift shift hsh a b c) (fun r =>
      (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) ≡
        (wordVal env.toEnvironment a : ℤ) + (wordVal env.toEnvironment b : ℤ) +
          (2 ^ shift : ℤ) * (wordVal env.toEnvironment c : ℤ)
          [ZMOD (2 ^ w : ℤ)]) :=
  completeJudge.bind (csaRaw_complete env _ _ _) fun r hr =>
  completeJudge.pure _ (csaPow2Shift_val_mod env.toEnvironment shift hsh a b c r.1 r.2 hr)

/-- Triangular carry-save fold for `a * b mod 2^w` (`2 ≤ w`): reduces `m + 2` partial products
    directly into a 2-word carry-save pair `(s, c)` using `csaPow2Shift`. -/
def mulPow2Fold {w : ℕ} (hw : 2 ≤ w) (a b : Word w) :
    (m : ℕ) → m + 2 ≤ w → Circuit K (Word w × Word w)
  | 0, _ => do
    let s0 ← andBitWord a[0] b
    let p1 ← andBitWord a[1] (sliceWord 0 (w - 1) b)
    return (s0, shiftPadWord 1 (by omega) p1)
  | m + 1, hm => do
    let (s, c) ← mulPow2Fold hw a b m (by omega)
    let pk ← andBitWord a[m + 2] (sliceWord 0 (w - (m + 2)) b)
    csaPow2Shift (m + 2) (by omega) s c pk

def mulPow2FoldCost (w : ℕ) : ℕ → ℕ
  | 0 => w + (w - 1)
  | m + 1 => mulPow2FoldCost w m + (w - (m + 2)) + (w - 1 - (m + 2))

theorem mulPow2Fold_cost {w : ℕ} (hw : 2 ≤ w) (a b : Word w) :
    ∀ (m : ℕ) (hm : m + 2 ≤ w),
      CostIs (mulPow2Fold hw a b m hm) ⟨mulPow2FoldCost w m, mulPow2FoldCost w m⟩
  | 0, _ =>
    costIs_eq
      (CostIs.bind (andBitWord_cost a[0] b) fun _ =>
       CostIs.bind (andBitWord_cost a[1] (sliceWord 0 (w - 1) b)) fun _ => CostIs.pure _)
      (by simp only [mulPow2FoldCost]; change (⟨w + ((w - 1) + 0), w + ((w - 1) + 0)⟩ : Count) = _; simp)
  | m + 1, hm =>
    costIs_eq
      (CostIs.bind (mulPow2Fold_cost hw a b m (by omega)) fun _ =>
       CostIs.bind (andBitWord_cost a[m + 2] (sliceWord 0 (w - (m + 2)) b)) fun _ =>
       csaPow2Shift_cost (m + 2) (by omega) _ _ _)
      (by
        simp only [mulPow2FoldCost]
        change (⟨mulPow2FoldCost w m + ((w - (m + 2)) + (w - 1 - (m + 2))),
                 mulPow2FoldCost w m + ((w - (m + 2)) + (w - 1 - (m + 2)))⟩ : Count) = _
        congr 1 <;> omega)

theorem mulPow2Fold_elab {w : ℕ} (hw : 2 ≤ w) (a b : Word w) :
    ∀ (m : ℕ) (hm : m + 2 ≤ w), ElabSpec (mulPow2Fold hw a b m hm) (mulPow2FoldCost w m)
  | 0, _ =>
    ElabSpec.eq
      (ElabSpec.bind (andBitWord_elab a[0] b) fun _ =>
       ElabSpec.bind (andBitWord_elab a[1] (sliceWord 0 (w - 1) b)) fun _ => ElabSpec.pure _)
      (by simp [mulPow2FoldCost])
  | m + 1, hm =>
    ElabSpec.eq
      (ElabSpec.bind (mulPow2Fold_elab hw a b m (by omega)) fun _ =>
       ElabSpec.bind (andBitWord_elab a[m + 2] (sliceWord 0 (w - (m + 2)) b)) fun _ =>
       csaPow2Shift_elab (m + 2) (by omega) _ _ _)
      (by simp [mulPow2FoldCost]; omega)

theorem mulPow2Fold_checked {aff : Prop} {w : ℕ} (hw : 2 ≤ w) (a b : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    ∀ (m : ℕ) (hm : m + 2 ≤ w),
      Checked aff (mulPow2Fold hw a b m hm) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2)
  | 0, _ =>
    Checked.bind (andBitWord_checked a[0] (fun h => ha h 0 (by omega)) b hb) fun _ hs0 =>
    Checked.bind (andBitWord_checked a[1] (fun h => ha h 1 (by omega)) (sliceWord 0 (w - 1) b)
      (fun h => affine_sliceWord 0 (w - 1) (hb h))) fun _ hp1 =>
    Checked.pure _ fun h => ⟨hs0 h, affine_shiftPadWord (by omega) (hp1 h)⟩
  | m + 1, hm =>
    Checked.bind (mulPow2Fold_checked hw a b ha hb m (by omega)) fun _ hsc =>
    Checked.bind (andBitWord_checked a[m + 2] (fun h => ha h (m + 2) (by omega))
      (sliceWord 0 (w - (m + 2)) b) (fun h => affine_sliceWord 0 (w - (m + 2)) (hb h))) fun _ hpk =>
    csaPow2Shift_checked (m + 2) (by omega) _ _ _ (fun h => (hsc h).1) (fun h => (hsc h).2) hpk

theorem mulPow2Fold_safe {w n : ℕ} (hw : 2 ≤ w) (a b : Word w) (ha : ReadsW n a) (hb : ReadsW n b) :
    ∀ (m : ℕ) (hm : m + 2 ≤ w),
      Safe n (mulPow2Fold hw a b m hm) (fun m' r => ReadsW m' r.1 ∧ ReadsW m' r.2)
  | 0, _ =>
    Safe.bind (andBitWord_safe a[0] (ha 0 (by omega)) b hb) fun _ hk1 _ hs0 =>
    Safe.bind (andBitWord_safe a[1] ((ha 1 (by omega)).mono hk1) (sliceWord 0 (w - 1) b)
      ((reads_sliceWord 0 (w - 1) hb).mono hk1)) fun _ hk2 _ hp1 =>
    Safe.pure _ fun _ hm =>
      ⟨hs0.mono (hk2.trans hm), (reads_shiftPadWord (by omega) hp1).mono hm⟩
  | m + 1, hm =>
    Safe.bind (mulPow2Fold_safe hw a b ha hb m (by omega)) fun _ hk1 _ hsc =>
    Safe.bind (andBitWord_safe a[m + 2] ((ha (m + 2) (by omega)).mono hk1)
      (sliceWord 0 (w - (m + 2)) b) ((reads_sliceWord 0 (w - (m + 2)) hb).mono hk1)) fun _ hk2 _ hpk =>
    csaPow2Shift_safe (m + 2) (by omega) _ _ _ (hsc.1.mono hk2) (hsc.2.mono hk2) hpk

private theorem mulPow2_term_mod (env : Environment K) {w k : ℕ} (hk : k < w) (a b : Word w) :
    ((2 ^ k : ℤ) * (((a[k].eval env).val : ℤ) * (wordVal env (sliceWord 0 (w - k) b) : ℤ))) ≡
      ((a[k].eval env).val : ℤ) * (2 ^ k : ℤ) * (wordVal env b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
  have hsl := wordVal_sliceWord_zero env (w - k) b (by omega)
  have hmul2k : (2 ^ k : ℤ) * (wordVal env (sliceWord 0 (w - k) b) : ℤ) ≡
      (2 ^ k : ℤ) * (wordVal env b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hsl ⊢
    obtain ⟨t, ht⟩ := hsl
    refine ⟨t, ?_⟩
    have hp : (2 ^ w : ℤ) = (2 ^ k : ℤ) * (2 ^ (w - k) : ℤ) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hp, ← mul_sub, ht]; ring
  have h1 := hmul2k.mul_left ((a[k].eval env).val : ℤ)
  convert h1 using 1 <;> ring

theorem mulPow2Fold_sound (env : Environment K) {w : ℕ} (hw : 2 ≤ w) (a b : Word w) :
    ∀ (m : ℕ) (hm : m + 2 ≤ w),
      soundJudge env (mulPow2Fold hw a b m hm) (fun r =>
        (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
          (∑ j ∈ Finset.range (m + 2), ((a[j]?.getD 0).eval env).val * 2 ^ j : ℕ) * (wordVal env b : ℤ)
            [ZMOD (2 ^ w : ℤ)])
  | 0, _ =>
    soundJudge.bind (andBitWord_sound env a[0] b) fun s0 hs0 =>
    soundJudge.bind (andBitWord_sound env a[1] (sliceWord 0 (w - 1) b)) fun p1 hp1 =>
    soundJudge.pure _ (by
      have hpad : wordVal env (shiftPadWord 1 (by omega) p1) = 2 ^ 1 * wordVal env p1 :=
        wordVal_shiftPad env (by omega) p1
      rw [hs0, hpad, hp1]
      have ht1 := mulPow2_term_mod env (by omega : 1 < w) a b
      have h0 : (((a[0].eval env).val * wordVal env b : ℕ) : ℤ) +
          ((2 ^ 1 * ((a[1].eval env).val * wordVal env (sliceWord 0 (w - 1) b)) : ℕ) : ℤ) ≡
          ((a[0].eval env).val : ℤ) * (wordVal env b : ℤ) +
          ((a[1].eval env).val : ℤ) * (2 ^ 1 : ℤ) * (wordVal env b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
        have h' := Int.ModEq.add_left (((a[0].eval env).val : ℤ) * (wordVal env b : ℤ)) ht1
        convert h' using 1 <;> (push_cast; ring)
      convert h0 using 1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Vector.getElem?_eq_getElem, show 0 < w by omega, show 1 < w by omega, ↓reduceDIte,
        Option.getD_some, pow_zero, mul_one, pow_one]
      push_cast; ring)
  | m + 1, hm =>
    soundJudge.bind (mulPow2Fold_sound env hw a b m (by omega)) fun sc hsc =>
    soundJudge.bind (andBitWord_sound env a[m + 2] (sliceWord 0 (w - (m + 2)) b)) fun pk hpk =>
    soundJudge.weaken (csaPow2Shift_sound env (m + 2) (by omega) sc.1 sc.2 pk) fun r hr => by
      have hterm := mulPow2_term_mod env (by omega : m + 2 < w) a b
      have hstep : (wordVal env sc.1 : ℤ) + (wordVal env sc.2 : ℤ) + (2 ^ (m + 2) : ℤ) * (wordVal env pk : ℤ) ≡
          ((∑ j ∈ Finset.range (m + 2), ((a[j]?.getD 0).eval env).val * 2 ^ j : ℕ) : ℤ) * (wordVal env b : ℤ) +
          ((a[m + 2].eval env).val : ℤ) * (2 ^ (m + 2) : ℤ) * (wordVal env b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
        rw [hpk]
        simpa only [Nat.cast_mul] using hsc.add hterm
      have hcomb := hr.trans hstep
      convert hcomb using 1
      simp only [Finset.sum_range_succ, Vector.getElem?_eq_getElem, show m + 2 < w by omega,
        ↓reduceDIte, Option.getD_some, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

theorem mulPow2Fold_complete (env : ProverEnvironment K) {w : ℕ} (hw : 2 ≤ w) (a b : Word w) :
    ∀ (m : ℕ) (hm : m + 2 ≤ w),
      completeJudge env (mulPow2Fold hw a b m hm) (fun r =>
        (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) ≡
          (∑ j ∈ Finset.range (m + 2), ((a[j]?.getD 0).eval env.toEnvironment).val * 2 ^ j : ℕ) *
            (wordVal env.toEnvironment b : ℤ) [ZMOD (2 ^ w : ℤ)])
  | 0, _ =>
    completeJudge.bind (andBitWord_complete env a[0] b) fun s0 hs0 =>
    completeJudge.bind (andBitWord_complete env a[1] (sliceWord 0 (w - 1) b)) fun p1 hp1 =>
    completeJudge.pure _ (by
      have hpad : wordVal env.toEnvironment (shiftPadWord 1 (by omega) p1) =
          2 ^ 1 * wordVal env.toEnvironment p1 :=
        wordVal_shiftPad env.toEnvironment (by omega) p1
      rw [hs0, hpad, hp1]
      have ht1 := mulPow2_term_mod env.toEnvironment (by omega : 1 < w) a b
      have h0 : (((a[0].eval env.toEnvironment).val * wordVal env.toEnvironment b : ℕ) : ℤ) +
          ((2 ^ 1 * ((a[1].eval env.toEnvironment).val * wordVal env.toEnvironment (sliceWord 0 (w - 1) b)) : ℕ) : ℤ) ≡
          ((a[0].eval env.toEnvironment).val : ℤ) * (wordVal env.toEnvironment b : ℤ) +
          ((a[1].eval env.toEnvironment).val : ℤ) * (2 ^ 1 : ℤ) * (wordVal env.toEnvironment b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
        have h' := Int.ModEq.add_left (((a[0].eval env.toEnvironment).val : ℤ) * (wordVal env.toEnvironment b : ℤ)) ht1
        convert h' using 1 <;> (push_cast; ring)
      convert h0 using 1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Vector.getElem?_eq_getElem, show 0 < w by omega, show 1 < w by omega, ↓reduceDIte,
        Option.getD_some, pow_zero, mul_one, pow_one]
      push_cast; ring)
  | m + 1, hm =>
    completeJudge.bind (mulPow2Fold_complete env hw a b m (by omega)) fun sc hsc =>
    completeJudge.bind (andBitWord_complete env a[m + 2] (sliceWord 0 (w - (m + 2)) b)) fun pk hpk =>
    completeJudge.weaken (csaPow2Shift_complete env (m + 2) (by omega) sc.1 sc.2 pk) fun r hr => by
      have hterm := mulPow2_term_mod env.toEnvironment (by omega : m + 2 < w) a b
      have hstep : (wordVal env.toEnvironment sc.1 : ℤ) + (wordVal env.toEnvironment sc.2 : ℤ) +
          (2 ^ (m + 2) : ℤ) * (wordVal env.toEnvironment pk : ℤ) ≡
          ((∑ j ∈ Finset.range (m + 2), ((a[j]?.getD 0).eval env.toEnvironment).val * 2 ^ j : ℕ) : ℤ) *
            (wordVal env.toEnvironment b : ℤ) +
          ((a[m + 2].eval env.toEnvironment).val : ℤ) * (2 ^ (m + 2) : ℤ) *
            (wordVal env.toEnvironment b : ℤ) [ZMOD (2 ^ w : ℤ)] := by
        rw [hpk]
        simpa only [Nat.cast_mul] using hsc.add hterm
      have hcomb := hr.trans hstep
      convert hcomb using 1
      simp only [Finset.sum_range_succ, Vector.getElem?_eq_getElem, show m + 2 < w by omega,
        ↓reduceDIte, Option.getD_some, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

def mulPow2RowCount (w : ℕ) : ℕ := if 2 ≤ w then 2 else w

def mulPow2Cost (w : ℕ) : ℕ := if 2 ≤ w then mulPow2FoldCost w (w - 2) else mulPow2Ands w w

def mulPow2Rows {w : ℕ} (a b : Word w) : Circuit K (List (Word w)) :=
  if h : 2 ≤ w then do
    let (s, c) ← mulPow2Fold h a b (w - 2) (by omega)
    return [s, c]
  else
    mulPow2RowsAux a b w le_rfl

theorem mulPow2Rows_cost {w : ℕ} (a b : Word w) :
    CostIs (mulPow2Rows a b) ⟨mulPow2Cost w, mulPow2Cost w⟩ := by
  unfold mulPow2Rows mulPow2Cost
  split_ifs with h
  · exact costIs_eq (CostIs.bind (mulPow2Fold_cost h a b (w - 2) (by omega)) fun _ => CostIs.pure _)
      (by change (⟨mulPow2FoldCost w (w - 2) + 0, mulPow2FoldCost w (w - 2) + 0⟩ : Count) = _; simp)
  · exact mulPow2RowsAux_cost a b w le_rfl

theorem mulPow2Rows_elab {w : ℕ} (a b : Word w) :
    ElabSpec (mulPow2Rows a b) (mulPow2Cost w) := by
  unfold mulPow2Rows mulPow2Cost
  split_ifs with h
  · exact ElabSpec.eq (ElabSpec.bind (mulPow2Fold_elab h a b (w - 2) (by omega)) fun _ => ElabSpec.pure _) (by omega)
  · exact mulPow2RowsAux_elab a b w le_rfl

theorem mulPow2Rows_checked {aff : Prop} {w : ℕ} (a b : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (mulPow2Rows a b) (fun rs => rs.length = mulPow2RowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) := by
  unfold mulPow2Rows mulPow2RowCount
  split_ifs with h
  · exact Checked.bind (mulPow2Fold_checked h a b ha hb (w - 2) (by omega)) fun _ hr =>
      Checked.pure _ fun haff => ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact (hr haff).1
        · exact (hr haff).2⟩
  · exact mulPow2RowsAux_checked a b ha hb w le_rfl

theorem mulPow2Rows_safe {w n : ℕ} (a b : Word w) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (mulPow2Rows a b) (fun m rs => rs.length = mulPow2RowCount w ∧ ∀ x ∈ rs, ReadsW m x) := by
  unfold mulPow2Rows mulPow2RowCount
  split_ifs with h
  · exact Safe.bind (mulPow2Fold_safe h a b ha hb (w - 2) (by omega)) fun _ _ _ hr =>
      Safe.pure _ fun _ hm => ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hr.1.mono hm
        · exact hr.2.mono hm⟩
  · exact mulPow2RowsAux_safe a b ha hb w le_rfl

theorem mulPow2Rows_sound (env : Environment K) {w : ℕ} (a b : Word w) :
    soundJudge env (mulPow2Rows a b) (fun rs =>
      rs.length = mulPow2RowCount w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * (wordVal env b : ℤ) [ZMOD (modVal .pow2 w : ℤ)]) := by
  unfold mulPow2Rows mulPow2RowCount
  split_ifs with h
  · exact soundJudge.bind (mulPow2Fold_sound env h a b (w - 2) (by omega)) fun r hr =>
      soundJudge.pure _ ⟨rfl, by
        simp only [listWordSum, add_zero, modVal]
        have hw : w - 2 + 2 = w := by omega
        rw [hw, ← wordVal_eq_sum] at hr
        exact_mod_cast hr⟩
  · exact soundJudge.weaken (mulPow2RowsAux_sound env a b w le_rfl) fun _ ⟨hlen, hmod⟩ =>
      ⟨hlen, by rw [wordVal_eq_sum]; simpa [modVal] using hmod⟩

theorem mulPow2Rows_complete (env : ProverEnvironment K) {w : ℕ} (a b : Word w) :
    completeJudge env (mulPow2Rows a b) (fun rs =>
      rs.length = mulPow2RowCount w ∧
      listWordSum env.toEnvironment rs ≡ (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ)
        [ZMOD (modVal .pow2 w : ℤ)]) := by
  unfold mulPow2Rows mulPow2RowCount
  split_ifs with h
  · exact completeJudge.bind (mulPow2Fold_complete env h a b (w - 2) (by omega)) fun r hr =>
      completeJudge.pure _ ⟨rfl, by
        simp only [listWordSum, add_zero, modVal]
        have hw : w - 2 + 2 = w := by omega
        rw [hw, ← wordVal_eq_sum] at hr
        exact_mod_cast hr⟩
  · exact completeJudge.weaken (mulPow2RowsAux_complete env a b w le_rfl) fun _ ⟨hlen, hmod⟩ =>
      ⟨hlen, by rw [wordVal_eq_sum]; simpa [modVal] using hmod⟩

/-- Partial products for `a * b mod (2^w - 1)`: `w` rows, `w * w` AND gates. -/
def mulMersRowsAux {w : ℕ} (a b : Word w) : (k : ℕ) → k ≤ w → Circuit K (List (Word w))
  | 0, _ => pure []
  | k + 1, hk => do
    let rest ← mulMersRowsAux a b k (by omega)
    let prod ← andBitWord a[k] b
    return rotlWord k (by omega) prod :: rest

theorem mulMersRowsAux_cost {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), CostIs (mulMersRowsAux a b k hk) ⟨k * w, k * w⟩
  | 0, _ => costIs_eq (CostIs.pure _) (by simp [Count.zero])
  | k + 1, hk =>
    costIs_eq
      (CostIs.bind (mulMersRowsAux_cost a b k (by omega)) fun _ =>
       CostIs.bind (andBitWord_cost a[k] b) fun _ => CostIs.pure _)
      (by change (⟨k * w + (w + 0), k * w + (w + 0)⟩ : Count) = ⟨(k + 1) * w, (k + 1) * w⟩; congr 1 <;> ring)

theorem mulMersRowsAux_elab {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), ElabSpec (mulMersRowsAux a b k hk) (k * w)
  | 0, _ => ElabSpec.eq (ElabSpec.pure _) (by simp)
  | k + 1, hk =>
    ElabSpec.eq
      (ElabSpec.bind (mulMersRowsAux_elab a b k (by omega)) fun _ =>
       ElabSpec.bind (andBitWord_elab a[k] b) fun _ => ElabSpec.pure _)
      (by ring)

theorem mulMersRowsAux_checked {aff : Prop} {w : ℕ} (a b : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    ∀ (k : ℕ) (hk : k ≤ w),
      Checked aff (mulMersRowsAux a b k hk) (fun rs => rs.length = k ∧ ∀ x ∈ rs, GF2Core.AffineW x)
  | 0, _ => Checked.pure _ fun _ => ⟨rfl, fun _ h => by cases h⟩
  | k + 1, hk =>
    Checked.bind (mulMersRowsAux_checked a b ha hb k (by omega)) fun _ hrest =>
    Checked.bind (andBitWord_checked a[k] (fun h => ha h k (by omega)) b hb) fun _ hprod =>
    Checked.pure _ fun h =>
      ⟨by simp [(hrest h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact affine_rotlWord k (by omega) (hprod h)
        · exact (hrest h).2 x hx⟩

theorem mulMersRowsAux_safe {w n : ℕ} (a b : Word w) (ha : ReadsW n a) (hb : ReadsW n b) :
    ∀ (k : ℕ) (hk : k ≤ w),
      Safe n (mulMersRowsAux a b k hk) (fun m rs => rs.length = k ∧ ∀ x ∈ rs, ReadsW m x)
  | 0, _ => Safe.pure _ fun _ _ => ⟨rfl, fun _ h => by cases h⟩
  | k + 1, hk =>
    Safe.bind (mulMersRowsAux_safe a b ha hb k (by omega)) fun _ hk1 _ hrest =>
    Safe.bind (andBitWord_safe a[k] ((ha k (by omega)).mono hk1) b (hb.mono hk1)) fun _ hk2 _ hprod =>
    Safe.pure _ fun _ hn =>
      ⟨by simp [hrest.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact (reads_rotlWord k (by omega) hprod).mono hn
        · exact (hrest.2 x hx).mono (hk2.trans hn)⟩

theorem mulMersRowsAux_sound (env : Environment K) {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      soundJudge env (mulMersRowsAux a b k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env rs ≡
          (∑ j ∈ Finset.range k, ((a[j]?.getD 0).eval env).val * 2 ^ j : ℕ) * (wordVal env b : ℤ)
            [ZMOD (modVal .mers w : ℤ)])
  | 0, _ => soundJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | k + 1, hk =>
    soundJudge.bind (mulMersRowsAux_sound env a b k (by omega)) fun rest ⟨hlen, hrest⟩ =>
    soundJudge.bind (andBitWord_sound env a[k] b) fun prod hprod =>
    soundJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hrot := wordVal_rotlWord_mod env k (by omega) prod
      rw [hprod] at hrot
      have hkw : k < w := by omega
      have hcomb := hrot.add hrest
      convert hcomb using 1
      simp only [Vector.getElem?_eq_getElem, hkw, ↓reduceDIte, Option.getD_some, Nat.cast_mul]; ring⟩

theorem mulMersRowsAux_complete (env : ProverEnvironment K) {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      completeJudge env (mulMersRowsAux a b k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env.toEnvironment rs ≡
          (∑ j ∈ Finset.range k, ((a[j]?.getD 0).eval env.toEnvironment).val * 2 ^ j : ℕ) *
            (wordVal env.toEnvironment b : ℤ) [ZMOD (modVal .mers w : ℤ)])
  | 0, _ => completeJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | k + 1, hk =>
    completeJudge.bind (mulMersRowsAux_complete env a b k (by omega)) fun rest ⟨hlen, hrest⟩ =>
    completeJudge.bind (andBitWord_complete env a[k] b) fun prod hprod =>
    completeJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hrot := wordVal_rotlWord_mod env.toEnvironment k (by omega) prod
      rw [hprod] at hrot
      have hkw : k < w := by omega
      have hcomb := hrot.add hrest
      convert hcomb using 1
      simp only [Vector.getElem?_eq_getElem, hkw, ↓reduceDIte, Option.getD_some, Nat.cast_mul]; ring⟩

def mulMersRows {w : ℕ} (a b : Word w) : Circuit K (List (Word w)) :=
  mulMersRowsAux a b w le_rfl

theorem mulMersRows_cost {w : ℕ} (a b : Word w) : CostIs (mulMersRows a b) ⟨w * w, w * w⟩ :=
  mulMersRowsAux_cost a b w le_rfl

theorem mulMersRows_elab {w : ℕ} (a b : Word w) : ElabSpec (mulMersRows a b) (w * w) :=
  mulMersRowsAux_elab a b w le_rfl

theorem mulMersRows_checked {aff : Prop} {w : ℕ} (a b : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (mulMersRows a b) (fun rs => rs.length = w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  mulMersRowsAux_checked a b ha hb w le_rfl

theorem mulMersRows_safe {w n : ℕ} (a b : Word w) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (mulMersRows a b) (fun m rs => rs.length = w ∧ ∀ x ∈ rs, ReadsW m x) :=
  mulMersRowsAux_safe a b ha hb w le_rfl

theorem mulMersRows_sound (env : Environment K) {w : ℕ} (a b : Word w) :
    soundJudge env (mulMersRows a b) (fun rs =>
      rs.length = w ∧ listWordSum env rs ≡ (wordVal env a : ℤ) * (wordVal env b : ℤ) [ZMOD (modVal .mers w : ℤ)]) :=
  soundJudge.weaken (mulMersRowsAux_sound env a b w le_rfl) fun _ ⟨hlen, hmod⟩ =>
    ⟨hlen, by rw [wordVal_eq_sum]; exact hmod⟩

theorem mulMersRows_complete (env : ProverEnvironment K) {w : ℕ} (a b : Word w) :
    completeJudge env (mulMersRows a b) (fun rs =>
      rs.length = w ∧
      listWordSum env.toEnvironment rs ≡ (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ)
        [ZMOD (modVal .mers w : ℤ)]) :=
  completeJudge.weaken (mulMersRowsAux_complete env a b w le_rfl) fun _ ⟨hlen, hmod⟩ =>
    ⟨hlen, by rw [wordVal_eq_sum]; exact hmod⟩

/-- Partial products for `a_lo * b_lo mod (2^w + 1)`: `k` rows with bias `2^k - 1 - k`. -/
def mulFermLoAux {w : ℕ} (a b : Word w) : (k : ℕ) → k ≤ w → Circuit K (List (Word w))
  | 0, _ => pure []
  | k + 1, hk => do
    let rest ← mulFermLoAux a b k (by omega)
    let prod ← andBitWord a[k] b
    return negRotlWord k (by omega) prod :: rest

theorem mulFermLoAux_cost {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), CostIs (mulFermLoAux a b k hk) ⟨k * w, k * w⟩
  | 0, _ => costIs_eq (CostIs.pure _) (by simp [Count.zero])
  | k + 1, hk =>
    costIs_eq
      (CostIs.bind (mulFermLoAux_cost a b k (by omega)) fun _ =>
       CostIs.bind (andBitWord_cost a[k] b) fun _ => CostIs.pure _)
      (by change (⟨k * w + (w + 0), k * w + (w + 0)⟩ : Count) = ⟨(k + 1) * w, (k + 1) * w⟩; congr 1 <;> ring)

theorem mulFermLoAux_elab {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), ElabSpec (mulFermLoAux a b k hk) (k * w)
  | 0, _ => ElabSpec.eq (ElabSpec.pure _) (by simp)
  | k + 1, hk =>
    ElabSpec.eq
      (ElabSpec.bind (mulFermLoAux_elab a b k (by omega)) fun _ =>
       ElabSpec.bind (andBitWord_elab a[k] b) fun _ => ElabSpec.pure _)
      (by ring)

theorem mulFermLoAux_checked {aff : Prop} {w : ℕ} (a b : Word w)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    ∀ (k : ℕ) (hk : k ≤ w),
      Checked aff (mulFermLoAux a b k hk) (fun rs => rs.length = k ∧ ∀ x ∈ rs, GF2Core.AffineW x)
  | 0, _ => Checked.pure _ fun _ => ⟨rfl, fun _ h => by cases h⟩
  | k + 1, hk =>
    Checked.bind (mulFermLoAux_checked a b ha hb k (by omega)) fun _ hrest =>
    Checked.bind (andBitWord_checked a[k] (fun h => ha h k (by omega)) b hb) fun _ hprod =>
    Checked.pure _ fun h =>
      ⟨by simp [(hrest h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact affine_negRotlWord k (by omega) (hprod h)
        · exact (hrest h).2 x hx⟩

theorem mulFermLoAux_safe {w n : ℕ} (a b : Word w) (ha : ReadsW n a) (hb : ReadsW n b) :
    ∀ (k : ℕ) (hk : k ≤ w),
      Safe n (mulFermLoAux a b k hk) (fun m rs => rs.length = k ∧ ∀ x ∈ rs, ReadsW m x)
  | 0, _ => Safe.pure _ fun _ _ => ⟨rfl, fun _ h => by cases h⟩
  | k + 1, hk =>
    Safe.bind (mulFermLoAux_safe a b ha hb k (by omega)) fun _ hk1 _ hrest =>
    Safe.bind (andBitWord_safe a[k] ((ha k (by omega)).mono hk1) b (hb.mono hk1)) fun _ hk2 _ hprod =>
    Safe.pure _ fun _ hn =>
      ⟨by simp [hrest.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact (reads_negRotlWord k (by omega) hprod).mono hn
        · exact (hrest.2 x hx).mono (hk2.trans hn)⟩

theorem mulFermLoAux_sound (env : Environment K) {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      soundJudge env (mulFermLoAux a b k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env rs ≡
          (∑ j ∈ Finset.range k, ((a[j]?.getD 0).eval env).val * 2 ^ j : ℕ) * (wordVal env b : ℤ) +
            ((2 ^ k : ℤ) - 1 - (k : ℤ)) [ZMOD (modVal .ferm w : ℤ)])
  | 0, _ => soundJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | k + 1, hk =>
    soundJudge.bind (mulFermLoAux_sound env a b k (by omega)) fun rest ⟨hlen, hrest⟩ =>
    soundJudge.bind (andBitWord_sound env a[k] b) fun prod hprod =>
    soundJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one]
      have hrot := wordVal_negRotlWord_mod env k (by omega) prod
      rw [hprod] at hrot
      have hkw : k < w := by omega
      have hcomb := hrot.add hrest
      convert hcomb using 1
      simp only [Vector.getElem?_eq_getElem, hkw, ↓reduceDIte, Option.getD_some, Nat.cast_mul, pow_succ]; ring⟩

theorem mulFermLoAux_complete (env : ProverEnvironment K) {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      completeJudge env (mulFermLoAux a b k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env.toEnvironment rs ≡
          (∑ j ∈ Finset.range k, ((a[j]?.getD 0).eval env.toEnvironment).val * 2 ^ j : ℕ) *
            (wordVal env.toEnvironment b : ℤ) + ((2 ^ k : ℤ) - 1 - (k : ℤ)) [ZMOD (modVal .ferm w : ℤ)])
  | 0, _ => completeJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | k + 1, hk =>
    completeJudge.bind (mulFermLoAux_complete env a b k (by omega)) fun rest ⟨hlen, hrest⟩ =>
    completeJudge.bind (andBitWord_complete env a[k] b) fun prod hprod =>
    completeJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one]
      have hrot := wordVal_negRotlWord_mod env.toEnvironment k (by omega) prod
      rw [hprod] at hrot
      have hkw : k < w := by omega
      have hcomb := hrot.add hrest
      convert hcomb using 1
      simp only [Vector.getElem?_eq_getElem, hkw, ↓reduceDIte, Option.getD_some, Nat.cast_mul, pow_succ]; ring⟩

/-- Static bias of `mulFermRows`: `(2^w - 1 - w) - 4`. -/
def mulFermBias (w : ℕ) : ℤ := ((2 ^ w : ℤ) - 1 - (w : ℤ)) - 4

/-- Full multiplication rows for `a, b : Word (w + 1)` mod `2^w + 1`: `w + 3` rows, `(w + 1)^2` AND gates. -/
def mulFermRows {w : ℕ} (a b : Word (w + 1)) : Circuit K (List (Word w)) := do
  let loRows ← mulFermLoAux (vpop a) (vpop b) w le_rfl
  let r1 ← andBitWord a[w] (vpop b)
  let r2 ← andBitWord b[w] (vpop a)
  let hh ← andGate a[w] b[w]
  return notWord r1 :: notWord r2 :: bit0Word w hh :: loRows

theorem mulFermRows_cost {w : ℕ} (a b : Word (w + 1)) :
    CostIs (mulFermRows a b) ⟨(w + 1) * (w + 1), (w + 1) * (w + 1)⟩ :=
  costIs_eq
    (CostIs.bind (mulFermLoAux_cost (vpop a) (vpop b) w le_rfl) fun _ =>
     CostIs.bind (andBitWord_cost a[w] (vpop b)) fun _ =>
     CostIs.bind (andBitWord_cost b[w] (vpop a)) fun _ =>
     CostIs.bind (andGate_cost a[w] b[w]) fun _ => CostIs.pure _)
    (by change (⟨w * w + (w + (w + (1 + 0))), w * w + (w + (w + (1 + 0)))⟩ : Count) = _; congr 1 <;> ring)

theorem mulFermRows_elab {w : ℕ} (a b : Word (w + 1)) :
    ElabSpec (mulFermRows a b) ((w + 1) * (w + 1)) :=
  ElabSpec.eq
    (ElabSpec.bind (mulFermLoAux_elab (vpop a) (vpop b) w le_rfl) fun _ =>
     ElabSpec.bind (andBitWord_elab a[w] (vpop b)) fun _ =>
     ElabSpec.bind (andBitWord_elab b[w] (vpop a)) fun _ =>
     ElabSpec.bind (andGate_elab a[w] b[w]) fun _ => ElabSpec.pure _)
    (by ring)

theorem mulFermRows_checked {aff : Prop} {w : ℕ} (a b : Word (w + 1))
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (mulFermRows a b) (fun rs => rs.length = w + 3 ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (mulFermLoAux_checked (vpop a) (vpop b)
    (fun h i hi => by simpa [vpop] using ha h i (by omega))
    (fun h i hi => by simpa [vpop] using hb h i (by omega)) w le_rfl) fun _ hlo =>
  Checked.bind (andBitWord_checked a[w] (fun h => ha h w (by omega)) (vpop b)
    (fun h i hi => by simpa [vpop] using hb h i (by omega))) fun _ hr1 =>
  Checked.bind (andBitWord_checked b[w] (fun h => hb h w (by omega)) (vpop a)
    (fun h i hi => by simpa [vpop] using ha h i (by omega))) fun _ hr2 =>
  Checked.bind (andGate_checked a[w] b[w] (fun h => ha h w (by omega)) (fun h => hb h w (by omega))) fun _ hhh =>
  Checked.pure _ fun h =>
    ⟨by simp [(hlo h).1], fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact affine_notWord (hr1 h)
      · exact affine_notWord (hr2 h)
      · exact affine_bitScaleWord w (hhh h) 1
      · exact (hlo h).2 x hx⟩

theorem mulFermRows_safe {w n : ℕ} (a b : Word (w + 1)) (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (mulFermRows a b) (fun m rs => rs.length = w + 3 ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (mulFermLoAux_safe (vpop a) (vpop b)
    (fun i hi => by simpa [vpop] using ha i (by omega))
    (fun i hi => by simpa [vpop] using hb i (by omega)) w le_rfl) fun _ hk1 _ hlo =>
  Safe.bind (andBitWord_safe a[w] ((ha w (by omega)).mono hk1) (vpop b)
    (fun i hi => by simpa [vpop] using (hb i (by omega)).mono hk1)) fun _ hk2 _ hr1 =>
  Safe.bind (andBitWord_safe b[w] ((hb w (by omega)).mono (hk1.trans hk2)) (vpop a)
    (fun i hi => by simpa [vpop] using (ha i (by omega)).mono (hk1.trans hk2))) fun _ hk3 _ hr2 =>
  Safe.bind (andGate_safe a[w] b[w] ((ha w (by omega)).mono ((hk1.trans hk2).trans hk3))
    ((hb w (by omega)).mono ((hk1.trans hk2).trans hk3))) fun _ hk4 _ hhh =>
  Safe.pure _ fun _ hn =>
    ⟨by simp [hlo.1], fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact (reads_notWord hr1).mono ((hk3.trans hk4).trans hn)
      · exact (reads_notWord hr2).mono (hk4.trans hn)
      · exact (reads_bitScaleWord w hhh 1).mono hn
      · exact (hlo.2 x hx).mono (((hk2.trans hk3).trans hk4).trans hn)⟩

private theorem mulFerm_combine (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word (w + 1))
    {loRows : List (Word w)} {r1 r2 : Word w} {hh : Wire}
    (hlo : listWordSum env loRows ≡
      (wordVal env (vpop a) : ℤ) * (wordVal env (vpop b) : ℤ) + ((2 ^ w : ℤ) - 1 - (w : ℤ))
        [ZMOD (modVal .ferm w : ℤ)])
    (hr1 : wordVal env r1 = (a[w].eval env).val * wordVal env (vpop b))
    (hr2 : wordVal env r2 = (b[w].eval env).val * wordVal env (vpop a))
    (hhh : hh.eval env = a[w].eval env * b[w].eval env) :
    listWordSum env (notWord r1 :: notWord r2 :: bit0Word w hh :: loRows) ≡
      (wordVal env a : ℤ) * (wordVal env b : ℤ) + mulFermBias w [ZMOD (modVal .ferm w : ℤ)] := by
  have ha_eq : (wordVal env a : ℤ) ≡ (wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [wordVal_pop env a, ← wordVal_vpop' env a, Int.modEq_iff_dvd,
        show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-((a[w].eval env).val : ℤ), by push_cast; ring⟩
  have hb_eq : (wordVal env b : ℤ) ≡ (wordVal env (vpop b) : ℤ) - ((b[w].eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [wordVal_pop env b, ← wordVal_vpop' env b, Int.modEq_iff_dvd,
        show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-((b[w].eval env).val : ℤ), by push_cast; ring⟩
  have hab := ha_eq.mul hb_eq
  have hn1 : (wordVal env (notWord r1) : ℤ) ≡ -(wordVal env r1 : ℤ) - 2 [ZMOD (modVal .ferm w : ℤ)] := by
    have hn := wordVal_notWord env r1
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-1, by zify at hn; linarith⟩
  have hn2 : (wordVal env (notWord r2) : ℤ) ≡ -(wordVal env r2 : ℤ) - 2 [ZMOD (modVal .ferm w : ℤ)] := by
    have hn := wordVal_notWord env r2
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-1, by zify at hn; linarith⟩
  have hsum : listWordSum env (notWord r1 :: notWord r2 :: bit0Word w hh :: loRows) ≡
      (-(wordVal env r1 : ℤ) - 2) + (-(wordVal env r2 : ℤ) - 2) + (wordVal env (bit0Word w hh) : ℤ) +
        ((wordVal env (vpop a) : ℤ) * (wordVal env (vpop b) : ℤ) + ((2 ^ w : ℤ) - 1 - (w : ℤ)))
        [ZMOD (modVal .ferm w : ℤ)] := by
    simp only [listWordSum]
    have h1 := ((hn1.add hn2).add (Int.ModEq.refl (wordVal env (bit0Word w hh) : ℤ))).add hlo
    convert h1 using 1; ring
  have hrhs : (-(wordVal env r1 : ℤ) - 2) + (-(wordVal env r2 : ℤ) - 2) + (wordVal env (bit0Word w hh) : ℤ) +
        ((wordVal env (vpop a) : ℤ) * (wordVal env (vpop b) : ℤ) + ((2 ^ w : ℤ) - 1 - (w : ℤ))) =
      ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) *
        ((wordVal env (vpop b) : ℤ) - ((b[w].eval env).val : ℤ)) + mulFermBias w := by
    rw [hr1, hr2, wordVal_bit0Word env hw, hhh, f2_and_val, mulFermBias]
    push_cast; ring
  rw [hrhs] at hsum
  exact hsum.trans (hab.symm.add_right (mulFermBias w))

theorem mulFermRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word (w + 1)) :
    soundJudge env (mulFermRows a b) (fun rs =>
      rs.length = w + 3 ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * (wordVal env b : ℤ) + mulFermBias w [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (mulFermLoAux_sound env (vpop a) (vpop b) w le_rfl) fun _ ⟨hlen, hlo⟩ =>
  soundJudge.bind (andBitWord_sound env a[w] (vpop b)) fun _ hr1 =>
  soundJudge.bind (andBitWord_sound env b[w] (vpop a)) fun _ hr2 =>
  soundJudge.bind (andGate_sound env a[w] b[w]) fun _ hhh =>
  soundJudge.pure _ ⟨by simp [hlen], by
    rw [← wordVal_eq_sum] at hlo
    exact mulFerm_combine env hw a b hlo hr1 hr2 hhh⟩

theorem mulFermRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a b : Word (w + 1)) :
    completeJudge env (mulFermRows a b) (fun rs =>
      rs.length = w + 3 ∧
      listWordSum env.toEnvironment rs ≡
        (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment b : ℤ) + mulFermBias w
          [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (mulFermLoAux_complete env (vpop a) (vpop b) w le_rfl) fun _ ⟨hlen, hlo⟩ =>
  completeJudge.bind (andBitWord_complete env a[w] (vpop b)) fun _ hr1 =>
  completeJudge.bind (andBitWord_complete env b[w] (vpop a)) fun _ hr2 =>
  completeJudge.bind (andGate_complete env a[w] b[w]) fun _ hhh =>
  completeJudge.pure _ ⟨by simp [hlen], by
    rw [← wordVal_eq_sum] at hlo
    exact mulFerm_combine env.toEnvironment hw a b hlo hr1 hr2 hhh⟩

/-! ## 3. Half-Cost Squaring Row Builders: `sqrPow2Rows`, `sqrMersRows`, `sqrFermRows` -/

/-- Diagonal bits of `a^2 mod 2^w`: bit `2*k` is `a[k]`, odd bits are `0` (0 gates). -/
def diagPow2 {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun i : Fin w => if i.val % 2 = 0 then a[i.val / 2]'(by omega) else (0 : Wire)

theorem affine_diagPow2 {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) : GF2Core.AffineW (diagPow2 a) := by
  intro i hi; simp only [diagPow2, Vector.getElem_ofFn]; split_ifs
  · exact ha (i / 2) (by omega)
  · exact affine_const 0

theorem reads_diagPow2 {m w : ℕ} {a : Word w} (ha : ReadsW m a) : ReadsW m (diagPow2 a) := by
  intro i hi; simp only [diagPow2, Vector.getElem_ofFn]; split_ifs
  · exact ha (i / 2) (by omega)
  · exact Reads.const m 0

/-- Off-diagonal rows for `a^2 mod 2^w`: for `i = 0 .. k-1` (where `2*i + 2 ≤ w`),
    computes `a[i] & a[j]` for `j ∈ [i+1, w - 1 - i)` at bit `i + j + 1`. -/
def sqrPow2OffAux {w : ℕ} (a : Word w) : (k : ℕ) → 2 * k ≤ w → Circuit K (List (Word w))
  | 0, _ => pure []
  | k + 1, hk => do
    let rest ← sqrPow2OffAux a k (by omega)
    let len := w - (2 * k + 2)
    let prod ← andBitWord a[k] (sliceWord (k + 1) len a)
    let row : Word w := Vector.ofFn fun i : Fin w =>
      if h : i.val < 2 * k + 2 then (0 : Wire) else prod[i.val - (2 * k + 2)]'(by omega)
    return row :: rest

def sqrPow2Ands (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sqrPow2Ands w k + (w - (2 * k + 2))

theorem sqrPow2OffAux_cost {w : ℕ} (a : Word w) :
    ∀ (k : ℕ) (hk : 2 * k ≤ w), CostIs (sqrPow2OffAux a k hk) ⟨sqrPow2Ands w k, sqrPow2Ands w k⟩
  | 0, _ => costIs_eq (CostIs.pure _) (by simp [sqrPow2Ands, Count.zero])
  | k + 1, hk =>
    costIs_eq
      (CostIs.bind (sqrPow2OffAux_cost a k (by omega)) fun _ =>
       CostIs.bind (andBitWord_cost a[k] (sliceWord (k + 1) (w - (2 * k + 2)) a)) fun _ => CostIs.pure _)
      (by simp only [sqrPow2Ands]; change (⟨sqrPow2Ands w k + ((w - (2 * k + 2)) + 0), sqrPow2Ands w k + ((w - (2 * k + 2)) + 0)⟩ : Count) = _; simp)

theorem sqrPow2OffAux_elab {w : ℕ} (a : Word w) :
    ∀ (k : ℕ) (hk : 2 * k ≤ w), ElabSpec (sqrPow2OffAux a k hk) (sqrPow2Ands w k)
  | 0, _ => ElabSpec.eq (ElabSpec.pure _) (by simp [sqrPow2Ands])
  | k + 1, hk =>
    ElabSpec.eq
      (ElabSpec.bind (sqrPow2OffAux_elab a k (by omega)) fun _ =>
       ElabSpec.bind (andBitWord_elab a[k] (sliceWord (k + 1) (w - (2 * k + 2)) a)) fun _ => ElabSpec.pure _)
      (by simp [sqrPow2Ands])

theorem sqrPow2OffAux_checked {aff : Prop} {w : ℕ} (a : Word w) (ha : aff → GF2Core.AffineW a) :
    ∀ (k : ℕ) (hk : 2 * k ≤ w),
      Checked aff (sqrPow2OffAux a k hk) (fun rs => rs.length = k ∧ ∀ x ∈ rs, GF2Core.AffineW x)
  | 0, _ => Checked.pure _ fun _ => ⟨rfl, fun _ h => by cases h⟩
  | k + 1, hk =>
    Checked.bind (sqrPow2OffAux_checked a ha k (by omega)) fun _ hrest =>
    Checked.bind (andBitWord_checked a[k] (fun h => ha h k (by omega))
      (sliceWord (k + 1) (w - (2 * k + 2)) a) (fun h => affine_sliceWord _ _ (ha h))) fun _ hprod =>
    Checked.pure _ fun h =>
      ⟨by simp [(hrest h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · intro i hi; simp only [Vector.getElem_ofFn]; split_ifs with hlt
          · exact affine_const 0
          · exact hprod h (i - (2 * k + 2)) (by omega)
        · exact (hrest h).2 x hx⟩

theorem sqrPow2OffAux_safe {w n : ℕ} (a : Word w) (ha : ReadsW n a) :
    ∀ (k : ℕ) (hk : 2 * k ≤ w),
      Safe n (sqrPow2OffAux a k hk) (fun m rs => rs.length = k ∧ ∀ x ∈ rs, ReadsW m x)
  | 0, _ => Safe.pure _ fun _ _ => ⟨rfl, fun _ h => by cases h⟩
  | k + 1, hk =>
    Safe.bind (sqrPow2OffAux_safe a ha k (by omega)) fun _ hk1 _ hrest =>
    Safe.bind (andBitWord_safe a[k] ((ha k (by omega)).mono hk1)
      (sliceWord (k + 1) (w - (2 * k + 2)) a) ((reads_sliceWord _ _ ha).mono hk1)) fun _ hk2 _ hprod =>
    Safe.pure _ fun _ hn =>
      ⟨by simp [hrest.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · intro i hi; simp only [Vector.getElem_ofFn]; split_ifs with hlt
          · exact Reads.const _ 0
          · exact (hprod (i - (2 * k + 2)) (by omega)).mono hn
        · exact (hrest.2 x hx).mono (hk2.trans hn)⟩

/-- Helper: algebraic decomposition of `wordVal a ^ 2` into diagonal + off-diagonal sums. -/
private theorem wordVal_sq_decomp (env : Environment K) {w : ℕ} (a : Word w) :
    wordVal env a * wordVal env a =
      ∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) +
      ∑ i ∈ Finset.range w,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) := by
  have hbit_sq : ∀ x : K, x.val * x.val = x.val := fun x => by
    rcases f2_cases x with rfl | rfl <;> decide
  have hgen : ∀ n, (∑ i ∈ Finset.range n, ((a[i]?.getD 0).eval env).val * 2 ^ i) *
      (∑ i ∈ Finset.range n, ((a[i]?.getD 0).eval env).val * 2 ^ i) =
      ∑ i ∈ Finset.range n, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) +
      ∑ i ∈ Finset.range n,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (n - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      set f : ℕ → ℕ := fun i => ((a[i]?.getD 0).eval env).val * 2 ^ i
      have hsq : (∑ i ∈ Finset.range (m + 1), f i) * (∑ i ∈ Finset.range (m + 1), f i) =
          (∑ i ∈ Finset.range m, f i) * (∑ i ∈ Finset.range m, f i) +
          2 * f m * (∑ i ∈ Finset.range m, f i) + f m * f m := by
        rw [Finset.sum_range_succ]; ring
      rw [hsq, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      have hfm : f m * f m = ((a[m]?.getD 0).eval env).val * 2 ^ (2 * m) := by
        simp only [f]
        have : (((a[m]?.getD 0).eval env).val * 2 ^ m) * (((a[m]?.getD 0).eval env).val * 2 ^ m) =
            (((a[m]?.getD 0).eval env).val * ((a[m]?.getD 0).eval env).val) * (2 ^ m * 2 ^ m) := by ring
        rw [this, hbit_sq, ← pow_add, show m + m = 2 * m by omega]
      have hzero_last : m + 1 - (m + 1) = 0 := by omega
      rw [hzero_last, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      have hoff : ∑ i ∈ Finset.range m,
          2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
            (∑ j ∈ Finset.range (m + 1 - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) =
          ∑ i ∈ Finset.range m,
            2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
              (∑ j ∈ Finset.range (m - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) +
          2 * f m * (∑ i ∈ Finset.range m, f i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i hi
        have hi' : i < m := Finset.mem_range.mp hi
        have hstep : m + 1 - (i + 1) = (m - (i + 1)) + 1 := by omega
        rw [hstep, Finset.sum_range_succ, mul_add]
        congr 1
        have hidx : i + 1 + (m - (i + 1)) = m := by omega
        rw [hidx]; simp only [f]; ring
      rw [hoff, hfm]; ring
  rw [wordVal_eq_sum]; exact hgen w

private theorem wordVal_diagPow2_mod (env : Environment K) {w : ℕ} (a : Word w) :
    (wordVal env (diagPow2 a) : ℤ) ≡
      (∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) [ZMOD (2 ^ w : ℤ)] := by
  have hsplit : ∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) =
      wordVal env (diagPow2 a) +
      2 ^ w * ∑ i ∈ Finset.range (w - (w + 1) / 2),
        ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i) - w) := by
    have hdiag : wordVal env (diagPow2 a) =
        ∑ i ∈ Finset.range ((w + 1) / 2), ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) := by
      rw [wordVal_eq_sum]
      have h2k : ∀ n, ∑ j ∈ Finset.range n,
          (if j % 2 = 0 then ((a[j / 2]?.getD 0).eval env).val else 0) * 2 ^ j =
          ∑ i ∈ Finset.range ((n + 1) / 2), ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hm : m % 2 = 0
          · have h1 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
            have h2 : (m + 1) / 2 = m / 2 := by omega
            have h3 : 2 * (m / 2) = m := by omega
            rw [h1, Finset.sum_range_succ, h2, h3]; simp [hm]
          · have h1 : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
            rw [h1]; simp [hm]
      rw [← h2k w]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j < w := Finset.mem_range.mp hj
      have hj2 : j / 2 < w := by omega
      simp only [diagPow2, Vector.getElem?_eq_getElem, hj', hj2, ↓reduceDIte, Option.getD_some,
        Vector.getElem_ofFn]
      split_ifs <;> simp [Expression.eval]
    rw [hdiag]
    have hle : (w + 1) / 2 ≤ w := by omega
    have hw : w = (w + 1) / 2 + (w - (w + 1) / 2) := by omega
    conv_lhs => arg 1; rw [hw]
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    have hge : w ≤ 2 * ((w + 1) / 2 + i) := by omega
    calc ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i))
        = ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * (2 ^ w * 2 ^ (2 * ((w + 1) / 2 + i) - w)) := by
          rw [← pow_add, Nat.add_sub_of_le hge]
      _ = 2 ^ w * (((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i) - w)) := by ring
  rw [Int.modEq_iff_dvd]
  refine ⟨((∑ i ∈ Finset.range (w - (w + 1) / 2),
    ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i) - w) : ℕ) : ℤ), ?_⟩
  have hz : ((∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) : ℤ) =
      (wordVal env (diagPow2 a) : ℤ) + (2 ^ w : ℤ) *
        ((∑ i ∈ Finset.range (w - (w + 1) / 2),
          ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i) - w) : ℕ) : ℤ) := by
    exact_mod_cast hsplit
  linarith

private theorem sqrPow2_term_mod (env : Environment K) {w k : ℕ} (hk : 2 * k + 2 ≤ w) (a : Word w) :
    (2 ^ (2 * k + 2) * (((a[k].eval env).val) * wordVal env (sliceWord (k + 1) (w - (2 * k + 2)) a)) : ℤ) ≡
      (2 * ((a[k]?.getD 0).eval env).val * 2 ^ k *
        (∑ j ∈ Finset.range (w - (k + 1)), ((a[(k + 1) + j]?.getD 0).eval env).val * 2 ^ ((k + 1) + j)) : ℕ)
        [ZMOD (2 ^ w : ℤ)] := by
  have hkw : k < w := by omega
  have hsum : ∑ j ∈ Finset.range (w - (k + 1)), ((a[(k + 1) + j]?.getD 0).eval env).val * 2 ^ ((k + 1) + j) =
      2 ^ (k + 1) * (wordVal env (sliceWord (k + 1) (w - (2 * k + 2)) a) +
        2 ^ (w - (2 * k + 2)) * ∑ j ∈ Finset.range (k + 1),
          ((a[(k + 1) + (w - (2 * k + 2) + j)]?.getD 0).eval env).val * 2 ^ j) := by
    have hlen : w - (k + 1) = (w - (2 * k + 2)) + (k + 1) := by omega
    rw [hlen, Finset.sum_range_add, Finset.mul_sum, mul_add]
    congr 1
    · rw [wordVal_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j < w - (2 * k + 2) := Finset.mem_range.mp hj
      have hlt : k + 1 + j < w := by omega
      simp only [GF2RnsOps.sliceWord, Vector.getElem?_eq_getElem, hj', hlt, ↓reduceDIte, Option.getD_some,
        Vector.getElem_ofFn]
      rw [pow_add]; ring
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [show (k + 1) + (w - (2 * k + 2) + j) = (k + 1) + (w - (2 * k + 2)) + j by omega]
      rw [pow_add, pow_add]; ring
  rw [hsum]
  set T : ℕ := ∑ j ∈ Finset.range (k + 1), ((a[(k + 1) + (w - (2 * k + 2) + j)]?.getD 0).eval env).val * 2 ^ j
  have hp1 : 2 * 2 ^ k * 2 ^ (k + 1) = 2 ^ (2 * k + 2) := by
    rw [mul_assoc, ← pow_add, show 2 * 2 ^ (k + (k + 1)) = 2 ^ (k + (k + 1) + 1) by rw [pow_succ]; ring]
    congr 1; omega
  have hp2 : 2 ^ (2 * k + 2) * 2 ^ (w - (2 * k + 2)) = 2 ^ w := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [Int.modEq_iff_dvd]
  refine ⟨(((a[k].eval env).val * T : ℕ) : ℤ), ?_⟩
  have heq : 2 * ((a[k]?.getD 0).eval env).val * 2 ^ k *
      (2 ^ (k + 1) * (wordVal env (sliceWord (k + 1) (w - (2 * k + 2)) a) + 2 ^ (w - (2 * k + 2)) * T)) =
      2 ^ (2 * k + 2) * ((a[k].eval env).val * wordVal env (sliceWord (k + 1) (w - (2 * k + 2)) a)) +
      2 ^ w * ((a[k].eval env).val * T) := by
    simp only [Vector.getElem?_eq_getElem, hkw, ↓reduceDIte, Option.getD_some]
    calc 2 * (a[k].eval env).val * 2 ^ k *
          (2 ^ (k + 1) * (wordVal env (sliceWord (k + 1) (w - (2 * k + 2)) a) + 2 ^ (w - (2 * k + 2)) * T))
        = (2 * 2 ^ k * 2 ^ (k + 1)) * ((a[k].eval env).val *
            (wordVal env (sliceWord (k + 1) (w - (2 * k + 2)) a) + 2 ^ (w - (2 * k + 2)) * T)) := by ring
      _ = 2 ^ (2 * k + 2) * ((a[k].eval env).val * wordVal env (sliceWord (k + 1) (w - (2 * k + 2)) a)) +
          (2 ^ (2 * k + 2) * 2 ^ (w - (2 * k + 2))) * ((a[k].eval env).val * T) := by rw [hp1]; ring
      _ = _ := by rw [hp2]
  have hz : ((2 * ((a[k]?.getD 0).eval env).val * 2 ^ k *
      (2 ^ (k + 1) * (wordVal env (sliceWord (k + 1) (w - (2 * k + 2)) a) + 2 ^ (w - (2 * k + 2)) * T)) : ℕ) : ℤ) =
      (2 ^ (2 * k + 2) : ℤ) * (((a[k].eval env).val : ℤ) * (wordVal env (sliceWord (k + 1) (w - (2 * k + 2)) a) : ℤ)) +
      (2 ^ w : ℤ) * (((a[k].eval env).val * T : ℕ) : ℤ) := by
    exact_mod_cast heq
  linarith

theorem sqrPow2OffAux_sound (env : Environment K) {w : ℕ} (a : Word w) :
    ∀ (k : ℕ) (hk : 2 * k ≤ w),
      soundJudge env (sqrPow2OffAux a k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env rs ≡
          (∑ i ∈ Finset.range k,
            2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
              (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ)
            [ZMOD (2 ^ w : ℤ)])
  | 0, _ => soundJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | k + 1, hk =>
    soundJudge.bind (sqrPow2OffAux_sound env a k (by omega)) fun rest ⟨hlen, hrest⟩ =>
    soundJudge.bind (andBitWord_sound env a[k] (sliceWord (k + 1) (w - (2 * k + 2)) a)) fun prod hprod =>
    soundJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ, Nat.cast_add]
      rw [wordVal_shiftPad env (by omega), hprod]
      have ht := sqrPow2_term_mod env hk a
      have hcomb := ht.add hrest
      convert hcomb using 1
      · push_cast; ring
      · ring⟩

theorem sqrPow2OffAux_complete (env : ProverEnvironment K) {w : ℕ} (a : Word w) :
    ∀ (k : ℕ) (hk : 2 * k ≤ w),
      completeJudge env (sqrPow2OffAux a k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env.toEnvironment rs ≡
          (∑ i ∈ Finset.range k,
            2 * ((a[i]?.getD 0).eval env.toEnvironment).val * 2 ^ i *
              (∑ j ∈ Finset.range (w - (i + 1)),
                ((a[(i + 1) + j]?.getD 0).eval env.toEnvironment).val * 2 ^ ((i + 1) + j)) : ℕ)
            [ZMOD (2 ^ w : ℤ)])
  | 0, _ => completeJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | k + 1, hk =>
    completeJudge.bind (sqrPow2OffAux_complete env a k (by omega)) fun rest ⟨hlen, hrest⟩ =>
    completeJudge.bind (andBitWord_complete env a[k] (sliceWord (k + 1) (w - (2 * k + 2)) a)) fun prod hprod =>
    completeJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ, Nat.cast_add]
      rw [wordVal_shiftPad env.toEnvironment (by omega), hprod]
      have ht := sqrPow2_term_mod env.toEnvironment hk a
      have hcomb := ht.add hrest
      convert hcomb using 1
      · push_cast; ring
      · ring⟩

/-- Triangular carry-save fold for `a^2 mod 2^w` (`3 ≤ w`): folds `diagPow2 a` and all
    non-empty off-diagonal rows `i = 0 .. m` (`2*m + 2 < w`) into a 2-word carry-save pair. -/
def sqrPow2Fold {w : ℕ} (hw : 3 ≤ w) (a : Word w) :
    (m : ℕ) → 2 * m + 2 < w → Circuit K (Word w × Word w)
  | 0, _ => do
    let p0 ← andBitWord a[0] (sliceWord 1 (w - 2) a)
    return (diagPow2 a, shiftPadWord 2 (by omega) p0)
  | m + 1, hm => do
    let (s, c) ← sqrPow2Fold hw a m (by omega)
    let pk ← andBitWord a[m + 1] (sliceWord (m + 2) (w - (2 * (m + 1) + 2)) a)
    csaPow2Shift (2 * (m + 1) + 2) (by omega) s c pk

def sqrPow2FoldCost (w : ℕ) : ℕ → ℕ
  | 0 => w - 2
  | m + 1 => sqrPow2FoldCost w m + (w - (2 * (m + 1) + 2)) + (w - 1 - (2 * (m + 1) + 2))

theorem sqrPow2Fold_cost {w : ℕ} (hw : 3 ≤ w) (a : Word w) :
    ∀ (m : ℕ) (hm : 2 * m + 2 < w),
      CostIs (sqrPow2Fold hw a m hm) ⟨sqrPow2FoldCost w m, sqrPow2FoldCost w m⟩
  | 0, _ =>
    costIs_eq
      (CostIs.bind (andBitWord_cost a[0] (sliceWord 1 (w - 2) a)) fun _ => CostIs.pure _)
      (by simp only [sqrPow2FoldCost]; change (⟨(w - 2) + 0, (w - 2) + 0⟩ : Count) = _; simp)
  | m + 1, hm =>
    costIs_eq
      (CostIs.bind (sqrPow2Fold_cost hw a m (by omega)) fun _ =>
       CostIs.bind (andBitWord_cost a[m + 1] (sliceWord (m + 2) (w - (2 * (m + 1) + 2)) a)) fun _ =>
       csaPow2Shift_cost (2 * (m + 1) + 2) (by omega) _ _ _)
      (by
        simp only [sqrPow2FoldCost]
        change (⟨sqrPow2FoldCost w m + ((w - (2 * (m + 1) + 2)) + (w - 1 - (2 * (m + 1) + 2))),
                 sqrPow2FoldCost w m + ((w - (2 * (m + 1) + 2)) + (w - 1 - (2 * (m + 1) + 2)))⟩ : Count) = _
        congr 1 <;> omega)

theorem sqrPow2Fold_elab {w : ℕ} (hw : 3 ≤ w) (a : Word w) :
    ∀ (m : ℕ) (hm : 2 * m + 2 < w), ElabSpec (sqrPow2Fold hw a m hm) (sqrPow2FoldCost w m)
  | 0, _ =>
    ElabSpec.eq
      (ElabSpec.bind (andBitWord_elab a[0] (sliceWord 1 (w - 2) a)) fun _ => ElabSpec.pure _)
      (by simp [sqrPow2FoldCost])
  | m + 1, hm =>
    ElabSpec.eq
      (ElabSpec.bind (sqrPow2Fold_elab hw a m (by omega)) fun _ =>
       ElabSpec.bind (andBitWord_elab a[m + 1] (sliceWord (m + 2) (w - (2 * (m + 1) + 2)) a)) fun _ =>
       csaPow2Shift_elab (2 * (m + 1) + 2) (by omega) _ _ _)
      (by simp [sqrPow2FoldCost]; omega)

theorem sqrPow2Fold_checked {aff : Prop} {w : ℕ} (hw : 3 ≤ w) (a : Word w)
    (ha : aff → GF2Core.AffineW a) :
    ∀ (m : ℕ) (hm : 2 * m + 2 < w),
      Checked aff (sqrPow2Fold hw a m hm) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2)
  | 0, _ =>
    Checked.bind (andBitWord_checked a[0] (fun h => ha h 0 (by omega))
      (sliceWord 1 (w - 2) a) (fun h => affine_sliceWord 1 (w - 2) (ha h))) fun _ hp0 =>
    Checked.pure _ fun h => ⟨affine_diagPow2 (ha h), affine_shiftPadWord (by omega) (hp0 h)⟩
  | m + 1, hm =>
    Checked.bind (sqrPow2Fold_checked hw a ha m (by omega)) fun _ hsc =>
    Checked.bind (andBitWord_checked a[m + 1] (fun h => ha h (m + 1) (by omega))
      (sliceWord (m + 2) (w - (2 * (m + 1) + 2)) a)
      (fun h => affine_sliceWord (m + 2) (w - (2 * (m + 1) + 2)) (ha h))) fun _ hpk =>
    csaPow2Shift_checked (2 * (m + 1) + 2) (by omega) _ _ _
      (fun h => (hsc h).1) (fun h => (hsc h).2) hpk

theorem sqrPow2Fold_safe {w n : ℕ} (hw : 3 ≤ w) (a : Word w) (ha : ReadsW n a) :
    ∀ (m : ℕ) (hm : 2 * m + 2 < w),
      Safe n (sqrPow2Fold hw a m hm) (fun m' r => ReadsW m' r.1 ∧ ReadsW m' r.2)
  | 0, _ =>
    Safe.bind (andBitWord_safe a[0] (ha 0 (by omega))
      (sliceWord 1 (w - 2) a) (reads_sliceWord 1 (w - 2) ha)) fun _ hk1 _ hp0 =>
    Safe.pure _ fun _ hm =>
      ⟨(reads_diagPow2 ha).mono (hk1.trans hm), (reads_shiftPadWord (by omega) hp0).mono hm⟩
  | m + 1, hm =>
    Safe.bind (sqrPow2Fold_safe hw a ha m (by omega)) fun _ hk1 _ hsc =>
    Safe.bind (andBitWord_safe a[m + 1] ((ha (m + 1) (by omega)).mono hk1)
      (sliceWord (m + 2) (w - (2 * (m + 1) + 2)) a)
      ((reads_sliceWord (m + 2) (w - (2 * (m + 1) + 2)) ha).mono hk1)) fun _ hk2 _ hpk =>
    csaPow2Shift_safe (2 * (m + 1) + 2) (by omega) _ _ _ (hsc.1.mono hk2) (hsc.2.mono hk2) hpk

theorem sqrPow2Fold_sound (env : Environment K) {w : ℕ} (hw : 3 ≤ w) (a : Word w) :
    ∀ (m : ℕ) (hm : 2 * m + 2 < w),
      soundJudge env (sqrPow2Fold hw a m hm) (fun r =>
        (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
          (wordVal env (diagPow2 a) : ℤ) +
          (∑ i ∈ Finset.range (m + 1),
            2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
              (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ)
            [ZMOD (2 ^ w : ℤ)])
  | 0, _ =>
    soundJudge.bind (andBitWord_sound env a[0] (sliceWord 1 (w - 2) a)) fun p0 hp0 =>
    soundJudge.pure _ (by
      have hpad : wordVal env (shiftPadWord 2 (by omega) p0) = 2 ^ 2 * wordVal env p0 :=
        wordVal_shiftPad env (by omega) p0
      rw [hpad, hp0]
      have ht := sqrPow2_term_mod env (k := 0) (by omega) a
      have h1 := Int.ModEq.add_left (wordVal env (diagPow2 a) : ℤ) ht
      convert h1 using 1
      · push_cast; ring
      · simp)
  | m + 1, hm =>
    soundJudge.bind (sqrPow2Fold_sound env hw a m (by omega)) fun sc hsc =>
    soundJudge.bind (andBitWord_sound env a[m + 1] (sliceWord (m + 2) (w - (2 * (m + 1) + 2)) a)) fun pk hpk =>
    soundJudge.weaken (csaPow2Shift_sound env (2 * (m + 1) + 2) (by omega) sc.1 sc.2 pk) fun r hr => by
      have ht := sqrPow2_term_mod env (k := m + 1) (by omega) a
      have hstep : (wordVal env sc.1 : ℤ) + (wordVal env sc.2 : ℤ) +
          (2 ^ (2 * (m + 1) + 2) : ℤ) * (wordVal env pk : ℤ) ≡
          (wordVal env (diagPow2 a) : ℤ) +
          ((∑ i ∈ Finset.range (m + 1),
            2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
              (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ) +
          ((2 * ((a[m + 1]?.getD 0).eval env).val * 2 ^ (m + 1) *
            (∑ j ∈ Finset.range (w - (m + 1 + 1)), ((a[(m + 1 + 1) + j]?.getD 0).eval env).val * 2 ^ ((m + 1 + 1) + j)) : ℕ) : ℤ)
            [ZMOD (2 ^ w : ℤ)] := by
        rw [hpk]
        simpa only [Nat.cast_mul] using hsc.add ht
      have hcomb := hr.trans hstep
      convert hcomb using 1
      rw [Finset.sum_range_succ, Nat.cast_add]; ring

theorem sqrPow2Fold_complete (env : ProverEnvironment K) {w : ℕ} (hw : 3 ≤ w) (a : Word w) :
    ∀ (m : ℕ) (hm : 2 * m + 2 < w),
      completeJudge env (sqrPow2Fold hw a m hm) (fun r =>
        (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) ≡
          (wordVal env.toEnvironment (diagPow2 a) : ℤ) +
          (∑ i ∈ Finset.range (m + 1),
            2 * ((a[i]?.getD 0).eval env.toEnvironment).val * 2 ^ i *
              (∑ j ∈ Finset.range (w - (i + 1)),
                ((a[(i + 1) + j]?.getD 0).eval env.toEnvironment).val * 2 ^ ((i + 1) + j)) : ℕ)
            [ZMOD (2 ^ w : ℤ)])
  | 0, _ =>
    completeJudge.bind (andBitWord_complete env a[0] (sliceWord 1 (w - 2) a)) fun p0 hp0 =>
    completeJudge.pure _ (by
      have hpad : wordVal env.toEnvironment (shiftPadWord 2 (by omega) p0) =
          2 ^ 2 * wordVal env.toEnvironment p0 :=
        wordVal_shiftPad env.toEnvironment (by omega) p0
      rw [hpad, hp0]
      have ht := sqrPow2_term_mod env.toEnvironment (k := 0) (by omega) a
      have h1 := Int.ModEq.add_left (wordVal env.toEnvironment (diagPow2 a) : ℤ) ht
      convert h1 using 1
      · push_cast; ring
      · simp)
  | m + 1, hm =>
    completeJudge.bind (sqrPow2Fold_complete env hw a m (by omega)) fun sc hsc =>
    completeJudge.bind (andBitWord_complete env a[m + 1] (sliceWord (m + 2) (w - (2 * (m + 1) + 2)) a)) fun pk hpk =>
    completeJudge.weaken (csaPow2Shift_complete env (2 * (m + 1) + 2) (by omega) sc.1 sc.2 pk) fun r hr => by
      have ht := sqrPow2_term_mod env.toEnvironment (k := m + 1) (by omega) a
      have hstep : (wordVal env.toEnvironment sc.1 : ℤ) + (wordVal env.toEnvironment sc.2 : ℤ) +
          (2 ^ (2 * (m + 1) + 2) : ℤ) * (wordVal env.toEnvironment pk : ℤ) ≡
          (wordVal env.toEnvironment (diagPow2 a) : ℤ) +
          ((∑ i ∈ Finset.range (m + 1),
            2 * ((a[i]?.getD 0).eval env.toEnvironment).val * 2 ^ i *
              (∑ j ∈ Finset.range (w - (i + 1)),
                ((a[(i + 1) + j]?.getD 0).eval env.toEnvironment).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ) +
          ((2 * ((a[m + 1]?.getD 0).eval env.toEnvironment).val * 2 ^ (m + 1) *
            (∑ j ∈ Finset.range (w - (m + 1 + 1)),
              ((a[(m + 1 + 1) + j]?.getD 0).eval env.toEnvironment).val * 2 ^ ((m + 1 + 1) + j)) : ℕ) : ℤ)
            [ZMOD (2 ^ w : ℤ)] := by
        rw [hpk]
        simpa only [Nat.cast_mul] using hsc.add ht
      have hcomb := hr.trans hstep
      convert hcomb using 1
      rw [Finset.sum_range_succ, Nat.cast_add]; ring

def sqrPow2RowCount (w : ℕ) : ℕ := if 3 ≤ w then 2 else w / 2 + 1

def sqrPow2Cost (w : ℕ) : ℕ :=
  if 3 ≤ w then sqrPow2FoldCost w ((w - 1) / 2 - 1) else sqrPow2Ands w (w / 2)

/-- Squaring rows for `a^2 mod 2^w`: 2 carry-save rows (for `3 ≤ w`) via triangular `csaPow2Shift`. -/
def sqrPow2Rows {w : ℕ} (a : Word w) : Circuit K (List (Word w)) :=
  if h : 3 ≤ w then do
    let (s, c) ← sqrPow2Fold h a ((w - 1) / 2 - 1) (by omega)
    return [s, c]
  else do
    let off ← sqrPow2OffAux a (w / 2) (by omega)
    return diagPow2 a :: off

theorem sqrPow2Rows_cost {w : ℕ} (a : Word w) :
    CostIs (sqrPow2Rows a) ⟨sqrPow2Cost w, sqrPow2Cost w⟩ := by
  unfold sqrPow2Rows sqrPow2Cost
  split_ifs with h
  · exact costIs_eq (CostIs.bind (sqrPow2Fold_cost h a ((w - 1) / 2 - 1) (by omega)) fun _ => CostIs.pure _)
      (by change (⟨sqrPow2FoldCost w ((w - 1) / 2 - 1) + 0, sqrPow2FoldCost w ((w - 1) / 2 - 1) + 0⟩ : Count) = _; simp)
  · exact costIs_eq (CostIs.bind (sqrPow2OffAux_cost a (w / 2) (by omega)) fun _ => CostIs.pure _)
      (by change (⟨sqrPow2Ands w (w / 2) + 0, sqrPow2Ands w (w / 2) + 0⟩ : Count) = _; simp)

theorem sqrPow2Rows_elab {w : ℕ} (a : Word w) : ElabSpec (sqrPow2Rows a) (sqrPow2Cost w) := by
  unfold sqrPow2Rows sqrPow2Cost
  split_ifs with h
  · exact ElabSpec.eq (ElabSpec.bind (sqrPow2Fold_elab h a ((w - 1) / 2 - 1) (by omega)) fun _ => ElabSpec.pure _) (by omega)
  · exact ElabSpec.eq (ElabSpec.bind (sqrPow2OffAux_elab a (w / 2) (by omega)) fun _ => ElabSpec.pure _) (by omega)

theorem sqrPow2Rows_checked {aff : Prop} {w : ℕ} (a : Word w) (ha : aff → GF2Core.AffineW a) :
    Checked aff (sqrPow2Rows a) (fun rs => rs.length = sqrPow2RowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) := by
  unfold sqrPow2Rows sqrPow2RowCount
  split_ifs with h
  · exact Checked.bind (sqrPow2Fold_checked h a ha ((w - 1) / 2 - 1) (by omega)) fun _ hr =>
      Checked.pure _ fun haff => ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact (hr haff).1
        · exact (hr haff).2⟩
  · exact Checked.bind (sqrPow2OffAux_checked a ha (w / 2) (by omega)) fun _ hoff =>
      Checked.pure _ fun haff => ⟨by simp [(hoff haff).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact affine_diagPow2 (ha haff)
        · exact (hoff haff).2 x hx⟩

theorem sqrPow2Rows_safe {w n : ℕ} (a : Word w) (ha : ReadsW n a) :
    Safe n (sqrPow2Rows a) (fun m rs => rs.length = sqrPow2RowCount w ∧ ∀ x ∈ rs, ReadsW m x) := by
  unfold sqrPow2Rows sqrPow2RowCount
  split_ifs with h
  · exact Safe.bind (sqrPow2Fold_safe h a ha ((w - 1) / 2 - 1) (by omega)) fun _ _ _ hr =>
      Safe.pure _ fun _ hm => ⟨rfl, fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hr.1.mono hm
        · exact hr.2.mono hm⟩
  · exact Safe.bind (sqrPow2OffAux_safe a ha (w / 2) (by omega)) fun _ hk _ hoff =>
      Safe.pure _ fun _ hn => ⟨by simp [hoff.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact (reads_diagPow2 ha).mono (hk.trans hn)
        · exact (hoff.2 x hx).mono hn⟩

private theorem sqrPow2_tail_dvd_from (env : Environment K) {w k : ℕ} (hk : w ≤ 2 * k + 2) (hkw : k ≤ w) (a : Word w) :
    (2 ^ w : ℤ) ∣ ((∑ i ∈ Finset.range (w - k),
      2 * ((a[k + i]?.getD 0).eval env).val * 2 ^ (k + i) *
        (∑ j ∈ Finset.range (w - (k + i + 1)),
          ((a[(k + i + 1) + j]?.getD 0).eval env).val * 2 ^ ((k + i + 1) + j)) : ℕ) : ℤ) := by
  have hdvd_nat : 2 ^ w ∣ ∑ i ∈ Finset.range (w - k),
      2 * ((a[k + i]?.getD 0).eval env).val * 2 ^ (k + i) *
        (∑ j ∈ Finset.range (w - (k + i + 1)),
          ((a[(k + i + 1) + j]?.getD 0).eval env).val * 2 ^ ((k + i + 1) + j)) := by
    apply Finset.dvd_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.dvd_sum; intro j _
    have hexp : w ≤ 1 + (k + i) + ((k + i + 1) + j) := by omega
    have hpow : 2 ^ w ∣ 2 * 2 ^ (k + i) * 2 ^ ((k + i + 1) + j) := by
      have heq : 2 * 2 ^ (k + i) * 2 ^ ((k + i + 1) + j) =
          2 ^ (1 + (k + i) + ((k + i + 1) + j)) := by
        symm; rw [pow_add, pow_add, pow_one]
      rw [heq]; exact Nat.pow_dvd_pow 2 hexp
    exact dvd_trans hpow ⟨((a[k + i]?.getD 0).eval env).val *
      ((a[(k + i + 1) + j]?.getD 0).eval env).val, by ring⟩
  exact_mod_cast hdvd_nat

private theorem sqrPow2_combine_mod (env : Environment K) {w k : ℕ} (hk : w ≤ 2 * k + 2) (hkw : k ≤ w)
    (a : Word w) (lhs : ℤ)
    (h : lhs ≡ (wordVal env (diagPow2 a) : ℤ) +
      (∑ i ∈ Finset.range k,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ)
        [ZMOD (2 ^ w : ℤ)]) :
    lhs ≡ (wordVal env a : ℤ) * (wordVal env a : ℤ) [ZMOD (2 ^ w : ℤ)] := by
  have hdiag := wordVal_diagPow2_mod env a
  have htail := sqrPow2_tail_dvd_from env hk hkw a
  have hsplit : ∑ i ∈ Finset.range w,
      2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
        (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) =
      ∑ i ∈ Finset.range k,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) +
      ∑ i ∈ Finset.range (w - k),
        2 * ((a[k + i]?.getD 0).eval env).val * 2 ^ (k + i) *
          (∑ j ∈ Finset.range (w - (k + i + 1)),
            ((a[(k + i + 1) + j]?.getD 0).eval env).val * 2 ^ ((k + i + 1) + j)) := by
    have hw : w = k + (w - k) := by omega
    conv_lhs => arg 1; rw [hw]
    rw [Finset.sum_range_add]
  have hoff_full : ((∑ i ∈ Finset.range k,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ) ≡
      ((∑ i ∈ Finset.range w,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ)
        [ZMOD (2 ^ w : ℤ)] := by
    rw [hsplit, Nat.cast_add]
    have h0 : ((∑ i ∈ Finset.range (w - k),
        2 * ((a[k + i]?.getD 0).eval env).val * 2 ^ (k + i) *
          (∑ j ∈ Finset.range (w - (k + i + 1)),
            ((a[(k + i + 1) + j]?.getD 0).eval env).val * 2 ^ ((k + i + 1) + j)) : ℕ) : ℤ) ≡ 0
        [ZMOD (2 ^ w : ℤ)] := Int.modEq_zero_iff_dvd.mpr htail
    have h1 := (Int.ModEq.refl ((∑ i ∈ Finset.range k,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ)).add h0.symm
    simpa using h1
  have hcomb := h.trans (hdiag.add hoff_full)
  have hsq := wordVal_sq_decomp env a
  have hsqz : (wordVal env a : ℤ) * (wordVal env a : ℤ) =
      ((∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) : ℤ) +
      ((∑ i ∈ Finset.range w,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ) := by
    exact_mod_cast hsq
  rw [← hsqz] at hcomb
  exact hcomb

theorem sqrPow2Rows_sound (env : Environment K) {w : ℕ} (a : Word w) :
    soundJudge env (sqrPow2Rows a) (fun rs =>
      rs.length = sqrPow2RowCount w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .pow2 w : ℤ)]) := by
  unfold sqrPow2Rows sqrPow2RowCount
  split_ifs with h
  · exact soundJudge.bind (sqrPow2Fold_sound env h a ((w - 1) / 2 - 1) (by omega)) fun r hr =>
      soundJudge.pure _ ⟨rfl, by
        simp only [listWordSum, add_zero, modVal]
        exact sqrPow2_combine_mod env (k := (w - 1) / 2 - 1 + 1) (by omega) (by omega) a _ hr⟩
  · exact soundJudge.bind (sqrPow2OffAux_sound env a (w / 2) (by omega)) fun off ⟨hlen, hoff⟩ =>
      soundJudge.pure _ ⟨by simp [hlen], by
        simp only [listWordSum, modVal]
        exact sqrPow2_combine_mod env (k := w / 2) (by omega) (by omega) a _ (Int.ModEq.add_left _ hoff)⟩

theorem sqrPow2Rows_complete (env : ProverEnvironment K) {w : ℕ} (a : Word w) :
    completeJudge env (sqrPow2Rows a) (fun rs =>
      rs.length = sqrPow2RowCount w ∧
      listWordSum env.toEnvironment rs ≡
        (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .pow2 w : ℤ)]) := by
  unfold sqrPow2Rows sqrPow2RowCount
  split_ifs with h
  · exact completeJudge.bind (sqrPow2Fold_complete env h a ((w - 1) / 2 - 1) (by omega)) fun r hr =>
      completeJudge.pure _ ⟨rfl, by
        simp only [listWordSum, add_zero, modVal]
        exact sqrPow2_combine_mod env.toEnvironment (k := (w - 1) / 2 - 1 + 1) (by omega) (by omega) a _ hr⟩
  · exact completeJudge.bind (sqrPow2OffAux_complete env a (w / 2) (by omega)) fun off ⟨hlen, hoff⟩ =>
      completeJudge.pure _ ⟨by simp [hlen], by
        simp only [listWordSum, modVal]
        exact sqrPow2_combine_mod env.toEnvironment (k := w / 2) (by omega) (by omega) a _ (Int.ModEq.add_left _ hoff)⟩

/-! ### Mersenne & Fermat squaring rows -/

/-- Upper diagonal row for `a^2`: bits `i ≥ (w+1)/2` placed at `2*i - w` (0 gates). -/
def diagHiWord {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun j : Fin w =>
    if h : (j.val + w) % 2 = 0 then a[(j.val + w) / 2]'(by omega) else (0 : Wire)

theorem affine_diagHiWord {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (diagHiWord a) := by
  intro i hi; simp only [diagHiWord, Vector.getElem_ofFn]; split_ifs
  · exact ha ((i + w) / 2) (by omega)
  · exact affine_const 0

theorem reads_diagHiWord {m w : ℕ} {a : Word w} (ha : ReadsW m a) :
    ReadsW m (diagHiWord a) := by
  intro i hi; simp only [diagHiWord, Vector.getElem_ofFn]; split_ifs
  · exact ha ((i + w) / 2) (by omega)
  · exact Reads.const m 0

private theorem wordVal_diagHi_sum (env : Environment K) {w : ℕ} (a : Word w) :
    wordVal env (diagHiWord a) =
      ∑ i ∈ Finset.range (w - (w + 1) / 2),
        ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i) - w) := by
  rw [wordVal_eq_sum]
  have haux : ∀ n, n ≤ w →
      ∑ j ∈ Finset.range n, (if (j + w) % 2 = 0 then ((a[(j + w) / 2]?.getD 0).eval env).val else 0) * 2 ^ j =
      ∑ i ∈ Finset.range ((n + w + 1) / 2 - (w + 1) / 2),
        ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i) - w) := by
    intro n hn; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      by_cases hm : (m + w) % 2 = 0
      · have h1 : (m + 1 + w + 1) / 2 - (w + 1) / 2 = ((m + w + 1) / 2 - (w + 1) / 2) + 1 := by omega
        have h2 : (w + 1) / 2 + ((m + w + 1) / 2 - (w + 1) / 2) = (m + w) / 2 := by omega
        have h3 : 2 * ((m + w) / 2) - w = m := by omega
        rw [h1, Finset.sum_range_succ, h2, h3]; simp [hm]
      · have h1 : (m + 1 + w + 1) / 2 - (w + 1) / 2 = (m + w + 1) / 2 - (w + 1) / 2 := by omega
        rw [h1]; simp [hm]
  have hw_eq : (w + w + 1) / 2 - (w + 1) / 2 = w - (w + 1) / 2 := by omega
  rw [← hw_eq, ← haux w le_rfl]
  apply Finset.sum_congr rfl; intro j hj
  have hj' : j < w := Finset.mem_range.mp hj
  have hjw : (j + w) / 2 < w := by omega
  simp only [diagHiWord, Vector.getElem?_eq_getElem, hj', hjw, ↓reduceDIte, Option.getD_some,
    Vector.getElem_ofFn]
  split_ifs <;> simp [Expression.eval]

private theorem wordVal_diag_mers_mod (env : Environment K) {w : ℕ} (a : Word w) :
    (wordVal env (diagPow2 a) : ℤ) + (wordVal env (diagHiWord a) : ℤ) ≡
      (∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) [ZMOD (modVal .mers w : ℤ)] := by
  have h1 := wordVal_diagPow2_mod env a
  -- Actually easier: prove directly from `wordVal_diagHi_sum`!
  have hsplit : ∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) =
      wordVal env (diagPow2 a) + 2 ^ w * wordVal env (diagHiWord a) := by
    rw [wordVal_diagHi_sum]
    have hdiag : wordVal env (diagPow2 a) =
        ∑ i ∈ Finset.range ((w + 1) / 2), ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) := by
      rw [wordVal_eq_sum]
      have h2k : ∀ n, ∑ j ∈ Finset.range n,
          (if j % 2 = 0 then ((a[j / 2]?.getD 0).eval env).val else 0) * 2 ^ j =
          ∑ i ∈ Finset.range ((n + 1) / 2), ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hm : m % 2 = 0
          · have h1 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
            have h2 : (m + 1) / 2 = m / 2 := by omega
            have h3 : 2 * (m / 2) = m := by omega
            rw [h1, Finset.sum_range_succ, h2, h3]; simp [hm]
          · have h1 : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
            rw [h1]; simp [hm]
      rw [← h2k w]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j < w := Finset.mem_range.mp hj
      have hj2 : j / 2 < w := by omega
      simp only [diagPow2, Vector.getElem?_eq_getElem, hj', hj2, ↓reduceDIte, Option.getD_some,
        Vector.getElem_ofFn]
      split_ifs <;> simp [Expression.eval]
    rw [hdiag]
    have hw : w = (w + 1) / 2 + (w - (w + 1) / 2) := by omega
    conv_lhs => arg 1; rw [hw]
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    have hge : w ≤ 2 * ((w + 1) / 2 + i) := by omega
    calc ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i))
        = ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * (2 ^ w * 2 ^ (2 * ((w + 1) / 2 + i) - w)) := by
          rw [← pow_add, Nat.add_sub_of_le hge]
      _ = 2 ^ w * (((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i) - w)) := by ring
  have h1le : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  rw [Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, h1le]]
  refine ⟨(wordVal env (diagHiWord a) : ℤ), ?_⟩
  have hz : ((∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) : ℤ) =
      (wordVal env (diagPow2 a) : ℤ) + (2 ^ w : ℤ) * (wordVal env (diagHiWord a) : ℤ) := by
    exact_mod_cast hsplit
  linarith

private theorem wordVal_diag_ferm_mod (env : Environment K) {w : ℕ} (a : Word w) :
    (wordVal env (diagPow2 a) : ℤ) + (wordVal env (notWord (diagHiWord a)) : ℤ) ≡
      (∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) - 2
        [ZMOD (modVal .ferm w : ℤ)] := by
  have hsplit : ∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) =
      wordVal env (diagPow2 a) + 2 ^ w * wordVal env (diagHiWord a) := by
    rw [wordVal_diagHi_sum]
    have hdiag : wordVal env (diagPow2 a) =
        ∑ i ∈ Finset.range ((w + 1) / 2), ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) := by
      rw [wordVal_eq_sum]
      have h2k : ∀ n, ∑ j ∈ Finset.range n,
          (if j % 2 = 0 then ((a[j / 2]?.getD 0).eval env).val else 0) * 2 ^ j =
          ∑ i ∈ Finset.range ((n + 1) / 2), ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) := by
        intro n; induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hm : m % 2 = 0
          · have h1 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
            have h2 : (m + 1) / 2 = m / 2 := by omega
            have h3 : 2 * (m / 2) = m := by omega
            rw [h1, Finset.sum_range_succ, h2, h3]; simp [hm]
          · have h1 : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
            rw [h1]; simp [hm]
      rw [← h2k w]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j < w := Finset.mem_range.mp hj
      have hj2 : j / 2 < w := by omega
      simp only [diagPow2, Vector.getElem?_eq_getElem, hj', hj2, ↓reduceDIte, Option.getD_some,
        Vector.getElem_ofFn]
      split_ifs <;> simp [Expression.eval]
    rw [hdiag]
    have hw : w = (w + 1) / 2 + (w - (w + 1) / 2) := by omega
    conv_lhs => arg 1; rw [hw]
    rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    have hge : w ≤ 2 * ((w + 1) / 2 + i) := by omega
    calc ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i))
        = ((a[(w + 1) / 2 + i]?.getD 0).eval env).val * (2 ^ w * 2 ^ (2 * ((w + 1) / 2 + i) - w)) := by
          rw [← pow_add, Nat.add_sub_of_le hge]
      _ = 2 ^ w * (((a[(w + 1) / 2 + i]?.getD 0).eval env).val * 2 ^ (2 * ((w + 1) / 2 + i) - w)) := by ring
  have hnot := wordVal_notWord env (diagHiWord a)
  rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
  refine ⟨(wordVal env (diagHiWord a) : ℤ) - 1, ?_⟩
  have hz : ((∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) : ℤ) =
      (wordVal env (diagPow2 a) : ℤ) + (2 ^ w : ℤ) * (wordVal env (diagHiWord a) : ℤ) := by
    exact_mod_cast hsplit
  zify at hnot; linarith

/-- Zero-extend `u : Word len` (`len ≤ w`) to `Word w`. -/
def zextTo {len : ℕ} (w : ℕ) (hlen : len ≤ w) (u : Word len) : Word w :=
  Vector.ofFn fun i : Fin w => if h : i.val < len then u[i.val]'h else (0 : Wire)

theorem affine_zextTo {len : ℕ} (w : ℕ) (hlen : len ≤ w) {u : Word len} (hu : GF2Core.AffineW u) :
    GF2Core.AffineW (zextTo w hlen u) := by
  intro i hi; simp only [zextTo, Vector.getElem_ofFn]; split_ifs with h
  · exact hu i h
  · exact affine_const 0

theorem reads_zextTo {m len : ℕ} (w : ℕ) (hlen : len ≤ w) {u : Word len} (hu : ReadsW m u) :
    ReadsW m (zextTo w hlen u) := by
  intro i hi; simp only [zextTo, Vector.getElem_ofFn]; split_ifs with h
  · exact hu i h
  · exact Reads.const m 0

theorem wordVal_zextTo (env : Environment K) {len : ℕ} (w : ℕ) (hlen : len ≤ w) (u : Word len) :
    wordVal env (zextTo w hlen u) = wordVal env u := by
  rw [wordVal_eq_sum, wordVal_eq_sum]
  have hw : w = len + (w - len) := by omega
  conv_lhs => arg 1; rw [hw]
  rw [Finset.sum_range_add]
  have hhi : ∑ j ∈ Finset.range (w - len),
      (((zextTo w hlen u)[len + j]?.getD 0).eval env).val * 2 ^ (len + j) = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    have hj' : j < w - len := Finset.mem_range.mp hj
    have hlt : len + j < w := by omega
    have hnot : ¬ (len + j < len) := by omega
    simp [zextTo, hlt, hnot, Expression.eval]
  rw [hhi, add_zero]
  apply Finset.sum_congr rfl; intro i hi
  have hi' : i < len := Finset.mem_range.mp hi
  have hiw : i < w := by omega
  simp [zextTo, hi', hiw]

/-- Merged single-row diagonal word for odd `w` mod `2^w - 1`: even bits `a[s/2]`, odd bits `a[(s+w)/2]`. -/
def diagMersOdd {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun s : Fin w =>
    if s.val % 2 = 0 then a[s.val / 2]'(by omega)
    else if h : (s.val + w) / 2 < w then a[(s.val + w) / 2]'h else 0

theorem affine_diagMersOdd {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (diagMersOdd a) := by
  intro i hi; simp only [diagMersOdd, Vector.getElem_ofFn]; split_ifs with h1 h2
  · exact ha _ (by omega)
  · exact ha _ h2
  · exact affine_const 0

theorem reads_diagMersOdd {m w : ℕ} {a : Word w} (ha : ReadsW m a) :
    ReadsW m (diagMersOdd a) := by
  intro i hi; simp only [diagMersOdd, Vector.getElem_ofFn]; split_ifs with h1 h2
  · exact ha _ (by omega)
  · exact ha _ h2
  · exact Reads.const m 0

private theorem wordVal_diagMersOdd (env : Environment K) {w : ℕ} (hodd : w % 2 = 1) (a : Word w) :
    wordVal env (diagMersOdd a) = wordVal env (diagPow2 a) + wordVal env (diagHiWord a) := by
  rw [wordVal_eq_sum, wordVal_eq_sum, wordVal_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro s hs
  have hs' : s < w := Finset.mem_range.mp hs
  by_cases he : s % 2 = 0
  · have hsw : (s + w) % 2 ≠ 0 := by omega
    have hdiv : s / 2 < w := by omega
    simp only [diagMersOdd, diagPow2, diagHiWord, Vector.getElem?_eq_getElem, hs', hdiv, ↓reduceDIte,
      Option.getD_some, Vector.getElem_ofFn, he, ↓reduceIte, hsw, Expression.eval, ZMod.val_zero,
      Nat.zero_mul, Nat.add_zero]
  · have hsw : (s + w) % 2 = 0 := by omega
    have hdiv : (s + w) / 2 < w := by omega
    simp only [diagMersOdd, diagPow2, diagHiWord, Vector.getElem?_eq_getElem, hs', hdiv, ↓reduceDIte,
      Option.getD_some, Vector.getElem_ofFn, he, ↓reduceIte, hsw, Expression.eval, ZMod.val_zero,
      Nat.zero_mul, Nat.zero_add]

/-- Merged single-row diagonal word for odd `w` mod `2^w + 1`: even bits `a[s/2]`, odd bits `1 - a[(s+w)/2]`. -/
def diagFermOdd {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun s : Fin w =>
    if s.val % 2 = 0 then a[s.val / 2]'(by omega)
    else if h : (s.val + w) / 2 < w then (1 : Wire) + a[(s.val + w) / 2]'h else 0

def oddMaskVal : ℕ → ℤ
  | 0 => 0
  | n + 1 => oddMaskVal n + if n % 2 = 1 then (2 ^ n : ℤ) else 0

private theorem oddMaskVal_eq_sum (w : ℕ) :
    oddMaskVal w = ∑ s ∈ Finset.range w, (if s % 2 = 1 then (2 ^ s : ℤ) else 0) := by
  induction w with
  | zero => simp [oddMaskVal]
  | succ n ih => rw [oddMaskVal, Finset.sum_range_succ, ih]

theorem affine_diagFermOdd {w : ℕ} {a : Word w} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (diagFermOdd a) := by
  intro i hi; simp only [diagFermOdd, Vector.getElem_ofFn]; split_ifs with h1 h2
  · exact ha _ (by omega)
  · exact affine_add (affine_const 1) (ha _ h2)
  · exact affine_const 0

theorem reads_diagFermOdd {m w : ℕ} {a : Word w} (ha : ReadsW m a) :
    ReadsW m (diagFermOdd a) := by
  intro i hi; simp only [diagFermOdd, Vector.getElem_ofFn]; split_ifs with h1 h2
  · exact ha _ (by omega)
  · exact Reads.add (Reads.const m 1) (ha _ h2)
  · exact Reads.const m 0

private theorem f2_one_add_val (x : K) : (((1 + x : K).val : ℤ)) = 1 - (x.val : ℤ) := by
  rcases f2_cases x with rfl | rfl <;> decide

private theorem wordVal_diagFermOdd_mod (env : Environment K) {w : ℕ} (hodd : w % 2 = 1) (a : Word w) :
    (wordVal env (diagFermOdd a) : ℤ) ≡
      ((∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) : ℤ) + oddMaskVal w
        [ZMOD (modVal .ferm w : ℤ)] := by
  have heq : (wordVal env (diagFermOdd a) : ℤ) =
      (wordVal env (diagPow2 a) : ℤ) - (wordVal env (diagHiWord a) : ℤ) + oddMaskVal w := by
    rw [wordVal_eq_sum, wordVal_eq_sum, wordVal_eq_sum, oddMaskVal_eq_sum]
    push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s hs
    have hs' : s < w := Finset.mem_range.mp hs
    by_cases he : s % 2 = 0
    · have hsw : (s + w) % 2 ≠ 0 := by omega
      have hmo : s % 2 ≠ 1 := by omega
      have hdiv : s / 2 < w := by omega
      simp only [diagFermOdd, diagPow2, diagHiWord, Vector.getElem?_eq_getElem, hs', ↓reduceDIte,
        Option.getD_some, Vector.getElem_ofFn, he, ↓reduceIte, hsw, show (0 : ℕ) ≠ 1 by decide,
        Expression.eval, ZMod.val_zero]
      ring
    · have hsw : (s + w) % 2 = 0 := by omega
      have hmo : s % 2 = 1 := by omega
      have hdiv : (s + w) / 2 < w := by omega
      simp only [diagFermOdd, diagPow2, diagHiWord, Vector.getElem?_eq_getElem, hs', hdiv, ↓reduceDIte,
        Option.getD_some, Vector.getElem_ofFn, hmo, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hsw,
        Expression.eval, ZMod.val_zero]
      rw [f2_one_add_val]; ring
  have hnot := wordVal_notWord env (diagHiWord a)
  have hdiag := wordVal_diag_ferm_mod env a
  have hdiff : (wordVal env (diagFermOdd a) : ℤ) ≡
      (wordVal env (diagPow2 a) : ℤ) + (wordVal env (notWord (diagHiWord a)) : ℤ) + 2 + oddMaskVal w
        [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    refine ⟨1, ?_⟩
    zify at hnot; linarith
  exact hdiff.trans (by convert hdiag.add_right (2 + oddMaskVal w) using 1 <;> ring)

def sqrOffAnds (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sqrOffAnds w k + (w - (k + 1))

/-- Column-packed off-diagonal pairing: maps `(row r < w/2, col s < w)` to an optional pair `(i, j)`
with `0 ≤ i < j < w` and `(i + j + 1) % w = s`. -/
def sqrSlotPair (w r s : ℕ) : Option (ℕ × ℕ) :=
  let t := (s + w - 1) % w
  let nA := (t + 1) / 2
  if r < nA then some (r, t - r)
  else
    let i := (t + 1) + (r - nA)
    let j := t + w - i
    if i < j then some (i, j) else none

def sqrPairSlot (w i j : ℕ) : ℕ × ℕ :=
  let s := (i + j + 1) % w
  let t := (i + j) % w
  let nA := (t + 1) / 2
  let r := if i + j < w then i else nA + (i - (t + 1))
  (r, s)

theorem sqrSlotPair_props {w r s i j : ℕ} (hw : 1 ≤ w) (hr : r < w / 2) (hs : s < w)
    (h : sqrSlotPair w r s = some (i, j)) :
    i < j ∧ j < w ∧ (i + j + 1) % w = s ∧ sqrPairSlot w i j = (r, s) := by
  simp only [sqrSlotPair] at h
  have ht_eq : (s + w - 1) % w = if s = 0 then w - 1 else s - 1 := by
    split_ifs with hs0
    · subst hs0; simp [Nat.mod_eq_of_lt (by omega : w - 1 < w)]
    · have : s + w - 1 = (s - 1) + w := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  set t := (s + w - 1) % w
  have ht_lt : t < w := Nat.mod_lt _ (by omega)
  split_ifs at h with h1 h2
  · injection h with hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hij_lt : r < t - r := by omega
    have hj_lt : t - r < w := by omega
    have hsum : r + (t - r) = t := by omega
    have hmod : (t + 1) % w = s := by
      rw [show t = if s = 0 then w - 1 else s - 1 from ht_eq]
      split_ifs with hs0
      · subst hs0; simp [Nat.sub_add_cancel hw]
      · rw [show s - 1 + 1 = s by omega, Nat.mod_eq_of_lt hs]
    refine ⟨hij_lt, hj_lt, by rw [hsum]; exact hmod, ?_⟩
    simp only [sqrPairSlot, hsum, hmod, Nat.mod_eq_of_lt ht_lt, ht_lt, ↓reduceIte]
  · injection h with hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hs_ne : s ≠ 0 := by
      intro hs0
      have ht0 : t = w - 1 := by rw [show t = if s = 0 then w - 1 else s - 1 from ht_eq, if_pos hs0]
      omega
    have ht_s : t = s - 1 := by rw [show t = if s = 0 then w - 1 else s - 1 from ht_eq, if_neg hs_ne]
    have hsum : (t + 1 + (r - (t + 1) / 2)) + (t + w - (t + 1 + (r - (t + 1) / 2))) = t + w := by omega
    have hmod : (t + w + 1) % w = s := by
      have : t + w + 1 = s + w := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    have htmod : (t + w) % w = t := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
    refine ⟨h2, by omega, by rw [hsum]; exact hmod, ?_⟩
    simp only [sqrPairSlot, hsum, hmod, htmod, show ¬ (t + w < w) by omega, ↓reduceIte]
    ext <;> dsimp <;> omega

private theorem sqrPairSlot_props {w i j : ℕ} (hw : 1 ≤ w) (hi : i < j) (hj : j < w) :
    (sqrPairSlot w i j).1 < w / 2 ∧ (sqrPairSlot w i j).2 < w ∧
    sqrSlotPair w (sqrPairSlot w i j).1 (sqrPairSlot w i j).2 = some (i, j) := by
  simp only [sqrPairSlot]
  set s := (i + j + 1) % w
  set t := (i + j) % w
  have hs_lt : s < w := Nat.mod_lt _ (by omega)
  have ht_lt : t < w := Nat.mod_lt _ (by omega)
  have ht_back : (s + w - 1) % w = t := by
    have h1 : s = if i + j + 1 < w then i + j + 1 else if i + j + 1 = w then 0 else i + j + 1 - w := by
      dsimp [s]
      split_ifs with h1 h2
      · exact Nat.mod_eq_of_lt h1
      · rw [h2, Nat.mod_self]
      · have : i + j + 1 = (i + j + 1 - w) + w := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : t = if i + j < w then i + j else i + j - w := by
      dsimp [t]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have : i + j = (i + j - w) + w := by omega
        conv_lhs => rw [this]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    split_ifs with a b c d <;> try omega
    · have : i + j + 1 + w - 1 = (i + j) + w := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have : i + j + 1 - w + w - 1 = (i + j - w) + w := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  split_ifs with hlt
  · have ht_eq : t = i + j := Nat.mod_eq_of_lt hlt
    refine ⟨by omega, hs_lt, ?_⟩
    simp only [sqrSlotPair, ht_back, show i < (t + 1) / 2 by omega, ↓reduceIte]
    congr 1; ext <;> dsimp <;> omega
  · have ht_eq : t = i + j - w := by
      have : i + j = (i + j - w) + w := by omega
      dsimp [t]; conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, hs_lt, ?_⟩
    simp only [sqrSlotPair, ht_back, show ¬ ((t + 1) / 2 + (i - (t + 1)) < (t + 1) / 2) by omega, ↓reduceIte]
    have hi_eq : t + 1 + ((t + 1) / 2 + (i - (t + 1)) - (t + 1) / 2) = i := by omega
    have hj_eq : t + w - i = j := by omega
    rw [hi_eq, hj_eq, if_pos hi]

def sqrSlotAnds (w r s : ℕ) : ℕ :=
  if (sqrSlotPair w r s).isSome then 1 else 0

def sqrRowAnds (w r : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => sqrRowAnds w r s + sqrSlotAnds w r s

def sqrOffPackAnds (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => sqrOffPackAnds w r + sqrRowAnds w r w

private theorem sqrRowAnds_eq_sum (w r k : ℕ) :
    sqrRowAnds w r k = ∑ s ∈ Finset.range k, sqrSlotAnds w r s := by
  induction k with
  | zero => simp [sqrRowAnds]
  | succ s ih => rw [sqrRowAnds, Finset.sum_range_succ, ih]

private theorem sqrOffPackAnds_eq_sum (w k : ℕ) :
    sqrOffPackAnds w k = ∑ r ∈ Finset.range k, ∑ s ∈ Finset.range w, sqrSlotAnds w r s := by
  induction k with
  | zero => simp [sqrOffPackAnds]
  | succ r ih => rw [sqrOffPackAnds, Finset.sum_range_succ, ih, sqrRowAnds_eq_sum]

private theorem sqrOffAnds_eq_sum (w : ℕ) :
    ∀ k, k ≤ w → sqrOffAnds w k = ∑ i ∈ Finset.range k, (w - (i + 1))
  | 0, _ => by simp [sqrOffAnds]
  | k + 1, hk => by rw [sqrOffAnds, Finset.sum_range_succ, sqrOffAnds_eq_sum w k (by omega)]

/-- General bijection summing any function `f i j` over all packed slots `(r < w/2, s < w)` equals
summing `f i j` over all `0 ≤ i < j < w`. -/
theorem sqrPack_sum_bij {α : Type*} [AddCommMonoid α] (w : ℕ) (hw : 1 ≤ w) (f : ℕ → ℕ → α) :
    ∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w,
      (match sqrSlotPair w r s with | none => (0 : α) | some (i, j) => f i j) =
    ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range (w - (i + 1)), f i ((i + 1) + j) := by
  -- Convert both sides to sums over filtered product sets
  let S := (Finset.range (w / 2) ×ˢ Finset.range w).filter (fun p => (sqrSlotPair w p.1 p.2).isSome)
  let T := (Finset.range w ×ˢ Finset.range w).filter (fun p => p.1 < p.2)
  have hL : ∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w,
        (match sqrSlotPair w r s with | none => (0 : α) | some (i, j) => f i j) =
      ∑ p ∈ S, (match sqrSlotPair w p.1 p.2 with | none => (0 : α) | some (i, j) => f i j) := by
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    simp only [S, Finset.mem_filter, hp, true_and] at hnot
    cases h : sqrSlotPair w p.1 p.2 with
    | none => rfl
    | some _ => simp [h] at hnot
  have hR : ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range (w - (i + 1)), f i ((i + 1) + j) =
      ∑ p ∈ T, f p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro i hi
    have hi' : i < w := Finset.mem_range.mp hi
    have hw_split : w = (i + 1) + (w - (i + 1)) := by omega
    conv_rhs => rw [hw_split, Finset.sum_range_add]
    have hlo : ∑ j ∈ Finset.range (i + 1), (if i < j then f i j else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hj' : j < i + 1 := Finset.mem_range.mp hj
      simp [show ¬ (i < j) by omega]
    rw [hlo, zero_add]
    apply Finset.sum_congr rfl; intro j _
    simp [show i < i + 1 + j by omega]
  rw [hL, hR]
  refine Finset.sum_bij'
    (fun p hp => (sqrSlotPair w p.1 p.2).get (Finset.mem_filter.mp hp).2)
    (fun q _ => sqrPairSlot w q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have ⟨hmem, hsome⟩ := Finset.mem_filter.mp hp
    have ⟨hr, hs⟩ := Finset.mem_product.mp hmem
    rw [Finset.mem_range] at hr hs
    obtain ⟨ij, h⟩ := Option.isSome_iff_exists.mp hsome
    have ⟨hij, hjw, _, _⟩ := sqrSlotPair_props hw hr hs h
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, h, Option.get_some]
    exact ⟨⟨by omega, hjw⟩, hij⟩
  · intro q hq
    have ⟨hmem, hij⟩ := Finset.mem_filter.mp hq
    have ⟨hi, hj⟩ := Finset.mem_product.mp hmem
    rw [Finset.mem_range] at hi hj
    have ⟨hr, hs, hsp⟩ := sqrPairSlot_props hw hij hj
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hr, hs⟩, by simp [hsp]⟩
  · intro p hp
    have ⟨hmem, hsome⟩ := Finset.mem_filter.mp hp
    have ⟨hr, hs⟩ := Finset.mem_product.mp hmem
    rw [Finset.mem_range] at hr hs
    obtain ⟨ij, h⟩ := Option.isSome_iff_exists.mp hsome
    have ⟨_, _, _, hinv⟩ := sqrSlotPair_props hw hr hs h
    simpa [h] using hinv
  · intro q hq
    have ⟨hmem, hij⟩ := Finset.mem_filter.mp hq
    have ⟨_, hj⟩ := Finset.mem_product.mp hmem
    rw [Finset.mem_range] at hj
    have ⟨_, _, hsp⟩ := sqrPairSlot_props hw hij hj
    simp [hsp]
  · intro p hp
    have hsome := (Finset.mem_filter.mp hp).2
    obtain ⟨ij, h⟩ := Option.isSome_iff_exists.mp hsome
    simp [h]

private theorem sqrOffPackAnds_eq (w : ℕ) (hw : 1 ≤ w) :
    sqrOffPackAnds w (w / 2) = sqrOffAnds w (w - 1) := by
  rw [sqrOffPackAnds_eq_sum, sqrOffAnds_eq_sum w (w - 1) (by omega)]
  have hbij := sqrPack_sum_bij w hw (fun _ _ => (1 : ℕ))
  have hL : ∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w, sqrSlotAnds w r s =
      ∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w,
        (match sqrSlotPair w r s with | none => (0 : ℕ) | some (_, _) => 1) := by
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro s _
    unfold sqrSlotAnds
    cases sqrSlotPair w r s <;> rfl
  rw [hL, hbij]
  have hw1 : w = (w - 1) + 1 := by omega
  conv_lhs => rw [hw1, Finset.sum_range_succ]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.sub_self, add_zero]
  rw [← hw1]

def sqrFermSlotBias (w r s : ℕ) : ℤ :=
  match sqrSlotPair w r s with
  | none => 0
  | some (i, j) => if i + j + 1 < w then 0 else (2 ^ s : ℤ)

def sqrFermRowBias (w r : ℕ) : ℕ → ℤ
  | 0 => 0
  | s + 1 => sqrFermRowBias w r s + sqrFermSlotBias w r s

def sqrFermPackBiasAux (w : ℕ) : ℕ → ℤ
  | 0 => 0
  | r + 1 => sqrFermPackBiasAux w r + sqrFermRowBias w r w

private theorem sqrFermRowBias_eq_sum (w r k : ℕ) :
    sqrFermRowBias w r k = ∑ s ∈ Finset.range k, sqrFermSlotBias w r s := by
  induction k with
  | zero => simp [sqrFermRowBias]
  | succ s ih => rw [sqrFermRowBias, Finset.sum_range_succ, ih]

theorem sqrFermPackBiasAux_eq_sum (w k : ℕ) :
    sqrFermPackBiasAux w k = ∑ r ∈ Finset.range k, ∑ s ∈ Finset.range w, sqrFermSlotBias w r s := by
  induction k with
  | zero => simp [sqrFermPackBiasAux]
  | succ r ih => rw [sqrFermPackBiasAux, Finset.sum_range_succ, ih, sqrFermRowBias_eq_sum]

private def sqrSlotTermVal (ferm : Bool) (env : Environment K) {w : ℕ} (a : Word w) (r s : ℕ) : ℤ :=
  match sqrSlotPair w r s with
  | none => 0
  | some (i, j) =>
    let prod : ℤ := (((a[i]?.getD 0).eval env).val * ((a[j]?.getD 0).eval env).val : ℕ)
    if ferm && !(i + j + 1 < w) then (1 - prod) * (2 ^ s : ℤ) else prod * (2 ^ s : ℤ)

/-- Single column slot `(r, s)` of packed off-diagonal squaring. -/
def sqrPackSlot (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) (r s : ℕ)
    (hr : r < w / 2) (hs : s < w) : Circuit K Wire :=
  match h : sqrSlotPair w r s with
  | none => pure (0 : Wire)
  | some (i, j) => do
    have hij := sqrSlotPair_props hw hr hs h
    let p ← andGate (a[i]'(by omega)) (a[j]'(by omega))
    return if ferm && !(i + j + 1 < w) then (1 : Wire) + p else p

theorem sqrPackSlot_cost (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) (r s : ℕ)
    (hr : r < w / 2) (hs : s < w) :
    CostIs (sqrPackSlot ferm hw a r s hr hs) ⟨sqrSlotAnds w r s, sqrSlotAnds w r s⟩ := by
  unfold sqrPackSlot sqrSlotAnds
  split
  · rename_i hnone
    exact costIs_eq (CostIs.pure (0 : Wire)) (by simp [hnone, Count.zero])
  · rename_i i j hsome
    have hij := sqrSlotPair_props hw hr hs hsome
    exact costIs_eq
      (CostIs.bind (andGate_cost (a[i]'(by omega)) (a[j]'(by omega))) fun _ => CostIs.pure _)
      (by simp [hsome]; rfl)

theorem sqrPackSlot_elab (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) (r s : ℕ)
    (hr : r < w / 2) (hs : s < w) :
    ElabSpec (sqrPackSlot ferm hw a r s hr hs) (sqrSlotAnds w r s) := by
  unfold sqrPackSlot sqrSlotAnds
  split
  · rename_i hnone
    exact ElabSpec.eq (ElabSpec.pure (0 : Wire)) (by simp [hnone])
  · rename_i i j hsome
    have hij := sqrSlotPair_props hw hr hs hsome
    exact ElabSpec.eq
      (ElabSpec.bind (andGate_elab (a[i]'(by omega)) (a[j]'(by omega))) fun _ => ElabSpec.pure _)
      (by simp [hsome])

theorem sqrPackSlot_checked (ferm : Bool) {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a : Word w)
    (ha : aff → GF2Core.AffineW a) (r s : ℕ) (hr : r < w / 2) (hs : s < w) :
    Checked aff (sqrPackSlot ferm hw a r s hr hs) Affine := by
  unfold sqrPackSlot
  split
  · exact Checked.pure _ fun _ => affine_const 0
  · rename_i i j hsome
    have hij := sqrSlotPair_props hw hr hs hsome
    exact Checked.bind (andGate_checked (a[i]'(by omega)) (a[j]'(by omega))
        (fun h => ha h i (by omega)) (fun h => ha h j (by omega))) fun p hp =>
      Checked.pure _ fun h => by
        split_ifs
        · exact affine_add (affine_const 1) (hp h)
        · exact hp h

theorem sqrPackSlot_safe (ferm : Bool) {w n : ℕ} (hw : 1 ≤ w) (a : Word w) (ha : ReadsW n a)
    (r s : ℕ) (hr : r < w / 2) (hs : s < w) :
    Safe n (sqrPackSlot ferm hw a r s hr hs) (fun m b => Reads m b) := by
  unfold sqrPackSlot
  split
  · exact Safe.pure _ fun _ _ => Reads.const _ 0
  · rename_i i j hsome
    have hij := sqrSlotPair_props hw hr hs hsome
    exact Safe.bind (andGate_safe (a[i]'(by omega)) (a[j]'(by omega))
        (ha i (by omega)) (ha j (by omega))) fun _ _ p hp =>
      Safe.pure _ fun _ hn => by
        split_ifs
        · exact Reads.add (Reads.const _ 1) (hp.mono hn)
        · exact hp.mono hn

private theorem sqrPackSlot_sound (ferm : Bool) (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (a : Word w) (r s : ℕ) (hr : r < w / 2) (hs : s < w) :
    soundJudge env (sqrPackSlot ferm hw a r s hr hs) (fun b =>
      ((b.eval env).val : ℤ) * (2 ^ s : ℤ) = sqrSlotTermVal ferm env a r s) := by
  unfold sqrPackSlot
  split
  · rename_i hnone
    exact soundJudge.pure _ (by simp [sqrSlotTermVal, hnone, Expression.eval])
  · rename_i i j hsome
    have hij := sqrSlotPair_props hw hr hs hsome
    exact soundJudge.bind (andGate_sound env (a[i]'(by omega)) (a[j]'(by omega))) fun p hp =>
      soundJudge.pure _ (by
        have hi : i < w := by omega
        have hj : j < w := by omega
        unfold sqrSlotTermVal
        rw [hsome]
        simp only [Vector.getElem?_eq_getElem, hi, hj, Option.getD_some]
        split_ifs with hneg
        · simp only [Expression.eval, f2_one_add_val, hp, f2_and_val]
        · rw [hp, f2_and_val])

private theorem sqrPackSlot_complete (ferm : Bool) (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (a : Word w) (r s : ℕ) (hr : r < w / 2) (hs : s < w) :
    completeJudge env (sqrPackSlot ferm hw a r s hr hs) (fun b =>
      ((b.eval env.toEnvironment).val : ℤ) * (2 ^ s : ℤ) = sqrSlotTermVal ferm env.toEnvironment a r s) := by
  unfold sqrPackSlot
  split
  · rename_i hnone
    exact completeJudge.pure _ (by simp [sqrSlotTermVal, hnone, Expression.eval])
  · rename_i i j hsome
    have hij := sqrSlotPair_props hw hr hs hsome
    exact completeJudge.bind (andGate_complete env (a[i]'(by omega)) (a[j]'(by omega))) fun p hp =>
      completeJudge.pure _ (by
        have hi : i < w := by omega
        have hj : j < w := by omega
        unfold sqrSlotTermVal
        rw [hsome]
        simp only [Vector.getElem?_eq_getElem, hi, hj, Option.getD_some]
        split_ifs with hneg
        · simp only [Expression.eval, f2_one_add_val, hp, f2_and_val]
        · rw [hp, f2_and_val])

/-- Build one packed off-diagonal row `r < w/2` of `a^2`, columns `0..k-1`. -/
def sqrPackRowAux (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) (r : ℕ) (hr : r < w / 2) :
    (k : ℕ) → k ≤ w → Circuit K (Word k)
  | 0, _ => pure #v[]
  | s + 1, hs => do
    let lo ← sqrPackRowAux ferm hw a r hr s (by omega)
    let bit ← sqrPackSlot ferm hw a r s hr (by omega)
    return lo.push bit

theorem sqrPackRowAux_cost (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) (r : ℕ) (hr : r < w / 2) :
    ∀ (k : ℕ) (hk : k ≤ w), CostIs (sqrPackRowAux ferm hw a r hr k hk) ⟨sqrRowAnds w r k, sqrRowAnds w r k⟩
  | 0, _ => costIs_eq (CostIs.pure _) (by simp [sqrRowAnds, Count.zero])
  | s + 1, hs =>
    costIs_eq
      (CostIs.bind (sqrPackRowAux_cost ferm hw a r hr s (by omega)) fun _ =>
       CostIs.bind (sqrPackSlot_cost ferm hw a r s hr (by omega)) fun _ => CostIs.pure _)
      (by simp only [sqrRowAnds]; change (⟨sqrRowAnds w r s + (sqrSlotAnds w r s + 0), sqrRowAnds w r s + (sqrSlotAnds w r s + 0)⟩ : Count) = _; simp)

theorem sqrPackRowAux_elab (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) (r : ℕ) (hr : r < w / 2) :
    ∀ (k : ℕ) (hk : k ≤ w), ElabSpec (sqrPackRowAux ferm hw a r hr k hk) (sqrRowAnds w r k)
  | 0, _ => ElabSpec.eq (ElabSpec.pure _) (by simp [sqrRowAnds])
  | s + 1, hs =>
    ElabSpec.eq
      (ElabSpec.bind (sqrPackRowAux_elab ferm hw a r hr s (by omega)) fun _ =>
       ElabSpec.bind (sqrPackSlot_elab ferm hw a r s hr (by omega)) fun _ => ElabSpec.pure _)
      (by simp [sqrRowAnds])

theorem sqrPackRowAux_checked (ferm : Bool) {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a : Word w)
    (ha : aff → GF2Core.AffineW a) (r : ℕ) (hr : r < w / 2) :
    ∀ (k : ℕ) (hk : k ≤ w), Checked aff (sqrPackRowAux ferm hw a r hr k hk) GF2Core.AffineW
  | 0, _ => Checked.pure _ fun _ _ h => by omega
  | s + 1, hs =>
    Checked.bind (sqrPackRowAux_checked ferm hw a ha r hr s (by omega)) fun _ hlo =>
    Checked.bind (sqrPackSlot_checked ferm hw a ha r s hr (by omega)) fun _ hb =>
    Checked.pure _ fun h idx hidx => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact hlo h idx hlt
      · exact hb h

theorem sqrPackRowAux_safe (ferm : Bool) {w n : ℕ} (hw : 1 ≤ w) (a : Word w) (ha : ReadsW n a)
    (r : ℕ) (hr : r < w / 2) :
    ∀ (k : ℕ) (hk : k ≤ w), Safe n (sqrPackRowAux ferm hw a r hr k hk) (fun m u => ReadsW m u)
  | 0, _ => Safe.pure _ fun _ _ _ h => by omega
  | s + 1, hs =>
    Safe.bind (sqrPackRowAux_safe ferm hw a ha r hr s (by omega)) fun _ hk1 _ hlo =>
    Safe.bind (sqrPackSlot_safe ferm hw a (fun i hi => (ha i hi).mono hk1) r s hr (by omega)) fun _ hk2 _ hb =>
    Safe.pure _ fun _ hn idx hidx => by
      rw [Vector.getElem_push]; split_ifs with hlt
      · exact (hlo idx hlt).mono (hk2.trans hn)
      · exact hb.mono hn

private theorem sqrPackRowAux_sound (ferm : Bool) (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (a : Word w) (r : ℕ) (hr : r < w / 2) :
    ∀ (k : ℕ) (hk : k ≤ w),
      soundJudge env (sqrPackRowAux ferm hw a r hr k hk) (fun u =>
        (wordVal env u : ℤ) = ∑ s ∈ Finset.range k, sqrSlotTermVal ferm env a r s)
  | 0, _ => soundJudge.pure _ (by simp [wordVal_zero_n])
  | s + 1, hs =>
    soundJudge.bind (sqrPackRowAux_sound ferm env hw a r hr s (by omega)) fun lo hlo =>
    soundJudge.bind (sqrPackSlot_sound ferm env hw a r s hr (by omega)) fun b hb =>
    soundJudge.pure _ (by rw [wordVal_push, Finset.sum_range_succ]; push_cast; linarith)

private theorem sqrPackRowAux_complete (ferm : Bool) (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (a : Word w) (r : ℕ) (hr : r < w / 2) :
    ∀ (k : ℕ) (hk : k ≤ w),
      completeJudge env (sqrPackRowAux ferm hw a r hr k hk) (fun u =>
        (wordVal env.toEnvironment u : ℤ) = ∑ s ∈ Finset.range k, sqrSlotTermVal ferm env.toEnvironment a r s)
  | 0, _ => completeJudge.pure _ (by simp [wordVal_zero_n])
  | s + 1, hs =>
    completeJudge.bind (sqrPackRowAux_complete ferm env hw a r hr s (by omega)) fun lo hlo =>
    completeJudge.bind (sqrPackSlot_complete ferm env hw a r s hr (by omega)) fun b hb =>
    completeJudge.pure _ (by rw [wordVal_push, Finset.sum_range_succ]; push_cast; linarith)

/-- Column-packed off-diagonal rows: `k ≤ w / 2` rows total. -/
def sqrOffPackAux (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    (k : ℕ) → k ≤ w / 2 → Circuit K (List (Word w))
  | 0, _ => pure []
  | r + 1, hr => do
    let rest ← sqrOffPackAux ferm hw a r (by omega)
    let row ← sqrPackRowAux ferm hw a r (by omega) w le_rfl
    return row :: rest

theorem sqrOffPackAux_cost (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w / 2), CostIs (sqrOffPackAux ferm hw a k hk) ⟨sqrOffPackAnds w k, sqrOffPackAnds w k⟩
  | 0, _ => costIs_eq (CostIs.pure _) (by simp [sqrOffPackAnds, Count.zero])
  | r + 1, hr =>
    costIs_eq
      (CostIs.bind (sqrOffPackAux_cost ferm hw a r (by omega)) fun _ =>
       CostIs.bind (sqrPackRowAux_cost ferm hw a r (by omega) w le_rfl) fun _ => CostIs.pure _)
      (by simp only [sqrOffPackAnds]; change (⟨sqrOffPackAnds w r + (sqrRowAnds w r w + 0), sqrOffPackAnds w r + (sqrRowAnds w r w + 0)⟩ : Count) = _; simp)

theorem sqrOffPackAux_elab (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w / 2), ElabSpec (sqrOffPackAux ferm hw a k hk) (sqrOffPackAnds w k)
  | 0, _ => ElabSpec.eq (ElabSpec.pure _) (by simp [sqrOffPackAnds])
  | r + 1, hr =>
    ElabSpec.eq
      (ElabSpec.bind (sqrOffPackAux_elab ferm hw a r (by omega)) fun _ =>
       ElabSpec.bind (sqrPackRowAux_elab ferm hw a r (by omega) w le_rfl) fun _ => ElabSpec.pure _)
      (by simp [sqrOffPackAnds])

theorem sqrOffPackAux_checked (ferm : Bool) {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a : Word w)
    (ha : aff → GF2Core.AffineW a) :
    ∀ (k : ℕ) (hk : k ≤ w / 2),
      Checked aff (sqrOffPackAux ferm hw a k hk) (fun rs => rs.length = k ∧ ∀ x ∈ rs, GF2Core.AffineW x)
  | 0, _ => Checked.pure _ fun _ => ⟨rfl, fun _ h => by cases h⟩
  | r + 1, hr =>
    Checked.bind (sqrOffPackAux_checked ferm hw a ha r (by omega)) fun _ hrest =>
    Checked.bind (sqrPackRowAux_checked ferm hw a ha r (by omega) w le_rfl) fun _ hrow =>
    Checked.pure _ fun h =>
      ⟨by simp [(hrest h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hrow h
        · exact (hrest h).2 x hx⟩

theorem sqrOffPackAux_safe (ferm : Bool) {w n : ℕ} (hw : 1 ≤ w) (a : Word w) (ha : ReadsW n a) :
    ∀ (k : ℕ) (hk : k ≤ w / 2),
      Safe n (sqrOffPackAux ferm hw a k hk) (fun m rs => rs.length = k ∧ ∀ x ∈ rs, ReadsW m x)
  | 0, _ => Safe.pure _ fun _ _ => ⟨rfl, fun _ h => by cases h⟩
  | r + 1, hr =>
    Safe.bind (sqrOffPackAux_safe ferm hw a ha r (by omega)) fun _ hk1 _ hrest =>
    Safe.bind (sqrPackRowAux_safe ferm hw a (fun i hi => (ha i hi).mono hk1) r (by omega) w le_rfl) fun _ hk2 _ hrow =>
    Safe.pure _ fun _ hn =>
      ⟨by simp [hrest.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hrow.mono hn
        · exact (hrest.2 x hx).mono (hk2.trans hn)⟩

private theorem sqrOffPackAux_sound (ferm : Bool) (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w / 2),
      soundJudge env (sqrOffPackAux ferm hw a k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env rs = ∑ r ∈ Finset.range k, ∑ s ∈ Finset.range w, sqrSlotTermVal ferm env a r s)
  | 0, _ => soundJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | r + 1, hr =>
    soundJudge.bind (sqrOffPackAux_sound ferm env hw a r (by omega)) fun rest ⟨hlen, hrest⟩ =>
    soundJudge.bind (sqrPackRowAux_sound ferm env hw a r (by omega) w le_rfl) fun row hrow =>
    soundJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ]; linarith⟩

private theorem sqrOffPackAux_complete (ferm : Bool) (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w / 2),
      completeJudge env (sqrOffPackAux ferm hw a k hk) (fun rs =>
        rs.length = k ∧
        listWordSum env.toEnvironment rs =
          ∑ r ∈ Finset.range k, ∑ s ∈ Finset.range w, sqrSlotTermVal ferm env.toEnvironment a r s)
  | 0, _ => completeJudge.pure _ ⟨rfl, by simp [listWordSum]⟩
  | r + 1, hr =>
    completeJudge.bind (sqrOffPackAux_complete ferm env hw a r (by omega)) fun rest ⟨hlen, hrest⟩ =>
    completeJudge.bind (sqrPackRowAux_complete ferm env hw a r (by omega) w le_rfl) fun row hrow =>
    completeJudge.pure _ ⟨by simp [hlen], by
      simp only [listWordSum, Finset.sum_range_succ]; linarith⟩

private theorem pow2_mod_mers (w e : ℕ) (hw : 1 ≤ w) :
    (2 ^ (e % w) : ℤ) ≡ (2 ^ e : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hdiv := Nat.div_add_mod e w
  have h1le : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  have h2w : (2 ^ w : ℤ) ≡ 1 [ZMOD (modVal .mers w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, h1le]]
    exact ⟨-1, by ring⟩
  have hpow : (2 ^ (w * (e / w)) : ℤ) ≡ 1 [ZMOD (modVal .mers w : ℤ)] := by
    rw [pow_mul]; simpa using h2w.pow (e / w)
  have hmul := (hpow.mul_right (2 ^ (e % w) : ℤ)).symm
  rw [one_mul] at hmul
  convert hmul using 1
  rw [← pow_add, hdiv]

private theorem sqrOff_sum_eq (env : Environment K) {w : ℕ} (a : Word w) :
    ((∑ i ∈ Finset.range w,
      2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
        (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ) =
    ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range (w - (i + 1)),
      ((((a[i]?.getD 0).eval env).val * ((a[(i + 1) + j]?.getD 0).eval env).val : ℕ) : ℤ) *
        (2 ^ (i + ((i + 1) + j) + 1) : ℤ) := by
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have hp : (2 : ℤ) ^ (i + (i + 1 + j) + 1) = 2 * (2 : ℤ) ^ i * (2 : ℤ) ^ (i + 1 + j) := by
    rw [show i + (i + 1 + j) + 1 = 1 + i + (i + 1 + j) by omega, pow_add, pow_add, pow_one]
  rw [hp]; ring

theorem finset_sum_modEq {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {m : ℤ}
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD m]) :
    ∑ x ∈ s, f x ≡ ∑ x ∈ s, g x [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private theorem sqrOffPack_mers_mod (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    (∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w, sqrSlotTermVal false env a r s) ≡
      ((∑ i ∈ Finset.range w,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ)
        [ZMOD (modVal .mers w : ℤ)] := by
  rw [sqrOff_sum_eq]
  have h1 : (∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w, sqrSlotTermVal false env a r s) ≡
      ∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w,
        (match sqrSlotPair w r s with
         | none => (0 : ℤ)
         | some (i, j) =>
           ((((a[i]?.getD 0).eval env).val * ((a[j]?.getD 0).eval env).val : ℕ) : ℤ) * (2 ^ (i + j + 1) : ℤ))
        [ZMOD (modVal .mers w : ℤ)] := by
    apply finset_sum_modEq; intro r hr
    apply finset_sum_modEq; intro s hs
    rw [Finset.mem_range] at hr hs
    unfold sqrSlotTermVal
    cases h : sqrSlotPair w r s with
    | none => exact Int.ModEq.refl 0
    | some ij =>
      obtain ⟨i, j⟩ := ij
      have ⟨_, _, hmod, _⟩ := sqrSlotPair_props hw hr hs h
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hp := pow2_mod_mers w (i + j + 1) hw
      rw [hmod] at hp
      exact hp.mul_left _
  exact h1.trans (by rw [sqrPack_sum_bij w hw])

private theorem sqrOffPack_ferm_mod (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    (∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w, sqrSlotTermVal true env a r s) ≡
      ((∑ i ∈ Finset.range w,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ) +
        sqrFermPackBiasAux w (w / 2) [ZMOD (modVal .ferm w : ℤ)] := by
  rw [sqrOff_sum_eq, sqrFermPackBiasAux_eq_sum]
  have h1 : (∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w, sqrSlotTermVal true env a r s) ≡
      ∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w,
        ((match sqrSlotPair w r s with
          | none => (0 : ℤ)
          | some (i, j) =>
            ((((a[i]?.getD 0).eval env).val * ((a[j]?.getD 0).eval env).val : ℕ) : ℤ) * (2 ^ (i + j + 1) : ℤ)) +
          sqrFermSlotBias w r s)
        [ZMOD (modVal .ferm w : ℤ)] := by
    apply finset_sum_modEq; intro r hr
    apply finset_sum_modEq; intro s hs
    rw [Finset.mem_range] at hr hs
    unfold sqrSlotTermVal sqrFermSlotBias
    cases h : sqrSlotPair w r s with
    | none => simp
    | some ij =>
      obtain ⟨i, j⟩ := ij
      have ⟨hij, hjw, hmod, _⟩ := sqrSlotPair_props hw hr hs h
      by_cases hlt : i + j + 1 < w
      · have hs_eq : i + j + 1 = s := by rw [← hmod, Nat.mod_eq_of_lt hlt]
        simp [hs_eq, show ¬(w ≤ s) by omega, hs]
      · have hs_eq : i + j + 1 = w + s := by
          have : i + j + 1 = (i + j + 1 - w) + w := by omega
          have hsub : (i + j + 1) % w = i + j + 1 - w := by
            conv_lhs => rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        simp only [Bool.true_and, hlt, decide_false, Bool.not_false, ↓reduceIte]
        have h2w : (2 ^ w : ℤ) ≡ -1 [ZMOD (modVal .ferm w : ℤ)] := by
          rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
          exact ⟨-1, by ring⟩
        have hpow : -(2 ^ s : ℤ) ≡ (2 ^ (i + j + 1) : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
          rw [hs_eq, pow_add]
          simpa using (h2w.symm.mul_right (2 ^ s : ℤ))
        have hprod := hpow.mul_left ((((a[i]?.getD 0).eval env).val * ((a[j]?.getD 0).eval env).val : ℕ) : ℤ)
        convert hprod.add_right (2 ^ s : ℤ) using 1 <;> ring
  refine h1.trans ?_
  have hsplit : (∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w,
      ((match sqrSlotPair w r s with
        | none => (0 : ℤ)
        | some (i, j) =>
          ((((a[i]?.getD 0).eval env).val * ((a[j]?.getD 0).eval env).val : ℕ) : ℤ) * (2 ^ (i + j + 1) : ℤ)) +
        sqrFermSlotBias w r s)) =
      (∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w,
        (match sqrSlotPair w r s with
         | none => (0 : ℤ)
         | some (i, j) =>
           ((((a[i]?.getD 0).eval env).val * ((a[j]?.getD 0).eval env).val : ℕ) : ℤ) * (2 ^ (i + j + 1) : ℤ))) +
      (∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w, sqrFermSlotBias w r s) := by
    simp only [Finset.sum_add_distrib]
  rw [hsplit, sqrPack_sum_bij w hw]

def sqrMersRowCount (w : ℕ) : ℕ := w / 2 + if w % 2 = 1 then 1 else 2

/-- Column-packed squaring rows for `a^2 mod (2^w - 1)`: `sqrMersRowCount w` rows, `w*(w-1)/2` AND gates! -/
def sqrMersRows {w : ℕ} (hw : 1 ≤ w) (a : Word w) : Circuit K (List (Word w)) := do
  let off ← sqrOffPackAux false hw a (w / 2) le_rfl
  if w % 2 = 1 then
    return diagMersOdd a :: off
  else
    return diagPow2 a :: diagHiWord a :: off

theorem sqrMersRows_cost {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    CostIs (sqrMersRows hw a) ⟨sqrOffAnds w (w - 1), sqrOffAnds w (w - 1)⟩ :=
  costIs_eq
    (CostIs.bind (sqrOffPackAux_cost false hw a (w / 2) le_rfl) fun _ =>
      by split_ifs <;> exact CostIs.pure _)
    (by
      rw [sqrOffPackAnds_eq w hw]
      change (⟨sqrOffAnds w (w - 1) + 0, sqrOffAnds w (w - 1) + 0⟩ : Count) = _; simp)

theorem sqrMersRows_elab {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    ElabSpec (sqrMersRows hw a) (sqrOffAnds w (w - 1)) :=
  ElabSpec.eq
    (ElabSpec.bind (sqrOffPackAux_elab false hw a (w / 2) le_rfl) fun _ =>
      by split_ifs <;> exact ElabSpec.pure _)
    (by rw [sqrOffPackAnds_eq w hw]; omega)

theorem sqrMersRows_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a : Word w) (ha : aff → GF2Core.AffineW a) :
    Checked aff (sqrMersRows hw a) (fun rs => rs.length = sqrMersRowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (sqrOffPackAux_checked false hw a ha (w / 2) le_rfl) fun _ hoff => by
    split_ifs with hodd
    · exact Checked.pure _ fun h => ⟨by simp [sqrMersRowCount, hodd, (hoff h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact affine_diagMersOdd (ha h)
        · exact (hoff h).2 x hx⟩
    · exact Checked.pure _ fun h => ⟨by simp [sqrMersRowCount, hodd, (hoff h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact affine_diagPow2 (ha h)
        · exact affine_diagHiWord (ha h)
        · exact (hoff h).2 x hx⟩

theorem sqrMersRows_safe {w n : ℕ} (hw : 1 ≤ w) (a : Word w) (ha : ReadsW n a) :
    Safe n (sqrMersRows hw a) (fun m rs => rs.length = sqrMersRowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (sqrOffPackAux_safe false hw a ha (w / 2) le_rfl) fun _ hk _ hoff => by
    split_ifs with hodd
    · exact Safe.pure _ fun _ hn => ⟨by simp [sqrMersRowCount, hodd, hoff.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact (reads_diagMersOdd ha).mono (hk.trans hn)
        · exact (hoff.2 x hx).mono hn⟩
    · exact Safe.pure _ fun _ hn => ⟨by simp [sqrMersRowCount, hodd, hoff.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact (reads_diagPow2 ha).mono (hk.trans hn)
        · exact (reads_diagHiWord ha).mono (hk.trans hn)
        · exact (hoff.2 x hx).mono hn⟩

private theorem sqrMers_combine (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w)
    {off : List (Word w)}
    (hoff : listWordSum env off = ∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w, sqrSlotTermVal false env a r s) :
    (if w % 2 = 1 then listWordSum env (diagMersOdd a :: off)
     else listWordSum env (diagPow2 a :: diagHiWord a :: off)) ≡
      (wordVal env a : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hdiag := wordVal_diag_mers_mod env a
  have hoff_mod : listWordSum env off ≡
      ((∑ i ∈ Finset.range w,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ)
        [ZMOD (modVal .mers w : ℤ)] := by
    rw [hoff]; exact sqrOffPack_mers_mod env hw a
  have hcomb := hdiag.add hoff_mod
  have hsqz : (wordVal env a : ℤ) * (wordVal env a : ℤ) =
      ((∑ i ∈ Finset.range w, ((a[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) : ℤ) +
      ((∑ i ∈ Finset.range w,
        2 * ((a[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)), ((a[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ) := by
    exact_mod_cast wordVal_sq_decomp env a
  rw [← hsqz] at hcomb
  split_ifs with hodd
  · simp only [listWordSum, wordVal_diagMersOdd env hodd a, Nat.cast_add]
    exact hcomb
  · simp only [listWordSum]
    convert hcomb using 1; ring

theorem sqrMersRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    soundJudge env (sqrMersRows hw a) (fun rs =>
      rs.length = sqrMersRowCount w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)]) :=
  soundJudge.bind (sqrOffPackAux_sound false env hw a (w / 2) le_rfl) fun off ⟨hlen, hoff⟩ => by
    have hcomb := sqrMers_combine env hw a hoff
    split_ifs with hodd
    · rw [if_pos hodd] at hcomb
      exact soundJudge.pure _ ⟨by simp [sqrMersRowCount, hodd, hlen], hcomb⟩
    · rw [if_neg hodd] at hcomb
      exact soundJudge.pure _ ⟨by simp [sqrMersRowCount, hodd, hlen], hcomb⟩

theorem sqrMersRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    completeJudge env (sqrMersRows hw a) (fun rs =>
      rs.length = sqrMersRowCount w ∧
      listWordSum env.toEnvironment rs ≡
        (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment a : ℤ) [ZMOD (modVal .mers w : ℤ)]) :=
  completeJudge.bind (sqrOffPackAux_complete false env hw a (w / 2) le_rfl) fun off ⟨hlen, hoff⟩ => by
    have hcomb := sqrMers_combine env.toEnvironment hw a hoff
    split_ifs with hodd
    · rw [if_pos hodd] at hcomb
      exact completeJudge.pure _ ⟨by simp [sqrMersRowCount, hodd, hlen], hcomb⟩
    · rw [if_neg hodd] at hcomb
      exact completeJudge.pure _ ⟨by simp [sqrMersRowCount, hodd, hlen], hcomb⟩

def sqrFermRowCount (w : ℕ) : ℕ := w / 2 + if w % 2 = 1 then 3 else 4

/-- O(w) column-wise Fermat bias for column-packed squaring (fast kernel reduction). -/
def sqrFermColBias (w s : ℕ) : ℤ :=
  if s = 0 then (w / 2 : ℤ) else (((w - s) / 2 : ℕ) : ℤ) * (2 ^ s : ℤ)

def sqrFermColBiasSum (w : ℕ) : ℕ → ℤ
  | 0 => 0
  | s + 1 => sqrFermColBiasSum w s + sqrFermColBias w s

private theorem sqrFermColBiasSum_eq_sum (w k : ℕ) :
    sqrFermColBiasSum w k = ∑ s ∈ Finset.range k, sqrFermColBias w s := by
  induction k with
  | zero => simp [sqrFermColBiasSum]
  | succ s ih => rw [sqrFermColBiasSum, Finset.sum_range_succ, ih]

theorem sqrFermPackBiasAux_eq_colBiasSum (w : ℕ) (hw : 1 ≤ w) :
    sqrFermPackBiasAux w (w / 2) = sqrFermColBiasSum w w := by
  rw [sqrFermPackBiasAux_eq_sum, sqrFermColBiasSum_eq_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s hs
  have hs' : s < w := Finset.mem_range.mp hs
  by_cases hs0 : s = 0
  · subst hs0
    simp only [sqrFermColBias, ↓reduceIte]
    have h1 : ∀ r ∈ Finset.range (w / 2), sqrFermSlotBias w r 0 = 1 := by
      intro r hr
      have hr' : r < w / 2 := Finset.mem_range.mp hr
      have ht : (0 + w - 1) % w = w - 1 := by simp [Nat.mod_eq_of_lt (by omega : w - 1 < w)]
      have hna : ((0 + w - 1) % w + 1) / 2 = w / 2 := by rw [ht]; omega
      simp only [sqrFermSlotBias, sqrSlotPair, ht, show r < (w - 1 + 1) / 2 by omega, ↓reduceIte]
      have hnot : ¬ (r + (w - 1 - r) + 1 < w) := by omega
      simp [hnot]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range]
    simp
  · simp only [sqrFermColBias, hs0, ↓reduceIte]
    have ht : (s + w - 1) % w = s - 1 := by
      have : s + w - 1 = (s - 1) + w := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hna : (s - 1 + 1) / 2 = s / 2 := by omega
    have hle : s / 2 + (w - s) / 2 ≤ w / 2 := by omega
    have hslot : ∀ r ∈ Finset.range (w / 2),
        sqrFermSlotBias w r s =
          if s / 2 ≤ r ∧ r < s / 2 + (w - s) / 2 then (2 ^ s : ℤ) else 0 := by
      intro r hr
      have hr' : r < w / 2 := Finset.mem_range.mp hr
      simp only [sqrFermSlotBias, sqrSlotPair, ht, hna]
      by_cases h1 : r < s / 2
      · have hlt : r + (s - 1 - r) + 1 < w := by omega
        simp [h1, hlt, show ¬ (s / 2 ≤ r ∧ r < s / 2 + (w - s) / 2) by omega]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s - 1 + 1 + (r - s / 2) < s - 1 + w - (s - 1 + 1 + (r - s / 2))
        · have hge : ¬ (s - 1 + 1 + (r - s / 2) + (s - 1 + w - (s - 1 + 1 + (r - s / 2))) + 1 < w) := by omega
          have hcond : s / 2 ≤ r ∧ r < s / 2 + (w - s) / 2 := by omega
          simp [h2, hge, hcond]
        · have hcond : ¬ (s / 2 ≤ r ∧ r < s / 2 + (w - s) / 2) := by omega
          simp [h2, hcond]
    rw [Finset.sum_congr rfl hslot]
    have hsplit1 : w / 2 = (s / 2 + (w - s) / 2) + (w / 2 - (s / 2 + (w - s) / 2)) := by omega
    conv_lhs => rw [hsplit1, Finset.sum_range_add]
    have hhi : ∑ x ∈ Finset.range (w / 2 - (s / 2 + (w - s) / 2)),
        (if s / 2 ≤ s / 2 + (w - s) / 2 + x ∧ s / 2 + (w - s) / 2 + x < s / 2 + (w - s) / 2 then (2 ^ s : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show ¬ (s / 2 + (w - s) / 2 + x < s / 2 + (w - s) / 2) by omega]
    rw [hhi, add_zero, Finset.sum_range_add]
    have hlo : ∑ x ∈ Finset.range (s / 2),
        (if s / 2 ≤ x ∧ x < s / 2 + (w - s) / 2 then (2 ^ s : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hx' : x < s / 2 := Finset.mem_range.mp hx
      simp [show ¬ (s / 2 ≤ x) by omega]
    rw [hlo, zero_add]
    have hmid : ∀ x ∈ Finset.range ((w - s) / 2),
        (if s / 2 ≤ s / 2 + x ∧ s / 2 + x < s / 2 + (w - s) / 2 then (2 ^ s : ℤ) else 0) = (2 ^ s : ℤ) := by
      intro x hx
      have hx' : x < (w - s) / 2 := Finset.mem_range.mp hx
      simp [show s / 2 ≤ s / 2 + x ∧ s / 2 + x < s / 2 + (w - s) / 2 by omega]
    rw [Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range]
    simp

def sqrFermBias (w : ℕ) : ℤ :=
  sqrFermColBiasSum w w + (if w % 2 = 1 then oddMaskVal w else -2) - 3

/-- Column-packed squaring rows for `a : Word (w + 1)` mod `2^w + 1`: `sqrFermRowCount w` rows, `w*(w+1)/2` AND gates! -/
def sqrFermRows {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) : Circuit K (List (Word w)) := do
  let lo := vpop a
  let hi := a[w]
  let off ← sqrOffPackAux true hw lo (w / 2) le_rfl
  let cross ← andBitWord hi lo
  if w % 2 = 1 then
    return diagFermOdd lo :: notWord (negRotl1 cross) :: bit0Word w hi :: off
  else
    return diagPow2 lo :: notWord (diagHiWord lo) :: notWord (negRotl1 cross) :: bit0Word w hi :: off

theorem sqrFermRows_cost {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) :
    CostIs (sqrFermRows hw a) ⟨sqrOffAnds w (w - 1) + w, sqrOffAnds w (w - 1) + w⟩ :=
  costIs_eq
    (CostIs.bind (sqrOffPackAux_cost true hw (vpop a) (w / 2) le_rfl) fun _ =>
     CostIs.bind (andBitWord_cost a[w] (vpop a)) fun _ => by split_ifs <;> exact CostIs.pure _)
    (by
      rw [sqrOffPackAnds_eq w hw]
      change (⟨sqrOffAnds w (w - 1) + (w + 0), sqrOffAnds w (w - 1) + (w + 0)⟩ : Count) = _; simp)

theorem sqrFermRows_elab {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) :
    ElabSpec (sqrFermRows hw a) (sqrOffAnds w (w - 1) + w) :=
  ElabSpec.eq
    (ElabSpec.bind (sqrOffPackAux_elab true hw (vpop a) (w / 2) le_rfl) fun _ =>
     ElabSpec.bind (andBitWord_elab a[w] (vpop a)) fun _ => by split_ifs <;> exact ElabSpec.pure _)
    (by rw [sqrOffPackAnds_eq w hw]; omega)

theorem sqrFermRows_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) (ha : aff → GF2Core.AffineW a) :
    Checked aff (sqrFermRows hw a) (fun rs => rs.length = sqrFermRowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (sqrOffPackAux_checked true hw (vpop a)
    (fun h i hi => by simpa [vpop] using ha h i (by omega)) (w / 2) le_rfl) fun _ hoff =>
  Checked.bind (andBitWord_checked a[w] (fun h => ha h w (by omega)) (vpop a)
    (fun h i hi => by simpa [vpop] using ha h i (by omega))) fun _ hcr => by
    split_ifs with hodd
    · exact Checked.pure _ fun h => ⟨by simp [sqrFermRowCount, hodd, (hoff h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact affine_diagFermOdd fun i hi => by simpa [vpop] using ha h i (by omega)
        · exact affine_notWord (affine_negRotl1 (hcr h))
        · exact affine_bitScaleWord w (ha h w (by omega)) 1
        · exact (hoff h).2 x hx⟩
    · exact Checked.pure _ fun h => ⟨by simp [sqrFermRowCount, hodd, (hoff h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | rfl | hx
        · exact affine_diagPow2 fun i hi => by simpa [vpop] using ha h i (by omega)
        · exact affine_notWord (affine_diagHiWord fun i hi => by simpa [vpop] using ha h i (by omega))
        · exact affine_notWord (affine_negRotl1 (hcr h))
        · exact affine_bitScaleWord w (ha h w (by omega)) 1
        · exact (hoff h).2 x hx⟩

theorem sqrFermRows_safe {w n : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) (ha : ReadsW n a) :
    Safe n (sqrFermRows hw a) (fun m rs => rs.length = sqrFermRowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (sqrOffPackAux_safe true hw (vpop a)
    (fun i hi => by simpa [vpop] using ha i (by omega)) (w / 2) le_rfl) fun _ hk1 _ hoff =>
  Safe.bind (andBitWord_safe a[w] ((ha w (by omega)).mono hk1) (vpop a)
    (fun i hi => by simpa [vpop] using (ha i (by omega)).mono hk1)) fun _ hk2 _ hcr => by
    split_ifs with hodd
    · exact Safe.pure _ fun _ hn => ⟨by simp [sqrFermRowCount, hodd, hoff.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact (reads_diagFermOdd fun i hi => by simpa [vpop] using ha i (by omega)).mono ((hk1.trans hk2).trans hn)
        · exact (reads_notWord (reads_negRotl1 hcr)).mono hn
        · exact (reads_bitScaleWord w (ha w (by omega)) 1).mono ((hk1.trans hk2).trans hn)
        · exact (hoff.2 x hx).mono (hk2.trans hn)⟩
    · exact Safe.pure _ fun _ hn => ⟨by simp [sqrFermRowCount, hodd, hoff.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | rfl | hx
        · exact (reads_diagPow2 fun i hi => by simpa [vpop] using ha i (by omega)).mono ((hk1.trans hk2).trans hn)
        · exact (reads_notWord (reads_diagHiWord fun i hi => by simpa [vpop] using ha i (by omega))).mono ((hk1.trans hk2).trans hn)
        · exact (reads_notWord (reads_negRotl1 hcr)).mono hn
        · exact (reads_bitScaleWord w (ha w (by omega)) 1).mono ((hk1.trans hk2).trans hn)
        · exact (hoff.2 x hx).mono (hk2.trans hn)⟩

private theorem sqrFerm_combine (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1))
    {off : List (Word w)} {cross : Word w}
    (hoff : listWordSum env off =
      ∑ r ∈ Finset.range (w / 2), ∑ s ∈ Finset.range w, sqrSlotTermVal true env (vpop a) r s)
    (hcr : wordVal env cross = (a[w].eval env).val * wordVal env (vpop a)) :
    (if w % 2 = 1 then
       listWordSum env (diagFermOdd (vpop a) :: notWord (negRotl1 cross) :: bit0Word w a[w] :: off)
     else
       listWordSum env (diagPow2 (vpop a) :: notWord (diagHiWord (vpop a)) ::
         notWord (negRotl1 cross) :: bit0Word w a[w] :: off)) ≡
      (wordVal env a : ℤ) * (wordVal env a : ℤ) + sqrFermBias w [ZMOD (modVal .ferm w : ℤ)] := by
  have ha_eq : (wordVal env a : ℤ) ≡ (wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [wordVal_pop env a, ← wordVal_vpop' env a, Int.modEq_iff_dvd,
        show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-((a[w].eval env).val : ℤ), by push_cast; ring⟩
  have ha2 := ha_eq.mul ha_eq
  have hoff_mod : listWordSum env off ≡
      ((∑ i ∈ Finset.range w,
        2 * (((vpop a)[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)),
            (((vpop a)[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ) +
        sqrFermPackBiasAux w (w / 2) [ZMOD (modVal .ferm w : ℤ)] := by
    rw [hoff]; exact sqrOffPack_ferm_mod env hw (vpop a)
  have hsqz : (wordVal env (vpop a) : ℤ) * (wordVal env (vpop a) : ℤ) =
      ((∑ i ∈ Finset.range w, (((vpop a)[i]?.getD 0).eval env).val * 2 ^ (2 * i) : ℕ) : ℤ) +
      ((∑ i ∈ Finset.range w,
        2 * (((vpop a)[i]?.getD 0).eval env).val * 2 ^ i *
          (∑ j ∈ Finset.range (w - (i + 1)),
            (((vpop a)[(i + 1) + j]?.getD 0).eval env).val * 2 ^ ((i + 1) + j)) : ℕ) : ℤ) := by
    exact_mod_cast wordVal_sq_decomp env (vpop a)
  have hcross : (wordVal env (notWord (negRotl1 cross)) : ℤ) ≡
      -2 * (wordVal env cross : ℤ) - 3 [ZMOD (modVal .ferm w : ℤ)] := by
    have hnr := wordVal_carryShift_mod .ferm env hw cross
    simp only [carryShift, csaBias, Nat.cast_one] at hnr
    have hnw := wordVal_notWord env (negRotl1 cross)
    have hnot : (wordVal env (notWord (negRotl1 cross)) : ℤ) ≡
        -(wordVal env (negRotl1 cross) : ℤ) - 2 [ZMOD (modVal .ferm w : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
      exact ⟨-1, by zify at hnw; linarith⟩
    exact hnot.trans (by convert hnr.neg.add_right (-2) using 1 <;> ring)
  have hbit_sq : ((a[w].eval env).val : ℤ) * ((a[w].eval env).val : ℤ) = ((a[w].eval env).val : ℤ) := by
    generalize a[w].eval env = v
    rcases f2_cases v with rfl | rfl <;> decide
  split_ifs with hodd
  · have hdiag := wordVal_diagFermOdd_mod env hodd (vpop a)
    have hlo2 : (wordVal env (diagFermOdd (vpop a)) : ℤ) + listWordSum env off ≡
        (wordVal env (vpop a) : ℤ) * (wordVal env (vpop a) : ℤ) +
          sqrFermPackBiasAux w (w / 2) + oddMaskVal w [ZMOD (modVal .ferm w : ℤ)] := by
      have hcomb := hdiag.add hoff_mod
      convert hcomb using 1; linarith
    have hsum : listWordSum env (diagFermOdd (vpop a) :: notWord (negRotl1 cross) :: bit0Word w a[w] :: off) ≡
        ((wordVal env (vpop a) : ℤ) * (wordVal env (vpop a) : ℤ) +
          sqrFermPackBiasAux w (w / 2) + oddMaskVal w) +
          (-2 * (wordVal env cross : ℤ) - 3) + (wordVal env (bit0Word w a[w]) : ℤ)
          [ZMOD (modVal .ferm w : ℤ)] := by
      simp only [listWordSum]
      have h1 := (hlo2.add hcross).add (Int.ModEq.refl (wordVal env (bit0Word w a[w]) : ℤ))
      convert h1 using 1; ring
    have hrhs : ((wordVal env (vpop a) : ℤ) * (wordVal env (vpop a) : ℤ) +
          sqrFermPackBiasAux w (w / 2) + oddMaskVal w) +
          (-2 * (wordVal env cross : ℤ) - 3) + (wordVal env (bit0Word w a[w]) : ℤ) =
        ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) *
          ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) + sqrFermBias w := by
      rw [hcr, wordVal_bit0Word env hw, sqrFermBias, if_pos hodd, ← sqrFermPackBiasAux_eq_colBiasSum w hw]
      push_cast; linarith [hbit_sq]
    rw [hrhs] at hsum
    exact hsum.trans (ha2.symm.add_right (sqrFermBias w))
  · have hdiag := wordVal_diag_ferm_mod env (vpop a)
    have hlo2 : (wordVal env (diagPow2 (vpop a)) : ℤ) + (wordVal env (notWord (diagHiWord (vpop a))) : ℤ) +
        listWordSum env off ≡ (wordVal env (vpop a) : ℤ) * (wordVal env (vpop a) : ℤ) +
          sqrFermPackBiasAux w (w / 2) - 2 [ZMOD (modVal .ferm w : ℤ)] := by
      have hcomb := hdiag.add hoff_mod
      convert hcomb using 1; linarith
    have hsum : listWordSum env (diagPow2 (vpop a) :: notWord (diagHiWord (vpop a)) ::
          notWord (negRotl1 cross) :: bit0Word w a[w] :: off) ≡
        ((wordVal env (vpop a) : ℤ) * (wordVal env (vpop a) : ℤ) + sqrFermPackBiasAux w (w / 2) - 2) +
          (-2 * (wordVal env cross : ℤ) - 3) + (wordVal env (bit0Word w a[w]) : ℤ)
          [ZMOD (modVal .ferm w : ℤ)] := by
      simp only [listWordSum]
      have h1 := (hlo2.add hcross).add (Int.ModEq.refl (wordVal env (bit0Word w a[w]) : ℤ))
      convert h1 using 1; ring
    have hrhs : ((wordVal env (vpop a) : ℤ) * (wordVal env (vpop a) : ℤ) + sqrFermPackBiasAux w (w / 2) - 2) +
          (-2 * (wordVal env cross : ℤ) - 3) + (wordVal env (bit0Word w a[w]) : ℤ) =
        ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) *
          ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) + sqrFermBias w := by
      rw [hcr, wordVal_bit0Word env hw, sqrFermBias, if_neg hodd, ← sqrFermPackBiasAux_eq_colBiasSum w hw]
      push_cast; linarith [hbit_sq]
    rw [hrhs] at hsum
    exact hsum.trans (ha2.symm.add_right (sqrFermBias w))

theorem sqrFermRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) :
    soundJudge env (sqrFermRows hw a) (fun rs =>
      rs.length = sqrFermRowCount w ∧
      listWordSum env rs ≡ (wordVal env a : ℤ) * (wordVal env a : ℤ) + sqrFermBias w [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (sqrOffPackAux_sound true env hw (vpop a) (w / 2) le_rfl) fun _ ⟨hlen, hoff⟩ =>
  soundJudge.bind (andBitWord_sound env a[w] (vpop a)) fun _ hcr => by
    have hcomb := sqrFerm_combine env hw a hoff hcr
    split_ifs with hodd
    · rw [if_pos hodd] at hcomb
      exact soundJudge.pure _ ⟨by simp [sqrFermRowCount, hodd, hlen], hcomb⟩
    · rw [if_neg hodd] at hcomb
      exact soundJudge.pure _ ⟨by simp [sqrFermRowCount, hodd, hlen], hcomb⟩

theorem sqrFermRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) :
    completeJudge env (sqrFermRows hw a) (fun rs =>
      rs.length = sqrFermRowCount w ∧
      listWordSum env.toEnvironment rs ≡
        (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment a : ℤ) + sqrFermBias w
          [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (sqrOffPackAux_complete true env hw (vpop a) (w / 2) le_rfl) fun _ ⟨hlen, hoff⟩ =>
  completeJudge.bind (andBitWord_complete env a[w] (vpop a)) fun _ hcr => by
    have hcomb := sqrFerm_combine env.toEnvironment hw a hoff hcr
    split_ifs with hodd
    · rw [if_pos hodd] at hcomb
      exact completeJudge.pure _ ⟨by simp [sqrFermRowCount, hodd, hlen], hcomb⟩
    · rw [if_neg hodd] at hcomb
      exact completeJudge.pure _ ⟨by simp [sqrFermRowCount, hodd, hlen], hcomb⟩

/-! ## 4. Zero-AND-Gate Constant Multiplication Rows (`cmulPow2Rows`, `cmulMersRows`, `cmulFermRows`) -/

def popcountBits (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => popcountBits c k + (if c.testBit k then 1 else 0)

def cmulPow2RowsAux {w : ℕ} (c : ℕ) (a : Word w) : (k : ℕ) → k ≤ w → List (Word w)
  | 0, _ => []
  | k + 1, hk =>
    let rest := cmulPow2RowsAux c a k (by omega)
    if c.testBit k then shlTruncWord k a :: rest else rest

def cmulPow2Rows {w : ℕ} (c : ℕ) (a : Word w) : List (Word w) :=
  cmulPow2RowsAux c a w le_rfl

theorem affine_cmulPow2RowsAux {w : ℕ} (c : ℕ) {a : Word w} (ha : GF2Core.AffineW a) :
    ∀ (k : ℕ) (hk : k ≤ w), ∀ x ∈ cmulPow2RowsAux c a k hk, GF2Core.AffineW x
  | 0, _, _, hx => by cases hx
  | k + 1, hk, x, hx => by
    simp only [cmulPow2RowsAux] at hx
    split_ifs at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact affine_shlTruncWord k ha
      · exact affine_cmulPow2RowsAux c ha k (by omega) x hx
    · exact affine_cmulPow2RowsAux c ha k (by omega) x hx

theorem reads_cmulPow2RowsAux {m w : ℕ} (c : ℕ) {a : Word w} (ha : ReadsW m a) :
    ∀ (k : ℕ) (hk : k ≤ w), ∀ x ∈ cmulPow2RowsAux c a k hk, ReadsW m x
  | 0, _, _, hx => by cases hx
  | k + 1, hk, x, hx => by
    simp only [cmulPow2RowsAux] at hx
    split_ifs at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact reads_shlTruncWord k ha
      · exact reads_cmulPow2RowsAux c ha k (by omega) x hx
    · exact reads_cmulPow2RowsAux c ha k (by omega) x hx

theorem listWordSum_cmulPow2RowsAux (env : Environment K) {w : ℕ} (c : ℕ) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      listWordSum env (cmulPow2RowsAux c a k hk) ≡
        ((c % 2 ^ k : ℕ) : ℤ) * (wordVal env a : ℤ) [ZMOD (2 ^ w : ℤ)]
  | 0, _ => by simp [cmulPow2RowsAux, listWordSum]
  | k + 1, hk => by
    have hih := listWordSum_cmulPow2RowsAux env c a k (by omega)
    have hmod_step := nat_mod_pow_succ c k
    simp only [cmulPow2RowsAux]
    split_ifs with hb
    · simp only [listWordSum]
      have hsh := wordVal_shlTruncWord_mod env k (by omega) a
      have hcomb := hsh.add hih
      rw [hmod_step, if_pos hb, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      convert hcomb using 1; ring
    · rw [hmod_step, if_neg hb, add_zero]
      exact hih

theorem listWordSum_cmulPow2Rows (env : Environment K) {w : ℕ} (c : ℕ) (a : Word w) :
    listWordSum env (cmulPow2Rows c a) ≡ (c : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
  have h := listWordSum_cmulPow2RowsAux env c a w le_rfl
  have hc : ((c % 2 ^ w : ℕ) : ℤ) ≡ (c : ℤ) [ZMOD (2 ^ w : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast Nat.mod_mod c (2 ^ w)
  simpa [cmulPow2Rows, modVal] using h.trans (hc.mul_right (wordVal env a : ℤ))

def cmulMersRowsAux {w : ℕ} (c : ℕ) (a : Word w) : (k : ℕ) → k ≤ w → List (Word w)
  | 0, _ => []
  | k + 1, hk =>
    let rest := cmulMersRowsAux c a k (by omega)
    if c.testBit k then rotlWord k (by omega) a :: rest else rest

/-- Signed-min-popcount constant multiplication mod `2^w - 1`: `≤ w/2` rows, 0 AND gates, 0 bias! -/
def cmulMersRows {w : ℕ} (c : ℕ) (a : Word w) : List (Word w) :=
  let m := 2 ^ w - 1
  let r := c % m
  let negR := m - r
  if popcountBits r w ≤ popcountBits negR w then
    cmulMersRowsAux r a w le_rfl
  else
    cmulMersRowsAux negR (notWord a) w le_rfl

theorem affine_cmulMersRowsAux {w : ℕ} (c : ℕ) {a : Word w} (ha : GF2Core.AffineW a) :
    ∀ (k : ℕ) (hk : k ≤ w), ∀ x ∈ cmulMersRowsAux c a k hk, GF2Core.AffineW x
  | 0, _, _, hx => by cases hx
  | k + 1, hk, x, hx => by
    simp only [cmulMersRowsAux] at hx
    split_ifs at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact affine_rotlWord k (by omega) ha
      · exact affine_cmulMersRowsAux c ha k (by omega) x hx
    · exact affine_cmulMersRowsAux c ha k (by omega) x hx

theorem reads_cmulMersRowsAux {m w : ℕ} (c : ℕ) {a : Word w} (ha : ReadsW m a) :
    ∀ (k : ℕ) (hk : k ≤ w), ∀ x ∈ cmulMersRowsAux c a k hk, ReadsW m x
  | 0, _, _, hx => by cases hx
  | k + 1, hk, x, hx => by
    simp only [cmulMersRowsAux] at hx
    split_ifs at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact reads_rotlWord k (by omega) ha
      · exact reads_cmulMersRowsAux c ha k (by omega) x hx
    · exact reads_cmulMersRowsAux c ha k (by omega) x hx

theorem affine_cmulMersRows {w : ℕ} (c : ℕ) {a : Word w} (ha : GF2Core.AffineW a) :
    ∀ x ∈ cmulMersRows c a, GF2Core.AffineW x := by
  unfold cmulMersRows; dsimp only []; split_ifs
  · exact affine_cmulMersRowsAux _ ha w le_rfl
  · exact affine_cmulMersRowsAux _ (affine_notWord ha) w le_rfl

theorem reads_cmulMersRows {m w : ℕ} (c : ℕ) {a : Word w} (ha : ReadsW m a) :
    ∀ x ∈ cmulMersRows c a, ReadsW m x := by
  unfold cmulMersRows; dsimp only []; split_ifs
  · exact reads_cmulMersRowsAux _ ha w le_rfl
  · exact reads_cmulMersRowsAux _ (reads_notWord ha) w le_rfl

theorem listWordSum_cmulMersRowsAux (env : Environment K) {w : ℕ} (c : ℕ) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      listWordSum env (cmulMersRowsAux c a k hk) ≡
        ((c % 2 ^ k : ℕ) : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)]
  | 0, _ => by simp [cmulMersRowsAux, listWordSum]
  | k + 1, hk => by
    have hih := listWordSum_cmulMersRowsAux env c a k (by omega)
    have hmod_step := nat_mod_pow_succ c k
    simp only [cmulMersRowsAux]
    split_ifs with hb
    · simp only [listWordSum]
      have hrot := wordVal_rotlWord_mod env k (by omega) a
      have hcomb := hrot.add hih
      rw [hmod_step, if_pos hb, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      convert hcomb using 1; ring
    · rw [hmod_step, if_neg hb, add_zero]
      exact hih

theorem listWordSum_cmulMersRows (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a : Word w) :
    listWordSum env (cmulMersRows c a) ≡ (c : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  unfold cmulMersRows; dsimp only []
  have hm_pos : 0 < 2 ^ w - 1 := modVal_pos .mers hw
  have hr_lt : c % (2 ^ w - 1) < 2 ^ w := lt_of_lt_of_le (Nat.mod_lt c hm_pos) (Nat.sub_le _ _)
  have hneg_lt : 2 ^ w - 1 - c % (2 ^ w - 1) < 2 ^ w := by omega
  have hr_mod : ((c % (2 ^ w - 1) : ℕ) : ℤ) ≡ (c : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast Nat.mod_mod c (2 ^ w - 1)
  split_ifs
  · have h := listWordSum_cmulMersRowsAux env (c % (2 ^ w - 1)) a w le_rfl
    rw [Nat.mod_eq_of_lt hr_lt] at h
    exact h.trans (hr_mod.mul_right (wordVal env a : ℤ))
  · have h := listWordSum_cmulMersRowsAux env (2 ^ w - 1 - c % (2 ^ w - 1)) (notWord a) w le_rfl
    rw [Nat.mod_eq_of_lt hneg_lt] at h
    have hnot : (wordVal env (notWord a) : ℤ) ≡ -(wordVal env a : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
      have hn := wordVal_notWord env a
      have h1le : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      rw [Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, h1le]]
      exact ⟨-1, by zify [h1le] at hn ⊢; linarith⟩
    have hneg_mod : ((2 ^ w - 1 - c % (2 ^ w - 1) : ℕ) : ℤ) ≡ -(c : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
      have hle : c % (2 ^ w - 1) ≤ 2 ^ w - 1 := Nat.le_of_lt (Nat.mod_lt c hm_pos)
      have h1 : ((2 ^ w - 1 - c % (2 ^ w - 1) : ℕ) : ℤ) ≡ -((c % (2 ^ w - 1) : ℕ) : ℤ)
          [ZMOD (modVal .mers w : ℤ)] := by
        rw [Int.modEq_iff_dvd, Nat.cast_sub hle]
        exact ⟨-1, by simp [modVal]; ring⟩
      exact h1.trans hr_mod.neg
    have hmul := hneg_mod.mul hnot
    simpa using h.trans hmul

def cmulFermLoAux {w : ℕ} (c : ℕ) (a : Word w) : (k : ℕ) → k ≤ w → List (Word w)
  | 0, _ => []
  | k + 1, hk =>
    let rest := cmulFermLoAux c a k (by omega)
    if c.testBit k then negRotlWord k (by omega) a :: rest else rest

def cmulFermLoBias (c : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => cmulFermLoBias c k + (if c.testBit k then (2 ^ k : ℤ) - 1 else 0)

theorem affine_cmulFermLoAux {w : ℕ} (c : ℕ) {a : Word w} (ha : GF2Core.AffineW a) :
    ∀ (k : ℕ) (hk : k ≤ w), ∀ x ∈ cmulFermLoAux c a k hk, GF2Core.AffineW x
  | 0, _, _, hx => by cases hx
  | k + 1, hk, x, hx => by
    simp only [cmulFermLoAux] at hx
    split_ifs at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact affine_negRotlWord k (by omega) ha
      · exact affine_cmulFermLoAux c ha k (by omega) x hx
    · exact affine_cmulFermLoAux c ha k (by omega) x hx

theorem reads_cmulFermLoAux {m w : ℕ} (c : ℕ) {a : Word w} (ha : ReadsW m a) :
    ∀ (k : ℕ) (hk : k ≤ w), ∀ x ∈ cmulFermLoAux c a k hk, ReadsW m x
  | 0, _, _, hx => by cases hx
  | k + 1, hk, x, hx => by
    simp only [cmulFermLoAux] at hx
    split_ifs at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact reads_negRotlWord k (by omega) ha
      · exact reads_cmulFermLoAux c ha k (by omega) x hx
    · exact reads_cmulFermLoAux c ha k (by omega) x hx

theorem listWordSum_cmulFermLoAux (env : Environment K) {w : ℕ} (c : ℕ) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w),
      listWordSum env (cmulFermLoAux c a k hk) ≡
        ((c % 2 ^ k : ℕ) : ℤ) * (wordVal env a : ℤ) + cmulFermLoBias c k [ZMOD (modVal .ferm w : ℤ)]
  | 0, _ => by simp [cmulFermLoAux, cmulFermLoBias, listWordSum]
  | k + 1, hk => by
    have hih := listWordSum_cmulFermLoAux env c a k (by omega)
    have hmod_step := nat_mod_pow_succ c k
    simp only [cmulFermLoAux, cmulFermLoBias]
    split_ifs with hb
    · simp only [listWordSum]
      have hrot := wordVal_negRotlWord_mod env k (by omega) a
      have hcomb := hrot.add hih
      rw [hmod_step, if_pos hb, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      convert hcomb using 1; ring
    · rw [hmod_step, if_neg hb, add_zero, add_zero]
      exact hih

/-- Signed-min-popcount constant multiplication mod `2^w + 1`: `≤ w/2 + 1` rows, 0 AND gates!
    Returns `(rows, bias)` where `listWordSum env rows ≡ c * wordVal env a + bias [ZMOD 2^w + 1]`. -/
def cmulFermBias (w c : ℕ) : ℤ :=
  let m := 2 ^ w + 1
  let r := c % m
  if r = 0 then 0
  else if r = 2 ^ w then -2
  else
    let negR := m - r
    if r = 1 ∨ popcountBits r w ≤ popcountBits negR w then
      cmulFermLoBias r w + (if negR = 2 ^ w then 1 else 0)
    else
      cmulFermLoBias negR w - 2 * (negR : ℤ)

def cmulFermRows {w : ℕ} (c : ℕ) (a : Word (w + 1)) : List (Word w) :=
  let m := 2 ^ w + 1
  let r := c % m
  let lo := vpop a
  let hi := a[w]
  if r = 0 then []
  else if r = 2 ^ w then
    [notWord lo, bit0Word w hi]
  else
    let negR := m - r
    if r = 1 ∨ popcountBits r w ≤ popcountBits negR w then
      let hiRow := if negR = 2 ^ w then bit0Word w ((1 : Wire) + hi) else bitScaleWord w hi negR
      hiRow :: cmulFermLoAux r lo w le_rfl
    else
      bitScaleWord w hi negR :: cmulFermLoAux negR (notWord lo) w le_rfl

theorem affine_cmulFermRows {w : ℕ} (c : ℕ) {a : Word (w + 1)} (ha : GF2Core.AffineW a) :
    ∀ x ∈ cmulFermRows c a, GF2Core.AffineW x := by
  have hlo : GF2Core.AffineW (vpop a) := fun i hi => by simpa [vpop] using ha i (by omega)
  have hhi : Affine a[w] := ha w (by omega)
  unfold cmulFermRows; dsimp only []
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
      by_cases hpop : c % (2 ^ w + 1) = 1 ∨ popcountBits (c % (2 ^ w + 1)) w ≤ popcountBits (2 ^ w + 1 - c % (2 ^ w + 1)) w
      · simp only [if_pos hpop]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · split_ifs
          · exact affine_bitScaleWord w (affine_add (affine_const 1) hhi) 1
          · exact affine_bitScaleWord w hhi _
        · exact affine_cmulFermLoAux _ hlo w le_rfl x hx
      · simp only [if_neg hpop]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact affine_bitScaleWord w hhi _
        · exact affine_cmulFermLoAux _ (affine_notWord hlo) w le_rfl x hx

theorem reads_cmulFermRows {m w : ℕ} (c : ℕ) {a : Word (w + 1)} (ha : ReadsW m a) :
    ∀ x ∈ cmulFermRows c a, ReadsW m x := by
  have hlo : ReadsW m (vpop a) := fun i hi => by simpa [vpop] using ha i (by omega)
  have hhi : Reads m a[w] := ha w (by omega)
  unfold cmulFermRows; dsimp only []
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
      by_cases hpop : c % (2 ^ w + 1) = 1 ∨ popcountBits (c % (2 ^ w + 1)) w ≤ popcountBits (2 ^ w + 1 - c % (2 ^ w + 1)) w
      · simp only [if_pos hpop]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · split_ifs
          · exact reads_bitScaleWord w (Reads.add (Reads.const m 1) hhi) 1
          · exact reads_bitScaleWord w hhi _
        · exact reads_cmulFermLoAux _ hlo w le_rfl x hx
      · simp only [if_neg hpop]; intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact reads_bitScaleWord w hhi _
        · exact reads_cmulFermLoAux _ (reads_notWord hlo) w le_rfl x hx

theorem listWordSum_cmulFermRows (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a : Word (w + 1)) :
    listWordSum env (cmulFermRows c a) ≡
      (c : ℤ) * (wordVal env a : ℤ) + cmulFermBias w c [ZMOD (modVal .ferm w : ℤ)] := by
  have hm_pos : 0 < 2 ^ w + 1 := by positivity
  set r := c % (2 ^ w + 1)
  have hr_mod : (r : ℤ) ≡ (c : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast Nat.mod_mod c (2 ^ w + 1)
  have ha_eq : (wordVal env a : ℤ) ≡ (wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [wordVal_pop env a, ← wordVal_vpop' env a, Int.modEq_iff_dvd,
        show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-((a[w].eval env).val : ℤ), by push_cast; ring⟩
  have hca : (r : ℤ) * ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) ≡
      (c : ℤ) * (wordVal env a : ℤ) [ZMOD (modVal .ferm w : ℤ)] := hr_mod.mul ha_eq.symm
  unfold cmulFermRows cmulFermBias
  dsimp only []
  change listWordSum env (if r = 0 then [] else if r = 2 ^ w then [notWord (vpop a), bit0Word w a[w]] else
    if r = 1 ∨ popcountBits r w ≤ popcountBits (2 ^ w + 1 - r) w then
      (if 2 ^ w + 1 - r = 2 ^ w then bit0Word w ((1 : Wire) + a[w]) else bitScaleWord w a[w] (2 ^ w + 1 - r)) :: cmulFermLoAux r (vpop a) w le_rfl
    else
      bitScaleWord w a[w] (2 ^ w + 1 - r) :: cmulFermLoAux (2 ^ w + 1 - r) (notWord (vpop a)) w le_rfl) ≡
    (c : ℤ) * (wordVal env a : ℤ) + (if r = 0 then 0 else if r = 2 ^ w then -2 else
    if r = 1 ∨ popcountBits r w ≤ popcountBits (2 ^ w + 1 - r) w then
      cmulFermLoBias r w + (if 2 ^ w + 1 - r = 2 ^ w then 1 else 0)
    else
      cmulFermLoBias (2 ^ w + 1 - r) w - 2 * ((2 ^ w + 1 - r : ℕ) : ℤ)) [ZMOD (modVal .ferm w : ℤ)]
  by_cases hr0 : r = 0
  · simp only [if_pos hr0, listWordSum, add_zero]
    have h0 : (0 : ℤ) = (r : ℤ) * ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) := by simp [hr0]
    rw [h0]; exact hca
  · simp only [if_neg hr0]
    by_cases hr2w : r = 2 ^ w
    · simp only [if_pos hr2w, listWordSum, add_zero]
      have hn : (wordVal env (notWord (vpop a)) : ℤ) ≡ -(wordVal env (vpop a) : ℤ) - 2
          [ZMOD (modVal .ferm w : ℤ)] := by
        have hnw := wordVal_notWord env (vpop a)
        rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
        exact ⟨-1, by zify at hnw; linarith⟩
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
      by_cases hpop : r = 1 ∨ popcountBits r w ≤ popcountBits (2 ^ w + 1 - r) w
      · simp only [if_pos hpop, listWordSum]
        have hlo := listWordSum_cmulFermLoAux env r (vpop a) w le_rfl
        rw [Nat.mod_eq_of_lt hr_lt] at hlo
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
          have : -(r : ℤ) * ((a[w].eval env).val : ℤ) + ((r : ℤ) * (wordVal env (vpop a) : ℤ) + cmulFermLoBias r w) =
              (r : ℤ) * ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) + (cmulFermLoBias r w + 0) := by ring
          rw [this]
      · simp only [if_neg hpop, listWordSum]
        have hr_ne1 : r ≠ 1 := fun h => hpop (Or.inl h)
        have hneg_lt : 2 ^ w + 1 - r < 2 ^ w := by omega
        have hlo := listWordSum_cmulFermLoAux env (2 ^ w + 1 - r) (notWord (vpop a)) w le_rfl
        rw [Nat.mod_eq_of_lt hneg_lt] at hlo
        have hnot : (wordVal env (notWord (vpop a)) : ℤ) ≡ -(wordVal env (vpop a) : ℤ) - 2
            [ZMOD (modVal .ferm w : ℤ)] := by
          have hnw := wordVal_notWord env (vpop a)
          rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
          exact ⟨-1, by zify at hnw; linarith⟩
        have hlo_mod : ((2 ^ w + 1 - r : ℕ) : ℤ) * (wordVal env (notWord (vpop a)) : ℤ) ≡
            ((2 ^ w + 1 - r : ℕ) : ℤ) * (-(wordVal env (vpop a) : ℤ) - 2) [ZMOD (modVal .ferm w : ℤ)] :=
          hnot.mul_left _
        have hlo2 : ((2 ^ w + 1 - r : ℕ) : ℤ) * (-(wordVal env (vpop a) : ℤ)) ≡
            (r : ℤ) * (wordVal env (vpop a) : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
          convert hneg_mod.mul_right (-(wordVal env (vpop a) : ℤ)) using 1; ring
        have hlo_all : listWordSum env (cmulFermLoAux (2 ^ w + 1 - r) (notWord (vpop a)) w le_rfl) ≡
            (r : ℤ) * (wordVal env (vpop a) : ℤ) + (cmulFermLoBias (2 ^ w + 1 - r) w - 2 * ((2 ^ w + 1 - r : ℕ) : ℤ))
              [ZMOD (modVal .ferm w : ℤ)] := by
          have h1 := hlo.trans (hlo_mod.add_right (cmulFermLoBias (2 ^ w + 1 - r) w))
          have h2 := hlo2.add_right (cmulFermLoBias (2 ^ w + 1 - r) w - 2 * ((2 ^ w + 1 - r : ℕ) : ℤ))
          exact h1.trans (by convert h2 using 1; ring)
        have hhi_val : (wordVal env (bitScaleWord w a[w] (2 ^ w + 1 - r)) : ℤ) =
            ((a[w].eval env).val : ℤ) * ((2 ^ w + 1 - r : ℕ) : ℤ) := by
          rw [wordVal_bitScaleWord, Nat.mod_eq_of_lt hneg_lt, Nat.cast_mul]
        have hhi_mod : ((a[w].eval env).val : ℤ) * ((2 ^ w + 1 - r : ℕ) : ℤ) ≡
            -(r : ℤ) * ((a[w].eval env).val : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
          convert hneg_mod.mul_left ((a[w].eval env).val : ℤ) using 1; ring
        rw [hhi_val]
        have hcomb := hhi_mod.add hlo_all
        refine (hcomb.trans ?_).trans (hca.add_right _)
        have : -(r : ℤ) * ((a[w].eval env).val : ℤ) +
            ((r : ℤ) * (wordVal env (vpop a) : ℤ) + (cmulFermLoBias (2 ^ w + 1 - r) w - 2 * ((2 ^ w + 1 - r : ℕ) : ℤ))) =
            (r : ℤ) * ((wordVal env (vpop a) : ℤ) - ((a[w].eval env).val : ℤ)) +
              (cmulFermLoBias (2 ^ w + 1 - r) w - 2 * ((2 ^ w + 1 - r : ℕ) : ℤ)) := by ring
        rw [this]

/-! ## 5. Row Evaluators: materialize a residue from rows + bias -/

def evalPow2Rows {w : ℕ} (rows : List (Word w)) (bias : ℤ) : Circuit K (Word w) := do
  let allRows := rows ++ biasPadRows .pow2 w rows.length bias
  let (s, c) ← wallaceMod .pow2 allRows
  let (sum, _) ← rippleAddCin s c (0 : Wire)
  return sum

def evalMersRows {w : ℕ} (rows : List (Word w)) (bias : ℤ) : Circuit K (Word w) := do
  let allRows := rows ++ biasPadRows .mers w rows.length bias
  let (s, c) ← wallaceMod .mers allRows
  cyclicMers s c

def evalFermRows {w : ℕ} (rows : List (Word w)) (bias : ℤ) : Circuit K (Word (w + 1)) := do
  let allRows := rows ++ biasPadRows .ferm w rows.length (bias - 1)
  let (s, c) ← wallaceMod .ferm allRows
  let (sum, cout) ← rippleAddCin s c (0 : Wire)
  return sum.push cout

def evalPow2RowsCost (w numRows : ℕ) (bias : ℤ) : Count :=
  let n := numRows + (biasPadRows .pow2 w numRows bias).length
  ⟨(n - 2) * w + w, (n - 2) * w + w⟩

def evalPow2RowsElab (w numRows : ℕ) (bias : ℤ) : ℕ :=
  let n := numRows + (biasPadRows .pow2 w numRows bias).length
  (n - 2) * w + w

theorem evalPow2Rows_cost {w : ℕ} (rows : List (Word w)) (bias : ℤ) :
    CostIs (evalPow2Rows rows bias) (evalPow2RowsCost w rows.length bias) :=
  costIs_eq
    (CostIs.bind (wallaceMod_cost .pow2 _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _)
    (by
      unfold evalPow2RowsCost; dsimp only []
      simp only [List.length_append]
      change (⟨(rows.length + (biasPadRows .pow2 w rows.length bias).length - 2) * w + (w + 0),
               (rows.length + (biasPadRows .pow2 w rows.length bias).length - 2) * w + (w + 0)⟩ : Count) = _
      simp)

theorem evalPow2Rows_elab {w : ℕ} (rows : List (Word w)) (bias : ℤ) :
    ElabSpec (evalPow2Rows rows bias) (evalPow2RowsElab w rows.length bias) :=
  ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .pow2 _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _)
    (by unfold evalPow2RowsElab; simp [List.length_append])

theorem evalPow2Rows_checked {aff : Prop} {w : ℕ} (rows : List (Word w)) (bias : ℤ)
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) :
    Checked aff (evalPow2Rows rows bias) (fun out => GF2Core.AffineW out) := by
  refine Checked.bind (wallaceMod_checked .pow2 (rows ++ biasPadRows .pow2 w rows.length bias) fun h x hx => ?_) fun r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows h x hx
    · exact affine_biasPadRows .pow2 w rows.length bias x hx
  · exact Checked.bind (rippleAddCin_checked r.1 r.2 (0 : Wire) (fun h => (hr h).1) (fun h => (hr h).2) (fun _ => affine_const 0)) fun q hq =>
      Checked.pure _ (fun h => (hq h).1)

theorem evalPow2Rows_safe {n w : ℕ} (rows : List (Word w)) (bias : ℤ)
    (hrows : ∀ x ∈ rows, ReadsW n x) :
    Safe n (evalPow2Rows rows bias) (fun m out => ReadsW m out) := by
  refine Safe.bind (wallaceMod_safe .pow2 (rows ++ biasPadRows .pow2 w rows.length bias) fun x hx => ?_) fun _ _ r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows x hx
    · exact reads_biasPadRows .pow2 n w rows.length bias x hx
  · exact Safe.bind (rippleAddCin_safe r.1 r.2 (0 : Wire) hr.1 hr.2 (Reads.const _ 0)) fun _ _ q hq =>
      Safe.pure _ fun _ hm i hi => (hq.1 i hi).mono hm

theorem evalPow2Rows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) :
    soundJudge env (evalPow2Rows rows bias) (fun out =>
      (wordVal env out : ℤ) ≡ listWordSum env rows - bias [ZMOD (modVal .pow2 w : ℤ)]) := by
  refine soundJudge.bind (wallaceMod_sound .pow2 env hw (rows ++ biasPadRows .pow2 w rows.length bias)) fun r hr => ?_
  refine soundJudge.bind (rippleAddCin_sound env r.1 r.2 (0 : Wire)) fun q hq => ?_
  refine soundJudge.pure _ ?_
  have hpad := biasPadRows_spec .pow2 env hw rows bias
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hpad
  have hsum : (wordVal env q.1 : ℤ) ≡ (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .pow2 w : ℤ) = (2 ^ w : ℤ) by simp [modVal]]
    refine ⟨((q.2.eval env).val : ℤ), ?_⟩
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    zify at hq; linarith
  have hcomb : (wordVal env q.1 : ℤ) ≡
      listWordSum env rows + (listWordSum env (biasPadRows .pow2 w rows.length bias) +
        (((rows.length + (biasPadRows .pow2 w rows.length bias).length - 2) * csaBias .pow2 : ℕ) : ℤ))
        [ZMOD (modVal .pow2 w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    exact hsum.trans (by convert hr using 1; ring)
  have h1 := hcomb.trans (hpad.add_left (listWordSum env rows))
  convert h1 using 1; ring

theorem evalPow2Rows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) :
    completeJudge env (evalPow2Rows rows bias) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ listWordSum env.toEnvironment rows - bias [ZMOD (modVal .pow2 w : ℤ)]) := by
  refine completeJudge.bind (wallaceMod_complete .pow2 env hw (rows ++ biasPadRows .pow2 w rows.length bias)) fun r hr => ?_
  refine completeJudge.bind (rippleAddCin_complete env r.1 r.2 (0 : Wire)) fun q hq => ?_
  refine completeJudge.pure _ ?_
  have hpad := biasPadRows_spec .pow2 env.toEnvironment hw rows bias
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hpad
  have hsum : (wordVal env.toEnvironment q.1 : ℤ) ≡
      (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .pow2 w : ℤ) = (2 ^ w : ℤ) by simp [modVal]]
    refine ⟨((q.2.eval env.toEnvironment).val : ℤ), ?_⟩
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    zify at hq; linarith
  have hcomb : (wordVal env.toEnvironment q.1 : ℤ) ≡
      listWordSum env.toEnvironment rows + (listWordSum env.toEnvironment (biasPadRows .pow2 w rows.length bias) +
        (((rows.length + (biasPadRows .pow2 w rows.length bias).length - 2) * csaBias .pow2 : ℕ) : ℤ))
        [ZMOD (modVal .pow2 w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    exact hsum.trans (by convert hr using 1; ring)
  have h1 := hcomb.trans (hpad.add_left (listWordSum env.toEnvironment rows))
  convert h1 using 1; ring

def evalMersRowsCost (w numRows : ℕ) (bias : ℤ) : Count :=
  let n := numRows + (biasPadRows .mers w numRows bias).length
  ⟨(n - 2) * w + w, (n - 2) * w + w⟩

def evalMersRowsElab (w numRows : ℕ) (bias : ℤ) : ℕ :=
  let n := numRows + (biasPadRows .mers w numRows bias).length
  (n - 2) * w + w

theorem evalMersRows_cost {w : ℕ} (rows : List (Word w)) (bias : ℤ) :
    CostIs (evalMersRows rows bias) (evalMersRowsCost w rows.length bias) :=
  costIs_eq
    (CostIs.bind (wallaceMod_cost .mers _) fun _ => cyclicMers_cost _ _)
    (by
      unfold evalMersRowsCost; dsimp only []
      simp only [List.length_append]
      rfl)

theorem evalMersRows_elab {w : ℕ} (rows : List (Word w)) (bias : ℤ) :
    ElabSpec (evalMersRows rows bias) (evalMersRowsElab w rows.length bias) :=
  ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .mers _) fun _ => cyclicMers_elab _ _)
    (by unfold evalMersRowsElab; simp [List.length_append])

theorem evalMersRows_checked {aff : Prop} {w : ℕ} (rows : List (Word w)) (bias : ℤ)
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) :
    Checked aff (evalMersRows rows bias) (fun out => GF2Core.AffineW out) := by
  refine Checked.bind (wallaceMod_checked .mers (rows ++ biasPadRows .mers w rows.length bias) fun h x hx => ?_) fun r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows h x hx
    · exact affine_biasPadRows .mers w rows.length bias x hx
  · exact cyclicMers_checked r.1 r.2 (fun h => (hr h).1) (fun h => (hr h).2)

theorem evalMersRows_safe {n w : ℕ} (rows : List (Word w)) (bias : ℤ)
    (hrows : ∀ x ∈ rows, ReadsW n x) :
    Safe n (evalMersRows rows bias) (fun m out => ReadsW m out) := by
  refine Safe.bind (wallaceMod_safe .mers (rows ++ biasPadRows .mers w rows.length bias) fun x hx => ?_) fun _ _ r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows x hx
    · exact reads_biasPadRows .mers n w rows.length bias x hx
  · exact cyclicMers_safe r.1 r.2 hr.1 hr.2

theorem evalMersRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) :
    soundJudge env (evalMersRows rows bias) (fun out =>
      (wordVal env out : ℤ) ≡ listWordSum env rows - bias [ZMOD (modVal .mers w : ℤ)]) := by
  refine soundJudge.bind (wallaceMod_sound .mers env hw (rows ++ biasPadRows .mers w rows.length bias)) fun r hr => ?_
  refine soundJudge.weaken (cyclicMers_sound env hw r.1 r.2) fun out hout => ?_
  have hpad := biasPadRows_spec .mers env hw rows bias
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hpad
  have hcomb : (wordVal env out : ℤ) ≡
      listWordSum env rows + (listWordSum env (biasPadRows .mers w rows.length bias) +
        (((rows.length + (biasPadRows .mers w rows.length bias).length - 2) * csaBias .mers : ℕ) : ℤ))
        [ZMOD (modVal .mers w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    exact hout.trans (by convert hr using 1; ring)
  have h1 := hcomb.trans (hpad.add_left (listWordSum env rows))
  convert h1 using 1; ring

theorem evalMersRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) :
    completeJudge env (evalMersRows rows bias) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ listWordSum env.toEnvironment rows - bias [ZMOD (modVal .mers w : ℤ)]) := by
  refine completeJudge.bind (wallaceMod_complete .mers env hw (rows ++ biasPadRows .mers w rows.length bias)) fun r hr => ?_
  refine completeJudge.weaken (cyclicMers_complete env hw r.1 r.2) fun out hout => ?_
  have hpad := biasPadRows_spec .mers env.toEnvironment hw rows bias
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hpad
  have hcomb : (wordVal env.toEnvironment out : ℤ) ≡
      listWordSum env.toEnvironment rows + (listWordSum env.toEnvironment (biasPadRows .mers w rows.length bias) +
        (((rows.length + (biasPadRows .mers w rows.length bias).length - 2) * csaBias .mers : ℕ) : ℤ))
        [ZMOD (modVal .mers w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    exact hout.trans (by convert hr using 1; ring)
  have h1 := hcomb.trans (hpad.add_left (listWordSum env.toEnvironment rows))
  convert h1 using 1; ring

def evalFermRowsCost (w numRows : ℕ) (bias : ℤ) : Count :=
  let n := numRows + (biasPadRows .ferm w numRows (bias - 1)).length
  ⟨(n - 2) * w + w, (n - 2) * w + w⟩

def evalFermRowsElab (w numRows : ℕ) (bias : ℤ) : ℕ :=
  let n := numRows + (biasPadRows .ferm w numRows (bias - 1)).length
  (n - 2) * w + w

theorem evalFermRows_cost {w : ℕ} (rows : List (Word w)) (bias : ℤ) :
    CostIs (evalFermRows rows bias) (evalFermRowsCost w rows.length bias) :=
  costIs_eq
    (CostIs.bind (wallaceMod_cost .ferm _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _)
    (by
      unfold evalFermRowsCost; dsimp only []
      simp only [List.length_append]
      change (⟨(rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * w + (w + 0),
               (rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * w + (w + 0)⟩ : Count) = _
      simp)

theorem evalFermRows_elab {w : ℕ} (rows : List (Word w)) (bias : ℤ) :
    ElabSpec (evalFermRows rows bias) (evalFermRowsElab w rows.length bias) :=
  ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .ferm _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _)
    (by unfold evalFermRowsElab; simp [List.length_append])

theorem evalFermRows_checked {aff : Prop} {w : ℕ} (rows : List (Word w)) (bias : ℤ)
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) :
    Checked aff (evalFermRows rows bias) (fun out => GF2Core.AffineW out) := by
  refine Checked.bind (wallaceMod_checked .ferm (rows ++ biasPadRows .ferm w rows.length (bias - 1)) fun h x hx => ?_) fun r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows h x hx
    · exact affine_biasPadRows .ferm w rows.length (bias - 1) x hx
  · refine Checked.bind (rippleAddCin_checked r.1 r.2 (0 : Wire) (fun h => (hr h).1) (fun h => (hr h).2) (fun _ => affine_const 0)) fun q hq => Checked.pure _ fun h => ?_
    intro i hi
    by_cases hlt : i < w
    · simpa [Vector.getElem_push_lt hlt] using (hq h).1 i hlt
    · have heq : i = w := by omega
      subst heq; simpa [Vector.getElem_push_eq] using (hq h).2

theorem evalFermRows_safe {n w : ℕ} (rows : List (Word w)) (bias : ℤ)
    (hrows : ∀ x ∈ rows, ReadsW n x) :
    Safe n (evalFermRows rows bias) (fun m out => ReadsW m out) := by
  refine Safe.bind (wallaceMod_safe .ferm (rows ++ biasPadRows .ferm w rows.length (bias - 1)) fun x hx => ?_) fun _ _ r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows x hx
    · exact reads_biasPadRows .ferm n w rows.length (bias - 1) x hx
  · refine Safe.bind (rippleAddCin_safe r.1 r.2 (0 : Wire) hr.1 hr.2 (Reads.const _ 0)) fun _ _ q hq => Safe.pure _ fun _ hm => ?_
    intro i hi
    by_cases hlt : i < w
    · simpa [Vector.getElem_push_lt hlt] using (hq.1 i hlt).mono hm
    · have heq : i = w := by omega
      subst heq; simpa [Vector.getElem_push_eq] using hq.2.mono hm

theorem evalFermRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) :
    soundJudge env (evalFermRows rows bias) (fun out =>
      (wordVal env out : ℤ) ≡ listWordSum env rows - bias [ZMOD (modVal .ferm w : ℤ)]) := by
  refine soundJudge.bind (wallaceMod_sound .ferm env hw (rows ++ biasPadRows .ferm w rows.length (bias - 1))) fun r hr => ?_
  refine soundJudge.bind (rippleAddCin_sound env r.1 r.2 (0 : Wire)) fun q hq => ?_
  refine soundJudge.pure _ ?_
  have hpad := biasPadRows_spec .ferm env hw rows (bias - 1)
  simp only [↓reduceIte] at hpad
  have hsum : (wordVal env (q.1.push q.2) : ℤ) = (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) := by
    rw [wordVal_push]
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    exact_mod_cast hq.symm
  rw [hsum]
  have hcomb : (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
      listWordSum env rows + (listWordSum env (biasPadRows .ferm w rows.length (bias - 1)) +
        (((rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ))
        [ZMOD (modVal .ferm w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    convert hr using 1; ring
  have hpad' : listWordSum env (biasPadRows .ferm w rows.length (bias - 1)) +
      (((rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ) ≡
      -bias [ZMOD (modVal .ferm w : ℤ)] := by
    have h1 := hpad.add_right (-1)
    convert h1 using 1 <;> ring
  have h1 := hcomb.trans (hpad'.add_left (listWordSum env rows))
  convert h1 using 1; ring

theorem evalFermRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (rows : List (Word w)) (bias : ℤ) :
    completeJudge env (evalFermRows rows bias) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ listWordSum env.toEnvironment rows - bias [ZMOD (modVal .ferm w : ℤ)]) := by
  refine completeJudge.bind (wallaceMod_complete .ferm env hw (rows ++ biasPadRows .ferm w rows.length (bias - 1))) fun r hr => ?_
  refine completeJudge.bind (rippleAddCin_complete env r.1 r.2 (0 : Wire)) fun q hq => ?_
  refine completeJudge.pure _ ?_
  have hpad := biasPadRows_spec .ferm env.toEnvironment hw rows (bias - 1)
  simp only [↓reduceIte] at hpad
  have hsum : (wordVal env.toEnvironment (q.1.push q.2) : ℤ) =
      (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) := by
    rw [wordVal_push]
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    exact_mod_cast hq.symm
  rw [hsum]
  have hcomb : (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) ≡
      listWordSum env.toEnvironment rows + (listWordSum env.toEnvironment (biasPadRows .ferm w rows.length (bias - 1)) +
        (((rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ))
        [ZMOD (modVal .ferm w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    convert hr using 1; ring
  have hpad' : listWordSum env.toEnvironment (biasPadRows .ferm w rows.length (bias - 1)) +
      (((rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ) ≡
      -bias [ZMOD (modVal .ferm w : ℤ)] := by
    have h1 := hpad.add_right (-1)
    convert h1 using 1 <;> ring
  have h1 := hcomb.trans (hpad'.add_left (listWordSum env.toEnvironment rows))
  convert h1 using 1; ring


/-- Evaluate Fermat rows with a free carry-in bit `cin` injected into `rippleAddCin` at bit 0,
    eliminating a full `w`-bit `bit0Word w cin` row from the Wallace tree. -/
def evalFermRowsCin {w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ) : Circuit K (Word (w + 1)) := do
  let allRows := rows ++ biasPadRows .ferm w rows.length (bias - 1)
  let (s, c) ← wallaceMod .ferm allRows
  let (sum, cout) ← rippleAddCin s c cin
  return sum.push cout

theorem evalFermRowsCin_cost {w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ) :
    CostIs (evalFermRowsCin cin rows bias) (evalFermRowsCost w rows.length bias) :=
  costIs_eq
    (CostIs.bind (wallaceMod_cost .ferm _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _)
    (by
      unfold evalFermRowsCost; dsimp only []
      simp only [List.length_append]
      change (⟨(rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * w + (w + 0),
               (rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * w + (w + 0)⟩ : Count) = _
      simp)

theorem evalFermRowsCin_elab {w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ) :
    ElabSpec (evalFermRowsCin cin rows bias) (evalFermRowsElab w rows.length bias) :=
  ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .ferm _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _)
    (by unfold evalFermRowsElab; simp [List.length_append])

theorem evalFermRowsCin_checked {aff : Prop} {w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ)
    (hcin : aff → Affine cin)
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) :
    Checked aff (evalFermRowsCin cin rows bias) (fun out => GF2Core.AffineW out) := by
  refine Checked.bind (wallaceMod_checked .ferm (rows ++ biasPadRows .ferm w rows.length (bias - 1)) fun h x hx => ?_) fun r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows h x hx
    · exact affine_biasPadRows .ferm w rows.length (bias - 1) x hx
  · refine Checked.bind (rippleAddCin_checked r.1 r.2 cin (fun h => (hr h).1) (fun h => (hr h).2) hcin) fun q hq => Checked.pure _ fun h => ?_
    intro i hi
    by_cases hlt : i < w
    · simpa [Vector.getElem_push_lt hlt] using (hq h).1 i hlt
    · have heq : i = w := by omega
      subst heq; simpa [Vector.getElem_push_eq] using (hq h).2

theorem evalFermRowsCin_safe {n w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ)
    (hcin : Reads n cin)
    (hrows : ∀ x ∈ rows, ReadsW n x) :
    Safe n (evalFermRowsCin cin rows bias) (fun m out => ReadsW m out) := by
  refine Safe.bind (wallaceMod_safe .ferm (rows ++ biasPadRows .ferm w rows.length (bias - 1)) fun x hx => ?_) fun _ hm1 r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows x hx
    · exact reads_biasPadRows .ferm n w rows.length (bias - 1) x hx
  · refine Safe.bind (rippleAddCin_safe r.1 r.2 cin hr.1 hr.2 (hcin.mono hm1)) fun _ _ q hq => Safe.pure _ fun _ hm => ?_
    intro i hi
    by_cases hlt : i < w
    · simpa [Vector.getElem_push_lt hlt] using (hq.1 i hlt).mono hm
    · have heq : i = w := by omega
      subst heq; simpa [Vector.getElem_push_eq] using hq.2.mono hm

theorem evalFermRowsCin_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (cin : Wire) (rows : List (Word w)) (bias : ℤ) :
    soundJudge env (evalFermRowsCin cin rows bias) (fun out =>
      (wordVal env out : ℤ) ≡ listWordSum env rows + ((cin.eval env).val : ℤ) - bias [ZMOD (modVal .ferm w : ℤ)]) := by
  refine soundJudge.bind (wallaceMod_sound .ferm env hw (rows ++ biasPadRows .ferm w rows.length (bias - 1))) fun r hr => ?_
  refine soundJudge.bind (rippleAddCin_sound env r.1 r.2 cin) fun q hq => ?_
  refine soundJudge.pure _ ?_
  have hpad := biasPadRows_spec .ferm env hw rows (bias - 1)
  simp only [↓reduceIte] at hpad
  have hsum : (wordVal env (q.1.push q.2) : ℤ) = (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) + ((cin.eval env).val : ℤ) := by
    rw [wordVal_push]
    exact_mod_cast hq.symm
  rw [hsum]
  have hcomb : (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) ≡
      listWordSum env rows + (listWordSum env (biasPadRows .ferm w rows.length (bias - 1)) +
        (((rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ))
        [ZMOD (modVal .ferm w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    convert hr using 1; ring
  have hpad' : listWordSum env (biasPadRows .ferm w rows.length (bias - 1)) +
      (((rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ) ≡
      -bias [ZMOD (modVal .ferm w : ℤ)] := by
    have h1 := hpad.add_right (-1)
    convert h1 using 1 <;> ring
  have h1 := (hcomb.trans (hpad'.add_left (listWordSum env rows))).add_right ((cin.eval env).val : ℤ)
  convert h1 using 1; ring

theorem evalFermRowsCin_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (cin : Wire) (rows : List (Word w)) (bias : ℤ) :
    completeJudge env (evalFermRowsCin cin rows bias) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ listWordSum env.toEnvironment rows + ((cin.eval env.toEnvironment).val : ℤ) - bias [ZMOD (modVal .ferm w : ℤ)]) := by
  refine completeJudge.bind (wallaceMod_complete .ferm env hw (rows ++ biasPadRows .ferm w rows.length (bias - 1))) fun r hr => ?_
  refine completeJudge.bind (rippleAddCin_complete env r.1 r.2 cin) fun q hq => ?_
  refine completeJudge.pure _ ?_
  have hpad := biasPadRows_spec .ferm env.toEnvironment hw rows (bias - 1)
  simp only [↓reduceIte] at hpad
  have hsum : (wordVal env.toEnvironment (q.1.push q.2) : ℤ) =
      (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) + ((cin.eval env.toEnvironment).val : ℤ) := by
    rw [wordVal_push]
    exact_mod_cast hq.symm
  rw [hsum]
  have hcomb : (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) ≡
      listWordSum env.toEnvironment rows + (listWordSum env.toEnvironment (biasPadRows .ferm w rows.length (bias - 1)) +
        (((rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ))
        [ZMOD (modVal .ferm w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    convert hr using 1; ring
  have hpad' : listWordSum env.toEnvironment (biasPadRows .ferm w rows.length (bias - 1)) +
      (((rows.length + (biasPadRows .ferm w rows.length (bias - 1)).length - 2) * csaBias .ferm : ℕ) : ℤ) ≡
      -bias [ZMOD (modVal .ferm w : ℤ)] := by
    have h1 := hpad.add_right (-1)
    convert h1 using 1 <;> ring
  have h1 := (hcomb.trans (hpad'.add_left (listWordSum env.toEnvironment rows))).add_right ((cin.eval env.toEnvironment).val : ℤ)
  convert h1 using 1; ring



/-- Evaluate power-of-2 rows with a free carry-in bit `cin` injected into `rippleAddCin` at bit 0,
    eliminating a constant `1` pad row when `bias = -1`. -/
def evalPow2RowsCin {w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ) : Circuit K (Word w) := do
  let allRows := rows ++ biasPadRows .pow2 w rows.length bias
  let (s, c) ← wallaceMod .pow2 allRows
  let (sum, _) ← rippleAddCin s c cin
  return sum

theorem evalPow2RowsCin_cost {w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ) :
    CostIs (evalPow2RowsCin cin rows bias) (evalPow2RowsCost w rows.length bias) :=
  costIs_eq
    (CostIs.bind (wallaceMod_cost .pow2 _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _)
    (by
      unfold evalPow2RowsCost; dsimp only []
      simp only [List.length_append]
      change (⟨(rows.length + (biasPadRows .pow2 w rows.length bias).length - 2) * w + (w + 0),
               (rows.length + (biasPadRows .pow2 w rows.length bias).length - 2) * w + (w + 0)⟩ : Count) = _
      simp)

theorem evalPow2RowsCin_elab {w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ) :
    ElabSpec (evalPow2RowsCin cin rows bias) (evalPow2RowsElab w rows.length bias) :=
  ElabSpec.eq
    (ElabSpec.bind (wallaceMod_elab .pow2 _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _)
    (by unfold evalPow2RowsElab; simp [List.length_append])

theorem evalPow2RowsCin_checked {aff : Prop} {w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ)
    (hcin : aff → Affine cin)
    (hrows : aff → ∀ x ∈ rows, GF2Core.AffineW x) :
    Checked aff (evalPow2RowsCin cin rows bias) (fun out => GF2Core.AffineW out) := by
  refine Checked.bind (wallaceMod_checked .pow2 (rows ++ biasPadRows .pow2 w rows.length bias) fun h x hx => ?_) fun r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows h x hx
    · exact affine_biasPadRows .pow2 w rows.length bias x hx
  · exact Checked.bind (rippleAddCin_checked r.1 r.2 cin (fun h => (hr h).1) (fun h => (hr h).2) hcin) fun q hq =>
      Checked.pure _ fun h i hi => (hq h).1 i hi

theorem evalPow2RowsCin_safe {n w : ℕ} (cin : Wire) (rows : List (Word w)) (bias : ℤ)
    (hcin : Reads n cin)
    (hrows : ∀ x ∈ rows, ReadsW n x) :
    Safe n (evalPow2RowsCin cin rows bias) (fun m out => ReadsW m out) := by
  refine Safe.bind (wallaceMod_safe .pow2 (rows ++ biasPadRows .pow2 w rows.length bias) fun x hx => ?_) fun _ hm1 r hr => ?_
  · simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact hrows x hx
    · exact reads_biasPadRows .pow2 n w rows.length bias x hx
  · exact Safe.bind (rippleAddCin_safe r.1 r.2 cin hr.1 hr.2 (hcin.mono hm1)) fun _ _ q hq =>
      Safe.pure _ fun _ hm i hi => (hq.1 i hi).mono hm

theorem evalPow2RowsCin_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (cin : Wire) (rows : List (Word w)) (bias : ℤ) :
    soundJudge env (evalPow2RowsCin cin rows bias) (fun out =>
      (wordVal env out : ℤ) ≡ listWordSum env rows + ((cin.eval env).val : ℤ) - bias [ZMOD (modVal .pow2 w : ℤ)]) := by
  refine soundJudge.bind (wallaceMod_sound .pow2 env hw (rows ++ biasPadRows .pow2 w rows.length bias)) fun r hr => ?_
  refine soundJudge.bind (rippleAddCin_sound env r.1 r.2 cin) fun q hq => ?_
  refine soundJudge.pure _ ?_
  have hpad := biasPadRows_spec .pow2 env hw rows bias
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hpad
  have hsum : (wordVal env q.1 : ℤ) ≡ (wordVal env r.1 : ℤ) + (wordVal env r.2 : ℤ) + ((cin.eval env).val : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .pow2 w : ℤ) = (2 ^ w : ℤ) by simp [modVal]]
    refine ⟨((q.2.eval env).val : ℤ), ?_⟩
    zify at hq; linarith
  have hcomb : (wordVal env q.1 : ℤ) ≡
      listWordSum env rows + (listWordSum env (biasPadRows .pow2 w rows.length bias) +
        (((rows.length + (biasPadRows .pow2 w rows.length bias).length - 2) * csaBias .pow2 : ℕ) : ℤ)) +
      ((cin.eval env).val : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    exact hsum.trans (by convert hr.add_right ((cin.eval env).val : ℤ) using 1; ring)
  have h1 := hcomb.trans ((hpad.add_left (listWordSum env rows)).add_right ((cin.eval env).val : ℤ))
  convert h1 using 1; ring

theorem evalPow2RowsCin_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (cin : Wire) (rows : List (Word w)) (bias : ℤ) :
    completeJudge env (evalPow2RowsCin cin rows bias) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ listWordSum env.toEnvironment rows + ((cin.eval env.toEnvironment).val : ℤ) - bias [ZMOD (modVal .pow2 w : ℤ)]) := by
  refine completeJudge.bind (wallaceMod_complete .pow2 env hw (rows ++ biasPadRows .pow2 w rows.length bias)) fun r hr => ?_
  refine completeJudge.bind (rippleAddCin_complete env r.1 r.2 cin) fun q hq => ?_
  refine completeJudge.pure _ ?_
  have hpad := biasPadRows_spec .pow2 env.toEnvironment hw rows bias
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at hpad
  have hsum : (wordVal env.toEnvironment q.1 : ℤ) ≡
      (wordVal env.toEnvironment r.1 : ℤ) + (wordVal env.toEnvironment r.2 : ℤ) + ((cin.eval env.toEnvironment).val : ℤ)
      [ZMOD (modVal .pow2 w : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .pow2 w : ℤ) = (2 ^ w : ℤ) by simp [modVal]]
    refine ⟨((q.2.eval env.toEnvironment).val : ℤ), ?_⟩
    zify at hq; linarith
  have hcomb : (wordVal env.toEnvironment q.1 : ℤ) ≡
      listWordSum env.toEnvironment rows + (listWordSum env.toEnvironment (biasPadRows .pow2 w rows.length bias) +
        (((rows.length + (biasPadRows .pow2 w rows.length bias).length - 2) * csaBias .pow2 : ℕ) : ℤ)) +
      ((cin.eval env.toEnvironment).val : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
    simp only [listWordSum_append, List.length_append] at hr
    exact hsum.trans (by convert hr.add_right ((cin.eval env.toEnvironment).val : ℤ) using 1; ring)
  have h1 := hcomb.trans ((hpad.add_left (listWordSum env.toEnvironment rows)).add_right ((cin.eval env.toEnvironment).val : ℤ))
  convert h1 using 1; ring



/-- `sqrFermRows` without the `bit0Word w a[w]` row, for use with `evalFermRowsCin a[w]`. -/
def sqrFermRowsNoBit0 {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) : Circuit K (List (Word w)) := do
  let lo := vpop a
  let hi := a[w]
  let off ← sqrOffPackAux true hw lo (w / 2) le_rfl
  let cross ← andBitWord hi lo
  if w % 2 = 1 then
    return diagFermOdd lo :: notWord (negRotl1 cross) :: off
  else
    return diagPow2 lo :: notWord (diagHiWord lo) :: notWord (negRotl1 cross) :: off

def sqrFermRowCountNoBit0 (w : ℕ) : ℕ :=
  w / 2 + if w % 2 = 1 then 2 else 3

theorem sqrFermRowsNoBit0_cost {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) :
    CostIs (sqrFermRowsNoBit0 hw a) ⟨sqrOffAnds w (w - 1) + w, sqrOffAnds w (w - 1) + w⟩ :=
  costIs_eq
    (CostIs.bind (sqrOffPackAux_cost true hw (vpop a) (w / 2) le_rfl) fun _ =>
     CostIs.bind (andBitWord_cost a[w] (vpop a)) fun _ => by split_ifs <;> exact CostIs.pure _)
    (by
      rw [sqrOffPackAnds_eq w hw]
      change (⟨sqrOffAnds w (w - 1) + (w + 0), sqrOffAnds w (w - 1) + (w + 0)⟩ : Count) = _; simp)

theorem sqrFermRowsNoBit0_elab {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) :
    ElabSpec (sqrFermRowsNoBit0 hw a) (sqrOffAnds w (w - 1) + w) :=
  ElabSpec.eq
    (ElabSpec.bind (sqrOffPackAux_elab true hw (vpop a) (w / 2) le_rfl) fun _ =>
     ElabSpec.bind (andBitWord_elab a[w] (vpop a)) fun _ => by split_ifs <;> exact ElabSpec.pure _)
    (by rw [sqrOffPackAnds_eq w hw]; omega)

theorem sqrFermRowsNoBit0_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) (ha : aff → GF2Core.AffineW a) :
    Checked aff (sqrFermRowsNoBit0 hw a) (fun rs => rs.length = sqrFermRowCountNoBit0 w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (sqrOffPackAux_checked true hw (vpop a)
    (fun h i hi => by simpa [vpop] using ha h i (by omega)) (w / 2) le_rfl) fun _ hoff =>
  Checked.bind (andBitWord_checked a[w] (fun h => ha h w (by omega)) (vpop a)
    (fun h i hi => by simpa [vpop] using ha h i (by omega))) fun _ hcr => by
    split_ifs with hodd
    · exact Checked.pure _ fun h => ⟨by simp [sqrFermRowCountNoBit0, hodd, (hoff h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact affine_diagFermOdd fun i hi => by simpa [vpop] using ha h i (by omega)
        · exact affine_notWord (affine_negRotl1 (hcr h))
        · exact (hoff h).2 x hx⟩
    · exact Checked.pure _ fun h => ⟨by simp [sqrFermRowCountNoBit0, hodd, (hoff h).1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact affine_diagPow2 fun i hi => by simpa [vpop] using ha h i (by omega)
        · exact affine_notWord (affine_diagHiWord fun i hi => by simpa [vpop] using ha h i (by omega))
        · exact affine_notWord (affine_negRotl1 (hcr h))
        · exact (hoff h).2 x hx⟩

theorem sqrFermRowsNoBit0_safe {w n : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) (ha : ReadsW n a) :
    Safe n (sqrFermRowsNoBit0 hw a) (fun m rs => rs.length = sqrFermRowCountNoBit0 w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (sqrOffPackAux_safe true hw (vpop a)
    (fun i hi => by simpa [vpop] using ha i (by omega)) (w / 2) le_rfl) fun _ hk1 _ hoff =>
  Safe.bind (andBitWord_safe a[w] ((ha w (by omega)).mono hk1) (vpop a)
    (fun i hi => by simpa [vpop] using (ha i (by omega)).mono hk1)) fun _ hk2 _ hcr => by
    split_ifs with hodd
    · exact Safe.pure _ fun _ hn => ⟨by simp [sqrFermRowCountNoBit0, hodd, hoff.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact (reads_diagFermOdd fun i hi => by simpa [vpop] using ha i (by omega)).mono ((hk1.trans hk2).trans hn)
        · exact (reads_notWord (reads_negRotl1 hcr)).mono hn
        · exact (hoff.2 x hx).mono (hk2.trans hn)⟩
    · exact Safe.pure _ fun _ hn => ⟨by simp [sqrFermRowCountNoBit0, hodd, hoff.1], fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact (reads_diagPow2 fun i hi => by simpa [vpop] using ha i (by omega)).mono ((hk1.trans hk2).trans hn)
        · exact (reads_notWord (reads_diagHiWord fun i hi => by simpa [vpop] using ha i (by omega))).mono ((hk1.trans hk2).trans hn)
        · exact (reads_notWord (reads_negRotl1 hcr)).mono hn
        · exact (hoff.2 x hx).mono (hk2.trans hn)⟩

theorem sqrFermRowsNoBit0_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) :
    soundJudge env (sqrFermRowsNoBit0 hw a) (fun rs =>
      rs.length = sqrFermRowCountNoBit0 w ∧
      listWordSum env rs + ((a[w].eval env).val : ℤ) ≡
        (wordVal env a : ℤ) * (wordVal env a : ℤ) + sqrFermBias w [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (sqrOffPackAux_sound true env hw (vpop a) (w / 2) le_rfl) fun off ⟨hlen, hoff⟩ =>
  soundJudge.bind (andBitWord_sound env a[w] (vpop a)) fun cross hcr => by
    have hcomb := sqrFerm_combine env hw a hoff hcr
    split_ifs with hodd
    · simp only [if_pos hodd] at hcomb
      refine soundJudge.pure _ ⟨by simp [sqrFermRowCountNoBit0, hodd, hlen], ?_⟩
      have hbw := wordVal_bit0Word env hw a[w]
      have heq : listWordSum env (diagFermOdd (vpop a) :: notWord (negRotl1 cross) :: off) + ((a[w].eval env).val : ℤ) =
          listWordSum env (diagFermOdd (vpop a) :: notWord (negRotl1 cross) :: bit0Word w a[w] :: off) := by
        simp only [listWordSum, hbw]; ring
      rwa [heq]
    · simp only [if_neg hodd] at hcomb
      refine soundJudge.pure _ ⟨by simp [sqrFermRowCountNoBit0, hodd, hlen], ?_⟩
      have hbw := wordVal_bit0Word env hw a[w]
      have heq : listWordSum env (diagPow2 (vpop a) :: notWord (diagHiWord (vpop a)) :: notWord (negRotl1 cross) :: off) + ((a[w].eval env).val : ℤ) =
          listWordSum env (diagPow2 (vpop a) :: notWord (diagHiWord (vpop a)) :: notWord (negRotl1 cross) :: bit0Word w a[w] :: off) := by
        simp only [listWordSum, hbw]; ring
      rwa [heq]

theorem sqrFermRowsNoBit0_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) :
    completeJudge env (sqrFermRowsNoBit0 hw a) (fun rs =>
      rs.length = sqrFermRowCountNoBit0 w ∧
      listWordSum env.toEnvironment rs + ((a[w].eval env.toEnvironment).val : ℤ) ≡
        (wordVal env.toEnvironment a : ℤ) * (wordVal env.toEnvironment a : ℤ) + sqrFermBias w [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (sqrOffPackAux_complete true env hw (vpop a) (w / 2) le_rfl) fun off ⟨hlen, hoff⟩ =>
  completeJudge.bind (andBitWord_complete env a[w] (vpop a)) fun cross hcr => by
    have hcomb := sqrFerm_combine env.toEnvironment hw a hoff hcr
    split_ifs with hodd
    · simp only [if_pos hodd] at hcomb
      refine completeJudge.pure _ ⟨by simp [sqrFermRowCountNoBit0, hodd, hlen], ?_⟩
      have hbw := wordVal_bit0Word env.toEnvironment hw a[w]
      have heq : listWordSum env.toEnvironment (diagFermOdd (vpop a) :: notWord (negRotl1 cross) :: off) + ((a[w].eval env.toEnvironment).val : ℤ) =
          listWordSum env.toEnvironment (diagFermOdd (vpop a) :: notWord (negRotl1 cross) :: bit0Word w a[w] :: off) := by
        simp only [listWordSum, hbw]; ring
      rwa [heq]
    · simp only [if_neg hodd] at hcomb
      refine completeJudge.pure _ ⟨by simp [sqrFermRowCountNoBit0, hodd, hlen], ?_⟩
      have hbw := wordVal_bit0Word env.toEnvironment hw a[w]
      have heq : listWordSum env.toEnvironment (diagPow2 (vpop a) :: notWord (diagHiWord (vpop a)) :: notWord (negRotl1 cross) :: off) + ((a[w].eval env.toEnvironment).val : ℤ) =
          listWordSum env.toEnvironment (diagPow2 (vpop a) :: notWord (diagHiWord (vpop a)) :: notWord (negRotl1 cross) :: bit0Word w a[w] :: off) := by
        simp only [listWordSum, hbw]; ring
      rwa [heq]

end Solution.BabyJubJubScalarMulGF2.GF2RnsMul

end

section

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul

namespace Pad

private theorem tap_join {N : ℕ} (x : Word N) (t d : ℕ) :
    sliceWord 0 t x ++ sliceWord t d x = sliceWord 0 (t+d) x := by
  ext i hi
  by_cases hl : i < t
  · rw [Vector.getElem_append_left hl]
    simp [sliceWord]
  · rw [Vector.getElem_append_right (by omega) (by omega)]
    simp [sliceWord, Nat.add_sub_of_le (show t ≤ i by omega)]

private theorem tap_extend (env : Environment K) {N m : ℕ} (x : Word N) (hm : N ≤ m) :
    wordVal env (sliceWord 0 m x) = wordVal env x := by
  rw [wordVal_eq_sum, wordVal_eq_sum]
  symm
  refine Finset.sum_congr rfl (g := fun i => (((sliceWord 0 m x)[i]?.getD 0).eval env).val * 2 ^ i) ?_
    |>.trans (Finset.sum_subset (Finset.range_mono hm) ?_)
  · intro i hi
    have h := Finset.mem_range.mp hi
    have hi' : i < m := by omega
    simp [sliceWord, h, hi']
  · intro i hi hn
    have h := Finset.mem_range.mp hi
    have hi' : ¬i < N := by simpa using hn
    simp [sliceWord, h, hi', Expression.eval]

private theorem tap_aff_append {a b : ℕ} {u : Word a} {v : Word b}
    (hu : GF2Core.AffineW u) (hv : GF2Core.AffineW v) : GF2Core.AffineW (u ++ v) := by
  intro i hi
  by_cases h : i < a
  · rw [Vector.getElem_append_left h]; exact hu i h
  · rw [Vector.getElem_append_right (by omega) (by omega)]; exact hv _ (by omega)

private theorem tap_read_append {k a b : ℕ} {u : Word a} {v : Word b}
    (hu : ReadsW k u) (hv : ReadsW k v) : ReadsW k (u ++ v) := by
  intro i hi
  by_cases h : i < a
  · rw [Vector.getElem_append_left h]; exact hu i h
  · rw [Vector.getElem_append_right (by omega) (by omega)]; exact hv _ (by omega)

/- Put the high digits of a public offset above the real input. When the
   low digits overlap, their outgoing carry selects between two constants.
   Both branches of that last select are free over the binary field. -/
def high (t : ℕ) := (t+1).log2 + 1

def choose (t : ℕ) (b : Wire) : Word (high t) :=
  Vector.ofFn fun i : Fin (high t) =>
    (bitScaleWord (high t) (1+b) t)[i.val] + (bitScaleWord (high t) b (t+1))[i.val]

private theorem affine_choose (t : ℕ) {b : Wire} (hb : Affine b) :
    GF2Core.AffineW (choose t b) := by
  intro i hi
  simp only [choose, Vector.getElem_ofFn]
  exact affine_add (affine_bitScaleWord _ (affine_add (affine_const 1) hb) _ i hi)
    (affine_bitScaleWord _ hb _ i hi)

private theorem reads_choose (t : ℕ) {m : ℕ} {b : Wire} (hb : Reads m b) :
    ReadsW m (choose t b) := by
  intro i hi
  simp only [choose, Vector.getElem_ofFn]
  exact (reads_bitScaleWord _ ((Reads.const m 1).add hb) _ i hi).add (reads_bitScaleWord _ hb _ i hi)

private theorem bit_eval (e : Environment K) (d : Bool) (a : Wire) :
    Expression.eval e (if d then a else 0) = if d then a.eval e else 0 := by
  cases d <;> simp [Expression.eval]

private theorem choose_val (e : Environment K) (t : ℕ) (b : Wire) :
    wordVal e (choose t b) = t + (b.eval e).val := by
  have ht : t+1 < 2^high t := Nat.lt_log2_self
  have h : wordVal e (choose t b) = wordVal e (bitScaleWord (high t) 1 (t + (b.eval e).val)) := by
    apply congrArg toNat
    ext i hi
    simp only [choose, bitScaleWord, Vector.getElem_ofFn]
    rcases f2_cases (b.eval e) with hb | hb <;>
      simp [bit_eval, Expression.eval, hb, show (1 : K).val = 1 from rfl,
        show (1 : K) + 1 = 0 by decide]
  have hl : t + (b.eval e).val < 2^high t := by have := f2_val_lt (b.eval e); omega
  rw [h, wordVal_bitScaleWord, Nat.mod_eq_of_lt hl]
  exact one_mul _

def size (N k c : ℕ) := k+(N-k)+high (c / 2^(N-k))

/-- Add a constant word with zero carry-in, omitting the affine first
    full-adder constraint: bit zero's carry is a constant or the input bit. -/
def addConst : {n : ℕ} → Word n → (v : ℕ) → Circuit K (Word n × Wire)
  | 0, _, _ => pure (#v[], (0 : Wire))
  | 1, a, v => pure (#v[a[0] + constBit (v.testBit 0)],
      (if v.testBit 0 then a[0] else (0 : Wire)))
  | n + 2, a, v => do
    let (lo, c) ← addConst (vpop a) v
    let (hi, cout) ← fullAdder a[n + 1] (constBit (v.testBit (n + 1))) c
    return (lo.push hi, cout)

theorem addConst_cost : ∀ {n : ℕ} (a : Word n) (v : ℕ),
    CostIs (addConst a v) ⟨n - 1, n - 1⟩
  | 0, _, _ => CostIs.pure _
  | 1, _, _ => CostIs.pure _
  | n + 2, a, v =>
    costIs_eq
      (CostIs.bind (addConst_cost (vpop a) v) fun r =>
       CostIs.bind (fullAdder_cost a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun _ =>
         CostIs.pure _)
      (by
        change (⟨n + 1 - 1, n + 1 - 1⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) =
          ⟨n + 2 - 1, n + 2 - 1⟩
        congr 1 <;> omega)

theorem addConst_elab : ∀ {n : ℕ} (a : Word n) (v : ℕ), ElabSpec (addConst a v) (n - 1)
  | 0, _, _ => ElabSpec.pure _
  | 1, _, _ => ElabSpec.pure _
  | n + 2, a, v =>
    ElabSpec.eq
      (ElabSpec.bind (addConst_elab (vpop a) v) fun r =>
       ElabSpec.bind (fullAdder_elab a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun _ =>
         ElabSpec.pure _)
      (by omega)

private theorem affine_constBit (b : Bool) : Affine (constBit b) := by
  cases b <;> exact affine_const _

private theorem reads_constBit (k : ℕ) (b : Bool) : Reads k (constBit b) := by
  cases b <;> exact Reads.const _ _

private theorem constBit_eq (b : Bool) : constBit b = if b then (1 : Wire) else 0 := rfl

theorem addConst_checked {aff : Prop} :
    ∀ {n : ℕ} (a : Word n) (v : ℕ), (aff → GF2Core.AffineW a) →
      Checked aff (addConst a v) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2)
  | 0, _, _, _ => Checked.pure _ fun _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), affine_const 0⟩
  | 1, a, v, ha => Checked.pure _ fun h => by
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact affine_add (ha h 0 (by decide)) (affine_constBit _)
      · by_cases hb : v.testBit 0 = true
        · simp only [if_pos hb]; exact ha h 0 (by decide)
        · simp only [if_neg hb]; exact affine_const 0
  | n + 2, a, v, ha =>
    Checked.bind (addConst_checked (vpop a) v
      (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))) fun r hr =>
    Checked.bind (fullAdder_checked a[n + 1] (constBit (v.testBit (n + 1))) r.2
      (fun h => ha h (n + 1) (by omega))
      (fun _ => affine_constBit _) (fun h => (hr h).2)) fun r2 hr2 =>
    Checked.pure (r.1.push r2.1, r2.2) fun h => by
      constructor
      · intro i hi
        by_cases him : i < n + 1
        · rw [Vector.getElem_push_lt him]; exact (hr h).1 i him
        · have heq : i = n + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).1
      · exact (hr2 h).2

theorem addConst_safe {k : ℕ} :
    ∀ {n : ℕ} (a : Word n) (v : ℕ), ReadsW k a →
      Safe k (addConst a v) (fun m r => ReadsW m r.1 ∧ Reads m r.2)
  | 0, _, _, _ => Safe.pure _ fun _ _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), Reads.const _ 0⟩
  | 1, a, v, ha => Safe.pure _ fun m hm => by
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ((ha 0 (by decide)).mono hm).add (reads_constBit m _)
      · by_cases hb : v.testBit 0 = true
        · simp only [if_pos hb]; simpa using (ha 0 (by decide)).mono hm
        · simp only [if_neg hb]; exact Reads.const m 0
  | n + 2, a, v, ha =>
    Safe.bind (addConst_safe (vpop a) v
      (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))) fun _ hm1 r hr =>
    Safe.bind (fullAdder_safe a[n + 1] (constBit (v.testBit (n + 1))) r.2
      ((ha (n + 1) (by omega)).mono hm1) (reads_constBit _ _) hr.2) fun _ hm2 r2 hr2 =>
    Safe.pure (r.1.push r2.1, r2.2) fun _ hm3 => by
      constructor
      · intro i hi
        by_cases him : i < n + 1
        · rw [Vector.getElem_push_lt him]
          exact (hr.1 i him).mono (le_trans hm2 hm3)
        · have heq : i = n + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2.1.mono hm3)
      · exact hr2.2.mono hm3

private theorem constBit_val (env : Environment K) (v i : ℕ) :
    ((constBit (v.testBit i)).eval env).val = if v.testBit i then 1 else 0 := by
  cases v.testBit i <;> simp [constBit, Expression.eval, show (1 : K).val = 1 by decide]

private theorem wordVal_constWord_succ (env : Environment K) (m v : ℕ) :
    wordVal env (constWord (m + 1) v) =
      wordVal env (constWord m v) + 2 ^ m * (if v.testBit m then 1 else 0) := by
  rw [wordVal_pop env (constWord (m + 1) v)]
  have hpop : wordVal env (constWord (m + 1) v).pop = wordVal env (constWord m v) := by
    apply congrArg (wordVal env)
    ext i hi
    simp [constWord]
  rw [hpop]
  congr 1
  simp only [constWord, Vector.getElem_ofFn, constBit_val]

private theorem addConst_step_eq {W C wr c A B r21 r22 Bpow : ℕ}
    (hih : W + C = wr + Bpow * c)
    (hfa : A + B + c = r21 + 2 * r22) :
    W + Bpow * A + (C + Bpow * B) = wr + Bpow * r21 + (Bpow * 2) * r22 := by
  calc W + Bpow * A + (C + Bpow * B) = (W + C) + Bpow * (A + B) := by ring
    _ = (wr + Bpow * c) + Bpow * (A + B) := by rw [hih]
    _ = wr + Bpow * (A + B + c) := by ring
    _ = wr + Bpow * (r21 + 2 * r22) := by rw [hfa]
    _ = wr + Bpow * r21 + (Bpow * 2) * r22 := by ring

private theorem add_const_bit (a : K) (b : Bool) :
    a.val + (if b then 1 else 0) =
      (a + (if b then (1 : K) else 0)).val + 2 * ((if b then a else 0).val) := by
  have hlt := f2_val_lt a
  cases b
  · simp [show (0 : K).val = 0 by decide]
  · have hnot : (a + 1).val = 1 - a.val := by
      rw [add_comm]; exact f2_not_val a
    rw [if_pos rfl, if_pos rfl, hnot]
    simp [show (1 : K).val = 1 by decide]
    omega

theorem addConst_sound (env : Environment K) :
    ∀ {n : ℕ} (a : Word n) (v : ℕ),
      soundJudge env (addConst a v) (fun r =>
        wordVal env a + wordVal env (constWord n v) =
          wordVal env r.1 + 2 ^ n * (r.2.eval env).val)
  | 0, a, v => soundJudge.pure _ (by
      have h0 : ((0 : Wire).eval env).val = 0 := rfl
      simp [wordVal_zero_n, h0])
  | 1, a, v => soundJudge.pure _ (by
      have hcv : wordVal env (constWord 1 v) = if v.testBit 0 then 1 else 0 := by
        have h := wordVal_constWord_succ env 0 v
        simpa [wordVal_zero_n] using h
      rw [hcv]
      have hw : wordVal env a = (a[0].eval env).val := by
        have hx := wordVal_pop env a
        have hzero : wordVal env a.pop = 0 := wordVal_zero_n env _
        rw [hx, hzero]; simp
      rw [hw]
      have hbits := add_const_bit (a[0].eval env) (v.testBit 0)
      simp only [pow_one]
      -- goal uses #v[...] wordVal and if carry
      have hvec : wordVal env (#v[a[0] + constBit (v.testBit 0)]) =
          (a[0].eval env + (if v.testBit 0 then (1 : K) else 0)).val := by
        simp [wordVal, toNat, wordAt, bitAt, constBit, Expression.eval]
        split_ifs <;> simp [Expression.eval]
      rw [hvec]
      have hcarry : ((if v.testBit 0 then a[0] else (0 : Wire)).eval env).val =
          (if v.testBit 0 then (a[0].eval env) else (0 : K)).val := by
        split_ifs <;> rfl
      rw [hcarry]
      simpa using hbits)
  | n + 2, a, v =>
    soundJudge.bind (addConst_sound env (vpop a) v) fun r hr =>
    soundJudge.bind (fullAdder_sound env a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun r2 hr2 =>
    soundJudge.pure _ (by
      have hpop := wordVal_pop env a
      have hcw := wordVal_constWord_succ env (n + 1) v
      have hfa : (a[n + 1].eval env).val +
          ((constBit (v.testBit (n + 1))).eval env).val + (r.2.eval env).val =
          (r2.1.eval env).val + 2 * (r2.2.eval env).val := hr2
      have hcv : ((constBit (v.testBit (n + 1))).eval env).val =
          if v.testBit (n + 1) then 1 else 0 := constBit_val env v (n + 1)
      rw [hcw, wordVal_push, hpop]
      exact addConst_step_eq hr (by simpa [hcv] using hfa))

theorem addConst_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (a : Word n) (v : ℕ),
      completeJudge env (addConst a v) (fun r =>
        wordVal env.toEnvironment a + wordVal env.toEnvironment (constWord n v) =
          wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val)
  | 0, a, v => completeJudge.pure _ (by
      have h0 : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
      simp [wordVal_zero_n, h0])
  | 1, a, v => completeJudge.pure _ (by
      have hcv : wordVal env.toEnvironment (constWord 1 v) = if v.testBit 0 then 1 else 0 := by
        have h := wordVal_constWord_succ env.toEnvironment 0 v
        simpa [wordVal_zero_n] using h
      rw [hcv]
      have hw : wordVal env.toEnvironment a = (a[0].eval env.toEnvironment).val := by
        have hx := wordVal_pop env.toEnvironment a
        have hzero : wordVal env.toEnvironment a.pop = 0 := wordVal_zero_n env.toEnvironment _
        rw [hx, hzero]; simp
      rw [hw]
      have hbits := add_const_bit (a[0].eval env.toEnvironment) (v.testBit 0)
      simp only [pow_one]
      have hvec : wordVal env.toEnvironment (#v[a[0] + constBit (v.testBit 0)]) =
          (a[0].eval env.toEnvironment + (if v.testBit 0 then (1 : K) else 0)).val := by
        simp [wordVal, toNat, wordAt, bitAt, constBit, Expression.eval]
        split_ifs <;> simp [Expression.eval]
      rw [hvec]
      have hcarry : ((if v.testBit 0 then a[0] else (0 : Wire)).eval env.toEnvironment).val =
          (if v.testBit 0 then (a[0].eval env.toEnvironment) else (0 : K)).val := by
        split_ifs <;> rfl
      rw [hcarry]
      simpa using hbits)
  | n + 2, a, v =>
    completeJudge.bind (addConst_complete env (vpop a) v) fun r hr =>
    completeJudge.bind (fullAdder_complete env a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun r2 hr2 =>
    completeJudge.pure _ (by
      have hpop := wordVal_pop env.toEnvironment a
      have hcw := wordVal_constWord_succ env.toEnvironment (n + 1) v
      have hfa : (a[n + 1].eval env.toEnvironment).val +
          ((constBit (v.testBit (n + 1))).eval env.toEnvironment).val +
          (r.2.eval env.toEnvironment).val =
          (r2.1.eval env.toEnvironment).val + 2 * (r2.2.eval env.toEnvironment).val := hr2
      have hcv : ((constBit (v.testBit (n + 1))).eval env.toEnvironment).val =
          if v.testBit (n + 1) then 1 else 0 := constBit_val env.toEnvironment v (n + 1)
      rw [hcw, wordVal_push, hpop]
      exact addConst_step_eq hr (by simpa [hcv] using hfa))

def inject {N : ℕ} (k c : ℕ) (x : Word N) : Circuit K (Word (size N k c)) := do
  let r ← addConst (sliceWord k (N-k) x) c
  return ((sliceWord 0 k x ++ r.1) ++ choose (c / 2^(N-k)) r.2)

theorem inject_cost {N : ℕ} (k c : ℕ) (x : Word N) :
    CostIs (inject k c x) ⟨N-k-1,N-k-1⟩ :=
  costIs_eq (CostIs.bind (addConst_cost _ _) fun _ => CostIs.pure _)
    (by change (⟨N - k - 1, N - k - 1⟩ : Count) + Count.zero = ⟨N - k - 1, N - k - 1⟩; rfl)

theorem inject_elab {N : ℕ} (k c : ℕ) (x : Word N) :
    ElabSpec (inject k c x) (N-k-1) :=
  (ElabSpec.bind (addConst_elab _ _) fun _ => ElabSpec.pure _).eq (by omega)

theorem inject_checked {aff : Prop} {N : ℕ} {x : Word N} (k c : ℕ)
    (hx : aff → GF2Core.AffineW x) :
    Checked aff (inject k c x) GF2Core.AffineW := by
  unfold inject
  refine Checked.bind (addConst_checked _ _ (fun h => affine_sliceWord _ _ (hx h))) fun r hr =>
      Checked.pure _ fun h => tap_aff_append (tap_aff_append (affine_sliceWord _ _ (hx h)) (hr h).1)
        (affine_choose _ (hr h).2)

theorem inject_safe {N m : ℕ} {x : Word N} (k c : ℕ) (hx : ReadsW m x) :
    Safe m (inject k c x) (fun n u => ReadsW n u) := by
  unfold inject
  refine Safe.bind (addConst_safe _ _ (reads_sliceWord _ _ hx)) fun _ h r hr =>
      Safe.pure _ fun _ h' => (tap_read_append (tap_read_append (reads_sliceWord _ _ (hx.mono h)) hr.1)
        (reads_choose _ hr.2)).mono h'

private theorem inject_val (e : Environment K) {N : ℕ} (k c : ℕ) (x : Word N)
    (r : Word (N-k) × Wire)
    (hr : wordVal e (sliceWord k (N-k) x) + wordVal e (constWord (N-k) c) + ((0:Wire).eval e).val =
      wordVal e r.1 + 2^(N-k)*(r.2.eval e).val) :
    wordVal e ((sliceWord 0 k x ++ r.1) ++ choose (c / 2^(N-k)) r.2) =
      wordVal e x + 2^k*c := by
  have hx := tap_extend e x (show N ≤ k+(N-k) by omega)
  rw [← tap_join, wordVal_append] at hx
  rw [wordVal_constWord, show ((0:Wire).eval e).val = 0 from rfl, add_zero] at hr
  rw [wordVal_append, wordVal_append, choose_val, pow_add]
  linear_combination hx - 2^k * hr + 2^k * (Nat.mod_add_div c (2^(N-k)))

theorem inject_sound (e : Environment K) {N : ℕ} (k c : ℕ) (x : Word N) :
    soundJudge e (inject k c x) (fun u => wordVal e u = wordVal e x + 2^k*c) := by
  unfold inject
  exact soundJudge.bind (addConst_sound e _ _) fun r hr =>
    soundJudge.pure _ (inject_val e k c x r hr)

theorem inject_complete (e : ProverEnvironment K) {N : ℕ} (k c : ℕ) (x : Word N) :
    completeJudge e (inject k c x) (fun u => wordVal e.toEnvironment u =
      wordVal e.toEnvironment x + 2^k*c) := by
  unfold inject
  exact completeJudge.bind (addConst_complete e _ _) fun r hr =>
    completeJudge.pure _ (inject_val e.toEnvironment k c x r hr)

/- The cyclic adder folds without bias. A normal complemented-high adder
   with input carry one subtracts exactly one modulo the Fermat factor. -/
def halves {w : ℕ} (s : Word (2*w)) : Circuit K (Word w × Word (w+1)) := do
  let lo := sliceWord 0 w s
  let hi := sliceWord w w s
  let m ← cyclicMers lo hi
  let f ← rippleAddCin lo (notWord hi) 1
  return (m, f.1.push f.2)

theorem halves_cost {w : ℕ} (s : Word (2*w)) : CostIs (halves s) ⟨w+w,w+w⟩ := by
  unfold halves
  exact costIs_eq (CostIs.bind (cyclicMers_cost _ _) fun _ =>
    CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _) rfl

theorem halves_elab {w : ℕ} (s : Word (2*w)) : ElabSpec (halves s) (w+w) := by
  unfold halves
  exact ElabSpec.bind (cyclicMers_elab _ _) fun _ =>
    ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _

theorem halves_checked {aff : Prop} {w : ℕ} {s : Word (2*w)} (hs : aff → GF2Core.AffineW s) :
    Checked aff (halves s) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  unfold halves
  refine Checked.bind (cyclicMers_checked _ _ (fun h => affine_sliceWord _ _ (hs h))
    (fun h => affine_sliceWord _ _ (hs h))) fun _ hm =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (hs h))
      (fun h => affine_notWord (affine_sliceWord _ _ (hs h))) (fun _ => affine_const 1)) fun r hr =>
    Checked.pure _ fun h => ⟨hm h, fun i hi => ?_⟩
  rw [Vector.getElem_push]; split_ifs with hlt
  · exact (hr h).1 i hlt
  · exact (hr h).2

theorem halves_safe {n w : ℕ} {s : Word (2*w)} (hs : ReadsW n s) :
    Safe n (halves s) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  unfold halves
  refine Safe.bind (cyclicMers_safe _ _ (reads_sliceWord _ _ hs)
    (reads_sliceWord _ _ hs)) fun _ h _ hm =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ (hs.mono h))
      (reads_notWord (reads_sliceWord _ _ (hs.mono h))) (Reads.const _ 1)) fun _ h' f hf =>
    Safe.pure _ fun _ h'' => ⟨hm.mono (h'.trans h''), fun i hi => ?_⟩
  rw [Vector.getElem_push]; split_ifs with hlt
  · exact (hf.1 i hlt).mono h''
  · exact hf.2.mono h''

def Halved (e : Environment K) {w : ℕ} (z : ℤ) (r : Word w × Word (w+1)) : Prop :=
  (wordVal e r.1 : ℤ) ≡ z [ZMOD (modVal .mers w : ℤ)] ∧
  (wordVal e r.2 : ℤ) ≡ z - 1 [ZMOD (modVal .ferm w : ℤ)]

private theorem halves_val (e : Environment K) {w : ℕ} (s : Word (2*w)) (z : ℤ)
    (hz : (wordVal e s : ℤ) ≡ z [ZMOD (modVal .mers (2*w) : ℤ)])
    (m : Word w) (f : Word w × Wire)
    (hm : (wordVal e m : ℤ) ≡ (wordVal e (sliceWord 0 w s) : ℤ) + wordVal e (sliceWord w w s)
      [ZMOD (modVal .mers w : ℤ)])
    (hf : wordVal e (sliceWord 0 w s) + wordVal e (notWord (sliceWord w w s)) + ((1:Wire).eval e).val =
      wordVal e f.1 + 2^w * (f.2.eval e).val) :
    Halved e z (m, f.1.push f.2) := by
  have hs := wordVal_split2w e s
  have hd : (modVal .mers (2*w) : ℤ) = (modVal .mers w : ℤ) * (modVal .ferm w : ℤ) := by
    simp only [modVal, Nat.cast_sub (Nat.one_le_pow (2*w) 2 (by decide)),
      Nat.cast_sub (Nat.one_le_pow w 2 (by decide))]
    push_cast
    rw [show 2*w = w+w by omega, pow_add]
    ring
  have hn := wordVal_notWord e (sliceWord w w s)
  constructor
  · refine hm.trans (Int.ModEq.trans ?_ (hz.of_dvd (show (modVal .mers w : ℤ) ∣ _ from ⟨_, hd⟩)))
    rw [Int.modEq_iff_dvd]
    refine ⟨(wordVal e (sliceWord w w s) : ℤ), ?_⟩
    simp only [modVal, Nat.cast_sub (Nat.one_le_pow w 2 (by decide))]
    zify at hs
    push_cast
    linear_combination hs
  · have hz' := hz.of_dvd (show (modVal .ferm w : ℤ) ∣ _ from ⟨_, hd.trans (mul_comm _ _)⟩)
    refine Int.ModEq.trans ?_ (hz'.sub (Int.ModEq.refl 1))
    rw [Int.modEq_iff_dvd, wordVal_push]
    refine ⟨(wordVal e (sliceWord w w s) : ℤ) - 1, ?_⟩
    rw [show ((1:Wire).eval e).val = 1 from rfl] at hf
    simp only [modVal]
    zify at hf hs hn
    push_cast
    linear_combination hs + hf - hn

theorem halves_sound (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (s : Word (2*w)) (z : ℤ)
    (hz : (wordVal e s : ℤ) ≡ z [ZMOD (modVal .mers (2*w) : ℤ)]) :
    soundJudge e (halves s) (Halved e z) := by
  unfold halves
  exact soundJudge.bind (cyclicMers_sound e hw _ _) fun m hm =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun f hf =>
    soundJudge.pure _ (halves_val e s z hz m f hm hf)

theorem halves_complete (e : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (s : Word (2*w)) (z : ℤ)
    (hz : (wordVal e.toEnvironment s : ℤ) ≡ z [ZMOD (modVal .mers (2*w) : ℤ)]) :
    completeJudge e (halves s) (Halved e.toEnvironment z) := by
  unfold halves
  exact completeJudge.bind (cyclicMers_complete e hw _ _) fun m hm =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun f hf =>
    completeJudge.pure _ (halves_val e.toEnvironment s z hz m f hm hf)

def reduce {N : ℕ} (w k c : ℕ) (x : Word N) : Circuit K (Word w) := do
  let y ← inject k c x
  let s ← wallaceMod .mers (splitChunks w y)
  let a ← cyclicMers s.1 s.2
  return id a

def reduceElab (w k c N : ℕ) :=
  (N-k) - 1 + ((numChunks (size N k c) w - 2) * w + w)

private theorem chunks_cost {N : ℕ} (w : ℕ) (x : Word N) :
    CostIs (wallaceMod .mers (splitChunks w x))
      ⟨(numChunks N w - 2)*w,(numChunks N w - 2)*w⟩ := by
  exact costIs_eq (wallaceMod_cost .mers _) (by rw [splitChunks_length])

private theorem chunks_elab {N : ℕ} (w : ℕ) (x : Word N) :
    ElabSpec (wallaceMod .mers (splitChunks w x)) ((numChunks N w - 2)*w) := by
  exact ElabSpec.eq (wallaceMod_elab .mers _) (by rw [splitChunks_length])

theorem reduce_cost {N : ℕ} (w k c : ℕ) (x : Word N) :
    CostIs (reduce w k c x) ⟨reduceElab w k c N, reduceElab w k c N⟩ := by
  unfold reduce
  refine costIs_eq (CostIs.bind (inject_cost k c x) fun _ =>
    CostIs.bind (chunks_cost w _) fun _ =>
    CostIs.bind (cyclicMers_cost _ _) fun _ => CostIs.pure _) rfl

theorem reduce_elab {N : ℕ} (w k c : ℕ) (x : Word N) :
    ElabSpec (reduce w k c x) (reduceElab w k c N) := by
  unfold reduce
  refine ElabSpec.eq (ElabSpec.bind (inject_elab k c x) fun _ =>
    ElabSpec.bind (chunks_elab w _) fun _ =>
    ElabSpec.bind (cyclicMers_elab _ _) fun _ => ElabSpec.pure _) rfl

theorem reduce_checked {aff : Prop} {N : ℕ} {x : Word N} (w k c : ℕ)
    (hx : aff → GF2Core.AffineW x) :
    Checked aff (reduce w k c x) GF2Core.AffineW := by
  unfold reduce
  refine Checked.bind (inject_checked k c hx) fun y hy =>
    Checked.bind (wallaceMod_checked .mers _ fun h => affine_splitChunks _ (hy h)) fun s hs =>
    Checked.bind (cyclicMers_checked _ _ (fun h => (hs h).1) (fun h => (hs h).2)) fun _ ha =>
    Checked.pure _ ha

theorem reduce_safe {m N : ℕ} {x : Word N} (w k c : ℕ) (hx : ReadsW m x) :
    Safe m (reduce w k c x) (fun n r => ReadsW n r) := by
  unfold reduce
  refine Safe.bind (inject_safe k c hx) fun _ _ y hy =>
    Safe.bind (wallaceMod_safe .mers _ (reads_splitChunks _ hy)) fun _ _ s hs =>
    Safe.bind (cyclicMers_safe _ _ hs.1 hs.2) fun _ _ _ ha =>
    Safe.pure _ fun _ h => ha.mono h

private theorem reduce_val (e : Environment K) {N w : ℕ} (hw : 1 ≤ w) (y : Word N)
    (s : Word w × Word w)
    (hs : (wordVal e s.1 : ℤ) + wordVal e s.2 ≡ listWordSum e (splitChunks w y) +
        ((((splitChunks w y).length - 2) * csaBias .mers : ℕ) : ℤ) [ZMOD (modVal .mers w : ℤ)]) :
    (wordVal e s.1 : ℤ) + wordVal e s.2 ≡ wordVal e y [ZMOD (modVal .mers w : ℤ)] := by
  simp only [csaBias, mul_zero, Nat.cast_zero, add_zero] at hs
  have h := weightedChunkSum_mod_mers e (w := w) hw (splitChunks w y)
  rw [weightedChunkSum_splitChunks e w hw y] at h
  exact hs.trans h.symm

def delta (k c : ℕ) : ℤ := (2:ℤ)^k * c

theorem reduce_sound (e : Environment K) {N : ℕ} (w k c : ℕ) (hw : 1 ≤ w) (x : Word N) :
    soundJudge e (reduce w k c x) (fun a =>
      (wordVal e a : ℤ) ≡ (wordVal e x : ℤ) + delta k c [ZMOD (modVal .mers w : ℤ)]) := by
  unfold reduce
  refine soundJudge.bind (inject_sound e k c x) fun y hy =>
    soundJudge.bind (wallaceMod_sound .mers e hw _) fun s hs => ?_
  have h := reduce_val e hw y s hs
  rw [hy, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact soundJudge.bind (cyclicMers_sound e hw _ _) fun a ha =>
    soundJudge.pure _ (ha.trans h)

theorem reduce_complete (e : ProverEnvironment K) {N : ℕ} (w k c : ℕ) (hw : 1 ≤ w) (x : Word N) :
    completeJudge e (reduce w k c x) (fun a =>
      (wordVal e.toEnvironment a : ℤ) ≡ (wordVal e.toEnvironment x : ℤ) + delta k c
        [ZMOD (modVal .mers w : ℤ)]) := by
  unfold reduce
  refine completeJudge.bind (inject_complete e k c x) fun y hy =>
    completeJudge.bind (wallaceMod_complete .mers e hw _) fun s hs => ?_
  have h := reduce_val e.toEnvironment hw y s hs
  rw [hy, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact completeJudge.bind (cyclicMers_complete e hw _ _) fun a ha =>
    completeJudge.pure _ (ha.trans h)

/-- The offset leaves the Mersenne coordinate unchanged and becomes exactly
    one in every Fermat coordinate. Use the same property for both folds. -/
def Bias (w k c : ℕ) := (delta k c ≡ 0 [ZMOD (modVal .mers w : ℤ)]) ∧
    (delta k c ≡ 1 [ZMOD (modVal .ferm w : ℤ)])

instance (w k c : ℕ) : Decidable (Bias w k c) := by unfold Bias; infer_instance

private theorem remove_m {w k c : ℕ} {v z : ℤ} (h : Bias w k c)
    (hv : v ≡ z + delta k c [ZMOD (modVal .mers w : ℤ)]) :
    v ≡ z [ZMOD (modVal .mers w : ℤ)] := by
  simpa using hv.trans (h.1.add_left z)

private theorem remove_f {w k c : ℕ} {v z : ℤ} (h : delta k c ≡ 1 [ZMOD (modVal .ferm w : ℤ)])
    (hv : v ≡ z + delta k c - 1 [ZMOD (modVal .ferm w : ℤ)]) :
    v ≡ z [ZMOD (modVal .ferm w : ℤ)] := by
  simpa using hv.trans ((h.add_left z).sub (Int.ModEq.refl 1))

def pair {N : ℕ} (w k c : ℕ) (x : Word N) : Circuit K (Word w × Word (w+1)) := do
  let a ← reduce (2*w) k c x
  let b ← halves a
  return id b

def triple {N : ℕ} (w k c : ℕ) (x : Word N) :
    Circuit K ((Word w × Word (w+1)) × Word (2*w+1)) := do
  let a ← reduce (2*(2*w)) k c x
  let b ← halves a
  let d ← halves b.1
  return (d,b.2)

def pairElab (w k c N : ℕ) := reduceElab (2*w) k c N + (w+w)
def tripleElab (w k c N : ℕ) := reduceElab (2*(2*w)) k c N + ((2*w+2*w)+(w+w))
def pairCost (w k c N : ℕ) : Count := ⟨pairElab w k c N, pairElab w k c N⟩
def tripleCost (w k c N : ℕ) : Count := ⟨tripleElab w k c N, tripleElab w k c N⟩

theorem pair_cost {N : ℕ} (w k c : ℕ) (x : Word N) :
    CostIs (pair w k c x) (pairCost w k c N) := by
  unfold pair
  exact costIs_eq (CostIs.bind (reduce_cost _ _ _ _) fun _ =>
    CostIs.bind (halves_cost _) fun _ => CostIs.pure _) rfl

theorem pair_elab {N : ℕ} (w k c : ℕ) (x : Word N) :
    ElabSpec (pair w k c x) (pairElab w k c N) := by
  unfold pair
  refine ElabSpec.eq (ElabSpec.bind (reduce_elab _ _ _ _) fun _ =>
    ElabSpec.bind (halves_elab _) fun _ => ElabSpec.pure _) rfl

theorem triple_cost {N : ℕ} (w k c : ℕ) (x : Word N) :
    CostIs (triple w k c x) (tripleCost w k c N) := by
  unfold triple
  exact costIs_eq (CostIs.bind (reduce_cost _ _ _ _) fun _ =>
    CostIs.bind (halves_cost _) fun _ =>
    CostIs.bind (halves_cost _) fun _ => CostIs.pure _) rfl

theorem triple_elab {N : ℕ} (w k c : ℕ) (x : Word N) :
    ElabSpec (triple w k c x) (tripleElab w k c N) := by
  unfold triple
  refine ElabSpec.eq (ElabSpec.bind (reduce_elab _ _ _ _) fun _ =>
    ElabSpec.bind (halves_elab _) fun _ =>
    ElabSpec.bind (halves_elab _) fun _ => ElabSpec.pure _) rfl

theorem pair_checked {aff : Prop} {N : ℕ} {x : Word N} (w k c : ℕ)
    (hx : aff → GF2Core.AffineW x) :
    Checked aff (pair w k c x) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  unfold pair
  exact Checked.bind (reduce_checked _ _ _ hx) fun _ ha =>
    Checked.bind (halves_checked ha) fun _ hb => Checked.pure _ hb

theorem triple_checked {aff : Prop} {N : ℕ} {x : Word N} (w k c : ℕ)
    (hx : aff → GF2Core.AffineW x) :
    Checked aff (triple w k c x) (fun r =>
      GF2Core.AffineW r.1.1 ∧ GF2Core.AffineW r.1.2 ∧ GF2Core.AffineW r.2) := by
  unfold triple
  exact Checked.bind (reduce_checked _ _ _ hx) fun _ ha =>
    Checked.bind (halves_checked ha) fun _ hb =>
    Checked.bind (halves_checked (fun h => (hb h).1)) fun _ hd =>
    Checked.pure _ fun h => ⟨(hd h).1, (hd h).2, (hb h).2⟩

theorem pair_safe {n N : ℕ} {x : Word N} (w k c : ℕ) (hx : ReadsW n x) :
    Safe n (pair w k c x) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  unfold pair
  exact Safe.bind (reduce_safe _ _ _ hx) fun _ _ _ ha =>
    Safe.bind (halves_safe ha) fun _ _ _ hb =>
    Safe.pure _ fun _ h => ⟨hb.1.mono h,hb.2.mono h⟩

theorem triple_safe {n N : ℕ} {x : Word N} (w k c : ℕ) (hx : ReadsW n x) :
    Safe n (triple w k c x) (fun m r => ReadsW m r.1.1 ∧ ReadsW m r.1.2 ∧ ReadsW m r.2) := by
  unfold triple
  exact Safe.bind (reduce_safe _ _ _ hx) fun _ _ _ ha =>
    Safe.bind (halves_safe ha) fun _ _ _ hb =>
    Safe.bind (halves_safe hb.1) fun _ h' _ hd =>
    Safe.pure _ fun _ h => ⟨hd.1.mono h,hd.2.mono h,hb.2.mono (h'.trans h)⟩

theorem pair_sound (e : Environment K) {N : ℕ} (w k c : ℕ) (x : Word N)
    (hw : 1 ≤ w) (hd : Bias w k c) :
    soundJudge e (pair w k c x) (fun r =>
      (wordVal e r.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold pair
  refine soundJudge.bind (reduce_sound e (2*w) k c (by omega) x) fun a ha =>
    soundJudge.bind (halves_sound e hw a _ ha) fun b hb =>
    soundJudge.pure _ ?_
  exact ⟨remove_m hd hb.1, remove_f hd.2 hb.2⟩

theorem triple_sound (e : Environment K) {N : ℕ} (w k c : ℕ) (x : Word N)
    (hw : 1 ≤ w) (hd : Bias w k c) (hg : delta k c ≡ 1 [ZMOD (modVal .ferm (2*w) : ℤ)]) :
    soundJudge e (triple w k c x) (fun r =>
      (wordVal e r.1.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e r.1.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm w : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm (2*w) : ℤ)]) := by
  unfold triple
  refine soundJudge.bind (reduce_sound e (2*(2*w)) k c (by omega) x) fun a ha =>
    soundJudge.bind (halves_sound e (show 1 ≤ 2*w by omega) a _ ha) fun b hb =>
    soundJudge.bind (halves_sound e hw b.1 _ hb.1) fun d hd' =>
    soundJudge.pure _ ?_
  exact ⟨remove_m hd hd'.1, remove_f hd.2 hd'.2, remove_f hg hb.2⟩

theorem pair_complete (e : ProverEnvironment K) {N : ℕ} (w k c : ℕ) (x : Word N)
    (hw : 1 ≤ w) (hd : Bias w k c) :
    completeJudge e (pair w k c x) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold pair
  refine completeJudge.bind (reduce_complete e (2*w) k c (by omega) x) fun a ha =>
    completeJudge.bind (halves_complete e hw a _ ha) fun b hb =>
    completeJudge.pure _ ?_
  exact ⟨remove_m hd hb.1, remove_f hd.2 hb.2⟩

theorem triple_complete (e : ProverEnvironment K) {N : ℕ} (w k c : ℕ) (x : Word N)
    (hw : 1 ≤ w) (hd : Bias w k c) (hg : delta k c ≡ 1 [ZMOD (modVal .ferm (2*w) : ℤ)]) :
    completeJudge e (triple w k c x) (fun r =>
      (wordVal e.toEnvironment r.1.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e.toEnvironment r.1.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm w : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm (2*w) : ℤ)]) := by
  unfold triple
  refine completeJudge.bind (reduce_complete e (2*(2*w)) k c (by omega) x) fun a ha =>
    completeJudge.bind (halves_complete e (show 1 ≤ 2*w by omega) a _ ha) fun b hb =>
    completeJudge.bind (halves_complete e hw b.1 _ hb.1) fun d hd' =>
    completeJudge.pure _ ?_
  exact ⟨remove_m hd hd'.1, remove_f hd.2 hd'.2, remove_f hg hb.2⟩

end Pad
end Solution.BabyJubJubScalarMulGF2.GF2RnsOps

end
