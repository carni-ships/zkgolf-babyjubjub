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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2Witgen
import Solution.BabyJubJubScalarMulGF2.MontComplete
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section







/-!
# GF(2) Helpers for Complete Affine Montgomery Arithmetic

Provides:
- `MontWire` (`Word 254 × Word 254 × Wire`) and `MontWireValid`
- `orGate`, `isZeroWord`, `isEqWord`, `muxMont`
- `modAddQ`, `modDoubleQ`, `modMulBitsQ`, `modMulConstQ`
- `witnessPair509`, `assertMulModEq`, `assertSqrModEq`
- `montX3Step` and `montY3Step` (shared by `montDblComplete` and `montAddComplete`)
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2MontHelpers

set_option maxRecDepth 8192

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba254
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete

/-! ## 0. Basic arithmetic and wire helpers -/

theorem count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl

theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; simp [Count.zero, count_add_mk]

theorem reads_constWord (k n v : ℕ) : ReadsW k (constWord n v) := fun i hi => by
  simp only [constWord, Vector.getElem_ofFn, constBit]
  split_ifs
  · exact Reads.const k 1
  · exact Reads.const k 0

theorem readsW_mono {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') :
    ReadsW m' w := fun i hi => (hw i hi).mono h

theorem q_cast_zero : (q : Fq) = 0 := ZMod.natCast_self q

theorem f2_eval_eq_one_iff (x : K) : x = 1 ↔ x.val = 1 := by
  rcases f2_cases x with rfl | rfl <;> decide

theorem f2_eval_eq_zero_iff (x : K) : x = 0 ↔ x.val = 0 := by
  rcases f2_cases x with rfl | rfl <;> decide

theorem f2_or_val (a b : K) : (a + b + a * b = 1) ↔ (a = 1 ∨ b = 1) := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;> decide

theorem f2_not_eq_one (a : K) : ((1 : K) + a = 1) ↔ a = 0 := by
  rcases f2_cases a with rfl | rfl <;> decide

theorem modSubQ_fq {a b r : ℕ} (ha : a < q) (hb : b < q)
    (hr : r = if a ≥ b then a - b else a + q - b) :
    (r : Fq) = (a : Fq) - (b : Fq) := by
  subst hr
  split_ifs with hge
  · have h : a - b + b = a := Nat.sub_add_cancel hge
    have hc := congrArg (Nat.cast : ℕ → Fq) h
    rw [Nat.cast_add] at hc
    linear_combination hc
  · have h : a + q - b + b = a + q := Nat.sub_add_cancel (by omega)
    have hc := congrArg (Nat.cast : ℕ → Fq) h
    rw [Nat.cast_add, Nat.cast_add, q_cast_zero] at hc
    linear_combination hc

/-! ## 1. `MontWire` representation -/

abbrev MontWire := Word 254 × Word 254 × Wire

def montRepOfEnv (env : Environment K) (m : MontWire) : MontRep :=
  ⟨(wordVal env m.1 : Fq), (wordVal env m.2.1 : Fq), decide (m.2.2.eval env = 1)⟩

def MontWireValid (env : Environment K) (P : Point) (m : MontWire) : Prop :=
  wordVal env m.1 < q ∧ wordVal env m.2.1 < q ∧ MontRepValid P (montRepOfEnv env m)

def AffineM (m : MontWire) : Prop :=
  GF2Core.AffineW m.1 ∧ GF2Core.AffineW m.2.1 ∧ Affine m.2.2

def ReadsM (k : ℕ) (m : MontWire) : Prop :=
  ReadsW k m.1 ∧ ReadsW k m.2.1 ∧ Reads k m.2.2

theorem readsM_mono {k k' : ℕ} {m : MontWire} (hm : ReadsM k m) (h : k ≤ k') :
    ReadsM k' m :=
  ⟨readsW_mono hm.1 h, readsW_mono hm.2.1 h, hm.2.2.mono h⟩

def infMontWire : MontWire := (constWord 254 0, constWord 254 0, (1 : Wire))

theorem affineM_infMontWire : AffineM infMontWire :=
  ⟨affine_constWord 254 0, affine_constWord 254 0, affine_const 1⟩

theorem readsM_infMontWire (k : ℕ) : ReadsM k infMontWire :=
  ⟨reads_constWord k 254 0, reads_constWord k 254 0, Reads.const k 1⟩

theorem montWireValid_infMontWire (env : Environment K) :
    MontWireValid env Specs.BabyJubJub.zero infMontWire := by
  refine ⟨?_, ?_, ?_⟩
  · unfold infMontWire; rw [wordVal_constWord]; simp [q_pos]
  · unfold infMontWire; rw [wordVal_constWord]; simp [q_pos]
  · unfold montRepOfEnv infMontWire
    simp only [Expression.eval, decide_true]
    exact montRepValid_zero _ _

/-! ## 2. Boolean gates: `orGate`, `andAll`, `isZeroWord`, `isEqWord`, `muxMont` -/

def orGate (a b : Wire) : Circuit K Wire := do
  let ab ← andGate a b
  pure (a + b + ab)

theorem orGate_cost (a b : Wire) : CostIs (orGate a b) ⟨1, 1⟩ :=
  costIs_eq (CostIs.bind (andGate_cost a b) fun _ => CostIs.pure _) (count_add_zero _)

theorem orGate_elab (a b : Wire) : ElabSpec (orGate a b) 1 :=
  ElabSpec.eq (ElabSpec.bind (andGate_elab a b) fun _ => ElabSpec.pure _) (by omega)

theorem orGate_checked {aff : Prop} (a b : Wire) (ha : aff → Affine a) (hb : aff → Affine b) :
    Checked aff (orGate a b) Affine :=
  Checked.bind (andGate_checked a b ha hb) fun ab hab =>
  Checked.pure (a + b + ab) fun h => affine_add (affine_add (ha h) (hb h)) (hab h)

theorem orGate_safe {k : ℕ} (a b : Wire) (ha : Reads k a) (hb : Reads k b) :
    Safe k (orGate a b) (fun m r => Reads m r) :=
  Safe.bind (andGate_safe a b ha hb) fun _ hm ab hab =>
  Safe.pure (a + b + ab) fun _ hk =>
    Reads.add (Reads.add (ha.mono (le_trans hm hk)) (hb.mono (le_trans hm hk))) (hab.mono hk)

theorem orGate_sound (env : Environment K) (a b : Wire) :
    soundJudge env (orGate a b) (fun r => r.eval env = 1 ↔ (a.eval env = 1 ∨ b.eval env = 1)) :=
  soundJudge.bind (andGate_sound env a b) fun ab hab =>
  soundJudge.pure (a + b + ab) (by
    simp only [Expression.eval, hab]
    exact f2_or_val (a.eval env) (b.eval env))

theorem orGate_complete (env : ProverEnvironment K) (a b : Wire) :
    completeJudge env (orGate a b) (fun r =>
      r.eval env.toEnvironment = 1 ↔
        (a.eval env.toEnvironment = 1 ∨ b.eval env.toEnvironment = 1)) :=
  completeJudge.bind (andGate_complete env a b) fun ab hab =>
  completeJudge.pure (a + b + ab) (by
    simp only [Expression.eval, hab]
    exact f2_or_val (a.eval env.toEnvironment) (b.eval env.toEnvironment))

/-- Fold `andGate` over a word starting from accumulator wire `acc`. -/
def andFold : {n : ℕ} → Wire → Word n → Circuit K Wire
  | 0, acc, _ => pure acc
  | n + 1, acc, w => do
    let acc' ← andGate acc w[0]
    andFold acc' (Vector.ofFn fun i : Fin n => w[i.val + 1]'(by omega))

theorem andFold_cost : ∀ {n : ℕ} (acc : Wire) (w : Word n), CostIs (andFold acc w) ⟨n, n⟩
  | 0, acc, _ => CostIs.pure acc
  | n + 1, acc, w =>
    costIs_eq (CostIs.bind (andGate_cost acc w[0]) fun acc' => andFold_cost acc' _)
      (by simp only [count_add_mk]; congr 1 <;> omega)

theorem andFold_elab : ∀ {n : ℕ} (acc : Wire) (w : Word n), ElabSpec (andFold acc w) n
  | 0, acc, _ => ElabSpec.pure acc
  | n + 1, acc, w =>
    ElabSpec.eq (ElabSpec.bind (andGate_elab acc w[0]) fun acc' => andFold_elab acc' _) (by omega)

theorem andFold_checked {aff : Prop} : ∀ {n : ℕ} (acc : Wire) (w : Word n)
    (_hacc : aff → Affine acc) (_hw : aff → GF2Core.AffineW w),
    Checked aff (andFold acc w) Affine
  | 0, acc, _, hacc, _ => Checked.pure acc hacc
  | n + 1, acc, w, hacc, hw =>
    Checked.bind (andGate_checked acc w[0] hacc (fun h => hw h 0 (by omega))) fun acc' hacc' =>
    andFold_checked acc' _ hacc' (fun h i hi => by
      simp only [Vector.getElem_ofFn]; exact hw h (i + 1) (by omega))

theorem andFold_safe : ∀ {n k : ℕ} (acc : Wire) (w : Word n)
    (_hacc : Reads k acc) (_hw : ReadsW k w),
    Safe k (andFold acc w) (fun m r => Reads m r)
  | 0, _, acc, _, hacc, _ => Safe.pure acc fun _ hk => hacc.mono hk
  | n + 1, _, acc, w, hacc, hw =>
    Safe.bind (andGate_safe acc w[0] hacc (hw 0 (by omega))) fun _ hm acc' hacc' =>
    andFold_safe acc' _ hacc' (fun i hi => by
      simp only [Vector.getElem_ofFn]; exact (hw (i + 1) (by omega)).mono hm)

theorem andFold_sound (env : Environment K) : ∀ {n : ℕ} (acc : Wire) (w : Word n),
    soundJudge env (andFold acc w) (fun r =>
      r.eval env = 1 ↔ (acc.eval env = 1 ∧ ∀ i (hi : i < n), w[i].eval env = 1))
  | 0, acc, _ => soundJudge.pure acc (by simp)
  | n + 1, acc, w =>
    soundJudge.bind (andGate_sound env acc w[0]) fun acc' hacc' =>
    soundJudge.weaken (andFold_sound env acc' _) fun r hr => by
      rw [hr, hacc']
      have hmul : (acc.eval env * w[0].eval env = 1) ↔ (acc.eval env = 1 ∧ w[0].eval env = 1) := by
        rcases f2_cases (acc.eval env) with h1 | h1 <;> rcases f2_cases (w[0].eval env) with h2 | h2 <;> simp [h1, h2]
      rw [hmul]
      constructor
      · rintro ⟨⟨ha, h0⟩, hrest⟩
        refine ⟨ha, fun i hi => ?_⟩
        cases i with
        | zero => exact h0
        | succ j => have h1 := hrest j (by omega); simpa [Vector.getElem_ofFn] using h1
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall 0 (by omega)⟩, fun j hj => by simpa using hall (j + 1) (by omega)⟩

theorem andFold_complete (env : ProverEnvironment K) : ∀ {n : ℕ} (acc : Wire) (w : Word n),
    completeJudge env (andFold acc w) (fun r =>
      r.eval env.toEnvironment = 1 ↔
        (acc.eval env.toEnvironment = 1 ∧ ∀ i (hi : i < n), w[i].eval env.toEnvironment = 1))
  | 0, acc, _ => completeJudge.pure acc (by simp)
  | n + 1, acc, w =>
    completeJudge.bind (andGate_complete env acc w[0]) fun acc' hacc' =>
    completeJudge.weaken (andFold_complete env acc' _) fun r hr => by
      rw [hr, hacc']
      have hmul : (acc.eval env.toEnvironment * w[0].eval env.toEnvironment = 1) ↔
          (acc.eval env.toEnvironment = 1 ∧ w[0].eval env.toEnvironment = 1) := by
        rcases f2_cases (acc.eval env.toEnvironment) with h1 | h1 <;>
          rcases f2_cases (w[0].eval env.toEnvironment) with h2 | h2 <;> simp [h1, h2]
      rw [hmul]
      constructor
      · rintro ⟨⟨ha, h0⟩, hrest⟩
        refine ⟨ha, fun i hi => ?_⟩
        cases i with
        | zero => exact h0
        | succ j => have h1 := hrest j (by omega); simpa [Vector.getElem_ofFn] using h1
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall 0 (by omega)⟩, fun j hj => by simpa using hall (j + 1) (by omega)⟩

theorem wordVal_eq_zero_iff (env : Environment K) {n : ℕ} (w : Word n) :
    wordVal env w = 0 ↔ ∀ i (hi : i < n), w[i].eval env = 0 := by
  rw [wordVal_eq_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi
    have h1 := h i (Finset.mem_range.mpr hi)
    simp only [Vector.getElem?_eq_getElem hi, Option.getD_some] at h1
    have hpow : 2 ^ i ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
    have hv : (w[i].eval env).val = 0 := (Nat.mul_eq_zero.mp h1).resolve_right hpow
    exact (f2_eval_eq_zero_iff _).mpr hv
  · intro h i hi
    have hi' : i < n := Finset.mem_range.mp hi
    simp only [Vector.getElem?_eq_getElem hi', Option.getD_some, h i hi', ZMod.val_zero, Nat.zero_mul]

/-- Checks whether `wordVal env w = 0`. Cost: `⟨n, n⟩`. -/
def isZeroWord {n : ℕ} (w : Word n) : Circuit K Wire :=
  andFold (1 : Wire) (notWord w)

theorem isZeroWord_cost {n : ℕ} (w : Word n) : CostIs (isZeroWord w) ⟨n, n⟩ :=
  andFold_cost 1 (notWord w)

theorem isZeroWord_elab {n : ℕ} (w : Word n) : ElabSpec (isZeroWord w) n :=
  andFold_elab 1 (notWord w)

theorem isZeroWord_checked {aff : Prop} {n : ℕ} (w : Word n) (hw : aff → GF2Core.AffineW w) :
    Checked aff (isZeroWord w) Affine :=
  andFold_checked 1 (notWord w) (fun _ => affine_const 1) (fun h => affine_notWord (hw h))

theorem isZeroWord_safe {n k : ℕ} (w : Word n) (hw : ReadsW k w) :
    Safe k (isZeroWord w) (fun m r => Reads m r) :=
  andFold_safe 1 (notWord w) (Reads.const k 1) (reads_notWord hw)

theorem isZeroWord_sound (env : Environment K) {n : ℕ} (w : Word n) :
    soundJudge env (isZeroWord w) (fun r => r.eval env = 1 ↔ wordVal env w = 0) :=
  soundJudge.weaken (andFold_sound env 1 (notWord w)) fun r hr => by
    rw [hr, wordVal_eq_zero_iff]
    simp only [Expression.eval, true_and, notWord, Vector.getElem_map]
    exact ⟨fun h i hi => (f2_not_eq_one _).mp (h i hi), fun h i hi => (f2_not_eq_one _).mpr (h i hi)⟩

theorem isZeroWord_complete (env : ProverEnvironment K) {n : ℕ} (w : Word n) :
    completeJudge env (isZeroWord w) (fun r =>
      r.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment w = 0) :=
  completeJudge.weaken (andFold_complete env 1 (notWord w)) fun r hr => by
    rw [hr, wordVal_eq_zero_iff]
    simp only [Expression.eval, true_and, notWord, Vector.getElem_map]
    exact ⟨fun h i hi => (f2_not_eq_one _).mp (h i hi), fun h i hi => (f2_not_eq_one _).mpr (h i hi)⟩

/-- Bitwise XOR of two words (0 gates). -/
def xorWord {n : ℕ} (a b : Word n) : Word n :=
  Vector.ofFn fun i : Fin n => a[i.val] + b[i.val]

theorem affine_xorWord {n : ℕ} {a b : Word n} (ha : GF2Core.AffineW a) (hb : GF2Core.AffineW b) :
    GF2Core.AffineW (xorWord a b) := fun i hi => by
  simp only [xorWord, Vector.getElem_ofFn]; exact affine_add (ha i hi) (hb i hi)

theorem reads_xorWord {k n : ℕ} {a b : Word n} (ha : ReadsW k a) (hb : ReadsW k b) :
    ReadsW k (xorWord a b) := fun i hi => by
  simp only [xorWord, Vector.getElem_ofFn]; exact Reads.add (ha i hi) (hb i hi)

theorem wordVal_testBit (env : Environment K) :
    ∀ {n : ℕ} (w : Word n) (j : ℕ) (_hj : j < n),
      (wordVal env w).testBit j = decide (w[j].eval env = 1)
  | 0, _, _, hj => absurd hj (by omega)
  | m + 1, w, j, hj => by
    rw [wordVal_pop]
    by_cases hjm : j < m
    · have hpow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← pow_add]; congr 1; omega
      have hdiv : (wordVal env w.pop + 2 ^ m * (w[m].eval env).val) / 2 ^ j =
          wordVal env w.pop / 2 ^ j + 2 ^ (m - j) * (w[m].eval env).val := by
        rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
      have hmod2 : ((wordVal env w.pop / 2 ^ j + 2 ^ (m - j) * (w[m].eval env).val) % 2) =
          (wordVal env w.pop / 2 ^ j) % 2 := by
        have h2dvd : 2 ∣ 2 ^ (m - j) := dvd_pow_self 2 (by omega)
        rcases h2dvd with ⟨k, hk⟩
        rw [hk, mul_assoc, Nat.add_mul_mod_self_left]
      have htb : (wordVal env w.pop + 2 ^ m * (w[m].eval env).val).testBit j =
          (wordVal env w.pop).testBit j := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hdiv, hmod2]
      rw [htb, wordVal_testBit env w.pop j hjm]
      simp
    · have hjeq : j = m := by omega
      subst hjeq
      have hlt : wordVal env w.pop < 2 ^ j := wordVal_lt env w.pop
      have hdiv : (wordVal env w.pop + 2 ^ j * (w[j].eval env).val) / 2 ^ j = (w[j].eval env).val := by
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt, Nat.zero_add]
      have htb : (wordVal env w.pop + 2 ^ j * (w[j].eval env).val).testBit j =
          ((w[j].eval env).val).testBit 0 := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, pow_zero, Nat.div_one]
      rw [htb]
      rcases f2_cases (w[j].eval env) with h0 | h1
      · simp [h0]
      · simp [h1]; decide

theorem wordVal_xor_eq_zero_iff (env : Environment K) {n : ℕ} (a b : Word n) :
    wordVal env (xorWord a b) = 0 ↔ wordVal env a = wordVal env b := by
  rw [wordVal_eq_zero_iff]
  constructor
  · intro h
    apply wordVal_ext
    intro i hi
    have h1 := h i hi
    simp only [xorWord, Vector.getElem_ofFn, Expression.eval] at h1
    exact (f2_eq_iff_add_eq_zero _ _).mpr h1
  · intro heq i hi
    simp only [xorWord, Vector.getElem_ofFn, Expression.eval]
    have hta := wordVal_testBit env a i hi
    have htb := wordVal_testBit env b i hi
    rw [heq] at hta
    have hdec : decide (a[i].eval env = 1) = decide (b[i].eval env = 1) := hta.symm.trans htb
    have hbit : a[i].eval env = b[i].eval env := by
      rcases f2_cases (a[i].eval env) with h1 | h1 <;>
        rcases f2_cases (b[i].eval env) with h2 | h2 <;> simp_all
    exact (f2_eq_iff_add_eq_zero _ _).mp hbit

/-- Checks whether `wordVal env a = wordVal env b`. Cost: `⟨n, n⟩`. -/
def isEqWord {n : ℕ} (a b : Word n) : Circuit K Wire :=
  isZeroWord (xorWord a b)

theorem isEqWord_cost {n : ℕ} (a b : Word n) : CostIs (isEqWord a b) ⟨n, n⟩ :=
  isZeroWord_cost (xorWord a b)

theorem isEqWord_elab {n : ℕ} (a b : Word n) : ElabSpec (isEqWord a b) n :=
  isZeroWord_elab (xorWord a b)

theorem isEqWord_checked {aff : Prop} {n : ℕ} (a b : Word n)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (isEqWord a b) Affine :=
  isZeroWord_checked (xorWord a b) (fun h => affine_xorWord (ha h) (hb h))

theorem isEqWord_safe {n k : ℕ} (a b : Word n) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (isEqWord a b) (fun m r => Reads m r) :=
  isZeroWord_safe (xorWord a b) (reads_xorWord ha hb)

theorem isEqWord_sound (env : Environment K) {n : ℕ} (a b : Word n) :
    soundJudge env (isEqWord a b) (fun r => r.eval env = 1 ↔ wordVal env a = wordVal env b) :=
  soundJudge.weaken (isZeroWord_sound env (xorWord a b)) fun r hr => by
    rw [hr, wordVal_xor_eq_zero_iff]

theorem isEqWord_complete (env : ProverEnvironment K) {n : ℕ} (a b : Word n) :
    completeJudge env (isEqWord a b) (fun r =>
      r.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment a = wordVal env.toEnvironment b) :=
  completeJudge.weaken (isZeroWord_complete env (xorWord a b)) fun r hr => by
    rw [hr, wordVal_xor_eq_zero_iff]

/-- Multiplexes two `MontWire` values: if `s = 1` then `x` else `y`. Cost: `⟨509, 509⟩`. -/
def muxMont (s : Wire) (x y : MontWire) : Circuit K MontWire := do
  let u ← muxWord s x.1 y.1
  let v ← muxWord s x.2.1 y.2.1
  let inf ← muxGate s x.2.2 y.2.2
  pure (u, v, inf)

theorem muxMont_cost (s : Wire) (x y : MontWire) : CostIs (muxMont s x y) ⟨509, 509⟩ :=
  costIs_eq
    (CostIs.bind (muxWord_cost s x.1 y.1) fun _ =>
     CostIs.bind (muxWord_cost s x.2.1 y.2.1) fun _ =>
     CostIs.bind (muxGate_cost s x.2.2 y.2.2) fun _ =>
     CostIs.pure _)
    (by simp only [count_add_mk, Count.zero])

theorem muxMont_elab (s : Wire) (x y : MontWire) : ElabSpec (muxMont s x y) 509 :=
  ElabSpec.eq
    (ElabSpec.bind (muxWord_elab s x.1 y.1) fun _ =>
     ElabSpec.bind (muxWord_elab s x.2.1 y.2.1) fun _ =>
     ElabSpec.bind (muxGate_elab s x.2.2 y.2.2) fun _ =>
     ElabSpec.pure _)
    (by omega)

theorem muxMont_checked {aff : Prop} (s : Wire) (x y : MontWire)
    (hs : aff → Affine s) (hx : aff → AffineM x) (hy : aff → AffineM y) :
    Checked aff (muxMont s x y) AffineM :=
  Checked.bind (muxWord_checked s x.1 y.1 hs (fun h => (hx h).1) (fun h => (hy h).1)) fun u hu =>
  Checked.bind (muxWord_checked s x.2.1 y.2.1 hs (fun h => (hx h).2.1) (fun h => (hy h).2.1)) fun v hv =>
  Checked.bind (muxGate_checked s x.2.2 y.2.2 hs (fun h => (hx h).2.2) (fun h => (hy h).2.2)) fun inf hinf =>
  Checked.pure (u, v, inf) fun h => ⟨hu h, hv h, hinf h⟩

theorem muxMont_safe {k : ℕ} (s : Wire) (x y : MontWire)
    (hs : Reads k s) (hx : ReadsM k x) (hy : ReadsM k y) :
    Safe k (muxMont s x y) (fun m r => ReadsM m r) :=
  Safe.bind (muxWord_safe s x.1 y.1 hs hx.1 hy.1) fun _ hm1 u hu =>
  Safe.bind (muxWord_safe s x.2.1 y.2.1 (hs.mono hm1) (readsW_mono hx.2.1 hm1) (readsW_mono hy.2.1 hm1))
    fun _ hm2 v hv =>
  Safe.bind (muxGate_safe s x.2.2 y.2.2 (hs.mono (le_trans hm1 hm2))
    (hx.2.2.mono (le_trans hm1 hm2)) (hy.2.2.mono (le_trans hm1 hm2))) fun _ hm3 inf hinf =>
  Safe.pure (u, v, inf) fun _ hk =>
    ⟨readsW_mono hu (le_trans (le_trans hm2 hm3) hk),
     readsW_mono hv (le_trans hm3 hk),
     hinf.mono hk⟩

theorem muxMont_sound (env : Environment K) (s : Wire) (x y : MontWire) :
    soundJudge env (muxMont s x y) (fun r =>
      wordVal env r.1 = (if s.eval env = 1 then wordVal env x.1 else wordVal env y.1) ∧
      wordVal env r.2.1 = (if s.eval env = 1 then wordVal env x.2.1 else wordVal env y.2.1) ∧
      r.2.2.eval env = (if s.eval env = 1 then x.2.2.eval env else y.2.2.eval env)) :=
  soundJudge.bind (muxWord_sound env s x.1 y.1) fun u hu =>
  soundJudge.bind (muxWord_sound env s x.2.1 y.2.1) fun v hv =>
  soundJudge.bind (muxGate_sound env s x.2.2 y.2.2) fun inf hinf =>
  soundJudge.pure (u, v, inf) ⟨hu, hv, hinf⟩

theorem muxMont_complete (env : ProverEnvironment K) (s : Wire) (x y : MontWire) :
    completeJudge env (muxMont s x y) (fun r =>
      wordVal env.toEnvironment r.1 =
        (if s.eval env.toEnvironment = 1 then wordVal env.toEnvironment x.1 else wordVal env.toEnvironment y.1) ∧
      wordVal env.toEnvironment r.2.1 =
        (if s.eval env.toEnvironment = 1 then wordVal env.toEnvironment x.2.1 else wordVal env.toEnvironment y.2.1) ∧
      r.2.2.eval env.toEnvironment =
        (if s.eval env.toEnvironment = 1 then x.2.2.eval env.toEnvironment else y.2.2.eval env.toEnvironment)) :=
  completeJudge.bind (muxWord_complete env s x.1 y.1) fun u hu =>
  completeJudge.bind (muxWord_complete env s x.2.1 y.2.1) fun v hv =>
  completeJudge.bind (muxGate_complete env s x.2.2 y.2.2) fun inf hinf =>
  completeJudge.pure (u, v, inf) ⟨hu, hv, hinf⟩

/-! ## 3. Modular addition, doubling, and small-constant multiplication mod `q` -/

def truncWord {n : ℕ} (w : Word (n + 1)) : Word n :=
  Vector.ofFn fun i : Fin n => w[i.val]'(by omega)

def trunc254 (w : Word 255) : Word 254 := truncWord w

private theorem wordVal_truncWord_of_lt (env : Environment K) {n : ℕ} (w : Word (n + 1))
    (hlt : wordVal env w < 2 ^ n) : wordVal env (truncWord w) = wordVal env w := by
  have hsum : wordVal env w = wordVal env (truncWord w) + (w[n].eval env).val * 2 ^ n := by
    rw [wordVal_eq_sum env w, wordVal_eq_sum env (truncWord w), Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      have hi'' : i < n + 1 := by omega
      simp [truncWord, Vector.getElem?_eq_getElem hi', Vector.getElem?_eq_getElem hi'']
    · simp [Vector.getElem?_eq_getElem (show n < n + 1 by omega)]
  have hb0 : (w[n].eval env).val = 0 := by
    by_contra hne
    have h1 : 1 ≤ (w[n].eval env).val := Nat.one_le_iff_ne_zero.mpr hne
    have h2 : 2 ^ n ≤ (w[n].eval env).val * 2 ^ n := Nat.le_mul_of_pos_left (2 ^ n) h1
    exact Nat.not_lt_of_ge (le_trans h2 (Nat.le_add_left _ _)) (hsum ▸ hlt)
  rw [hb0, Nat.zero_mul, add_zero] at hsum
  exact hsum.symm

private theorem wordVal_trunc254_of_lt (env : Environment K) (w : Word 255)
    (hlt : wordVal env w < 2 ^ 254) : wordVal env (trunc254 w) = wordVal env w :=
  wordVal_truncWord_of_lt env w hlt

private theorem affine_trunc254 {w : Word 255} (hw : GF2Core.AffineW w) :
    GF2Core.AffineW (trunc254 w) := fun i hi => by
  simp only [trunc254, truncWord, Vector.getElem_ofFn]; exact hw i (by omega)

private theorem reads_trunc254 {k : ℕ} {w : Word 255} (hw : ReadsW k w) :
    ReadsW k (trunc254 w) := fun i hi => by
  simp only [trunc254, truncWord, Vector.getElem_ofFn]; exact hw i (by omega)

/-- Reduces a 255-bit word `s < 2 * q` modulo `q`. Cost: `⟨509, 509⟩`. -/
def reduce255ModQ (s : Word 255) : Circuit K (Word 254) := do
  let d ← subWord s (constWord 255 q)
  muxWord d.2 (trunc254 d.1) (trunc254 s)

theorem reduce255ModQ_cost (s : Word 255) : CostIs (reduce255ModQ s) ⟨509, 509⟩ :=
  costIs_eq
    (CostIs.bind (subWord_cost s (constWord 255 q)) fun d =>
     muxWord_cost d.2 (trunc254 d.1) (trunc254 s))
    (by simp only [count_add_mk])

theorem reduce255ModQ_elab (s : Word 255) : ElabSpec (reduce255ModQ s) 509 :=
  ElabSpec.eq
    (ElabSpec.bind (subWord_elab s (constWord 255 q)) fun d =>
     muxWord_elab d.2 (trunc254 d.1) (trunc254 s))
    (by omega)

theorem reduce255ModQ_checked {aff : Prop} (s : Word 255) (hs : aff → GF2Core.AffineW s) :
    Checked aff (reduce255ModQ s) GF2Core.AffineW :=
  Checked.bind (subWord_checked s (constWord 255 q) hs (fun _ => affine_constWord 255 q)) fun d hd =>
  muxWord_checked d.2 (trunc254 d.1) (trunc254 s)
    (fun h => (hd h).2) (fun h => affine_trunc254 (hd h).1) (fun h => affine_trunc254 (hs h))

theorem reduce255ModQ_safe {k : ℕ} (s : Word 255) (hs : ReadsW k s) :
    Safe k (reduce255ModQ s) (fun m r => ReadsW m r) :=
  Safe.bind (subWord_safe s (constWord 255 q) hs (reads_constWord k 255 q)) fun _ hm d hd =>
  muxWord_safe d.2 (trunc254 d.1) (trunc254 s)
    hd.2 (reads_trunc254 hd.1) (reads_trunc254 (readsW_mono hs hm))

private theorem reduce255ModQ_val_helper {sv dv : ℕ} {ge : K}
    (hsv : sv < 2 * q) (hsub : sv + 2 ^ 255 = dv + q + 2 ^ 255 * ge.val) (hdv : dv < 2 ^ 255) :
    (ge = 1 ↔ sv ≥ q) ∧
    (if ge = 1 then dv = sv - q ∧ dv < q else sv < q) := by
  have hq254 : q < 2 ^ 254 := q_lt_254
  have hq255 : q < 2 ^ 255 := lt_trans hq254 (by decide)
  rcases f2_cases ge with rfl | rfl
  · simp only [ZMod.val_zero, Nat.mul_zero, add_zero] at hsub
    have hlt : sv < q := by omega
    refine ⟨by simp [show ¬(sv ≥ q) by omega], by simp [hlt]⟩
  · simp only [ZMod.val_one, Nat.mul_one] at hsub
    have hge : sv ≥ q := by omega
    have hd : dv = sv - q := by omega
    have hdlt : dv < q := by omega
    refine ⟨by simp [hge], by simp only [↓reduceIte]; exact ⟨hd, hdlt⟩⟩

theorem reduce255ModQ_sound (env : Environment K) (s : Word 255)
    (hs : wordVal env s < 2 * q) :
    soundJudge env (reduce255ModQ s) (fun r =>
      wordVal env r = (if wordVal env s ≥ q then wordVal env s - q else wordVal env s) ∧
      wordVal env r < q ∧ (wordVal env r : Fq) = (wordVal env s : Fq)) :=
  soundJudge.bind (subWord_sound env s (constWord 255 q)) fun d hd =>
  soundJudge.weaken (muxWord_sound env d.2 (trunc254 d.1) (trunc254 s)) fun r hr => by
    have hq255 : q < 2 ^ 255 := lt_trans q_lt_254 (by decide)
    rw [wordVal_constWord, Nat.mod_eq_of_lt hq255] at hd
    have ⟨hiff, hcase⟩ := reduce255ModQ_val_helper hs hd (wordVal_lt env d.1)
    by_cases hge : d.2.eval env = 1
    · have hge' : wordVal env s ≥ q := hiff.mp hge
      simp only [hge, ↓reduceIte] at hr hcase
      have htrunc : wordVal env (trunc254 d.1) = wordVal env d.1 :=
        wordVal_trunc254_of_lt env d.1 (lt_trans hcase.2 q_lt_254)
      rw [hr, htrunc, hcase.1]
      refine ⟨by simp [hge'], by omega, ?_⟩
      have h : wordVal env s - q + q = wordVal env s := Nat.sub_add_cancel hge'
      have hc := congrArg (Nat.cast : ℕ → Fq) h
      rw [Nat.cast_add, q_cast_zero, add_zero] at hc
      exact hc
    · have hlt' : ¬(wordVal env s ≥ q) := fun h => hge (hiff.mpr h)
      simp only [hge, ↓reduceIte] at hr hcase
      have htrunc : wordVal env (trunc254 s) = wordVal env s :=
        wordVal_trunc254_of_lt env s (lt_trans hcase q_lt_254)
      rw [hr, htrunc]
      exact ⟨by simp [hlt'], hcase, rfl⟩

theorem reduce255ModQ_complete (env : ProverEnvironment K) (s : Word 255)
    (hs : wordVal env.toEnvironment s < 2 * q) :
    completeJudge env (reduce255ModQ s) (fun r =>
      wordVal env.toEnvironment r =
        (if wordVal env.toEnvironment s ≥ q then wordVal env.toEnvironment s - q else wordVal env.toEnvironment s) ∧
      wordVal env.toEnvironment r < q ∧
      (wordVal env.toEnvironment r : Fq) = (wordVal env.toEnvironment s : Fq)) :=
  completeJudge.bind (subWord_complete env s (constWord 255 q)) fun d hd =>
  completeJudge.weaken (muxWord_complete env d.2 (trunc254 d.1) (trunc254 s)) fun r hr => by
    have hq255 : q < 2 ^ 255 := lt_trans q_lt_254 (by decide)
    rw [wordVal_constWord, Nat.mod_eq_of_lt hq255] at hd
    have ⟨hiff, hcase⟩ := reduce255ModQ_val_helper hs hd (wordVal_lt env.toEnvironment d.1)
    by_cases hge : d.2.eval env.toEnvironment = 1
    · have hge' : wordVal env.toEnvironment s ≥ q := hiff.mp hge
      simp only [hge, ↓reduceIte] at hr hcase
      have htrunc : wordVal env.toEnvironment (trunc254 d.1) = wordVal env.toEnvironment d.1 :=
        wordVal_trunc254_of_lt env.toEnvironment d.1 (lt_trans hcase.2 q_lt_254)
      rw [hr, htrunc, hcase.1]
      refine ⟨by simp [hge'], by omega, ?_⟩
      have h : wordVal env.toEnvironment s - q + q = wordVal env.toEnvironment s := Nat.sub_add_cancel hge'
      have hc := congrArg (Nat.cast : ℕ → Fq) h
      rw [Nat.cast_add, q_cast_zero, add_zero] at hc
      exact hc
    · have hlt' : ¬(wordVal env.toEnvironment s ≥ q) := fun h => hge (hiff.mpr h)
      simp only [hge, ↓reduceIte] at hr hcase
      have htrunc : wordVal env.toEnvironment (trunc254 s) = wordVal env.toEnvironment s :=
        wordVal_trunc254_of_lt env.toEnvironment s (lt_trans hcase q_lt_254)
      rw [hr, htrunc]
      exact ⟨by simp [hlt'], hcase, rfl⟩

/-- Modular addition `(a + b) mod q` for `a, b < q`. Cost: `⟨763, 763⟩`. -/
def modAddQ (a b : Word 254) : Circuit K (Word 254) := do
  let s ← addWord a b
  reduce255ModQ s

theorem modAddQ_cost (a b : Word 254) : CostIs (modAddQ a b) ⟨763, 763⟩ :=
  costIs_eq (CostIs.bind (addWord_cost a b) fun s => reduce255ModQ_cost s)
    (by simp only [count_add_mk])

theorem modAddQ_elab (a b : Word 254) : ElabSpec (modAddQ a b) 763 :=
  ElabSpec.eq (ElabSpec.bind (addWord_elab a b) fun s => reduce255ModQ_elab s) (by omega)

theorem modAddQ_checked {aff : Prop} (a b : Word 254)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (modAddQ a b) GF2Core.AffineW :=
  Checked.bind (addWord_checked a b ha hb) fun s hs => reduce255ModQ_checked s hs

theorem modAddQ_safe {k : ℕ} (a b : Word 254) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (modAddQ a b) (fun m r => ReadsW m r) :=
  Safe.bind (addWord_safe a b ha hb) fun _ _ s hs => reduce255ModQ_safe s hs

theorem modAddQ_sound (env : Environment K) (a b : Word 254)
    (ha : wordVal env a < q) (hb : wordVal env b < q) :
    soundJudge env (modAddQ a b) (fun r =>
      wordVal env r < q ∧ (wordVal env r : Fq) = (wordVal env a : Fq) + (wordVal env b : Fq)) :=
  soundJudge.bind (addWord_sound env a b) fun s hs =>
  soundJudge.weaken (reduce255ModQ_sound env s (by omega)) fun r hr => by
    refine ⟨hr.2.1, ?_⟩
    rw [hr.2.2, hs, Nat.cast_add]

theorem modAddQ_complete (env : ProverEnvironment K) (a b : Word 254)
    (ha : wordVal env.toEnvironment a < q) (hb : wordVal env.toEnvironment b < q) :
    completeJudge env (modAddQ a b) (fun r =>
      wordVal env.toEnvironment r < q ∧
      (wordVal env.toEnvironment r : Fq) =
        (wordVal env.toEnvironment a : Fq) + (wordVal env.toEnvironment b : Fq)) :=
  completeJudge.bind (addWord_complete env a b) fun s hs =>
  completeJudge.weaken (reduce255ModQ_complete env s (by omega)) fun r hr => by
    refine ⟨hr.2.1, ?_⟩
    rw [hr.2.2, hs, Nat.cast_add]

def shl1Word (a : Word 254) : Word 255 :=
  Vector.ofFn fun i : Fin 255 => if h : i.val = 0 then (0 : Wire) else a[i.val - 1]'(by omega)

private theorem wordVal_shl1 (env : Environment K) (a : Word 254) :
    wordVal env (shl1Word a) = 2 * wordVal env a := by
  rw [wordVal_eq_sum env (shl1Word a), wordVal_eq_sum env a, Finset.sum_range_succ']
  simp only [Vector.getElem?_eq_getElem (show 0 < 255 by omega), Option.getD_some,
    shl1Word, Vector.getElem_ofFn, ↓reduceDIte, Expression.eval, ZMod.val_zero, Nat.zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < 254 := Finset.mem_range.mp hi
  have hi'' : i + 1 < 255 := by omega
  simp only [Vector.getElem?_eq_getElem hi', Vector.getElem?_eq_getElem hi'',
    Option.getD_some, Vector.getElem_ofFn, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceDIte, Nat.add_sub_cancel, pow_succ]
  ring

private theorem affine_shl1 {a : Word 254} (ha : GF2Core.AffineW a) :
    GF2Core.AffineW (shl1Word a) := fun i hi => by
  simp only [shl1Word, Vector.getElem_ofFn]
  split_ifs
  · exact affine_const 0
  · exact ha (i - 1) (by omega)

private theorem reads_shl1 {k : ℕ} {a : Word 254} (ha : ReadsW k a) :
    ReadsW k (shl1Word a) := fun i hi => by
  simp only [shl1Word, Vector.getElem_ofFn]
  split_ifs
  · exact Reads.const k 0
  · exact ha (i - 1) (by omega)

/-- Modular doubling `(2 * a) mod q` for `a < q`. Cost: `⟨509, 509⟩`. -/
def modDoubleQ (a : Word 254) : Circuit K (Word 254) :=
  reduce255ModQ (shl1Word a)

theorem modDoubleQ_cost (a : Word 254) : CostIs (modDoubleQ a) ⟨509, 509⟩ :=
  reduce255ModQ_cost _

theorem modDoubleQ_elab (a : Word 254) : ElabSpec (modDoubleQ a) 509 :=
  reduce255ModQ_elab _

theorem modDoubleQ_checked {aff : Prop} (a : Word 254) (ha : aff → GF2Core.AffineW a) :
    Checked aff (modDoubleQ a) GF2Core.AffineW :=
  reduce255ModQ_checked _ (fun h => affine_shl1 (ha h))

theorem modDoubleQ_safe {k : ℕ} (a : Word 254) (ha : ReadsW k a) :
    Safe k (modDoubleQ a) (fun m r => ReadsW m r) :=
  reduce255ModQ_safe _ (reads_shl1 ha)

theorem modDoubleQ_sound (env : Environment K) (a : Word 254) (ha : wordVal env a < q) :
    soundJudge env (modDoubleQ a) (fun r =>
      wordVal env r < q ∧ (wordVal env r : Fq) = 2 * (wordVal env a : Fq)) :=
  soundJudge.weaken (reduce255ModQ_sound env _ (by rw [wordVal_shl1]; omega)) fun r hr => by
    refine ⟨hr.2.1, ?_⟩
    rw [hr.2.2, wordVal_shl1, Nat.cast_mul, Nat.cast_ofNat]

theorem modDoubleQ_complete (env : ProverEnvironment K) (a : Word 254)
    (ha : wordVal env.toEnvironment a < q) :
    completeJudge env (modDoubleQ a) (fun r =>
      wordVal env.toEnvironment r < q ∧
      (wordVal env.toEnvironment r : Fq) = 2 * (wordVal env.toEnvironment a : Fq)) :=
  completeJudge.weaken (reduce255ModQ_complete env _ (by rw [wordVal_shl1]; omega)) fun r hr => by
    refine ⟨hr.2.1, ?_⟩
    rw [hr.2.2, wordVal_shl1, Nat.cast_mul, Nat.cast_ofNat]

attribute [local irreducible] reduce255ModQ modAddQ modDoubleQ

/-- Constant multiplication by `bits` (MSB-first list of bits) via double-and-add mod `q`. -/
def bitsNat : List Bool → ℕ → ℕ
  | [], acc => acc
  | false :: rest, acc => bitsNat rest (2 * acc)
  | true :: rest, acc => bitsNat rest (2 * acc + 1)

def modMulBitsCost : List Bool → ℕ
  | [] => 0
  | b :: rest => 509 + (if b then 763 else 0) + modMulBitsCost rest

def modMulBitsAux (a : Word 254) : List Bool → Word 254 → Circuit K (Word 254)
  | [], acc => pure acc
  | false :: rest, acc => do
    let d ← modDoubleQ acc
    modMulBitsAux a rest d
  | true :: rest, acc => do
    let d ← modDoubleQ acc
    let s ← modAddQ d a
    modMulBitsAux a rest s

theorem modMulBitsAux_cost (a : Word 254) : ∀ (bs : List Bool) (acc : Word 254),
    CostIs (modMulBitsAux a bs acc) ⟨modMulBitsCost bs, modMulBitsCost bs⟩
  | [], acc => CostIs.pure acc
  | false :: rest, acc =>
    costIs_eq (CostIs.bind (modDoubleQ_cost acc) fun d => modMulBitsAux_cost a rest d)
      (by simp only [modMulBitsCost, Bool.false_eq_true, ↓reduceIte, add_zero, count_add_mk])
  | true :: rest, acc =>
    costIs_eq
      (CostIs.bind (modDoubleQ_cost acc) fun d =>
       CostIs.bind (modAddQ_cost d a) fun s => modMulBitsAux_cost a rest s)
      (by simp only [modMulBitsCost, ↓reduceIte, count_add_mk]; congr 1 <;> omega)

theorem modMulBitsAux_elab (a : Word 254) : ∀ (bs : List Bool) (acc : Word 254),
    ElabSpec (modMulBitsAux a bs acc) (modMulBitsCost bs)
  | [], acc => ElabSpec.pure acc
  | false :: rest, acc =>
    ElabSpec.eq (ElabSpec.bind (modDoubleQ_elab acc) fun d => modMulBitsAux_elab a rest d)
      (by simp [modMulBitsCost])
  | true :: rest, acc =>
    ElabSpec.eq
      (ElabSpec.bind (modDoubleQ_elab acc) fun d =>
       ElabSpec.bind (modAddQ_elab d a) fun s => modMulBitsAux_elab a rest s)
      (by simp [modMulBitsCost]; omega)

theorem modMulBitsAux_checked {aff : Prop} (a : Word 254) (ha : aff → GF2Core.AffineW a) :
    ∀ (bs : List Bool) (acc : Word 254) (_hacc : aff → GF2Core.AffineW acc),
    Checked aff (modMulBitsAux a bs acc) GF2Core.AffineW
  | [], acc, hacc => Checked.pure acc hacc
  | false :: rest, acc, hacc =>
    Checked.bind (modDoubleQ_checked acc hacc) fun d hd => modMulBitsAux_checked a ha rest d hd
  | true :: rest, acc, hacc =>
    Checked.bind (modDoubleQ_checked acc hacc) fun d hd =>
    Checked.bind (modAddQ_checked d a hd ha) fun s hs => modMulBitsAux_checked a ha rest s hs

theorem modMulBitsAux_safe : ∀ (bs : List Bool) {k : ℕ} (a acc : Word 254)
    (_ha : ReadsW k a) (_hacc : ReadsW k acc),
    Safe k (modMulBitsAux a bs acc) (fun m r => ReadsW m r)
  | [], _, _, acc, _, hacc => Safe.pure acc fun _ hk => readsW_mono hacc hk
  | false :: rest, _, a, acc, ha, hacc =>
    Safe.bind (modDoubleQ_safe acc hacc) fun _ hm d hd =>
    modMulBitsAux_safe rest a d (readsW_mono ha hm) hd
  | true :: rest, _, a, acc, ha, hacc =>
    Safe.bind (modDoubleQ_safe acc hacc) fun _ hm1 d hd =>
    Safe.bind (modAddQ_safe d a hd (readsW_mono ha hm1)) fun _ hm2 s hs =>
    modMulBitsAux_safe rest a s (readsW_mono ha (le_trans hm1 hm2)) hs

theorem modMulBitsAux_sound (env : Environment K) (a : Word 254) (ha : wordVal env a < q)
    (bs : List Bool) (acc : Word 254) (c : ℕ)
    (hacc : wordVal env acc < q) (hval : (wordVal env acc : Fq) = (c : Fq) * (wordVal env a : Fq)) :
    soundJudge env (modMulBitsAux a bs acc) (fun r =>
      wordVal env r < q ∧ (wordVal env r : Fq) = (bitsNat bs c : Fq) * (wordVal env a : Fq)) := by
  induction bs generalizing acc c with
  | nil => exact soundJudge.pure acc ⟨hacc, hval⟩
  | cons b rest ih =>
    cases b with
    | false =>
      exact soundJudge.bind (modDoubleQ_sound env acc hacc) fun d hd =>
        ih d (2 * c) hd.1 (by
          have h2 : (2 * c : ℕ) = c + c := Nat.two_mul c
          rw [hd.2, hval, h2, Nat.cast_add, add_mul, two_mul])
    | true =>
      exact soundJudge.bind (modDoubleQ_sound env acc hacc) fun d hd =>
        soundJudge.bind (modAddQ_sound env d a hd.1 ha) fun s hs =>
          ih s (2 * c + 1) hs.1 (by
            have h2 : (2 * c : ℕ) = c + c := Nat.two_mul c
            rw [hs.2, hd.2, hval, Nat.cast_add, h2, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, two_mul])

theorem modMulBitsAux_complete (env : ProverEnvironment K) (a : Word 254)
    (ha : wordVal env.toEnvironment a < q)
    (bs : List Bool) (acc : Word 254) (c : ℕ)
    (hacc : wordVal env.toEnvironment acc < q)
    (hval : (wordVal env.toEnvironment acc : Fq) = (c : Fq) * (wordVal env.toEnvironment a : Fq)) :
    completeJudge env (modMulBitsAux a bs acc) (fun r =>
      wordVal env.toEnvironment r < q ∧
      (wordVal env.toEnvironment r : Fq) = (bitsNat bs c : Fq) * (wordVal env.toEnvironment a : Fq)) := by
  induction bs generalizing acc c with
  | nil => exact completeJudge.pure acc ⟨hacc, hval⟩
  | cons b rest ih =>
    cases b with
    | false =>
      exact completeJudge.bind (modDoubleQ_complete env acc hacc) fun d hd =>
        ih d (2 * c) hd.1 (by
          have h2 : (2 * c : ℕ) = c + c := Nat.two_mul c
          rw [hd.2, hval, h2, Nat.cast_add, add_mul, two_mul])
    | true =>
      exact completeJudge.bind (modDoubleQ_complete env acc hacc) fun d hd =>
        completeJudge.bind (modAddQ_complete env d a hd.1 ha) fun s hs =>
          ih s (2 * c + 1) hs.1 (by
            have h2 : (2 * c : ℕ) = c + c := Nat.two_mul c
            rw [hs.2, hd.2, hval, Nat.cast_add, h2, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, two_mul])

/-- Binary bits of `2 * A_mont = 337396` after the leading 1:
    `337396 = 0b1010010010111110100`. -/
def twoABits : List Bool :=
  [false, true, false, false, true, false, false, true, false,
   true, true, true, true, true, false, true, false, false]

theorem bitsNat_twoABits : bitsNat twoABits 1 = 2 * montANat := by decide

def modMul2AQCost : ℕ := modMulBitsCost twoABits

/-- Computes `2 * A_mont * a mod q` for `a < q`. -/
def modMul2AQ (a : Word 254) : Circuit K (Word 254) :=
  modMulBitsAux a twoABits a

theorem modMul2AQ_cost (a : Word 254) : CostIs (modMul2AQ a) ⟨modMul2AQCost, modMul2AQCost⟩ :=
  modMulBitsAux_cost a twoABits a

theorem modMul2AQ_elab (a : Word 254) : ElabSpec (modMul2AQ a) modMul2AQCost :=
  modMulBitsAux_elab a twoABits a

theorem modMul2AQ_checked {aff : Prop} (a : Word 254) (ha : aff → GF2Core.AffineW a) :
    Checked aff (modMul2AQ a) GF2Core.AffineW :=
  modMulBitsAux_checked a ha twoABits a ha

theorem modMul2AQ_safe {k : ℕ} (a : Word 254) (ha : ReadsW k a) :
    Safe k (modMul2AQ a) (fun m r => ReadsW m r) :=
  modMulBitsAux_safe twoABits a a ha ha

theorem modMul2AQ_sound (env : Environment K) (a : Word 254) (ha : wordVal env a < q) :
    soundJudge env (modMul2AQ a) (fun r =>
      wordVal env r < q ∧ (wordVal env r : Fq) = 2 * A_mont * (wordVal env a : Fq)) :=
  soundJudge.weaken (modMulBitsAux_sound env a ha twoABits a 1 ha (by rw [Nat.cast_one, one_mul])) fun r hr => by
    refine ⟨hr.1, ?_⟩
    rw [hr.2, bitsNat_twoABits, Nat.cast_mul, Nat.cast_ofNat, montANat_eq]

theorem modMul2AQ_complete (env : ProverEnvironment K) (a : Word 254)
    (ha : wordVal env.toEnvironment a < q) :
    completeJudge env (modMul2AQ a) (fun r =>
      wordVal env.toEnvironment r < q ∧
      (wordVal env.toEnvironment r : Fq) = 2 * A_mont * (wordVal env.toEnvironment a : Fq)) :=
  completeJudge.weaken (modMulBitsAux_complete env a ha twoABits a 1 ha (by rw [Nat.cast_one, one_mul])) fun r hr => by
    refine ⟨hr.1, ?_⟩
    rw [hr.2, bitsNat_twoABits, Nat.cast_mul, Nat.cast_ofNat, montANat_eq]

/-! ## 4. Nondeterministic 509-bit witness & modular mul/sqr/x3/y3 assertions -/

def split509 (w : Word 509) : Word 254 × Word 255 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 255 => w[254 + i.val]'(by omega))

def witnessPair509 (ir : Witgen.WitgenIR K 509) : Circuit K (Word 254 × Word 255) := do
  let w ← allocWord 509 ir
  pure (split509 w)

theorem witnessPair509_cost (ir : Witgen.WitgenIR K 509) :
    CostIs (witnessPair509 ir) ⟨509, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost 509 ir) fun _ => CostIs.pure _) (count_add_zero _)

theorem witnessPair509_elab (ir : Witgen.WitgenIR K 509) :
    ElabSpec (witnessPair509 ir) 509 :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 509 ir) fun _ => ElabSpec.pure _) (by omega)

theorem witnessPair509_checked {aff : Prop} (ir : Witgen.WitgenIR K 509) (hir : IsIR ir) :
    Checked aff (witnessPair509 ir) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 509 ir hir) fun w hw =>
  Checked.pure (split509 w) fun h =>
    ⟨fun i hi => by simp only [split509, Vector.getElem_ofFn]; exact hw h i (by omega),
     fun i hi => by simp only [split509, Vector.getElem_ofFn]; exact hw h (254 + i) (by omega)⟩

theorem witnessPair509_safe {m : ℕ} (ir : Witgen.WitgenIR K 509)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (witnessPair509 ir) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (allocWord_safe ir hir) fun _ _ w hw =>
  Safe.pure (split509 w) fun _ hk =>
    ⟨fun i hi => by simp only [split509, Vector.getElem_ofFn]; exact (hw i (by omega)).mono hk,
     fun i hi => by simp only [split509, Vector.getElem_ofFn]; exact (hw (254 + i) (by omega)).mono hk⟩

theorem witnessPair509_sound (env : Environment K) (ir : Witgen.WitgenIR K 509) :
    soundJudge env (witnessPair509 ir) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 509 ir) fun _ _ => soundJudge.pure _ trivial

theorem witnessPair509_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 509)
    {va vb : ℕ} (hva : va < 2 ^ 254) (hvb : vb < 2 ^ 255)
    (heval : ir.eval env = pairBitsVec va vb) :
    completeJudge env (witnessPair509 ir) (fun r =>
      wordVal env.toEnvironment r.1 = va ∧ wordVal env.toEnvironment r.2 = vb) :=
  completeJudge.bind (allocWord_complete env 509 ir) fun w hw =>
  completeJudge.pure (split509 w) (by
    have hbit : ∀ i (hi : i < 509), w[i].eval env.toEnvironment = (pairBitsVec va vb)[i] := by
      intro i hi
      have := congrArg (fun v : Vector K 509 => v[i]) (hw.trans heval)
      simpa using this
    exact ⟨wordVal_pairBits_fst env.toEnvironment hva hbit,
           wordVal_pairBits_snd env.toEnvironment hvb hbit⟩)

/-! ## 4b. Nondeterministic 508-bit witness allocator -/

def split508 (w : Word 508) : Word 254 × Word 254 :=
  (Vector.ofFn fun i : Fin 254 => w[i.val]'(by omega),
   Vector.ofFn fun i : Fin 254 => w[254 + i.val]'(by omega))

def witnessPair508 (ir : Witgen.WitgenIR K 508) : Circuit K (Word 254 × Word 254) := do
  let w ← allocWord 508 ir
  pure (split508 w)

theorem witnessPair508_cost (ir : Witgen.WitgenIR K 508) :
    CostIs (witnessPair508 ir) ⟨508, 0⟩ :=
  costIs_eq (CostIs.bind (allocWord_cost 508 ir) fun _ => CostIs.pure _) (count_add_zero _)

theorem witnessPair508_elab (ir : Witgen.WitgenIR K 508) :
    ElabSpec (witnessPair508 ir) 508 :=
  ElabSpec.eq (ElabSpec.bind (allocWord_elab 508 ir) fun _ => ElabSpec.pure _) (by omega)

theorem witnessPair508_checked {aff : Prop} (ir : Witgen.WitgenIR K 508) (hir : IsIR ir) :
    Checked aff (witnessPair508 ir) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (allocWord_checked 508 ir hir) fun w hw =>
  Checked.pure (split508 w) fun h =>
    ⟨fun i hi => by simp only [split508, Vector.getElem_ofFn]; exact hw h i (by omega),
     fun i hi => by simp only [split508, Vector.getElem_ofFn]; exact hw h (254 + i) (by omega)⟩

theorem witnessPair508_safe {m : ℕ} (ir : Witgen.WitgenIR K 508)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (witnessPair508 ir) (fun k r => ReadsW k r.1 ∧ ReadsW k r.2) :=
  Safe.bind (allocWord_safe ir hir) fun _ _ w hw =>
  Safe.pure (split508 w) fun _ hk =>
    ⟨fun i hi => by simp only [split508, Vector.getElem_ofFn]; exact (hw i (by omega)).mono hk,
     fun i hi => by simp only [split508, Vector.getElem_ofFn]; exact (hw (254 + i) (by omega)).mono hk⟩

theorem witnessPair508_sound (env : Environment K) (ir : Witgen.WitgenIR K 508) :
    soundJudge env (witnessPair508 ir) (fun _ => True) :=
  soundJudge.bind (allocWord_sound env 508 ir) fun _ _ => soundJudge.pure _ trivial

theorem witnessPair508_complete (env : ProverEnvironment K) (ir : Witgen.WitgenIR K 508)
    {va vb : ℕ} (hva : va < 2 ^ 254) (hvb : vb < 2 ^ 254)
    (heval : ir.eval env = pairBitsVec508 va vb) :
    completeJudge env (witnessPair508 ir) (fun r =>
      wordVal env.toEnvironment r.1 = va ∧ wordVal env.toEnvironment r.2 = vb) :=
  completeJudge.bind (allocWord_complete env 508 ir) fun w hw =>
  completeJudge.pure (split508 w) (by
    have hbit : ∀ i (hi : i < 508), w[i].eval env.toEnvironment = (pairBitsVec508 va vb)[i] := by
      intro i hi
      have := congrArg (fun v : Vector K 508 => v[i]) (hw.trans heval)
      simpa using this
    exact ⟨wordVal_pairBits_fst508 env.toEnvironment hva hbit,
           wordVal_pairBits_snd508 env.toEnvironment hvb hbit⟩)

private theorem pow508_add_pow256_lt_509 : 2 ^ 508 + 2 ^ 256 < 2 ^ 509 := by
  have h1 : 2 ^ 256 < 2 ^ 508 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have h2 : 2 ^ 508 + 2 ^ 508 = 2 ^ 509 := by rw [← mul_two, ← pow_succ]
  exact h2 ▸ Nat.add_lt_add_left h1 (2 ^ 508)

private theorem mul254_lt_2_508 {a b : ℕ} (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) :
    a * b < 2 ^ 508 := by
  calc a * b < 2 ^ 254 * 2 ^ 254 := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ (254 + 254) := (pow_add 2 254 254).symm

theorem zmod_eq_of_nat_mul_eq {a b k c : ℕ} (h : a * b = k * q + c) :
    (a : Fq) * (b : Fq) = (c : Fq) := by
  have hcast := congrArg (Nat.cast : ℕ → Fq) h
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, q_cast_zero, mul_zero, zero_add] at hcast
  exact hcast

private theorem carry_zero_of_lt {n v s c : ℕ} (hv : v < 2 ^ n) (h : v = s + 2 ^ n * c) : c = 0 := by
  by_contra hne
  have hge : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hne
  have hmul : 2 ^ n ≤ 2 ^ n * c := Nat.le_mul_of_pos_right _ hge
  exact Nat.not_lt_of_ge (le_trans hmul (Nat.le_add_left _ s)) (h ▸ hv)

/-- Non-pattern-matching specs for `GF2Witgen` raw functions (prevents whnf unfolding). -/
theorem divModQRaw_spec' {vnum vden : ℕ} (hnum : vnum < q) (hden : vden < q) (hne : vden ≠ 0) :
    (divModQRaw vnum vden).1 < q ∧ (divModQRaw vnum vden).2 < 2 ^ 255 ∧
    (divModQRaw vnum vden).1 * vden = (divModQRaw vnum vden).2 * q + vnum := by
  have h := divModQRaw_spec hnum hden hne
  rcases hpair : divModQRaw vnum vden with ⟨v1, v2⟩
  rw [hpair] at h; exact h

theorem mulModQRaw_spec' {va vb : ℕ} (ha : va < q) (hb : vb < q) :
    (mulModQRaw va vb).1 < q ∧ (mulModQRaw va vb).2 < 2 ^ 255 ∧
    va * vb = (mulModQRaw va vb).2 * q + (mulModQRaw va vb).1 := by
  have h := mulModQRaw_spec ha hb
  rcases hpair : mulModQRaw va vb with ⟨v1, v2⟩
  rw [hpair] at h; exact h

theorem montX3Raw_spec' {vlam vx1 vx2 : ℕ} (hlam : vlam < q) (hx1 : vx1 < q) (hx2 : vx2 < q) :
    (montX3Raw vlam vx1 vx2).1 < q ∧ (montX3Raw vlam vx1 vx2).2 < 2 ^ 255 ∧
    vlam * vlam + 4 * q = (montX3Raw vlam vx1 vx2).2 * q + (montX3Raw vlam vx1 vx2).1 + vx1 + vx2 + montANat := by
  have h := montX3Raw_spec hlam hx1 hx2
  rcases hpair : montX3Raw vlam vx1 vx2 with ⟨v1, v2⟩
  rw [hpair] at h; exact h

theorem montY3Raw_spec' {vlam vdx3 vy1 : ℕ} (hlam : vlam < q) (hdx3 : vdx3 < q) (hy1 : vy1 < q) :
    (montY3Raw vlam vdx3 vy1).1 < q ∧ (montY3Raw vlam vdx3 vy1).2 < 2 ^ 255 ∧
    vlam * vdx3 + 2 * q = (montY3Raw vlam vdx3 vy1).2 * q + (montY3Raw vlam vdx3 vy1).1 + vy1 := by
  have h := montY3Raw_spec hlam hdx3 hy1
  rcases hpair : montY3Raw vlam vdx3 vy1 with ⟨v1, v2⟩
  rw [hpair] at h; exact h

theorem eval_divModQIR_raw (num den : Word 254) (env : ProverEnvironment K) :
    (divModQIR num den).eval env =
      pairBitsVec (divModQRaw (wordVal env.toEnvironment num) (wordVal env.toEnvironment den)).1
                  (divModQRaw (wordVal env.toEnvironment num) (wordVal env.toEnvironment den)).2 :=
  eval_divModQIR num den env

theorem eval_mulModQIR_raw (a b : Word 254) (env : ProverEnvironment K) :
    (mulModQIR a b).eval env =
      pairBitsVec (mulModQRaw (wordVal env.toEnvironment a) (wordVal env.toEnvironment b)).1
                  (mulModQRaw (wordVal env.toEnvironment a) (wordVal env.toEnvironment b)).2 := by
  rw [eval_mulModQIR]; simp only [mulModQValue, mulModQRaw]

theorem eval_divModQIR508_raw (num den : Word 254) (env : ProverEnvironment K) :
    (divModQIR508 num den).eval env =
      pairBitsVec508 (divModQRaw (wordVal env.toEnvironment num) (wordVal env.toEnvironment den)).1
                     (divModQRaw (wordVal env.toEnvironment num) (wordVal env.toEnvironment den)).2 :=
  eval_divModQIR508 num den env

theorem eval_mulModQIR508_raw (a b : Word 254) (env : ProverEnvironment K) :
    (mulModQIR508 a b).eval env =
      pairBitsVec508 (mulModQRaw (wordVal env.toEnvironment a) (wordVal env.toEnvironment b)).1
                     (mulModQRaw (wordVal env.toEnvironment a) (wordVal env.toEnvironment b)).2 := by
  rw [eval_mulModQIR508]; simp only [mulModQValue508, mulModQRaw]

theorem eval_montX3IR_raw (lam x1 x2 : Word 254) (env : ProverEnvironment K) :
    (montX3IR lam x1 x2).eval env =
      pairBitsVec (montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).1
                  (montX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x2)).2 := by
  rw [eval_montX3IR]; simp only [montX3Value, montX3Raw]

theorem eval_montY3IR_raw (lam dx3 y1 : Word 254) (env : ProverEnvironment K) :
    (montY3IR lam dx3 y1).eval env =
      pairBitsVec (montY3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment dx3) (wordVal env.toEnvironment y1)).1
                  (montY3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment dx3) (wordVal env.toEnvironment y1)).2 := by
  rw [eval_montY3IR]; simp only [montY3Value, montY3Raw]

attribute [local irreducible] divModQRaw mulModQRaw montX3Raw montY3Raw



































/-! ## 5. Reusable `montX3Step` and `montY3Step` -/



































attribute [local irreducible] orGate isZeroWord isEqWord muxMont
 modMul2AQ 

end Solution.BabyJubJubScalarMulGF2.GF2MontHelpers

end

section


namespace Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- `andFold` with the affine `1 ∧ x = x` first step omitted. Cost `n - 1`. -/
def andFoldOne : {n : ℕ} → Word n → Circuit K Wire
  | 0, _ => pure (1 : Wire)
  | n + 1, w => andFold w[0] (Vector.ofFn fun i : Fin n => w[i.val + 1]'(by omega))

theorem andFoldOne_cost : ∀ {n : ℕ} (w : Word n), CostIs (andFoldOne w) ⟨n - 1, n - 1⟩
  | 0, _ => CostIs.pure (1 : Wire)
  | n + 1, w => by
      simpa [andFoldOne] using andFold_cost (w[0]) (Vector.ofFn fun i : Fin n => w[i.val + 1]'(by omega))

theorem andFoldOne_elab : ∀ {n : ℕ} (w : Word n), ElabSpec (andFoldOne w) (n - 1)
  | 0, _ => ElabSpec.pure _
  | n + 1, w => by
      simpa [andFoldOne] using andFold_elab (w[0]) (Vector.ofFn fun i : Fin n => w[i.val + 1]'(by omega))

theorem andFoldOne_checked {aff : Prop} : ∀ {n : ℕ} (w : Word n),
    (aff → GF2Core.AffineW w) → Checked aff (andFoldOne w) Affine
  | 0, _, _ => Checked.pure _ fun _ => affine_const 1
  | n + 1, w, hw => by
      simpa [andFoldOne] using andFold_checked (w[0])
        (Vector.ofFn fun i : Fin n => w[i.val + 1]'(by omega))
        (fun h => hw h 0 (by omega))
        (fun h i hi => by
          simp only [Vector.getElem_ofFn]
          exact hw h (i + 1) (by omega))

theorem andFoldOne_safe : ∀ {n k : ℕ} (w : Word n), ReadsW k w →
    Safe k (andFoldOne w) (fun m r => Reads m r)
  | 0, k, _, _ => Safe.pure (1 : Wire) fun m _ => Reads.const m (1 : K)
  | n + 1, k, w, hw => by
      simpa [andFoldOne] using andFold_safe (w[0])
        (Vector.ofFn fun i : Fin n => w[i.val + 1]'(by omega))
        (hw 0 (by omega))
        (fun i hi => by
          simp only [Vector.getElem_ofFn]
          exact hw (i + 1) (by omega))

theorem andFoldOne_sound (env : Environment K) : ∀ {n : ℕ} (w : Word n),
    soundJudge env (andFoldOne w) (fun r => r.eval env = 1 ↔ ∀ i (hi : i < n), w[i].eval env = 1)
  | 0, _ => soundJudge.pure (1 : Wire) (by simp [Expression.eval])
  | n + 1, w => by
      have h := andFold_sound env (w[0]) (Vector.ofFn fun i : Fin n => w[i.val + 1]'(by omega))
      refine soundJudge.weaken h fun r hr => ?_
      rw [hr]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => exact h0
        | succ j => have hj := hrest j (by omega); simpa using hj
      · intro hall
        exact ⟨hall 0 (by omega), fun j hj => by simpa using hall (j + 1) (by omega)⟩

theorem andFoldOne_complete (env : ProverEnvironment K) : ∀ {n : ℕ} (w : Word n),
    completeJudge env (andFoldOne w) (fun r =>
      r.eval env.toEnvironment = 1 ↔ ∀ i (hi : i < n), w[i].eval env.toEnvironment = 1)
  | 0, _ => completeJudge.pure (1 : Wire) (by simp [Expression.eval])
  | n + 1, w => by
      have h := andFold_complete env (w[0]) (Vector.ofFn fun i : Fin n => w[i.val + 1]'(by omega))
      refine completeJudge.weaken h fun r hr => ?_
      rw [hr]
      constructor
      · rintro ⟨h0, hrest⟩ i hi
        cases i with
        | zero => exact h0
        | succ j => have hj := hrest j (by omega); simpa using hj
      · intro hall
        exact ⟨hall 0 (by omega), fun j hj => by simpa using hall (j + 1) (by omega)⟩

/-- `isZeroWord` with the affine first AND step omitted. Cost `⟨n - 1, n - 1⟩`. -/
def isZeroWordFast {n : ℕ} (w : Word n) : Circuit K Wire := andFoldOne (notWord w)

theorem isZeroWordFast_cost {n : ℕ} (w : Word n) : CostIs (isZeroWordFast w) ⟨n - 1, n - 1⟩ :=
  andFoldOne_cost (notWord w)

theorem isZeroWordFast_elab {n : ℕ} (w : Word n) : ElabSpec (isZeroWordFast w) (n - 1) :=
  andFoldOne_elab (notWord w)

theorem isZeroWordFast_checked {aff : Prop} {n : ℕ} (w : Word n) (hw : aff → GF2Core.AffineW w) :
    Checked aff (isZeroWordFast w) Affine :=
  andFoldOne_checked (notWord w) (fun h => affine_notWord (hw h))

theorem isZeroWordFast_safe {n k : ℕ} (w : Word n) (hw : ReadsW k w) :
    Safe k (isZeroWordFast w) (fun m r => Reads m r) :=
  andFoldOne_safe (notWord w) (reads_notWord hw)

theorem isZeroWordFast_sound (env : Environment K) {n : ℕ} (w : Word n) :
    soundJudge env (isZeroWordFast w) (fun r => r.eval env = 1 ↔ wordVal env w = 0) := by
  refine soundJudge.weaken (andFoldOne_sound env (notWord w)) fun r hr => by
    rw [hr, wordVal_eq_zero_iff]
    simp only [notWord, Vector.getElem_map]
    exact ⟨fun h i hi => (f2_not_eq_one _).mp (h i hi),
      fun h i hi => (f2_not_eq_one _).mpr (h i hi)⟩

theorem isZeroWordFast_complete (env : ProverEnvironment K) {n : ℕ} (w : Word n) :
    completeJudge env (isZeroWordFast w) (fun r =>
      r.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment w = 0) := by
  refine completeJudge.weaken (andFoldOne_complete env (notWord w)) fun r hr => by
    rw [hr, wordVal_eq_zero_iff]
    simp only [notWord, Vector.getElem_map]
    exact ⟨fun h i hi => (f2_not_eq_one _).mp (h i hi),
      fun h i hi => (f2_not_eq_one _).mpr (h i hi)⟩

/-- `isEqWord` with the affine first AND step omitted. Cost `⟨n - 1, n - 1⟩`. -/
def isEqWordFast {n : ℕ} (a b : Word n) : Circuit K Wire := isZeroWordFast (xorWord a b)

theorem isEqWordFast_cost {n : ℕ} (a b : Word n) : CostIs (isEqWordFast a b) ⟨n - 1, n - 1⟩ :=
  isZeroWordFast_cost (xorWord a b)

theorem isEqWordFast_elab {n : ℕ} (a b : Word n) : ElabSpec (isEqWordFast a b) (n - 1) :=
  isZeroWordFast_elab (xorWord a b)

theorem isEqWordFast_checked {aff : Prop} {n : ℕ} (a b : Word n)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (isEqWordFast a b) Affine :=
  isZeroWordFast_checked (xorWord a b) (fun h => affine_xorWord (ha h) (hb h))

theorem isEqWordFast_safe {n k : ℕ} (a b : Word n) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (isEqWordFast a b) (fun m r => Reads m r) :=
  isZeroWordFast_safe (xorWord a b) (reads_xorWord ha hb)

theorem isEqWordFast_sound (env : Environment K) {n : ℕ} (a b : Word n) :
    soundJudge env (isEqWordFast a b) (fun r => r.eval env = 1 ↔ wordVal env a = wordVal env b) := by
  refine soundJudge.weaken (isZeroWordFast_sound env (xorWord a b)) fun r hr => by
    rw [hr, wordVal_xor_eq_zero_iff]

theorem isEqWordFast_complete (env : ProverEnvironment K) {n : ℕ} (a b : Word n) :
    completeJudge env (isEqWordFast a b) (fun r =>
      r.eval env.toEnvironment = 1 ↔ wordVal env.toEnvironment a = wordVal env.toEnvironment b) := by
  refine completeJudge.weaken (isZeroWordFast_complete env (xorWord a b)) fun r hr => by
    rw [hr, wordVal_xor_eq_zero_iff]

end Solution.BabyJubJubScalarMulGF2.GF2MontHelpers

end
