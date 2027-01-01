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
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.DiscardCarry
import Solution.BabyJubJubScalarMulGF2.DiscardCarrySound
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.MontToEdOpt
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.WeierCurve

namespace OptSelector1

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.DiscardCarry
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open OptOther15

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem count_eta_cs (c : Count) : c = ⟨c.allocations, c.constraints⟩ := by cases c; rfl
private theorem count_add_assoc_cs (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero_cs (c : Count) : c + Count.zero = c := by cases c; rfl

/-! ## Low-bit slices -/

def takeLow {n : ℕ} (a : Word n) (t : ℕ) (ht : t ≤ n) : Word t :=
  Vector.ofFn fun i => a[i.val]'(by omega)

def dropLow {n : ℕ} (a : Word n) (t : ℕ) (ht : t ≤ n) : Word (n - t) :=
  Vector.ofFn fun i => a[t + i.val]'(by omega)

theorem affine_takeLow {n : ℕ} {a : Word n} (ha : GF2Core.AffineW a) (t : ℕ) (ht : t ≤ n) :
    GF2Core.AffineW (takeLow a t ht) := by
  intro i hi; simp only [takeLow, Vector.getElem_ofFn]; exact ha i (by omega)

theorem affine_dropLow {n : ℕ} {a : Word n} (ha : GF2Core.AffineW a) (t : ℕ) (ht : t ≤ n) :
    GF2Core.AffineW (dropLow a t ht) := by
  intro i hi; simp only [dropLow, Vector.getElem_ofFn]; exact ha (t + i) (by omega)

private theorem wordVal_cast_cs (env : Environment K) {n m : ℕ} (w : Word n) (h : n = m) :
    wordVal env (w.cast h) = wordVal env w := by
  subst h; rfl

theorem reads_takeLow {k n : ℕ} {a : Word n} (ha : ReadsW k a) (t : ℕ) (ht : t ≤ n) :
    ReadsW k (takeLow a t ht) := by
  intro i hi; simp only [takeLow, Vector.getElem_ofFn]; exact ha i (by omega)

theorem reads_dropLow {k n : ℕ} {a : Word n} (ha : ReadsW k a) (t : ℕ) (ht : t ≤ n) :
    ReadsW k (dropLow a t ht) := by
  intro i hi; simp only [dropLow, Vector.getElem_ofFn]; exact ha (t + i) (by omega)

def appendSplit {n t : ℕ} (ht : t ≤ n) (low : Word t) (high : Word (n - t)) : Word n :=
  (low ++ high).cast (by omega)

theorem affine_appendSplit {n t : ℕ} (ht : t ≤ n) {low : Word t} {high : Word (n - t)}
    (hl : GF2Core.AffineW low) (hh : GF2Core.AffineW high) : GF2Core.AffineW (appendSplit ht low high) := by
  intro i hi
  unfold appendSplit
  rw [Vector.getElem_cast]
  by_cases hit : i < t
  · rw [Vector.getElem_append_left hit]; exact hl i hit
  · rw [Vector.getElem_append_right (by omega : i < t + (n - t)) (by omega)]
    exact hh (i - t) (by omega)

theorem reads_appendSplit {k n t : ℕ} (ht : t ≤ n) {low : Word t} {high : Word (n - t)}
    (hl : ReadsW k low) (hh : ReadsW k high) : ReadsW k (appendSplit ht low high) := by
  intro i hi
  unfold appendSplit
  rw [Vector.getElem_cast]
  by_cases hit : i < t
  · rw [Vector.getElem_append_left hit]; exact hl i hit
  · rw [Vector.getElem_append_right (by omega : i < t + (n - t)) (by omega)]
    exact hh (i - t) (by omega)

theorem wordVal_appendSplit {n t : ℕ} (env : Environment K) (ht : t ≤ n)
    (low : Word t) (high : Word (n - t)) :
    wordVal env (appendSplit ht low high) = wordVal env low + 2 ^ t * wordVal env high := by
  unfold appendSplit
  rw [wordVal_cast_cs, wordVal_append]

theorem takeLow_dropLow_eq {n : ℕ} (a : Word n) (t : ℕ) (ht : t ≤ n) :
    appendSplit ht (takeLow a t ht) (dropLow a t ht) = a := by
  ext i hi
  unfold appendSplit
  rw [Vector.getElem_cast]
  by_cases hit : i < t
  · rw [Vector.getElem_append_left hit]
    simp only [takeLow, Vector.getElem_ofFn]
  · rw [Vector.getElem_append_right (by omega : i < t + (n - t)) (by omega)]
    simp only [dropLow, Vector.getElem_ofFn]
    congr 1; omega

theorem wordVal_take_drop {n : ℕ} (env : Environment K) (a : Word n) (t : ℕ) (ht : t ≤ n) :
    wordVal env a = wordVal env (takeLow a t ht) + 2 ^ t * wordVal env (dropLow a t ht) := by
  have h := congrArg (wordVal env) (takeLow_dropLow_eq a t ht)
  rw [← h, wordVal_appendSplit]

/-! ## Constant addition skipping an equal-bit prefix -/

def addConstCinSkip {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool) (t : ℕ) (ht : t < n) :
    Circuit K (Word n × Wire) := do
  let low := takeLow a t (Nat.le_of_lt ht)
  let high := dropLow a t (Nat.le_of_lt ht)
  let (hi, cout) ← addConstCin high (v / 2 ^ t) cin
  pure (appendSplit (Nat.le_of_lt ht) low hi, cout)

theorem addConstCinSkip_cost {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool) (t : ℕ) (ht : t < n) :
    CostIs (addConstCinSkip a v cin t ht) ⟨n - 1 - t, n - 1 - t⟩ := by
  unfold addConstCinSkip
  refine costIs_eq (CostIs.bind (addConstCin_cost (dropLow a t (Nat.le_of_lt ht)) (v / 2 ^ t) cin)
    fun r => CostIs.pure _) ?_
  have h : n - t - 1 = n - 1 - t := by omega
  rw [h, count_add_zero_cs]

theorem addConstCinSkip_elab {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool) (t : ℕ) (ht : t < n) :
    ElabSpec (addConstCinSkip a v cin t ht) (n - 1 - t) := by
  unfold addConstCinSkip
  refine (ElabSpec.bind (addConstCin_elab (dropLow a t (Nat.le_of_lt ht)) (v / 2 ^ t) cin)
    fun r => ElabSpec.pure _).eq ?_
  have h : n - t - 1 = n - 1 - t := by omega
  rw [h]; simp

theorem addConstCinSkip_checked {aff : Prop} {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool) (t : ℕ)
    (ht : t < n) (ha : aff → GF2Core.AffineW a) :
    Checked aff (addConstCinSkip a v cin t ht) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) := by
  unfold addConstCinSkip
  refine Checked.bind (addConstCin_checked (dropLow a t (Nat.le_of_lt ht)) (v / 2 ^ t) cin
    (fun h => affine_dropLow (ha h) t (Nat.le_of_lt ht))) fun r hr => ?_
  exact Checked.pure _ (fun h => ⟨affine_appendSplit (Nat.le_of_lt ht)
    (affine_takeLow (ha h) t (Nat.le_of_lt ht)) (hr h).1, (hr h).2⟩)

theorem addConstCinSkip_safe {n k : ℕ} (a : Word n) (v : ℕ) (cin : Bool) (t : ℕ)
    (ht : t < n) (ha : ReadsW k a) :
    Safe k (addConstCinSkip a v cin t ht) (fun m r => ReadsW m r.1 ∧ Reads m r.2) := by
  unfold addConstCinSkip
  refine Safe.bind (addConstCin_safe (dropLow a t (Nat.le_of_lt ht)) (v / 2 ^ t) cin
    (reads_dropLow ha t (Nat.le_of_lt ht))) fun m hm r hr => ?_
  exact Safe.pure _ (fun m' hm' => ⟨reads_appendSplit (Nat.le_of_lt ht)
    (reads_takeLow (ha.mono (le_trans hm hm')) t (Nat.le_of_lt ht)) (hr.1.mono hm'),
    hr.2.mono hm'⟩)

private theorem low_mod_eq {t : ℕ} {v : ℕ} {cin : Bool}
    (hmod : v % 2 ^ t = if cin then 2 ^ t - 1 else 0) :
    v % 2 ^ t + (if cin then 1 else 0) = 2 ^ t * (if cin then 1 else 0) := by
  rw [hmod]
  cases cin <;> simp
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  omega

theorem addConstCinSkip_sound (env : Environment K) {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool)
    (t : ℕ) (ht : t < n) (hvlt : v < 2 ^ n)
    (hmod : v % 2 ^ t = if cin then 2 ^ t - 1 else 0) :
    soundJudge env (addConstCinSkip a v cin t ht) (fun r =>
      wordVal env a + wordVal env (constWord n v) + (if cin then 1 else 0) =
        wordVal env r.1 + 2 ^ n * (r.2.eval env).val) := by
  unfold addConstCinSkip
  refine soundJudge.bind (addConstCin_sound env (dropLow a t (Nat.le_of_lt ht)) (v / 2 ^ t) cin) fun r hr => ?_
  apply soundJudge.pure
  have hsplit := wordVal_take_drop env a t (Nat.le_of_lt ht)
  have hwv : wordVal env (constWord n v) = v := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt hvlt]
  have hcv : wordVal env (constWord (n - t) (v / 2 ^ t)) = v / 2 ^ t := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), mul_comm]
    exact lt_of_lt_of_le hvlt (le_of_eq (by rw [← pow_add]; congr 1; omega))
  have hr' := hr
  rw [hcv] at hr'
  have hv := Nat.mod_add_div v (2 ^ t)
  have hpow : 2 ^ n = 2 ^ t * 2 ^ (n - t) := by
    rw [← pow_add]; congr 1; omega
  have hlowmod := low_mod_eq (t := t) (v := v) (cin := cin) hmod
  have hcin : (if cin then (1 : ℕ) else 0) = (if cin = true then 1 else 0) := by cases cin <;> rfl
  dsimp only
  rw [hwv, wordVal_appendSplit, hpow, hsplit, ← hv]
  calc
    wordVal env (takeLow a t (Nat.le_of_lt ht)) + 2 ^ t * wordVal env (dropLow a t (Nat.le_of_lt ht)) +
        (v % 2 ^ t + 2 ^ t * (v / 2 ^ t)) + (if cin then 1 else 0)
        = wordVal env (takeLow a t (Nat.le_of_lt ht)) +
            2 ^ t * (wordVal env (dropLow a t (Nat.le_of_lt ht)) + (v / 2 ^ t)) +
            (v % 2 ^ t + (if cin then 1 else 0)) := by ring
    _ = wordVal env (takeLow a t (Nat.le_of_lt ht)) +
            2 ^ t * (wordVal env (dropLow a t (Nat.le_of_lt ht)) + (v / 2 ^ t)) +
            2 ^ t * (if cin then 1 else 0) := by rw [hlowmod]
    _ = wordVal env (takeLow a t (Nat.le_of_lt ht)) +
            2 ^ t * (wordVal env (dropLow a t (Nat.le_of_lt ht)) + (v / 2 ^ t) +
              (if cin then 1 else 0)) := by ring
    _ = wordVal env (takeLow a t (Nat.le_of_lt ht)) +
            2 ^ t * (wordVal env r.1 + 2 ^ (n - t) * (r.2.eval env).val) := by
          rw [hcin] at hr'; rw [hr']
    _ = wordVal env (takeLow a t (Nat.le_of_lt ht)) + 2 ^ t * wordVal env r.1 +
          2 ^ t * (2 ^ (n - t) * (r.2.eval env).val) := by ring
    _ = wordVal env (takeLow a t (Nat.le_of_lt ht)) + 2 ^ t * wordVal env r.1 +
          2 ^ t * 2 ^ (n - t) * (r.2.eval env).val := by ring

theorem addConstCinSkip_complete (env : ProverEnvironment K) {n : ℕ} (a : Word n) (v : ℕ) (cin : Bool)
    (t : ℕ) (ht : t < n) (hvlt : v < 2 ^ n)
    (hmod : v % 2 ^ t = if cin then 2 ^ t - 1 else 0) :
    completeJudge env (addConstCinSkip a v cin t ht) (fun r =>
      wordVal env.toEnvironment a + wordVal env.toEnvironment (constWord n v) + (if cin then 1 else 0) =
        wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val) := by
  unfold addConstCinSkip
  refine completeJudge.bind (addConstCin_complete env (dropLow a t (Nat.le_of_lt ht)) (v / 2 ^ t) cin) fun r hr => ?_
  apply completeJudge.pure
  have hsplit := wordVal_take_drop env.toEnvironment a t (Nat.le_of_lt ht)
  have hwv : wordVal env.toEnvironment (constWord n v) = v := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt hvlt]
  have hcv : wordVal env.toEnvironment (constWord (n - t) (v / 2 ^ t)) = v / 2 ^ t := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), mul_comm]
    exact lt_of_lt_of_le hvlt (le_of_eq (by rw [← pow_add]; congr 1; omega))
  have hr' := hr
  rw [hcv] at hr'
  have hv := Nat.mod_add_div v (2 ^ t)
  have hpow : 2 ^ n = 2 ^ t * 2 ^ (n - t) := by
    rw [← pow_add]; congr 1; omega
  have hlowmod := low_mod_eq (t := t) (v := v) (cin := cin) hmod
  have hcin : (if cin then (1 : ℕ) else 0) = (if cin = true then 1 else 0) := by cases cin <;> rfl
  dsimp only
  rw [hwv, wordVal_appendSplit, hpow, hsplit, ← hv]
  calc
    wordVal env.toEnvironment (takeLow a t (Nat.le_of_lt ht)) + 2 ^ t * wordVal env.toEnvironment (dropLow a t (Nat.le_of_lt ht)) +
        (v % 2 ^ t + 2 ^ t * (v / 2 ^ t)) + (if cin then 1 else 0)
        = wordVal env.toEnvironment (takeLow a t (Nat.le_of_lt ht)) +
            2 ^ t * (wordVal env.toEnvironment (dropLow a t (Nat.le_of_lt ht)) + (v / 2 ^ t)) +
            (v % 2 ^ t + (if cin then 1 else 0)) := by ring
    _ = wordVal env.toEnvironment (takeLow a t (Nat.le_of_lt ht)) +
            2 ^ t * (wordVal env.toEnvironment (dropLow a t (Nat.le_of_lt ht)) + (v / 2 ^ t)) +
            2 ^ t * (if cin then 1 else 0) := by rw [hlowmod]
    _ = wordVal env.toEnvironment (takeLow a t (Nat.le_of_lt ht)) +
            2 ^ t * (wordVal env.toEnvironment (dropLow a t (Nat.le_of_lt ht)) + (v / 2 ^ t) +
              (if cin then 1 else 0)) := by ring
    _ = wordVal env.toEnvironment (takeLow a t (Nat.le_of_lt ht)) +
            2 ^ t * (wordVal env.toEnvironment r.1 + 2 ^ (n - t) * (r.2.eval env.toEnvironment).val) := by
          rw [hcin] at hr'; rw [hr']
    _ = wordVal env.toEnvironment (takeLow a t (Nat.le_of_lt ht)) + 2 ^ t * wordVal env.toEnvironment r.1 +
          2 ^ t * (2 ^ (n - t) * (r.2.eval env.toEnvironment).val) := by ring
    _ = wordVal env.toEnvironment (takeLow a t (Nat.le_of_lt ht)) + 2 ^ t * wordVal env.toEnvironment r.1 +
          2 ^ t * 2 ^ (n - t) * (r.2.eval env.toEnvironment).val := by ring


private theorem q_lt_254_cs : q < 2 ^ 254 := by decide
private theorem q_sub_one_lt_254_cs : q - 1 < 2 ^ 254 := by
  have h : q < 2 ^ 254 := q_lt_254_cs
  omega
private theorem q_sub_A3_lt_254_cs : q - A3_nat < 2 ^ 254 := by
  have h : q < 2 ^ 254 := q_lt_254_cs
  have hA : A3_nat < q := A3_nat_lt_q
  omega

def subConstRightSkip {n : ℕ} (a : Word n) (v : ℕ) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hwmod : ((2 ^ n - 1) - v) % 2 ^ t = 2 ^ t - 1) : Circuit K (Word n × Wire) :=
  addConstCinSkip a ((2 ^ n - 1) - v) true t ht

theorem subConstRightSkip_cost {n : ℕ} (a : Word n) (v : ℕ) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hwmod : ((2 ^ n - 1) - v) % 2 ^ t = 2 ^ t - 1) :
    CostIs (subConstRightSkip a v t ht hvlt hwmod) ⟨n - 1 - t, n - 1 - t⟩ :=
  addConstCinSkip_cost a ((2 ^ n - 1) - v) true t ht

theorem subConstRightSkip_elab {n : ℕ} (a : Word n) (v : ℕ) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hwmod : ((2 ^ n - 1) - v) % 2 ^ t = 2 ^ t - 1) :
    ElabSpec (subConstRightSkip a v t ht hvlt hwmod) (n - 1 - t) :=
  addConstCinSkip_elab a ((2 ^ n - 1) - v) true t ht

theorem subConstRightSkip_checked {aff : Prop} {n : ℕ} (a : Word n) (v : ℕ) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hwmod : ((2 ^ n - 1) - v) % 2 ^ t = 2 ^ t - 1) (ha : aff → GF2Core.AffineW a) :
    Checked aff (subConstRightSkip a v t ht hvlt hwmod) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) :=
  addConstCinSkip_checked a ((2 ^ n - 1) - v) true t ht ha

theorem subConstRightSkip_safe {n k : ℕ} (a : Word n) (v : ℕ) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hwmod : ((2 ^ n - 1) - v) % 2 ^ t = 2 ^ t - 1) (ha : ReadsW k a) :
    Safe k (subConstRightSkip a v t ht hvlt hwmod) (fun m r => ReadsW m r.1 ∧ Reads m r.2) :=
  addConstCinSkip_safe a ((2 ^ n - 1) - v) true t ht ha

theorem subConstRightSkip_sound (env : Environment K) {n : ℕ} (a : Word n) (v : ℕ) (t : ℕ)
    (ht : t < n) (hvlt : v < 2 ^ n) (hwmod : ((2 ^ n - 1) - v) % 2 ^ t = 2 ^ t - 1) :
    soundJudge env (subConstRightSkip a v t ht hvlt hwmod) (fun r =>
      wordVal env a + 2 ^ n = wordVal env r.1 + wordVal env (constWord n v) +
        2 ^ n * (r.2.eval env).val) := by
  have hwlt : (2 ^ n - 1) - v < 2 ^ n := by omega
  have hmod' : ((2 ^ n - 1) - v) % 2 ^ t = if true then 2 ^ t - 1 else 0 := by
    simpa using hwmod
  refine soundJudge.weaken (addConstCinSkip_sound env a ((2 ^ n - 1) - v) true t ht hwlt hmod') fun r hr => ?_
  have hwv : wordVal env (constWord n ((2 ^ n - 1) - v)) = (2 ^ n - 1) - v := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt hwlt]
  have hcv : wordVal env (constWord n v) = v := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt hvlt]
  rw [hwv] at hr
  rw [hcv]
  have hcin : (if true then (1 : ℕ) else 0) = 1 := rfl
  rw [hcin] at hr
  have hsum : 2 ^ n = ((2 ^ n - 1) - v) + v + 1 := by omega
  calc
    wordVal env a + 2 ^ n
        = wordVal env a + (((2 ^ n - 1) - v) + v + 1) := congrArg (fun x => wordVal env a + x) hsum
    _ = (wordVal env a + ((2 ^ n - 1) - v) + 1) + v := by ring
    _ = (wordVal env r.1 + 2 ^ n * (r.2.eval env).val) + v := by rw [hr]
    _ = wordVal env r.1 + v + 2 ^ n * (r.2.eval env).val := by ring

theorem subConstRightSkip_complete (env : ProverEnvironment K) {n : ℕ} (a : Word n) (v : ℕ) (t : ℕ)
    (ht : t < n) (hvlt : v < 2 ^ n) (hwmod : ((2 ^ n - 1) - v) % 2 ^ t = 2 ^ t - 1) :
    completeJudge env (subConstRightSkip a v t ht hvlt hwmod) (fun r =>
      wordVal env.toEnvironment a + 2 ^ n = wordVal env.toEnvironment r.1 +
        wordVal env.toEnvironment (constWord n v) + 2 ^ n * (r.2.eval env.toEnvironment).val) := by
  have hwlt : (2 ^ n - 1) - v < 2 ^ n := by omega
  have hmod' : ((2 ^ n - 1) - v) % 2 ^ t = if true then 2 ^ t - 1 else 0 := by
    simpa using hwmod
  refine completeJudge.weaken (addConstCinSkip_complete env a ((2 ^ n - 1) - v) true t ht hwlt hmod') fun r hr => ?_
  have hwv : wordVal env.toEnvironment (constWord n ((2 ^ n - 1) - v)) = (2 ^ n - 1) - v := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt hwlt]
  have hcv : wordVal env.toEnvironment (constWord n v) = v := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt hvlt]
  rw [hwv] at hr
  rw [hcv]
  have hcin : (if true then (1 : ℕ) else 0) = 1 := rfl
  rw [hcin] at hr
  have hsum : 2 ^ n = ((2 ^ n - 1) - v) + v + 1 := by omega
  calc
    wordVal env a + 2 ^ n
        = wordVal env a + (((2 ^ n - 1) - v) + v + 1) := congrArg (fun x => wordVal env a + x) hsum
    _ = (wordVal env a + ((2 ^ n - 1) - v) + 1) + v := by ring
    _ = (wordVal env r.1 + 2 ^ n * (r.2.eval env).val) + v := by rw [hr]
    _ = wordVal env r.1 + v + 2 ^ n * (r.2.eval env).val := by ring

def subConstLeftSkip {n : ℕ} (v : ℕ) (b : Word n) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hmod : v % 2 ^ t = 2 ^ t - 1) : Circuit K (Word n × Wire) :=
  addConstCinSkip (notWord b) v true t ht

theorem subConstLeftSkip_cost {n : ℕ} (v : ℕ) (b : Word n) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hmod : v % 2 ^ t = 2 ^ t - 1) :
    CostIs (subConstLeftSkip v b t ht hvlt hmod) ⟨n - 1 - t, n - 1 - t⟩ :=
  addConstCinSkip_cost (notWord b) v true t ht

theorem subConstLeftSkip_elab {n : ℕ} (v : ℕ) (b : Word n) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hmod : v % 2 ^ t = 2 ^ t - 1) :
    ElabSpec (subConstLeftSkip v b t ht hvlt hmod) (n - 1 - t) :=
  addConstCinSkip_elab (notWord b) v true t ht

theorem subConstLeftSkip_checked {aff : Prop} {n : ℕ} (v : ℕ) (b : Word n) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hmod : v % 2 ^ t = 2 ^ t - 1) (hb : aff → GF2Core.AffineW b) :
    Checked aff (subConstLeftSkip v b t ht hvlt hmod) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) :=
  addConstCinSkip_checked (notWord b) v true t ht (fun h => affine_notWord (hb h))

theorem subConstLeftSkip_safe {n k : ℕ} (v : ℕ) (b : Word n) (t : ℕ) (ht : t < n)
    (hvlt : v < 2 ^ n) (hmod : v % 2 ^ t = 2 ^ t - 1) (hb : ReadsW k b) :
    Safe k (subConstLeftSkip v b t ht hvlt hmod) (fun m r => ReadsW m r.1 ∧ Reads m r.2) :=
  addConstCinSkip_safe (notWord b) v true t ht (reads_notWord hb)

theorem subConstLeftSkip_sound (env : Environment K) {n : ℕ} (v : ℕ) (b : Word n) (t : ℕ)
    (ht : t < n) (hvlt : v < 2 ^ n) (hmod : v % 2 ^ t = 2 ^ t - 1) :
    soundJudge env (subConstLeftSkip v b t ht hvlt hmod) (fun r =>
      wordVal env (constWord n v) + 2 ^ n =
        wordVal env r.1 + wordVal env b + 2 ^ n * (r.2.eval env).val) := by
  have hmod' : v % 2 ^ t = if true then 2 ^ t - 1 else 0 := by simpa using hmod
  refine soundJudge.weaken (addConstCinSkip_sound env (notWord b) v true t ht hvlt hmod') fun r hr => ?_
  have hnot := wordVal_notWord env b
  have hcin : (if true then (1 : ℕ) else 0) = 1 := rfl
  rw [hcin] at hr
  have hcv : wordVal env (constWord n v) = v := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt hvlt]
  rw [hcv] at hr
  rw [hcv]
  calc
    v + 2 ^ n = v + (wordVal env (notWord b) + wordVal env b + 1) := by rw [hnot]
    _ = (wordVal env (notWord b) + v + 1) + wordVal env b := by ring
    _ = (wordVal env r.1 + 2 ^ n * (r.2.eval env).val) + wordVal env b := by rw [hr]
    _ = wordVal env r.1 + wordVal env b + 2 ^ n * (r.2.eval env).val := by ring

theorem subConstLeftSkip_complete (env : ProverEnvironment K) {n : ℕ} (v : ℕ) (b : Word n) (t : ℕ)
    (ht : t < n) (hvlt : v < 2 ^ n) (hmod : v % 2 ^ t = 2 ^ t - 1) :
    completeJudge env (subConstLeftSkip v b t ht hvlt hmod) (fun r =>
      wordVal env.toEnvironment (constWord n v) + 2 ^ n =
        wordVal env.toEnvironment r.1 + wordVal env.toEnvironment b +
          2 ^ n * (r.2.eval env.toEnvironment).val) := by
  have hmod' : v % 2 ^ t = if true then 2 ^ t - 1 else 0 := by simpa using hmod
  refine completeJudge.weaken (addConstCinSkip_complete env (notWord b) v true t ht hvlt hmod') fun r hr => ?_
  have hnot := wordVal_notWord env.toEnvironment b
  have hcin : (if true then (1 : ℕ) else 0) = 1 := rfl
  rw [hcin] at hr
  have hcv : wordVal env.toEnvironment (constWord n v) = v := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt hvlt]
  rw [hcv] at hr
  rw [hcv]
  calc
    v + 2 ^ n = v + (wordVal env.toEnvironment (notWord b) + wordVal env.toEnvironment b + 1) := by rw [hnot]
    _ = (wordVal env.toEnvironment (notWord b) + v + 1) + wordVal env.toEnvironment b := by ring
    _ = (wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val) +
          wordVal env.toEnvironment b := by rw [hr]
    _ = wordVal env.toEnvironment r.1 + wordVal env.toEnvironment b +
          2 ^ n * (r.2.eval env.toEnvironment).val := by ring

def modSubQDiscardBorrowConstRightSkip (a : Word 254) (c t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1) : Circuit K (Word 254 × Wire) := do
  let (d, cout) ← subConstRightSkip a c t ht hc hwmod
  let u ← rippleSum d (maskConst 254 (1 + cout) q) 0
  pure (u, 1 + cout)

def modSubQDiscardBorrowConstRightSkipCost (t : ℕ) : Count := ⟨506 - t, 506 - t⟩

theorem modSubQDiscardBorrowConstRightSkip_cost (a : Word 254) (c t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1) :
    CostIs (modSubQDiscardBorrowConstRightSkip a c t ht hc hwmod)
      (modSubQDiscardBorrowConstRightSkipCost t) := by
  unfold modSubQDiscardBorrowConstRightSkip modSubQDiscardBorrowConstRightSkipCost
  refine costIs_eq
    (CostIs.bind (subConstRightSkip_cost a c t ht hc hwmod) fun r =>
     CostIs.bind (rippleSum_cost r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
     CostIs.pure (u, 1 + r.2)) ?_
  change (⟨254 - 1 - t, 254 - 1 - t⟩ : Count) + ⟨253, 253⟩ = ⟨506 - t, 506 - t⟩
  have ht' : t ≤ 253 := by omega
  have h : 254 - 1 - t = 253 - t := by omega
  rw [h]
  change Count.mk ((253 - t) + 253) ((253 - t) + 253) = Count.mk (506 - t) (506 - t)
  congr 1 <;> omega

theorem modSubQDiscardBorrowConstRightSkip_elab (a : Word 254) (c t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1) :
    ElabSpec (modSubQDiscardBorrowConstRightSkip a c t ht hc hwmod) (506 - t) := by
  unfold modSubQDiscardBorrowConstRightSkip
  refine (ElabSpec.bind (subConstRightSkip_elab a c t ht hc hwmod) fun r =>
    ElabSpec.bind (rippleSum_elab r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
    ElabSpec.pure (u, 1 + r.2)).eq ?_
  have h : 254 - 1 - t = 253 - t := by omega
  rw [h]; omega

theorem modSubQDiscardBorrowConstRightSkip_checked {aff : Prop} (a : Word 254) (c t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1) (ha : aff → GF2Core.AffineW a) :
    Checked aff (modSubQDiscardBorrowConstRightSkip a c t ht hc hwmod)
      (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) := by
  unfold modSubQDiscardBorrowConstRightSkip
  refine Checked.bind (subConstRightSkip_checked a c t ht hc hwmod ha) fun r hr => ?_
  refine Checked.bind (rippleSum_checked r.1 (maskConst 254 (1 + r.2) q) 0
    (fun h => (hr h).1) (fun h => affine_maskConst 254 (affine_add (affine_const 1) (hr h).2) q)
    (fun _ => affine_const 0)) fun u hu => ?_
  exact Checked.pure (u, 1 + r.2) (fun h => ⟨hu h, affine_add (affine_const 1) (hr h).2⟩)

theorem modSubQDiscardBorrowConstRightSkip_safe {k : ℕ} (a : Word 254) (c t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1) (ha : ReadsW k a) :
    Safe k (modSubQDiscardBorrowConstRightSkip a c t ht hc hwmod)
      (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2) := by
  unfold modSubQDiscardBorrowConstRightSkip
  refine Safe.bind (subConstRightSkip_safe a c t ht hc hwmod ha) fun k1 h1 r hr => ?_
  refine Safe.bind (rippleSum_safe r.1 (maskConst 254 (1 + r.2) q) 0
    hr.1 (reads_maskConst 254 ((Reads.const k1 1).add hr.2) q) (Reads.const k1 0)) fun k2 h2 u hu => ?_
  exact Safe.pure (u, 1 + r.2) fun k3 h3 =>
    ⟨(hu.mono h3), (Reads.add (Reads.const k2 1) (hr.2.mono h2)).mono h3⟩

private theorem wordVal_const_lt_cs (env : Environment K) {c : ℕ} (hc : c < q) :
    wordVal env (constWord 254 c) = c := by
  rw [wordVal_constWord, Nat.mod_eq_of_lt (lt_trans hc q_lt_254_cs)]

private theorem modSubQ_math_cs {va vb vd vr c1 c2 : ℕ}
    (ha : va < q) (hb : vb < q) (hvd : vd < 2 ^ 254) (hvr : vr < 2 ^ 254)
    (hc1 : c1 = 0 ∨ c1 = 1) (hc2 : c2 = 0 ∨ c2 = 1)
    (h1 : va + 2 ^ 254 = vd + vb + 2 ^ 254 * c1)
    (h2 : vd + (1 - c1) * q = vr + 2 ^ 254 * c2) :
    vr = (if va ≥ vb then va - vb else va + q - vb) ∧ vr < q := by
  have hq : q < 2 ^ 254 := q_lt_254_cs
  rcases hc1 with rfl | rfl
  · simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.one_mul] at h1 h2
    have hlt : va < vb := by omega
    rcases hc2 with rfl | rfl
    · simp at h2; omega
    · simp only [Nat.mul_one] at h2
      have hvr_eq : vr = va + q - vb := by omega
      rw [if_neg (by omega)]
      exact ⟨hvr_eq, by omega⟩
  · simp only [Nat.mul_one, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at h1 h2
    have hge : va ≥ vb := by omega
    rcases hc2 with rfl | rfl
    · simp only [Nat.mul_zero, Nat.add_zero] at h2
      rw [if_pos hge]
      exact ⟨by omega, by omega⟩
    · simp only [Nat.mul_one] at h2; omega

private theorem modSubQ_math_wrap_cs {va vb vd c1 : ℕ}
    (ha : va < q) (hb : vb < q) (hvd : vd < 2 ^ 254)
    (hc1 : c1 = 0 ∨ c1 = 1)
    (h1 : va + 2 ^ 254 = vd + vb + 2 ^ 254 * c1) :
    c1 = if va ≥ vb then 1 else 0 := by
  have hq : q < 2 ^ 254 := q_lt_254_cs
  rcases hc1 with rfl | rfl
  · simp only [Nat.mul_zero, Nat.add_zero] at h1
    have hlt : va < vb := by omega
    rw [if_neg (by omega)]
  · simp only [Nat.mul_one] at h1
    have hge : va ≥ vb := by omega
    rw [if_pos hge]

theorem modSubQDiscardBorrowConstRightSkip_sound (env : Environment K) (a : Word 254) (c t : ℕ)
    (ht : t < 254) (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1)
    (ha : wordVal env a < q) (hclt : c < q) :
    soundJudge env (modSubQDiscardBorrowConstRightSkip a c t ht hc hwmod)
      (ModSubQDiscardBorrowSpec env a (constWord 254 c)) := by
  unfold modSubQDiscardBorrowConstRightSkip ModSubQDiscardBorrowSpec
  have hb : wordVal env (constWord 254 c) < q := by rw [wordVal_const_lt_cs env hclt]; exact hclt
  refine soundJudge.bind (subConstRightSkip_sound env a c t ht hc hwmod) fun r hr => ?_
  refine soundJudge.bind (rippleSum_sound env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c2, hc2, hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254_cs] at hr2
  have h0 : ((0 : Wire).eval env).val = 0 := rfl
  have hnot : ((1 + r.2).eval env).val = 1 - (r.2.eval env).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env).val = 0 ∨ (r.2.eval env).val = 1 := by have := f2_val_lt (r.2.eval env); omega
  have hm := modSubQ_math_cs ha hb (wordVal_lt env r.1) (wordVal_lt env r2) hc1 hc2 hr hr2
  have hw := modSubQ_math_wrap_cs ha hb (wordVal_lt env r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env).val) =
      if wordVal env a ≥ wordVal env (constWord 254 c) then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env a ≥ wordVal env (constWord 254 c) <;> simp [hge]
  exact soundJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

theorem modSubQDiscardBorrowConstRightSkip_complete (env : ProverEnvironment K) (a : Word 254)
    (c t : ℕ) (ht : t < 254) (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1)
    (ha : wordVal env.toEnvironment a < q) (hclt : c < q) :
    completeJudge env (modSubQDiscardBorrowConstRightSkip a c t ht hc hwmod)
      (fun res => ModSubQDiscardBorrowSpec env.toEnvironment a (constWord 254 c) res) := by
  unfold modSubQDiscardBorrowConstRightSkip ModSubQDiscardBorrowSpec
  have hb : wordVal env.toEnvironment (constWord 254 c) < q := by rw [wordVal_const_lt_cs env.toEnvironment hclt]; exact hclt
  refine completeJudge.bind (subConstRightSkip_complete env a c t ht hc hwmod) fun r hr => ?_
  refine completeJudge.bind (rippleSum_complete env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c2, hc2, hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254_cs] at hr2
  have h0 : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
  have hnot : ((1 + r.2).eval env.toEnvironment).val = 1 - (r.2.eval env.toEnvironment).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env.toEnvironment).val = 0 ∨ (r.2.eval env.toEnvironment).val = 1 := by
    have := f2_val_lt (r.2.eval env.toEnvironment); omega
  have hm := modSubQ_math_cs ha hb (wordVal_lt env.toEnvironment r.1) (wordVal_lt env.toEnvironment r2) hc1 hc2 hr hr2
  have hw := modSubQ_math_wrap_cs ha hb (wordVal_lt env.toEnvironment r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env.toEnvironment).val) =
      if wordVal env.toEnvironment a ≥ wordVal env.toEnvironment (constWord 254 c) then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env.toEnvironment a ≥ wordVal env.toEnvironment (constWord 254 c) <;> simp [hge]
  exact completeJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

def modSubQDiscardBorrowConstLeftSkip (c : ℕ) (b : Word 254) (t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hmod : c % 2 ^ t = 2 ^ t - 1) : Circuit K (Word 254 × Wire) := do
  let (d, cout) ← subConstLeftSkip c b t ht hc hmod
  let u ← rippleSum d (maskConst 254 (1 + cout) q) 0
  pure (u, 1 + cout)

def modSubQDiscardBorrowConstLeftSkipCost (t : ℕ) : Count := ⟨506 - t, 506 - t⟩

theorem modSubQDiscardBorrowConstLeftSkip_cost (c : ℕ) (b : Word 254) (t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hmod : c % 2 ^ t = 2 ^ t - 1) :
    CostIs (modSubQDiscardBorrowConstLeftSkip c b t ht hc hmod)
      (modSubQDiscardBorrowConstLeftSkipCost t) := by
  unfold modSubQDiscardBorrowConstLeftSkip modSubQDiscardBorrowConstLeftSkipCost
  refine costIs_eq
    (CostIs.bind (subConstLeftSkip_cost c b t ht hc hmod) fun r =>
     CostIs.bind (rippleSum_cost r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
     CostIs.pure (u, 1 + r.2)) ?_
  change (⟨254 - 1 - t, 254 - 1 - t⟩ : Count) + ⟨253, 253⟩ = ⟨506 - t, 506 - t⟩
  have ht' : t ≤ 253 := by omega
  have h : 254 - 1 - t = 253 - t := by omega
  rw [h]
  change Count.mk ((253 - t) + 253) ((253 - t) + 253) = Count.mk (506 - t) (506 - t)
  congr 1 <;> omega

theorem modSubQDiscardBorrowConstLeftSkip_elab (c : ℕ) (b : Word 254) (t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hmod : c % 2 ^ t = 2 ^ t - 1) :
    ElabSpec (modSubQDiscardBorrowConstLeftSkip c b t ht hc hmod) (506 - t) := by
  unfold modSubQDiscardBorrowConstLeftSkip
  refine (ElabSpec.bind (subConstLeftSkip_elab c b t ht hc hmod) fun r =>
    ElabSpec.bind (rippleSum_elab r.1 (maskConst 254 (1 + r.2) q) 0) fun u =>
    ElabSpec.pure (u, 1 + r.2)).eq ?_
  have h : 254 - 1 - t = 253 - t := by omega
  rw [h]; omega

theorem modSubQDiscardBorrowConstLeftSkip_checked {aff : Prop} (c : ℕ) (b : Word 254) (t : ℕ)
    (ht : t < 254) (hc : c < 2 ^ 254) (hmod : c % 2 ^ t = 2 ^ t - 1)
    (hb : aff → GF2Core.AffineW b) :
    Checked aff (modSubQDiscardBorrowConstLeftSkip c b t ht hc hmod)
      (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) := by
  unfold modSubQDiscardBorrowConstLeftSkip
  refine Checked.bind (subConstLeftSkip_checked c b t ht hc hmod hb) fun r hr => ?_
  refine Checked.bind (rippleSum_checked r.1 (maskConst 254 (1 + r.2) q) 0
    (fun h => (hr h).1) (fun h => affine_maskConst 254 (affine_add (affine_const 1) (hr h).2) q)
    (fun _ => affine_const 0)) fun u hu => ?_
  exact Checked.pure (u, 1 + r.2) (fun h => ⟨hu h, affine_add (affine_const 1) (hr h).2⟩)

theorem modSubQDiscardBorrowConstLeftSkip_safe {k : ℕ} (c : ℕ) (b : Word 254) (t : ℕ)
    (ht : t < 254) (hc : c < 2 ^ 254) (hmod : c % 2 ^ t = 2 ^ t - 1) (hb : ReadsW k b) :
    Safe k (modSubQDiscardBorrowConstLeftSkip c b t ht hc hmod)
      (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2) := by
  unfold modSubQDiscardBorrowConstLeftSkip
  refine Safe.bind (subConstLeftSkip_safe c b t ht hc hmod hb) fun k1 h1 r hr => ?_
  refine Safe.bind (rippleSum_safe r.1 (maskConst 254 (1 + r.2) q) 0
    hr.1 (reads_maskConst 254 ((Reads.const k1 1).add hr.2) q) (Reads.const k1 0)) fun k2 h2 u hu => ?_
  exact Safe.pure (u, 1 + r.2) fun k3 h3 =>
    ⟨(hu.mono h3), (Reads.add (Reads.const k2 1) (hr.2.mono h2)).mono h3⟩

theorem modSubQDiscardBorrowConstLeftSkip_sound (env : Environment K) (c : ℕ) (b : Word 254)
    (t : ℕ) (ht : t < 254) (hc2 : c < 2 ^ 254) (hmod : c % 2 ^ t = 2 ^ t - 1)
    (hc : c < q) (hb : wordVal env b < q) :
    soundJudge env (modSubQDiscardBorrowConstLeftSkip c b t ht hc2 hmod)
      (ModSubQDiscardBorrowSpec env (constWord 254 c) b) := by
  unfold modSubQDiscardBorrowConstLeftSkip ModSubQDiscardBorrowSpec
  have hc' : wordVal env (constWord 254 c) < q := by rw [wordVal_const_lt_cs env hc]; exact hc
  refine soundJudge.bind (subConstLeftSkip_sound env c b t ht hc2 hmod) fun r hr => ?_
  refine soundJudge.bind (rippleSum_sound env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c2, hc2', hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254_cs] at hr2
  have h0 : ((0 : Wire).eval env).val = 0 := rfl
  have hnot : ((1 + r.2).eval env).val = 1 - (r.2.eval env).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env).val = 0 ∨ (r.2.eval env).val = 1 := by have := f2_val_lt (r.2.eval env); omega
  have hm := modSubQ_math_cs hc' hb (wordVal_lt env r.1) (wordVal_lt env r2) hc1 hc2' hr hr2
  have hw := modSubQ_math_wrap_cs hc' hb (wordVal_lt env r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env).val) =
      if wordVal env (constWord 254 c) ≥ wordVal env b then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env (constWord 254 c) ≥ wordVal env b <;> simp [hge]
  exact soundJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

theorem modSubQDiscardBorrowConstLeftSkip_complete (env : ProverEnvironment K) (c : ℕ) (b : Word 254)
    (t : ℕ) (ht : t < 254) (hc2 : c < 2 ^ 254) (hmod : c % 2 ^ t = 2 ^ t - 1)
    (hc : c < q) (hb : wordVal env.toEnvironment b < q) :
    completeJudge env (modSubQDiscardBorrowConstLeftSkip c b t ht hc2 hmod)
      (fun res => ModSubQDiscardBorrowSpec env.toEnvironment (constWord 254 c) b res) := by
  unfold modSubQDiscardBorrowConstLeftSkip ModSubQDiscardBorrowSpec
  have hc' : wordVal env.toEnvironment (constWord 254 c) < q := by rw [wordVal_const_lt_cs env.toEnvironment hc]; exact hc
  refine completeJudge.bind (subConstLeftSkip_complete env c b t ht hc2 hmod) fun r hr => ?_
  refine completeJudge.bind (rippleSum_complete env (n := 253) r.1 (maskConst 254 (1 + r.2) q) 0) fun r2 hr2 => ?_
  obtain ⟨c2, hc2', hr2⟩ := hr2
  rw [wordVal_maskConst, Nat.mod_eq_of_lt q_lt_254_cs] at hr2
  have h0 : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
  have hnot : ((1 + r.2).eval env.toEnvironment).val = 1 - (r.2.eval env.toEnvironment).val := f2_not_val _
  rw [h0, Nat.add_zero, hnot] at hr2
  have hc1 : (r.2.eval env.toEnvironment).val = 0 ∨ (r.2.eval env.toEnvironment).val = 1 := by
    have := f2_val_lt (r.2.eval env.toEnvironment); omega
  have hm := modSubQ_math_cs hc' hb (wordVal_lt env.toEnvironment r.1) (wordVal_lt env.toEnvironment r2) hc1 hc2' hr hr2
  have hw := modSubQ_math_wrap_cs hc' hb (wordVal_lt env.toEnvironment r.1) hc1 hr
  have hwrap : (((1 + r.2).eval env.toEnvironment).val) =
      if wordVal env.toEnvironment (constWord 254 c) ≥ wordVal env.toEnvironment b then 0 else 1 := by
    rw [hnot, hw]
    by_cases hge : wordVal env.toEnvironment (constWord 254 c) ≥ wordVal env.toEnvironment b <;> simp [hge]
  exact completeJudge.pure (r2, 1 + r.2) ⟨hm.2, hm.1, hwrap⟩

def rnsModSubQConstSkip (a : Word 254) (aR : RnsVal) (c t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1) : Circuit K (Word 254 × Wire × RnsVal) := do
  let (r, wrap) ← modSubQDiscardBorrowConstRightSkip a c t ht hc hwmod
  let kR := OptOther15.muxRnsConst wrap (-((q - c : ℕ) : ℤ)) (c : ℤ)
  let rR ← rnsSub aR kR
  pure (r, wrap, rR)

def rnsModSubQConstSkipCost (t : ℕ) : Count := modSubQDiscardBorrowConstRightSkipCost t + rnsSubCost
def rnsModSubQConstSkipElab (t : ℕ) : ℕ := (506 - t) + rnsSubElab

theorem rnsModSubQConstSkip_cost (a : Word 254) (aR : RnsVal) (c t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1) :
    CostIs (rnsModSubQConstSkip a aR c t ht hc hwmod) (rnsModSubQConstSkipCost t) := by
  unfold rnsModSubQConstSkip rnsModSubQConstSkipCost
  exact costIs_eq
    (CostIs.bind (modSubQDiscardBorrowConstRightSkip_cost a c t ht hc hwmod) fun rw =>
     CostIs.bind (rnsSub_cost aR (OptOther15.muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ))) fun rR =>
     CostIs.pure (rw.1, rw.2, rR))
    (by simp only [count_add_assoc_cs, count_add_zero_cs])

theorem rnsModSubQConstSkip_elab (a : Word 254) (aR : RnsVal) (c t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1) :
    ElabSpec (rnsModSubQConstSkip a aR c t ht hc hwmod) (rnsModSubQConstSkipElab t) := by
  unfold rnsModSubQConstSkip rnsModSubQConstSkipElab
  exact (ElabSpec.bind (modSubQDiscardBorrowConstRightSkip_elab a c t ht hc hwmod) fun rw =>
    ElabSpec.bind (rnsSub_elab aR (OptOther15.muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ))) fun rR =>
    ElabSpec.pure (rw.1, rw.2, rR)).eq (by omega)

theorem rnsModSubQConstSkip_checked {aff : Prop} (a : Word 254) (aR : RnsVal) (c t : ℕ)
    (ht : t < 254) (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1)
    (ha : aff → GF2Core.AffineW a) (haR : aff → RnsAffine aR) :
    Checked aff (rnsModSubQConstSkip a aR c t ht hc hwmod)
      (fun r => GF2Core.AffineW r.1 ∧ Affine r.2.1 ∧ RnsAffine r.2.2) := by
  unfold rnsModSubQConstSkip
  refine Checked.bind (modSubQDiscardBorrowConstRightSkip_checked a c t ht hc hwmod ha) fun rw hrw => ?_
  refine Checked.bind (rnsSub_checked (a := aR)
    (b := OptOther15.muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ)) haR
    (fun h => OptOther15.muxRnsConst_affine rw.2 _ _ (hrw h).2)) fun rR hrR => ?_
  exact Checked.pure (rw.1, rw.2, rR) (fun h => ⟨(hrw h).1, (hrw h).2, hrR h⟩)

theorem rnsModSubQConstSkip_safe {k : ℕ} (a : Word 254) (aR : RnsVal) (c t : ℕ) (ht : t < 254)
    (hc : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1)
    (ha : ReadsW k a) (haR : RnsReads k aR) :
    Safe k (rnsModSubQConstSkip a aR c t ht hc hwmod)
      (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2.1 ∧ RnsReads k' r.2.2) := by
  unfold rnsModSubQConstSkip
  refine Safe.bind (modSubQDiscardBorrowConstRightSkip_safe a c t ht hc hwmod ha) fun k1 h1 rw hrw => ?_
  have hkR : RnsReads k1 (OptOther15.muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ)) :=
    OptOther15.muxRnsConst_reads rw.2 _ _ hrw.2
  refine Safe.bind (rnsSub_safe (rnsReads_mono h1 haR) hkR) fun k3 h3 rR hrR => ?_
  exact Safe.pure (rw.1, rw.2, rR) fun k4 h4 =>
    ⟨hrw.1.mono (by omega), hrw.2.mono (by omega), rnsReads_mono h4 hrR⟩

private theorem rnsModSubQConst_val_cs (env : Environment K) {a : Word 254} {c vr : ℕ}
    (ha : wordVal env a < q) (hc : c < q)
    (hvr : vr = if wordVal env a ≥ c then wordVal env a - c else wordVal env a + q - c) :
    (vr : ℤ) = (wordVal env a : ℤ) -
      (if (if wordVal env a ≥ c then 0 else 1) = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) := by
  by_cases hge : wordVal env a ≥ c
  · rw [hvr, if_pos hge, if_pos hge, if_neg (by decide : ¬ (0 = (1 : ℕ)))]
    have hsub : c ≤ wordVal env a := hge
    rw [Nat.cast_sub hsub]
  · rw [hvr, if_neg hge, if_neg hge, if_pos rfl]
    have hle : c ≤ q := le_of_lt hc
    have h1 : wordVal env a + q - c = wordVal env a + (q - c) := by omega
    rw [h1, Nat.cast_add, Nat.cast_sub hle]
    ring

theorem rnsModSubQConstSkip_sound (env : Environment K) (a : Word 254) (aR : RnsVal) (c t : ℕ)
    (ht : t < 254) (hc2 : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1)
    (ha : wordVal env a < q) (hc : c < q)
    (haR : RnsRepresents env aR (wordVal env a)) :
    soundJudge env (rnsModSubQConstSkip a aR c t ht hc2 hwmod) (fun r =>
      wordVal env r.1 < q ∧
      wordVal env r.1 = (if wordVal env a ≥ c then wordVal env a - c else wordVal env a + q - c) ∧
      (r.2.1.eval env).val = (if wordVal env a ≥ c then 0 else 1) ∧
      RnsRepresents env r.2.2 (wordVal env r.1)) := by
  unfold rnsModSubQConstSkip
  refine soundJudge.bind (modSubQDiscardBorrowConstRightSkip_sound env a c t ht hc2 hwmod ha hc) fun rw hrw => ?_
  obtain ⟨hrlt, hreq, hwrap⟩ := hrw
  rw [wordVal_const_lt_cs env hc] at hreq hwrap
  have hkR : RnsRepresents env (OptOther15.muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ))
      (if rw.2.eval env = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) :=
    OptOther15.muxRnsConst_represents env rw.2 _ _
  refine soundJudge.bind (rnsSub_sound env haR hkR) fun rR hrR => ?_
  have hsel : (if rw.2.eval env = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) =
      (if (if wordVal env a ≥ c then 0 else 1) = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) := by
    have hval := hwrap
    by_cases hge : wordVal env a ≥ c
    · have hval0 : (rw.2.eval env).val = 0 := by rw [hval, if_pos hge]
      have hne : rw.2.eval env ≠ 1 := by
        intro h
        have hv : (rw.2.eval env).val = 1 := by rw [h]; decide
        omega
      rw [if_neg hne]; simp [hge]
    · have h1 : (rw.2.eval env).val = 1 := by rw [hval, if_neg hge]
      have he : rw.2.eval env = 1 := (f2_eval_eq_one_iff _).mpr h1
      rw [if_pos he]; simp [hge]
  rw [hsel] at hrR
  have hval := rnsModSubQConst_val_cs env ha hc hreq
  rw [← hval] at hrR
  exact soundJudge.pure (rw.1, rw.2, rR) ⟨hrlt, hreq, hwrap, hrR⟩

theorem rnsModSubQConstSkip_complete (env : ProverEnvironment K) (a : Word 254) (aR : RnsVal)
    (c t : ℕ) (ht : t < 254) (hc2 : c < 2 ^ 254) (hwmod : ((2 ^ 254 - 1) - c) % 2 ^ t = 2 ^ t - 1)
    (ha : wordVal env.toEnvironment a < q) (hc : c < q)
    (haR : RnsRepresents env.toEnvironment aR (wordVal env.toEnvironment a)) :
    completeJudge env (rnsModSubQConstSkip a aR c t ht hc2 hwmod) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      wordVal env.toEnvironment r.1 =
        (if wordVal env.toEnvironment a ≥ c then wordVal env.toEnvironment a - c
          else wordVal env.toEnvironment a + q - c) ∧
      (r.2.1.eval env.toEnvironment).val = (if wordVal env.toEnvironment a ≥ c then 0 else 1) ∧
      RnsRepresents env.toEnvironment r.2.2 (wordVal env.toEnvironment r.1)) := by
  unfold rnsModSubQConstSkip
  refine completeJudge.bind (modSubQDiscardBorrowConstRightSkip_complete env a c t ht hc2 hwmod ha hc) fun rw hrw => ?_
  obtain ⟨hrlt, hreq, hwrap⟩ := hrw
  rw [wordVal_const_lt_cs env.toEnvironment hc] at hreq hwrap
  have hkR : RnsRepresents env.toEnvironment (OptOther15.muxRnsConst rw.2 (-((q - c : ℕ) : ℤ)) (c : ℤ))
      (if rw.2.eval env.toEnvironment = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) :=
    OptOther15.muxRnsConst_represents env.toEnvironment rw.2 _ _
  refine completeJudge.bind (rnsSub_complete env haR hkR) fun rR hrR => ?_
  have hsel : (if rw.2.eval env.toEnvironment = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) =
      (if (if wordVal env.toEnvironment a ≥ c then 0 else 1) = 1 then -((q - c : ℕ) : ℤ) else (c : ℤ)) := by
    have hval := hwrap
    by_cases hge : wordVal env.toEnvironment a ≥ c
    · have hval0 : (rw.2.eval env.toEnvironment).val = 0 := by rw [hval, if_pos hge]
      have hne : rw.2.eval env.toEnvironment ≠ 1 := by
        intro h
        have hv : (rw.2.eval env.toEnvironment).val = 1 := by rw [h]; decide
        omega
      rw [if_neg hne]; simp [hge]
    · have h1 : (rw.2.eval env.toEnvironment).val = 1 := by rw [hval, if_neg hge]
      have he : rw.2.eval env.toEnvironment = 1 := (f2_eval_eq_one_iff _).mpr h1
      rw [if_pos he]; simp [hge]
  rw [hsel] at hrR
  have hval := rnsModSubQConst_val_cs env.toEnvironment ha hc hreq
  rw [← hval] at hrR
  exact completeJudge.pure (rw.1, rw.2, rR) ⟨hrlt, hreq, hwrap, hrR⟩

/-! ## Concrete live specializations -/

private theorem q1_hwmod : ((2 ^ 254 - 1) - (q - 1)) % 2 ^ 28 = 2 ^ 28 - 1 := by decide
private theorem q1_lt : q - 1 < 2 ^ 254 := q_sub_one_lt_254_cs
private theorem qA3_hwmod : ((2 ^ 254 - 1) - (q - A3_nat)) % 2 ^ 3 = 2 ^ 3 - 1 := by decide
private theorem qA3_lt : q - A3_nat < 2 ^ 254 := q_sub_A3_lt_254_cs
private theorem q1_lt_q : q - 1 < q := by
  have : 0 < q := by decide
  omega
private theorem qA3_lt_q : q - A3_nat < q := by
  have h : A3_nat < q := A3_nat_lt_q
  have hpos : 0 < A3_nat := by unfold A3_nat; decide
  have hq : 0 < q := by decide
  omega

def rnsModSubQConstQ1 (a : Word 254) (aR : RnsVal) : Circuit K (Word 254 × Wire × RnsVal) :=
  rnsModSubQConstSkip a aR (q - 1) 28 (by decide) q1_lt q1_hwmod

def rnsModSubQConstQ1Cost : Count := rnsModSubQConstSkipCost 28
def rnsModSubQConstQ1Elab : ℕ := rnsModSubQConstSkipElab 28

theorem rnsModSubQConstQ1_cost (a : Word 254) (aR : RnsVal) :
    CostIs (rnsModSubQConstQ1 a aR) rnsModSubQConstQ1Cost :=
  rnsModSubQConstSkip_cost a aR (q - 1) 28 (by decide) q1_lt q1_hwmod

theorem rnsModSubQConstQ1_elab (a : Word 254) (aR : RnsVal) :
    ElabSpec (rnsModSubQConstQ1 a aR) rnsModSubQConstQ1Elab :=
  rnsModSubQConstSkip_elab a aR (q - 1) 28 (by decide) q1_lt q1_hwmod

theorem rnsModSubQConstQ1_checked {aff : Prop} (a : Word 254) (aR : RnsVal)
    (ha : aff → GF2Core.AffineW a) (haR : aff → RnsAffine aR) :
    Checked aff (rnsModSubQConstQ1 a aR)
      (fun r => GF2Core.AffineW r.1 ∧ Affine r.2.1 ∧ RnsAffine r.2.2) :=
  rnsModSubQConstSkip_checked a aR (q - 1) 28 (by decide) q1_lt q1_hwmod ha haR

theorem rnsModSubQConstQ1_safe {k : ℕ} (a : Word 254) (aR : RnsVal)
    (ha : ReadsW k a) (haR : RnsReads k aR) :
    Safe k (rnsModSubQConstQ1 a aR)
      (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2.1 ∧ RnsReads k' r.2.2) :=
  rnsModSubQConstSkip_safe a aR (q - 1) 28 (by decide) q1_lt q1_hwmod ha haR

theorem rnsModSubQConstQ1_sound (env : Environment K) (a : Word 254) (aR : RnsVal)
    (ha : wordVal env a < q) (haR : RnsRepresents env aR (wordVal env a)) :
    soundJudge env (rnsModSubQConstQ1 a aR) (fun r =>
      wordVal env r.1 < q ∧
      wordVal env r.1 = (if wordVal env a ≥ q - 1 then wordVal env a - (q - 1)
        else wordVal env a + q - (q - 1)) ∧
      (r.2.1.eval env).val = (if wordVal env a ≥ q - 1 then 0 else 1) ∧
      RnsRepresents env r.2.2 (wordVal env r.1)) :=
  rnsModSubQConstSkip_sound env a aR (q - 1) 28 (by decide) q1_lt q1_hwmod ha q1_lt_q haR

theorem rnsModSubQConstQ1_complete (env : ProverEnvironment K) (a : Word 254) (aR : RnsVal)
    (ha : wordVal env.toEnvironment a < q)
    (haR : RnsRepresents env.toEnvironment aR (wordVal env.toEnvironment a)) :
    completeJudge env (rnsModSubQConstQ1 a aR) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      wordVal env.toEnvironment r.1 =
        (if wordVal env.toEnvironment a ≥ q - 1 then wordVal env.toEnvironment a - (q - 1)
          else wordVal env.toEnvironment a + q - (q - 1)) ∧
      (r.2.1.eval env.toEnvironment).val = (if wordVal env.toEnvironment a ≥ q - 1 then 0 else 1) ∧
      RnsRepresents env.toEnvironment r.2.2 (wordVal env.toEnvironment r.1)) :=
  rnsModSubQConstSkip_complete env a aR (q - 1) 28 (by decide) q1_lt q1_hwmod ha q1_lt_q haR

def rnsModSubQConstQA3 (a : Word 254) (aR : RnsVal) : Circuit K (Word 254 × Wire × RnsVal) :=
  rnsModSubQConstSkip a aR (q - A3_nat) 3 (by decide) qA3_lt qA3_hwmod

def rnsModSubQConstQA3Cost : Count := rnsModSubQConstSkipCost 3
def rnsModSubQConstQA3Elab : ℕ := rnsModSubQConstSkipElab 3

theorem rnsModSubQConstQA3_cost (a : Word 254) (aR : RnsVal) :
    CostIs (rnsModSubQConstQA3 a aR) rnsModSubQConstQA3Cost :=
  rnsModSubQConstSkip_cost a aR (q - A3_nat) 3 (by decide) qA3_lt qA3_hwmod

theorem rnsModSubQConstQA3_elab (a : Word 254) (aR : RnsVal) :
    ElabSpec (rnsModSubQConstQA3 a aR) rnsModSubQConstQA3Elab :=
  rnsModSubQConstSkip_elab a aR (q - A3_nat) 3 (by decide) qA3_lt qA3_hwmod

theorem rnsModSubQConstQA3_checked {aff : Prop} (a : Word 254) (aR : RnsVal)
    (ha : aff → GF2Core.AffineW a) (haR : aff → RnsAffine aR) :
    Checked aff (rnsModSubQConstQA3 a aR)
      (fun r => GF2Core.AffineW r.1 ∧ Affine r.2.1 ∧ RnsAffine r.2.2) :=
  rnsModSubQConstSkip_checked a aR (q - A3_nat) 3 (by decide) qA3_lt qA3_hwmod ha haR

theorem rnsModSubQConstQA3_safe {k : ℕ} (a : Word 254) (aR : RnsVal)
    (ha : ReadsW k a) (haR : RnsReads k aR) :
    Safe k (rnsModSubQConstQA3 a aR)
      (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2.1 ∧ RnsReads k' r.2.2) :=
  rnsModSubQConstSkip_safe a aR (q - A3_nat) 3 (by decide) qA3_lt qA3_hwmod ha haR

theorem rnsModSubQConstQA3_sound (env : Environment K) (a : Word 254) (aR : RnsVal)
    (ha : wordVal env a < q) (haR : RnsRepresents env aR (wordVal env a)) :
    soundJudge env (rnsModSubQConstQA3 a aR) (fun r =>
      wordVal env r.1 < q ∧
      wordVal env r.1 = (if wordVal env a ≥ q - A3_nat then wordVal env a - (q - A3_nat)
        else wordVal env a + q - (q - A3_nat)) ∧
      (r.2.1.eval env).val = (if wordVal env a ≥ q - A3_nat then 0 else 1) ∧
      RnsRepresents env r.2.2 (wordVal env r.1)) :=
  rnsModSubQConstSkip_sound env a aR (q - A3_nat) 3 (by decide) qA3_lt qA3_hwmod ha qA3_lt_q haR

theorem rnsModSubQConstQA3_complete (env : ProverEnvironment K) (a : Word 254) (aR : RnsVal)
    (ha : wordVal env.toEnvironment a < q)
    (haR : RnsRepresents env.toEnvironment aR (wordVal env.toEnvironment a)) :
    completeJudge env (rnsModSubQConstQA3 a aR) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      wordVal env.toEnvironment r.1 =
        (if wordVal env.toEnvironment a ≥ q - A3_nat then wordVal env.toEnvironment a - (q - A3_nat)
          else wordVal env.toEnvironment a + q - (q - A3_nat)) ∧
      (r.2.1.eval env.toEnvironment).val = (if wordVal env.toEnvironment a ≥ q - A3_nat then 0 else 1) ∧
      RnsRepresents env.toEnvironment r.2.2 (wordVal env.toEnvironment r.1)) :=
  rnsModSubQConstSkip_complete env a aR (q - A3_nat) 3 (by decide) qA3_lt qA3_hwmod ha qA3_lt_q haR

private theorem one_mod_one : (1 : ℕ) % 2 ^ 1 = 2 ^ 1 - 1 := by decide
private theorem one_lt_254 : (1 : ℕ) < 2 ^ 254 := by decide
private theorem one_lt_q : (1 : ℕ) < q := by decide

def modSubQDiscardBorrowConstLeftOne (b : Word 254) : Circuit K (Word 254 × Wire) :=
  modSubQDiscardBorrowConstLeftSkip 1 b 1 (by decide) one_lt_254 one_mod_one

def modSubQDiscardBorrowConstLeftOneCost : Count := modSubQDiscardBorrowConstLeftSkipCost 1

theorem modSubQDiscardBorrowConstLeftOne_cost (b : Word 254) :
    CostIs (modSubQDiscardBorrowConstLeftOne b) modSubQDiscardBorrowConstLeftOneCost :=
  modSubQDiscardBorrowConstLeftSkip_cost 1 b 1 (by decide) one_lt_254 one_mod_one

theorem modSubQDiscardBorrowConstLeftOne_elab (b : Word 254) :
    ElabSpec (modSubQDiscardBorrowConstLeftOne b) 505 := by
  have h := modSubQDiscardBorrowConstLeftSkip_elab 1 b 1 (by decide) one_lt_254 one_mod_one
  simpa [modSubQDiscardBorrowConstLeftOne] using h

theorem modSubQDiscardBorrowConstLeftOne_checked {aff : Prop} (b : Word 254)
    (hb : aff → GF2Core.AffineW b) :
    Checked aff (modSubQDiscardBorrowConstLeftOne b) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) :=
  modSubQDiscardBorrowConstLeftSkip_checked 1 b 1 (by decide) one_lt_254 one_mod_one hb

theorem modSubQDiscardBorrowConstLeftOne_safe {k : ℕ} (b : Word 254) (hb : ReadsW k b) :
    Safe k (modSubQDiscardBorrowConstLeftOne b) (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2) :=
  modSubQDiscardBorrowConstLeftSkip_safe 1 b 1 (by decide) one_lt_254 one_mod_one hb

theorem modSubQDiscardBorrowConstLeftOne_sound (env : Environment K) (b : Word 254)
    (hb : wordVal env b < q) :
    soundJudge env (modSubQDiscardBorrowConstLeftOne b)
      (ModSubQDiscardBorrowSpec env (constWord 254 1) b) :=
  modSubQDiscardBorrowConstLeftSkip_sound env 1 b 1 (by decide) one_lt_254 one_mod_one one_lt_q hb

theorem modSubQDiscardBorrowConstLeftOne_complete (env : ProverEnvironment K) (b : Word 254)
    (hb : wordVal env.toEnvironment b < q) :
    completeJudge env (modSubQDiscardBorrowConstLeftOne b)
      (fun res => ModSubQDiscardBorrowSpec env.toEnvironment (constWord 254 1) b res) :=
  modSubQDiscardBorrowConstLeftSkip_complete env 1 b 1 (by decide) one_lt_254 one_mod_one one_lt_q hb

end OptSelector1
