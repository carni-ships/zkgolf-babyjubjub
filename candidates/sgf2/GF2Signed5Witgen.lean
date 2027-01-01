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
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Solution.BabyJubJubScalarMulGF2.MontComplete
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces


section


/-!
# Tier-2B Signed 5-Bit Window Recoding & Conditional Point Negation

Provides two small, verified GF(2) sub-circuits for 5-bit signed-digit (`[-16..16]`)
scalar multiplication:
- `signed5Recode`: recodes a 5-bit window `b` + carry-in `cin` into `(cout, absD)`
  with `absD ≤ 16` and `b + cin = 32 * cout + (-1)^cout * absD` (`20` allocs, `20` constraints).
- `condNegMont`: conditionally negates a `MontWire` via `modSubQ 0 v` + `muxWord`
  (`762` allocs, `762` constraints).
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q Fq Point OnCurve add zero)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.MontCurve
open Solution.BabyJubJubScalarMulGF2.MontComplete
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontComplete

private theorem count_add_mk' (a1 c1 a2 c2 : ℕ) :
    (⟨a1, c1⟩ : Count) + ⟨a2, c2⟩ = ⟨a1 + a2, c1 + c2⟩ := rfl

private theorem word5_decomp (env : Environment K) (s : Word 5) :
    wordVal env s =
      (s[0].eval env).val + 2 * (s[1].eval env).val + 4 * (s[2].eval env).val +
      8 * (s[3].eval env).val + 16 * (s[4].eval env).val := by
  rw [wordVal_eq_sum]
  simp [Finset.sum_range_succ]
  omega

private theorem word5_not_val (env : Environment K) (s : Word 5) :
    wordVal env (Vector.ofFn fun i : Fin 5 => (1 : Wire) + s[i]) = 31 - wordVal env s := by
  have h1 := word5_decomp env (Vector.ofFn fun i : Fin 5 => (1 : Wire) + s[i])
  have h2 := word5_decomp env s
  have hnot (j : ℕ) (hj : j < 5) :
      ((Vector.ofFn fun i : Fin 5 => (1 : Wire) + s[i])[j].eval env).val =
      1 - (s[j].eval env).val := by
    simp only [Vector.getElem_ofFn]
    exact f2_not_val (s[j].eval env)
  rw [hnot 0 (by decide), hnot 1 (by decide), hnot 2 (by decide),
      hnot 3 (by decide), hnot 4 (by decide)] at h1
  have b0 := f2_val_lt (s[0].eval env)
  have b1 := f2_val_lt (s[1].eval env)
  have b2 := f2_val_lt (s[2].eval env)
  have b3 := f2_val_lt (s[3].eval env)
  have b4 := f2_val_lt (s[4].eval env)
  omega

/-! ## 1. `signed5Recode` (`20` allocs, `20` constraints) -/

def signed5Recode (b : Word 5) (cin : Wire) : Circuit K (Wire × Word 5) := do
  let (s, c5) ← rippleAddCin b (constWord 5 0) cin
  let s01 ← orGate (s[0]'(by decide)) (s[1]'(by decide))
  let s23 ← orGate (s[2]'(by decide)) (s[3]'(by decide))
  let nz4 ← orGate s01 s23
  let ge17_lo ← andGate (s[4]'(by decide)) nz4
  let cout ← orGate c5 ge17_lo
  let notS : Word 5 := Vector.ofFn fun i => (1 : Wire) + s[i]
  let (negS, _) ← rippleAddCin notS (constWord 5 0) 1
  let absD ← muxWord cout negS s
  pure (cout, absD)

def signed5RecodeCost : ℕ := 20

theorem signed5Recode_cost (b : Word 5) (cin : Wire) :
    CostIs (signed5Recode b cin) ⟨signed5RecodeCost, signed5RecodeCost⟩ :=
  costIs_eq
    (CostIs.bind (rippleAddCin_cost b (constWord 5 0) cin) fun r =>
     CostIs.bind (orGate_cost _ _) fun s01 =>
     CostIs.bind (orGate_cost _ _) fun s23 =>
     CostIs.bind (orGate_cost s01 s23) fun nz4 =>
     CostIs.bind (andGate_cost _ nz4) fun ge17_lo =>
     CostIs.bind (orGate_cost r.2 ge17_lo) fun cout =>
     CostIs.bind (rippleAddCin_cost _ (constWord 5 0) 1) fun negR =>
     muxWord_cost cout negR.1 r.1)
    (by simp only [signed5RecodeCost, count_add_mk'])

theorem signed5Recode_elab (b : Word 5) (cin : Wire) :
    ElabSpec (signed5Recode b cin) signed5RecodeCost :=
  ElabSpec.eq
    (ElabSpec.bind (rippleAddCin_elab b (constWord 5 0) cin) fun r =>
     ElabSpec.bind (orGate_elab (r.1[0]'(by decide)) (r.1[1]'(by decide))) fun s01 =>
     ElabSpec.bind (orGate_elab (r.1[2]'(by decide)) (r.1[3]'(by decide))) fun s23 =>
     ElabSpec.bind (orGate_elab s01 s23) fun nz4 =>
     ElabSpec.bind (andGate_elab (r.1[4]'(by decide)) nz4) fun ge17_lo =>
     ElabSpec.bind (orGate_elab r.2 ge17_lo) fun cout =>
     ElabSpec.bind (rippleAddCin_elab (Vector.ofFn fun i => (1 : Wire) + r.1[i]) (constWord 5 0) 1) fun negR =>
     ElabSpec.bind (muxWord_elab cout negR.1 r.1) fun _ => ElabSpec.pure _)
    (by simp only [signed5RecodeCost])

theorem signed5Recode_checked {aff : Prop} (b : Word 5) (cin : Wire)
    (hb : aff → GF2Core.AffineW b) (hcin : aff → Affine cin) :
    Checked aff (signed5Recode b cin) (fun r => Affine r.1 ∧ GF2Core.AffineW r.2) :=
  Checked.bind (rippleAddCin_checked b (constWord 5 0) cin hb (fun _ => affine_constWord 5 0) hcin) fun r hr =>
  Checked.bind (orGate_checked _ _ (fun h => (hr h).1 0 (by decide)) (fun h => (hr h).1 1 (by decide))) fun s01 hs01 =>
  Checked.bind (orGate_checked _ _ (fun h => (hr h).1 2 (by decide)) (fun h => (hr h).1 3 (by decide))) fun s23 hs23 =>
  Checked.bind (orGate_checked s01 s23 hs01 hs23) fun nz4 hnz4 =>
  Checked.bind (andGate_checked _ nz4 (fun h => (hr h).1 4 (by decide)) hnz4) fun ge17_lo hge17 =>
  Checked.bind (orGate_checked r.2 ge17_lo (fun h => (hr h).2) hge17) fun cout hcout =>
  Checked.bind (rippleAddCin_checked (Vector.ofFn fun i => (1 : Wire) + r.1[i]) (constWord 5 0) 1
    (fun h i hi => by simp only [Vector.getElem_ofFn]; exact affine_add (affine_const 1) ((hr h).1 i hi))
    (fun _ => affine_constWord 5 0) (fun _ => affine_const 1)) fun negR hnegR =>
  Checked.bind (muxWord_checked cout negR.1 r.1 hcout (fun h => (hnegR h).1) (fun h => (hr h).1)) fun absD habsD =>
  Checked.pure (cout, absD) (fun h => ⟨hcout h, habsD h⟩)

theorem signed5Recode_safe {n : ℕ} (b : Word 5) (cin : Wire)
    (hb : ReadsW n b) (hcin : Reads n cin) :
    Safe n (signed5Recode b cin) (fun m r => Reads m r.1 ∧ ReadsW m r.2) := by
  refine Safe.bind (rippleAddCin_safe b (constWord 5 0) cin hb (reads_constWord n 5 0) hcin) fun m1 h1 r hr => ?_
  refine Safe.bind (orGate_safe _ _ (hr.1 0 (by decide)) (hr.1 1 (by decide))) fun m2 h2 s01 hs01 => ?_
  have hr2 : ReadsW m2 r.1 ∧ Reads m2 r.2 := ⟨fun i hi => (hr.1 i hi).mono h2, hr.2.mono h2⟩
  refine Safe.bind (orGate_safe _ _ (hr2.1 2 (by decide)) (hr2.1 3 (by decide))) fun m3 h3 s23 hs23 => ?_
  have hr3 : ReadsW m3 r.1 ∧ Reads m3 r.2 := ⟨fun i hi => (hr2.1 i hi).mono h3, hr2.2.mono h3⟩
  refine Safe.bind (orGate_safe s01 s23 (hs01.mono h3) hs23) fun m4 h4 nz4 hnz4 => ?_
  have hr4 : ReadsW m4 r.1 ∧ Reads m4 r.2 := ⟨fun i hi => (hr3.1 i hi).mono h4, hr3.2.mono h4⟩
  refine Safe.bind (andGate_safe _ nz4 (hr4.1 4 (by decide)) hnz4) fun m5 h5 ge17 hge17 => ?_
  have hr5 : ReadsW m5 r.1 ∧ Reads m5 r.2 := ⟨fun i hi => (hr4.1 i hi).mono h5, hr4.2.mono h5⟩
  refine Safe.bind (orGate_safe r.2 ge17 hr5.2 hge17) fun m6 h6 cout hcout => ?_
  have hr6 : ReadsW m6 r.1 := fun i hi => (hr5.1 i hi).mono h6
  refine Safe.bind (rippleAddCin_safe (Vector.ofFn fun i => (1 : Wire) + r.1[i]) (constWord 5 0) 1
    (fun i hi => by simp only [Vector.getElem_ofFn]; exact (Reads.const m6 1).add (hr6 i hi))
    (reads_constWord m6 5 0) (Reads.const m6 1)) fun m7 h7 negR hnegR => ?_
  have hr7 : ReadsW m7 r.1 := fun i hi => (hr6 i hi).mono h7
  refine Safe.bind (muxWord_safe cout negR.1 r.1 (hcout.mono h7) hnegR.1 hr7) fun m8 h8 absD habsD => ?_
  exact Safe.pure (cout, absD) fun _ hk => ⟨(hcout.mono (by omega)).mono hk, fun i hi => (habsD i hi).mono hk⟩

private theorem signed5Recode_math (env : Environment K) (b : Word 5) (cin : Wire)
    {s : Word 5} {c5 s01 s23 nz4 ge17_lo cout : Wire} {negS : Word 5} {cneg : Wire} {absD : Word 5}
    (hs : wordVal env s + 32 * (c5.eval env).val = wordVal env b + (cin.eval env).val)
    (hs01 : s01.eval env = 1 ↔ s[0].eval env = 1 ∨ s[1].eval env = 1)
    (hs23 : s23.eval env = 1 ↔ s[2].eval env = 1 ∨ s[3].eval env = 1)
    (hnz4 : nz4.eval env = 1 ↔ s01.eval env = 1 ∨ s23.eval env = 1)
    (hge17 : ge17_lo.eval env = (s[4].eval env) * (nz4.eval env))
    (hcout : cout.eval env = 1 ↔ c5.eval env = 1 ∨ ge17_lo.eval env = 1)
    (hneg : wordVal env negS + 32 * (cneg.eval env).val =
      wordVal env (Vector.ofFn fun i : Fin 5 => (1 : Wire) + s[i]) + 1)
    (habs : wordVal env absD = if cout.eval env = 1 then wordVal env negS else wordVal env s) :
    wordVal env absD ≤ 16 ∧
    (wordVal env b + (cin.eval env).val : ℤ) =
      32 * ((cout.eval env).val : ℤ) +
        if cout.eval env = 1 then -(wordVal env absD : ℤ) else (wordVal env absD : ℤ) := by
  have hb_lt : wordVal env b < 32 := wordVal_lt env b
  have hs_lt : wordVal env s < 32 := wordVal_lt env s
  have hns_lt : wordVal env negS < 32 := wordVal_lt env negS
  have hc_lt := f2_val_lt (cin.eval env)
  have hc5_lt := f2_val_lt (c5.eval env)
  have hcneg_lt := f2_val_lt (cneg.eval env)
  have hsd := word5_decomp env s
  have hnot := word5_not_val env s
  have hb0 := f2_val_lt (s[0].eval env)
  have hb1 := f2_val_lt (s[1].eval env)
  have hb2 := f2_val_lt (s[2].eval env)
  have hb3 := f2_val_lt (s[3].eval env)
  have hb4 := f2_val_lt (s[4].eval env)
  have hnz_iff : nz4.eval env = 1 ↔
      (s[0].eval env).val + 2 * (s[1].eval env).val +
      4 * (s[2].eval env).val + 8 * (s[3].eval env).val ≥ 1 := by
    rw [hnz4, hs01, hs23]
    constructor
    · rintro ((h | h) | (h | h)) <;> rw [h] <;> simp only [ZMod.val_one] <;> omega
    · intro hge
      rcases f2_cases (s[0].eval env) with h0 | h0
      · rcases f2_cases (s[1].eval env) with h1 | h1
        · rcases f2_cases (s[2].eval env) with h2 | h2
          · rcases f2_cases (s[3].eval env) with h3 | h3
            · rw [h0, h1, h2, h3] at hge; simp at hge
            · exact Or.inr (Or.inr h3)
          · exact Or.inr (Or.inl h2)
        · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h0)
  have hge17_iff : ge17_lo.eval env = 1 ↔ wordVal env s ≥ 17 := by
    rw [hge17]
    rcases f2_cases (s[4].eval env) with h4 | h4 <;> rcases f2_cases (nz4.eval env) with hnz | hnz
    · have : ¬(wordVal env s ≥ 17) := by rw [hsd, h4]; simp; omega
      simp [h4, hnz, this]
    · have : ¬(wordVal env s ≥ 17) := by rw [hsd, h4]; simp; omega
      simp [h4, hnz, this]
    · have hn0 : nz4.eval env ≠ 1 := by rw [hnz]; decide
      have hlt : ¬((s[0].eval env).val + 2 * (s[1].eval env).val +
          4 * (s[2].eval env).val + 8 * (s[3].eval env).val ≥ 1) := fun h => hn0 (hnz_iff.mpr h)
      have : ¬(wordVal env s ≥ 17) := by rw [hsd, h4]; simp only [ZMod.val_one]; omega
      simp [h4, hnz, this]
    · have hge := hnz_iff.mp hnz
      have : wordVal env s ≥ 17 := by rw [hsd, h4]; simp only [ZMod.val_one]; omega
      simp [h4, hnz, this]
  rw [hnot] at hneg
  rcases f2_cases (cout.eval env) with hc0 | hc1
  · have hc_ne1 : cout.eval env ≠ 1 := by rw [hc0]; decide
    have hnot_or : ¬(c5.eval env = 1 ∨ ge17_lo.eval env = 1) := fun h => hc_ne1 (hcout.mpr h)
    have hc5_0 : (c5.eval env).val = 0 := by
      rcases f2_cases (c5.eval env) with h | h
      · rw [h]; rfl
      · exact absurd (Or.inl h) hnot_or
    have hs_le16 : wordVal env s ≤ 16 := by
      by_contra hgt
      exact hnot_or (Or.inr (hge17_iff.mpr (by omega)))
    rw [habs, if_neg hc_ne1, hc0, if_neg (by decide : (0 : K) ≠ 1)]
    simp only [ZMod.val_zero] at hs ⊢
    constructor
    · exact hs_le16
    · omega
  · have h_or : c5.eval env = 1 ∨ ge17_lo.eval env = 1 := hcout.mp hc1
    rw [habs, if_pos hc1, hc1, if_pos rfl]
    simp only [ZMod.val_one]
    have hsum_ge17 : wordVal env b + (cin.eval env).val ≥ 17 := by
      rcases h_or with h | h
      · rw [h] at hs; simp only [ZMod.val_one, Nat.mul_one] at hs; omega
      · have := hge17_iff.mp h; omega
    have hsum_le32 : wordVal env b + (cin.eval env).val ≤ 32 := by omega
    have hneg_eq : wordVal env negS = 32 - (wordVal env b + (cin.eval env).val) := by
      rcases f2_cases (c5.eval env) with h | h
      · rw [h] at hs; simp only [ZMod.val_zero, Nat.mul_zero, Nat.add_zero] at hs
        have hcneg0 : (cneg.eval env).val = 0 := by
          rcases f2_cases (cneg.eval env) with hc | hc
          · rw [hc]; rfl
          · rw [hc] at hneg; simp only [ZMod.val_one, Nat.mul_one] at hneg; omega
        rw [hcneg0] at hneg; omega
      · rw [h] at hs; simp only [ZMod.val_one, Nat.mul_one] at hs
        have hs0 : wordVal env s = 0 := by omega
        rw [hs0] at hneg
        have hcneg1 : (cneg.eval env).val = 1 := by
          rcases f2_cases (cneg.eval env) with hc | hc
          · rw [hc] at hneg; simp only [ZMod.val_zero, Nat.mul_zero, Nat.add_zero] at hneg; omega
          · rw [hc]; rfl
        rw [hcneg1] at hneg; omega
    constructor <;> omega

theorem signed5Recode_sound (env : Environment K) (b : Word 5) (cin : Wire) :
    soundJudge env (signed5Recode b cin) (fun r =>
      wordVal env r.2 ≤ 16 ∧
      (wordVal env b + (cin.eval env).val : ℤ) =
        32 * ((r.1.eval env).val : ℤ) +
          if r.1.eval env = 1 then -(wordVal env r.2 : ℤ) else (wordVal env r.2 : ℤ)) :=
  soundJudge.bind (rippleAddCin_sound env b (constWord 5 0) cin) fun r hr =>
  soundJudge.bind (orGate_sound env (r.1[0]'(by decide)) (r.1[1]'(by decide))) fun s01 hs01 =>
  soundJudge.bind (orGate_sound env (r.1[2]'(by decide)) (r.1[3]'(by decide))) fun s23 hs23 =>
  soundJudge.bind (orGate_sound env s01 s23) fun nz4 hnz4 =>
  soundJudge.bind (andGate_sound env (r.1[4]'(by decide)) nz4) fun ge17_lo hge17 =>
  soundJudge.bind (orGate_sound env r.2 ge17_lo) fun cout hcout =>
  soundJudge.bind (rippleAddCin_sound env (Vector.ofFn fun i : Fin 5 => (1 : Wire) + r.1[i])
    (constWord 5 0) 1) fun negR hnegR =>
  soundJudge.bind (muxWord_sound env cout negR.1 r.1) fun absD habsD => by
    rw [wordVal_constWord, Nat.zero_mod, Nat.add_zero, show (2 ^ 5 : ℕ) = 32 by decide] at hr
    rw [wordVal_constWord, Nat.zero_mod, Nat.add_zero,
      show ((1 : Wire).eval env).val = 1 from rfl, show (2 ^ 5 : ℕ) = 32 by decide] at hnegR
    exact soundJudge.pure (cout, absD)
      (signed5Recode_math env b cin hr.symm hs01 hs23 hnz4 hge17 hcout hnegR.symm habsD)

theorem signed5Recode_complete (env : ProverEnvironment K) (b : Word 5) (cin : Wire) :
    completeJudge env (signed5Recode b cin) (fun r =>
      wordVal env.toEnvironment r.2 ≤ 16 ∧
      (wordVal env.toEnvironment b + (cin.eval env.toEnvironment).val : ℤ) =
        32 * ((r.1.eval env.toEnvironment).val : ℤ) +
          if r.1.eval env.toEnvironment = 1 then -(wordVal env.toEnvironment r.2 : ℤ)
          else (wordVal env.toEnvironment r.2 : ℤ)) :=
  completeJudge.bind (rippleAddCin_complete env b (constWord 5 0) cin) fun r hr =>
  completeJudge.bind (orGate_complete env (r.1[0]'(by decide)) (r.1[1]'(by decide))) fun s01 hs01 =>
  completeJudge.bind (orGate_complete env (r.1[2]'(by decide)) (r.1[3]'(by decide))) fun s23 hs23 =>
  completeJudge.bind (orGate_complete env s01 s23) fun nz4 hnz4 =>
  completeJudge.bind (andGate_complete env (r.1[4]'(by decide)) nz4) fun ge17_lo hge17 =>
  completeJudge.bind (orGate_complete env r.2 ge17_lo) fun cout hcout =>
  completeJudge.bind (rippleAddCin_complete env (Vector.ofFn fun i : Fin 5 => (1 : Wire) + r.1[i])
    (constWord 5 0) 1) fun negR hnegR =>
  completeJudge.bind (muxWord_complete env cout negR.1 r.1) fun absD habsD => by
    rw [wordVal_constWord, Nat.zero_mod, Nat.add_zero, show (2 ^ 5 : ℕ) = 32 by decide] at hr
    rw [wordVal_constWord, Nat.zero_mod, Nat.add_zero,
      show ((1 : Wire).eval env.toEnvironment).val = 1 from rfl, show (2 ^ 5 : ℕ) = 32 by decide] at hnegR
    exact completeJudge.pure (cout, absD)
      (signed5Recode_math env.toEnvironment b cin hr.symm hs01 hs23 hnz4 hge17 hcout hnegR.symm habsD)

attribute [local irreducible] signed5Recode

/-! ## 2. `condNegMont` (`762` allocs, `762` constraints) -/

def condNegMontCost : ℕ := 508 + 254

def condNegMont (sign : Wire) (m : MontWire) : Circuit K MontWire := do
  let vNeg ← modSubQ (constWord 254 0) m.2.1
  let vOut ← muxWord sign vNeg m.2.1
  pure (m.1, vOut, m.2.2)

theorem condNegMont_cost (sign : Wire) (m : MontWire) :
    CostIs (condNegMont sign m) ⟨condNegMontCost, condNegMontCost⟩ :=
  costIs_eq
    (CostIs.bind (modSubQ_cost (constWord 254 0) m.2.1) fun vNeg =>
     CostIs.bind (muxWord_cost sign vNeg m.2.1) fun _ => CostIs.pure _)
    (by simp only [condNegMontCost]; rfl)

theorem condNegMont_elab (sign : Wire) (m : MontWire) :
    ElabSpec (condNegMont sign m) condNegMontCost :=
  ElabSpec.eq
    (ElabSpec.bind (modSubQ_elab (constWord 254 0) m.2.1) fun vNeg =>
     ElabSpec.bind (muxWord_elab sign vNeg m.2.1) fun _ => ElabSpec.pure _)
    (by simp only [condNegMontCost])

theorem condNegMont_checked {aff : Prop} (sign : Wire) (m : MontWire)
    (hsign : aff → Affine sign) (hm : aff → AffineM m) :
    Checked aff (condNegMont sign m) AffineM :=
  Checked.bind (modSubQ_checked (constWord 254 0) m.2.1
    (fun _ => affine_constWord 254 0) (fun h => (hm h).2.1)) fun vNeg hvNeg =>
  Checked.bind (muxWord_checked sign vNeg m.2.1 hsign hvNeg (fun h => (hm h).2.1)) fun vOut hvOut =>
  Checked.pure (m.1, vOut, m.2.2) fun h => ⟨(hm h).1, hvOut h, (hm h).2.2⟩

theorem condNegMont_safe {n : ℕ} (sign : Wire) (m : MontWire)
    (hsign : Reads n sign) (hm : ReadsM n m) :
    Safe n (condNegMont sign m) ReadsM := by
  refine Safe.bind (modSubQ_safe (constWord 254 0) m.2.1 (reads_constWord n 254 0) hm.2.1) fun m1 h1 vNeg hvNeg => ?_
  have hm1 := readsM_mono hm h1
  refine Safe.bind (muxWord_safe sign vNeg m.2.1 (hsign.mono h1) hvNeg hm1.2.1) fun m2 h2 vOut hvOut => ?_
  exact Safe.pure (m.1, vOut, m.2.2) fun _ hk =>
    ⟨readsW_mono hm1.1 (le_trans h2 hk), readsW_mono hvOut hk, (hm1.2.2.mono h2).mono hk⟩

private theorem montRepValid_edNeg {P : Point} {mr : MontRep} (h : MontRepValid P mr) :
    MontRepValid (edNeg P) ⟨mr.u, -mr.v, mr.isInf⟩ := by
  unfold MontRepValid at *
  by_cases hPz : P = zero
  · have hNz : edNeg P = zero := by rw [hPz, edNeg_zero]
    rw [if_pos hPz] at h; rw [if_pos hNz]
    simpa using h
  · have hNz : edNeg P ≠ zero := fun h0 => hPz (by
      cases P; simp [edNeg, zero] at h0 ⊢; exact h0)
    rw [if_neg hPz] at h; rw [if_neg hNz]
    by_cases hPo : P = order2
    · have hNo : edNeg P = order2 := by rw [hPo]; simp [edNeg, order2]
      rw [if_pos hPo] at h; rw [if_pos hNo]
      simpa using h
    · have hNo : edNeg P ≠ order2 := fun h0 => hPo (by
        cases P; simp [edNeg, order2] at h0 ⊢; exact h0)
      rw [if_neg hPo] at h; rw [if_neg hNo]
      rcases h with ⟨hinf, hu, hv⟩
      refine ⟨hinf, ?_, ?_⟩
      · rw [hu, edToMont_edNeg]; rfl
      · rw [hv, edToMont_edNeg]; rfl

private theorem condNegMont_valid (env : Environment K) (sign : Wire) (Q : Point) (m : MontWire)
    (hq : MontWireValid env Q m) {vNeg vOut : Word 254}
    (hvNeg : wordVal env vNeg < q ∧
      wordVal env vNeg = if 0 ≥ wordVal env m.2.1 then 0 - wordVal env m.2.1 else 0 + q - wordVal env m.2.1)
    (hvOut : wordVal env vOut = if sign.eval env = 1 then wordVal env vNeg else wordVal env m.2.1) :
    MontWireValid env (if sign.eval env = 1 then edNeg Q else Q) (m.1, vOut, m.2.2) := by
  by_cases hs : sign.eval env = 1
  · rw [if_pos hs]
    rw [if_pos hs] at hvOut
    refine ⟨hq.1, by rw [hvOut]; exact hvNeg.1, ?_⟩
    have hv_fq : (wordVal env vOut : Fq) = -(wordVal env m.2.1 : Fq) := by
      rw [hvOut, hvNeg.2]
      split_ifs with h0
      · have hm0 : wordVal env m.2.1 = 0 := by omega
        rw [hm0]; simp
      · have hle : wordVal env m.2.1 ≤ q := le_of_lt hq.2.1
        rw [Nat.zero_add, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    have hrep : montRepOfEnv env (m.1, vOut, m.2.2) =
        ⟨(montRepOfEnv env m).u, -(montRepOfEnv env m).v, (montRepOfEnv env m).isInf⟩ := by
      unfold montRepOfEnv; rw [hv_fq]
    rw [hrep]
    exact montRepValid_edNeg hq.2.2
  · rw [if_neg hs]
    rw [if_neg hs] at hvOut
    refine ⟨hq.1, by rw [hvOut]; exact hq.2.1, ?_⟩
    have hrep : montRepOfEnv env (m.1, vOut, m.2.2) = montRepOfEnv env m := by
      unfold montRepOfEnv; rw [hvOut]
    rw [hrep]; exact hq.2.2

theorem condNegMont_sound (env : Environment K) (sign : Wire) (Q : Point) (m : MontWire)
    (hq : MontWireValid env Q m) :
    soundJudge env (condNegMont sign m) (fun r =>
      MontWireValid env (if sign.eval env = 1 then edNeg Q else Q) r) :=
  soundJudge.bind (modSubQ_sound env (constWord 254 0) m.2.1
    (by rw [wordVal_constWord, Nat.zero_mod]; exact (by decide : 0 < q)) hq.2.1) fun vNeg hvNeg =>
  soundJudge.bind (muxWord_sound env sign vNeg m.2.1) fun vOut hvOut => by
    rw [wordVal_constWord, Nat.zero_mod] at hvNeg
    exact soundJudge.pure (m.1, vOut, m.2.2) (condNegMont_valid env sign Q m hq hvNeg hvOut)

theorem condNegMont_complete (env : ProverEnvironment K) (sign : Wire) (Q : Point) (m : MontWire)
    (hq : MontWireValid env.toEnvironment Q m) :
    completeJudge env (condNegMont sign m) (fun r =>
      MontWireValid env.toEnvironment (if sign.eval env.toEnvironment = 1 then edNeg Q else Q) r) :=
  completeJudge.bind (modSubQ_complete env (constWord 254 0) m.2.1
    (by rw [wordVal_constWord, Nat.zero_mod]; exact (by decide : 0 < q)) hq.2.1) fun vNeg hvNeg =>
  completeJudge.bind (muxWord_complete env sign vNeg m.2.1) fun vOut hvOut => by
    rw [wordVal_constWord, Nat.zero_mod] at hvNeg
    exact completeJudge.pure (m.1, vOut, m.2.2) (condNegMont_valid env.toEnvironment sign Q m hq hvNeg hvOut)

attribute [local irreducible] condNegMont

end Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen

end

section


/-!
# Tier-2B 50-Window Signed-Digit Recoder & Bit-Slice Helpers

Recodes `k[0..249]` into 50 signed 5-bit digits `(sign_w, absD_w)` with `absD_w ≤ 16`
plus carry-out `c50`, and provides bit-slice lemmas for `k[250..253]`.
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2Signed5Recode

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Signed5Witgen

private theorem count_add_mk (a1 c1 a2 c2 : ℕ) :
    (⟨a1, c1⟩ : Count) + ⟨a2, c2⟩ = ⟨a1 + a2, c1 + c2⟩ := rfl

private theorem readsW_mono {n m k : ℕ} {w : Word k} (h : ReadsW n w) (hnm : n ≤ m) :
    ReadsW m w := fun i hi => (h i hi).mono hnm

theorem wordVal_bit_at' (env : Environment K) {n : ℕ} (w : Word n) (i : ℕ) (hi : i < n) :
    (wordVal env w / 2 ^ i) % 2 = (w[i].eval env).val := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [wordVal_pop]
    by_cases him : i = m
    · subst him
      rw [Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ i)]
      have hlt : wordVal env w.pop < 2 ^ i := wordVal_lt env w.pop
      rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
      exact Nat.mod_eq_of_lt (f2_val_lt _)
    · have him' : i < m := by omega
      have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ i)]
      have heven : 2 ∣ 2 ^ (m - i) * (w[m].eval env).val :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp heven, Nat.add_zero, Nat.mod_mod]
      simpa [Vector.getElem_pop] using ih w.pop him'

theorem wordVal_slice5 (env : Environment K) (k : Word 254) (w : ℕ) (hw : 5 * w + 4 < 254) :
    wordVal env (Vector.ofFn fun j : Fin 5 => k[5 * w + j.val]'(by omega)) =
      (wordVal env k / 2 ^ (5 * w)) % 32 := by
  rw [wordVal_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]
  have hget (j : ℕ) (hj : j < 5) :
      ((Vector.ofFn fun j : Fin 5 => k[5 * w + j.val]'(by omega))[j]?.getD 0 |> Expression.eval env).val =
        (wordVal env k / 2 ^ (5 * w + j)) % 2 := by
    have hmem : (Vector.ofFn fun j : Fin 5 => k[5 * w + j.val]'(by omega))[j]? =
        some (k[5 * w + j]'(by omega)) := by
      simp [hj]
    rw [hmem, Option.getD_some]
    exact (wordVal_bit_at' env k (5 * w + j) (by omega)).symm
  rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide), hget 4 (by decide)]
  set m := wordVal env k / 2 ^ (5 * w)
  have hd1 : wordVal env k / 2 ^ (5 * w + 1) = m / 2 := by
    simp only [m, Nat.div_div_eq_div_mul, Nat.pow_succ]
  have hd2 : wordVal env k / 2 ^ (5 * w + 2) = m / 4 := by
    simp only [m, Nat.div_div_eq_div_mul]; congr 1; rw [Nat.pow_add]
  have hd3 : wordVal env k / 2 ^ (5 * w + 3) = m / 8 := by
    simp only [m, Nat.div_div_eq_div_mul]; congr 1; rw [Nat.pow_add]
  have hd4 : wordVal env k / 2 ^ (5 * w + 4) = m / 16 := by
    simp only [m, Nat.div_div_eq_div_mul]; congr 1; rw [Nat.pow_add]
  rw [hd1, hd2, hd3, hd4]
  simp only [Nat.add_zero]
  omega

theorem wordVal_top4 (env : Environment K) (k : Word 254) :
    wordVal env (Vector.ofFn fun j : Fin 4 => k[250 + j.val]'(by omega)) =
      wordVal env k / 2 ^ 250 := by
  have hlt : wordVal env k / 2 ^ 250 < 16 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_lt_of_le (wordVal_lt env k) (by decide : 2 ^ 254 ≤ 16 * 2 ^ 250)
  rw [wordVal_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]
  have hget (j : ℕ) (hj : j < 4) :
      ((Vector.ofFn fun j : Fin 4 => k[250 + j.val]'(by omega))[j]?.getD 0 |> Expression.eval env).val =
        (wordVal env k / 2 ^ (250 + j)) % 2 := by
    have hmem : (Vector.ofFn fun j : Fin 4 => k[250 + j.val]'(by omega))[j]? =
        some (k[250 + j]'(by omega)) := by
      simp [hj]
    rw [hmem, Option.getD_some]
    exact (wordVal_bit_at' env k (250 + j) (by omega)).symm
  rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]
  have hd1 : wordVal env k / 2 ^ (250 + 1) = (wordVal env k / 2 ^ 250) / 2 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have hd2 : wordVal env k / 2 ^ (250 + 2) = (wordVal env k / 2 ^ 250) / 4 := by
    rw [Nat.div_div_eq_div_mul]; congr 1
  have hd3 : wordVal env k / 2 ^ (250 + 3) = (wordVal env k / 2 ^ 250) / 8 := by
    rw [Nat.div_div_eq_div_mul]; congr 1
  rw [hd1, hd2, hd3]
  omega

theorem wordVal_top5_eq (env : Environment K) (sum4 : Word 4) (ctop : Wire) :
    wordVal env (Vector.ofFn fun j : Fin 5 =>
      if hj : j.val < 4 then sum4[j.val]'hj else ctop) =
      wordVal env sum4 + 16 * (ctop.eval env).val := by
  rw [wordVal_eq_sum, wordVal_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.zero_add]
  have hv (i : ℕ) (hi : i < 5) :
      ((Vector.ofFn fun j : Fin 5 => if hj : j.val < 4 then sum4[j.val]'hj else ctop)[i]?.getD 0) =
        if hi4 : i < 4 then sum4[i]'hi4 else ctop := by
    simp [hi]
  have hs (i : ℕ) (hi : i < 4) : (sum4[i]?.getD 0) = sum4[i]'hi := by
    simp [hi]
  rw [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide),
      hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide)]
  simp only [show (0 : ℕ) < 4 by decide, show (1 : ℕ) < 4 by decide,
    show (2 : ℕ) < 4 by decide, show (3 : ℕ) < 4 by decide,
    show ¬((4 : ℕ) < 4) by decide, ↓reduceDIte]
  omega

def AffineDigits {w : ℕ} (d : Fin w → Wire × Word 5) : Prop :=
  ∀ i : Fin w, Affine (d i).1 ∧ GF2Core.AffineW (d i).2

def ReadsDigits (n : ℕ) {w : ℕ} (d : Fin w → Wire × Word 5) : Prop :=
  ∀ i : Fin w, Reads n (d i).1 ∧ ReadsW n (d i).2

theorem readsDigits_mono {n m : ℕ} {w : ℕ} {d : Fin w → Wire × Word 5}
    (h : ReadsDigits n d) (hnm : n ≤ m) : ReadsDigits m d :=
  fun i => ⟨(h i).1.mono hnm, readsW_mono (h i).2 hnm⟩

def carryAt {w : ℕ} (cin : Wire) (digits : Fin w → Wire × Word 5) (j : ℕ) : Wire :=
  if hj : j = 0 then cin
  else if hlt : j - 1 < w then (digits ⟨j - 1, hlt⟩).1
  else cin

def CarryChainValid (env : Environment K) (k : Word 254) (cin : Wire)
    (w : ℕ) (digits : Fin w → Wire × Word 5) (cout : Wire) : Prop :=
  cout = carryAt cin digits w ∧
  ∀ j : Fin w,
    wordVal env (digits j).2 ≤ 16 ∧
    (((wordVal env k / 2 ^ (5 * j.val)) % 32 : ℤ) + ((carryAt cin digits j.val).eval env).val : ℤ) =
      32 * (((digits j).1.eval env).val : ℤ) +
        if (digits j).1.eval env = 1 then -(wordVal env (digits j).2 : ℤ)
        else (wordVal env (digits j).2 : ℤ)

def recodeLoop (k : Word 254) : (w : ℕ) → w ≤ 50 → Wire → Circuit K ((Fin w → Wire × Word 5) × Wire)
  | 0, _, cin => pure (Fin.elim0, cin)
  | w + 1, hw, cin => do
    let (prev, cw) ← recodeLoop k w (by omega) cin
    let b : Word 5 := Vector.ofFn fun j : Fin 5 => k[5 * w + j.val]'(by omega)
    let (cnext, absD) ← signed5Recode b cw
    let digits : Fin (w + 1) → Wire × Word 5 := fun i =>
      if hi : i.val < w then prev ⟨i.val, hi⟩ else (cnext, absD)
    pure (digits, cnext)

theorem recodeLoop_cost (k : Word 254) (w : ℕ) (hw : w ≤ 50) (cin : Wire) :
    CostIs (recodeLoop k w hw cin) ⟨w * signed5RecodeCost, w * signed5RecodeCost⟩ := by
  induction w generalizing cin with
  | zero =>
    unfold recodeLoop
    exact costIs_eq (CostIs.pure _) (by simp only [Nat.zero_mul]; rfl)
  | succ w ih =>
    unfold recodeLoop
    refine costIs_eq
      (CostIs.bind (ih (by omega) cin) fun r1 =>
       CostIs.bind (signed5Recode_cost _ r1.2) fun r2 =>
       CostIs.pure _) ?_
    simp only [count_add_mk, Count.zero, Nat.add_zero, Nat.succ_mul]

theorem recodeLoop_elab (k : Word 254) (w : ℕ) (hw : w ≤ 50) (cin : Wire) :
    ElabSpec (recodeLoop k w hw cin) (w * signed5RecodeCost) := by
  induction w generalizing cin with
  | zero =>
    simpa [recodeLoop] using ElabSpec.pure _
  | succ w ih =>
    unfold recodeLoop
    refine ElabSpec.eq
      (ElabSpec.bind (ih (by omega) cin) fun r1 =>
       ElabSpec.bind (signed5Recode_elab _ r1.2) fun r2 =>
       ElabSpec.pure _) ?_
    simp only [Nat.succ_mul]; omega

theorem recodeLoop_checked {aff : Prop} (k : Word 254) (w : ℕ) (hw : w ≤ 50) (cin : Wire)
    (hk : aff → GF2Core.AffineW k) (hcin : aff → Affine cin) :
    Checked aff (recodeLoop k w hw cin) (fun r => AffineDigits r.1 ∧ Affine r.2) := by
  induction w with
  | zero =>
    unfold recodeLoop
    exact Checked.pure _ fun h => ⟨fun i => Fin.elim0 i, hcin h⟩
  | succ w ih =>
    unfold recodeLoop
    refine Checked.bind (ih (by omega)) fun r1 hr1 => ?_
    refine Checked.bind (signed5Recode_checked _ r1.2
      (fun h j _hj => by simp only [Vector.getElem_ofFn]; exact hk h (5 * w + j) (by omega))
      (fun h => (hr1 h).2)) fun r2 hr2 => ?_
    refine Checked.pure _ fun h => ⟨fun i => ?_, (hr2 h).1⟩
    by_cases hi : i.val < w
    · simp only [hi, ↓reduceDIte]
      exact (hr1 h).1 ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      exact hr2 h

theorem recodeLoop_safe {n : ℕ} (k : Word 254) (w : ℕ) (hw : w ≤ 50) (cin : Wire)
    (hk : ReadsW n k) (hcin : Reads n cin) :
    Safe n (recodeLoop k w hw cin) (fun m r => ReadsDigits m r.1 ∧ Reads m r.2) := by
  induction w generalizing n with
  | zero =>
    unfold recodeLoop
    exact Safe.pure _ fun _ hm => ⟨fun i => Fin.elim0 i, hcin.mono hm⟩
  | succ w ih =>
    unfold recodeLoop
    refine Safe.bind (ih (by omega) hk hcin) fun m1 h1 r1 hr1 => ?_
    refine Safe.bind (signed5Recode_safe _ r1.2
      (fun j hj => by simp only [Vector.getElem_ofFn]; exact (hk (5 * w + j) (by omega)).mono h1)
      hr1.2) fun m2 h2 r2 hr2 => ?_
    refine Safe.pure _ fun _ hm => ⟨fun i => ?_, hr2.1.mono hm⟩
    by_cases hi : i.val < w
    · simp only [hi, ↓reduceDIte]
      exact ⟨((hr1.1 ⟨i.val, hi⟩).1.mono h2).mono hm, readsW_mono (hr1.1 ⟨i.val, hi⟩).2 (le_trans h2 hm)⟩
    · simp only [hi, ↓reduceDIte]
      exact ⟨hr2.1.mono hm, readsW_mono hr2.2 hm⟩

private theorem carryAt_ext {w : ℕ} (cin : Wire) (prev : Fin w → Wire × Word 5)
    (digits : Fin (w + 1) → Wire × Word 5)
    (hprev : ∀ i : Fin w, digits ⟨i.val, by omega⟩ = prev i)
    (j : ℕ) (hj : j ≤ w) :
    carryAt cin digits j = carryAt cin prev j := by
  unfold carryAt
  by_cases hj0 : j = 0
  · simp [hj0]
  · have hlt1 : j - 1 < w + 1 := by omega
    have hlt2 : j - 1 < w := by omega
    simp only [hj0, ↓reduceDIte, hlt1, hlt2]
    exact congrArg Prod.fst (hprev ⟨j - 1, hlt2⟩)

theorem recodeLoop_sound (env : Environment K) (k : Word 254) (w : ℕ) (hw : w ≤ 50) (cin : Wire) :
    soundJudge env (recodeLoop k w hw cin) (fun r => CarryChainValid env k cin w r.1 r.2) := by
  induction w with
  | zero =>
    unfold recodeLoop
    exact soundJudge.pure _ ⟨by unfold carryAt; simp, fun i => Fin.elim0 i⟩
  | succ w ih =>
    unfold recodeLoop
    refine soundJudge.bind (ih (by omega)) fun r1 hr1 => ?_
    refine soundJudge.bind (signed5Recode_sound env _ r1.2) fun r2 hr2 => ?_
    refine soundJudge.pure _ ⟨?_, ?_⟩
    · unfold carryAt
      simp
    · intro j
      have hprev : ∀ i : Fin w,
          (if hi : i.val < w then r1.1 ⟨i.val, hi⟩ else r2) = r1.1 i := by
        intro i; simp [i.isLt]
      by_cases hj : j.val < w
      · have hdig : (if hi : j.val < w then r1.1 ⟨j.val, hi⟩ else r2) = r1.1 ⟨j.val, hj⟩ := by
          simp [hj]
        have hcar : carryAt cin (fun i : Fin (w + 1) =>
            if hi : i.val < w then r1.1 ⟨i.val, hi⟩ else r2) j.val =
            carryAt cin r1.1 j.val :=
          carryAt_ext cin r1.1 _ hprev j.val (by omega)
        dsimp only
        simp only [hdig]; rw [hcar]; exact hr1.2 ⟨j.val, hj⟩
      · have hjw : j.val = w := by omega
        have hdig : (if hi : j.val < w then r1.1 ⟨j.val, hi⟩ else r2) = r2 := by
          simp [hj]
        have hcar : carryAt cin (fun i : Fin (w + 1) =>
            if hi : i.val < w then r1.1 ⟨i.val, hi⟩ else r2) j.val = r1.2 := by
          rw [carryAt_ext cin r1.1 _ hprev j.val (by omega), hjw, ← hr1.1]
        dsimp only
        simp only [hdig]; rw [hcar, hjw]; rw [wordVal_slice5 env k w (by omega)] at hr2
        exact hr2

theorem recodeLoop_complete (env : ProverEnvironment K) (k : Word 254) (w : ℕ) (hw : w ≤ 50) (cin : Wire) :
    completeJudge env (recodeLoop k w hw cin) (fun r => CarryChainValid env.toEnvironment k cin w r.1 r.2) := by
  induction w with
  | zero =>
    unfold recodeLoop
    exact completeJudge.pure _ ⟨by unfold carryAt; simp, fun i => Fin.elim0 i⟩
  | succ w ih =>
    unfold recodeLoop
    refine completeJudge.bind (ih (by omega)) fun r1 hr1 => ?_
    refine completeJudge.bind (signed5Recode_complete env _ r1.2) fun r2 hr2 => ?_
    refine completeJudge.pure _ ⟨?_, ?_⟩
    · unfold carryAt
      simp
    · intro j
      have hprev : ∀ i : Fin w,
          (if hi : i.val < w then r1.1 ⟨i.val, hi⟩ else r2) = r1.1 i := by
        intro i; simp [i.isLt]
      by_cases hj : j.val < w
      · have hdig : (if hi : j.val < w then r1.1 ⟨j.val, hi⟩ else r2) = r1.1 ⟨j.val, hj⟩ := by
          simp [hj]
        have hcar : carryAt cin (fun i : Fin (w + 1) =>
            if hi : i.val < w then r1.1 ⟨i.val, hi⟩ else r2) j.val =
            carryAt cin r1.1 j.val :=
          carryAt_ext cin r1.1 _ hprev j.val (by omega)
        dsimp only
        simp only [hdig]; rw [hcar]; exact hr1.2 ⟨j.val, hj⟩
      · have hjw : j.val = w := by omega
        have hdig : (if hi : j.val < w then r1.1 ⟨j.val, hi⟩ else r2) = r2 := by
          simp [hj]
        have hcar : carryAt cin (fun i : Fin (w + 1) =>
            if hi : i.val < w then r1.1 ⟨i.val, hi⟩ else r2) j.val = r1.2 := by
          rw [carryAt_ext cin r1.1 _ hprev j.val (by omega), hjw, ← hr1.1]
        dsimp only
        simp only [hdig]; rw [hcar, hjw]; rw [wordVal_slice5 env.toEnvironment k w (by omega)] at hr2
        exact hr2

attribute [local irreducible] recodeLoop

end Solution.BabyJubJubScalarMulGF2.GF2Signed5Recode

end
