import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Arith
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OrderWindow7BTruncBase

namespace OptOrderWindow7BTrunc
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderWindow7 OptOrderWindow7B

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem assertMul_cost (a b : Wire) :
    CostIs (Circuit.assertZero (a * b)) ⟨0, 1⟩ := fun _ => rfl

private theorem assertMul_elab (a b : Wire) :
    ElabSpec (Circuit.assertZero (a * b)) 0 := ⟨fun _ => rfl, fun _ => trivial⟩

private theorem assertMul_checked {aff : Prop} (a b : Wire)
    (ha : aff → Affine a) (hb : aff → Affine b) :
    Checked aff (Circuit.assertZero (a * b)) (fun _ => True) where
  rank h := IsR1CSCirc.assertZero (isR1CSRow_mul (ha h) (hb h))
  ir _ := trivial
  output _ _ := trivial

private theorem assertMul_safe (n : ℕ) (a b : Wire) :
    Safe n (Circuit.assertZero (a * b)) (fun _ _ => True) :=
  fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩

private theorem assertMul_sound (env : Environment K) (a b : Wire) :
    soundJudge env (Circuit.assertZero (a * b)) (fun _ => (a * b).eval env = 0) := by
  intro n hs
  exact ⟨hs.1, ⟨trivial, trivial⟩⟩

private theorem assertMul_complete (env : ProverEnvironment K) (a b : Wire)
    (h : (a * b).eval env.toEnvironment = 0) :
    completeJudge env (Circuit.assertZero (a * b)) (fun _ => True) := by
  intro n _
  exact ⟨trivial, h, trivial⟩

/-- Asserts that a `(n+2)`-bit word is nonzero. Cost `⟨n, n+1⟩`: the product of
`n+2` complemented bits is built with `n` AND gates and the final product is
constrained to zero without allocating a wire. -/
def assertNonZeroWord : {n : ℕ} → Word (n + 2) → Circuit K Unit
  | 0, w => do
      let t := notWord w
      Circuit.assertZero (t[0] * t[1])
  | m + 1, w => do
      let t := notWord w
      let tail : Word (m + 1) :=
        Vector.ofFn fun i : Fin (m + 1) => t[i.val + 1]'(by omega)
      let acc ← andFold t[0] tail
      Circuit.assertZero (acc * t[m + 2])

theorem assertNonZeroWord_cost : {n : ℕ} → (w : Word (n + 2)) →
    CostIs (assertNonZeroWord w) ⟨n, n + 1⟩
  | 0, w => assertMul_cost _ _
  | m + 1, w => by
      apply costIs_eq
        (CostIs.bind (andFold_cost _ _) fun acc => assertMul_cost _ _)
      rfl

theorem assertNonZeroWord_elab : {n : ℕ} → (w : Word (n + 2)) →
    ElabSpec (assertNonZeroWord w) n
  | 0, w => assertMul_elab _ _
  | m + 1, w => by
      apply ElabSpec.eq
        (ElabSpec.bind (andFold_elab _ _) fun acc => assertMul_elab _ _)
      omega

theorem assertNonZeroWord_checked {aff : Prop} : {n : ℕ} → (w : Word (n + 2)) →
    (aff → AffW w) → Checked aff (assertNonZeroWord w) (fun _ => True)
  | 0, w, hw => by
      apply assertMul_checked
      · intro h; exact affine_notWord (hw h) 0 (by omega)
      · intro h; exact affine_notWord (hw h) 1 (by omega)
  | m + 1, w, hw => by
      apply Checked.bind
        (andFold_checked _ _
          (fun h => affine_notWord (hw h) 0 (by omega))
          (fun h i hi => by
            simp only [Vector.getElem_ofFn]
            exact affine_notWord (hw h) (i + 1) (by omega)))
      intro acc hacc
      exact assertMul_checked acc ((notWord w)[m + 2]) hacc
        (fun h => affine_notWord (hw h) (m + 2) (by omega))

theorem assertNonZeroWord_safe : {n : ℕ} → (w : Word (n + 2)) → {k : ℕ} →
    ReadsW k w → Safe k (assertNonZeroWord w) (fun _ _ => True)
  | 0, w, k, hw => by
      have h0 : Reads k ((notWord w)[0]) := reads_notWord hw 0 (by omega)
      have h1 : Reads k ((notWord w)[1]) := reads_notWord hw 1 (by omega)
      exact assertMul_safe k _ _
  | m + 1, w, k, hw => by
      have ht0 : Reads k ((notWord w)[0]) := reads_notWord hw 0 (by omega)
      have htail : ReadsW k
          (Vector.ofFn fun i : Fin (m + 1) => (notWord w)[i.val + 1]'(by omega)) := by
        intro i hi
        simp only [Vector.getElem_ofFn]
        exact reads_notWord hw (i + 1) (by omega)
      apply Safe.bind (andFold_safe _ _ ht0 htail)
      intro k1 hk1 acc hacc
      exact assertMul_safe k1 acc ((notWord w)[m + 2])

private theorem notBit_eq_one {e : Environment K} {n : ℕ} (w : Word n) {i : ℕ}
    (hi : i < n) (hzero : w[i].eval e = 0) :
    ((notWord w)[i]).eval e = 1 := by
  simp only [notWord, Vector.getElem_map, Expression.eval]
  exact (f2_not_eq_one _).mpr hzero

theorem assertNonZeroWord_sound (env : Environment K) : {n : ℕ} → (w : Word (n + 2)) →
    soundJudge env (assertNonZeroWord w) (fun _ => wordVal env w ≠ 0)
  | 0, w => by
      apply soundJudge.weaken (assertMul_sound env ((notWord w)[0]) ((notWord w)[1]))
      intro _ hz
      simp only [Expression.eval] at hz
      intro hw0
      have hb0 := (wordVal_eq_zero_iff env w).mp hw0 0 (by omega)
      have hb1 := (wordVal_eq_zero_iff env w).mp hw0 1 (by omega)
      have h0 := notBit_eq_one (e := env) w (i := 0) (by omega) hb0
      have h1 := notBit_eq_one (e := env) w (i := 1) (by omega) hb1
      rw [h0, h1] at hz
      exact absurd hz (by decide)
  | m + 1, w => by
      apply soundJudge.bind (andFold_sound env ((notWord w)[0])
        (Vector.ofFn fun i : Fin (m + 1) => (notWord w)[i.val + 1]'(by omega)))
      intro acc hacc
      apply soundJudge.weaken (assertMul_sound env acc ((notWord w)[m + 2]))
      intro _ hz
      simp only [Expression.eval] at hz
      intro hw0
      have hall : ∀ i (hi : i < m + 3), ((notWord w)[i]).eval env = 1 := by
        intro i hi
        have hwi := (wordVal_eq_zero_iff env w).mp hw0 i hi
        exact notBit_eq_one (e := env) w (i := i) hi hwi
      have hacc1 : acc.eval env = 1 := hacc.mpr ⟨hall 0 (by omega), fun i hi => by
        simp only [Vector.getElem_ofFn]
        exact hall (i + 1) (by omega)⟩
      have hlast1 : ((notWord w)[m + 2]).eval env = 1 := hall (m + 2) (by omega)
      rw [hacc1, hlast1] at hz
      exact absurd hz (by decide)

theorem assertNonZeroWord_complete (env : ProverEnvironment K) : {n : ℕ} → (w : Word (n + 2)) →
    wordVal env.toEnvironment w ≠ 0 →
    completeJudge env (assertNonZeroWord w) (fun _ => True)
  | 0, w, hne => by
      have hprod : (((notWord w)[0] * (notWord w)[1]).eval env.toEnvironment = 0) := by
        rcases f2_cases ((notWord w)[0].eval env.toEnvironment) with h0 | h0
        · simp [Expression.eval, h0]
        · rcases f2_cases ((notWord w)[1].eval env.toEnvironment) with h1 | h1
          · simp [Expression.eval, h1]
          · exfalso
            apply hne
            apply (wordVal_eq_zero_iff env.toEnvironment w).mpr
            intro i hi
            have hbit : ∀ j (hj : j < 2),
                ((notWord w)[j]).eval env.toEnvironment = 1 := by
              intro j hj
              have hj0 : j = 0 ∨ j = 1 := by omega
              rcases hj0 with rfl | rfl
              · exact h0
              · exact h1
            have hwval : ((notWord w)[i]).eval env.toEnvironment =
                (1 : K) + w[i].eval env.toEnvironment := by
              simp only [notWord, Vector.getElem_map, Expression.eval]
            have ht := hbit i hi
            rw [hwval] at ht
            exact (f2_not_eq_one _).mp ht
      exact assertMul_complete env _ _ hprod
  | m + 1, w, hne => by
      apply completeJudge.bind
        (andFold_complete env ((notWord w)[0])
          (Vector.ofFn fun i : Fin (m + 1) => (notWord w)[i.val + 1]'(by omega)))
      intro acc hacc
      have hprod : (acc * (notWord w)[m + 2]).eval env.toEnvironment = 0 := by
        rcases f2_cases (acc.eval env.toEnvironment) with ha | ha
        · simp [Expression.eval, ha]
        · rcases f2_cases ((notWord w)[m + 2].eval env.toEnvironment) with hl | hl
          · simp [Expression.eval, ha, hl]
          · exfalso
            apply hne
            apply (wordVal_eq_zero_iff env.toEnvironment w).mpr
            intro i hi
            have hparts := hacc.mp ha
            have hall : ∀ j (hj : j < m + 3),
                ((notWord w)[j]).eval env.toEnvironment = 1 := by
              intro j hj
              by_cases hj0 : j = 0
              · subst hj0; exact hparts.1
              · by_cases hjlast : j = m + 2
                · subst hjlast; exact hl
                · have hlt : j - 1 < m + 1 := by omega
                  have htail := hparts.2 (j - 1) hlt
                  have hjeq : j - 1 + 1 = j := by omega
                  simpa [Vector.getElem_ofFn, hjeq] using htail
            have hwval : ((notWord w)[i]).eval env.toEnvironment =
                (1 : K) + w[i].eval env.toEnvironment := by
              simp only [notWord, Vector.getElem_map, Expression.eval]
            have ht := hall i hi
            rw [hwval] at ht
            exact (f2_not_eq_one _).mp ht
      exact assertMul_complete env acc ((notWord w)[m + 2]) hprod

end OptOrderWindow7BTrunc







