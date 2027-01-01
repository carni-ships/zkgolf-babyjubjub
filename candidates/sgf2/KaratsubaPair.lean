import Challenge.Instances.BabyJubJubScalarMulGF2.Interface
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
import Solution.BabyJubJubScalarMulGF2.KaratsubaMul8
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces

/-!
# Paired base-8 Karatsuba multiplier sharing the right-hand operand

`karatsubaMul8Pair d a a' b` computes both `a * b` and `a' * b` for width
`wLen8 d`.  Because the `b`-side of the Karatsuba recursion is identical for
both products, every `b0 + b1` adder is computed once and shared: each internal
node costs `25 * m` instead of `26 * m` for two independent products, saving
`m` gates per node.  For `d = 4` the pair costs `32,440` versus `2 * 16,480 =
32,960`, a saving of `520` gates.
-/

namespace OptKaratsuba8

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba
open OptOrderWindow7BTrunc

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem count_add_mk (a b c d : ℕ) :
    (⟨a, b⟩ : Count) + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; rfl

private theorem wordVal_cast (env : Environment K) {n m : ℕ} (w : Word n) (h : n = m) :
    wordVal env (w.cast h) = wordVal env w := by
  subst h; rfl

private theorem affine_cast {n m : ℕ} {w : Word n} (hw : GF2Core.AffineW w) (h : n = m) :
    GF2Core.AffineW (w.cast h) := by
  subst h; exact hw

private theorem reads_cast {k n m : ℕ} {w : Word n} (hw : ReadsW k w) (h : n = m) :
    ReadsW k (w.cast h) := by
  subst h; exact hw

private theorem affine_append {m n : ℕ} {a : Word m} {b : Word n}
    (ha : GF2Core.AffineW a) (hb : GF2Core.AffineW b) : GF2Core.AffineW (a ++ b) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_append_left h]; exact ha i h
  · rw [Vector.getElem_append_right hi (by omega)]; exact hb (i - m) (by omega)

private theorem reads_append {k m n : ℕ} {a : Word m} {b : Word n}
    (ha : ReadsW k a) (hb : ReadsW k b) : ReadsW k (a ++ b) := by
  intro i hi
  by_cases h : i < m
  · rw [Vector.getElem_append_left h]; exact ha i h
  · rw [Vector.getElem_append_right hi (by omega)]; exact hb (i - m) (by omega)

private theorem affine_push {n : ℕ} {w : Word n} {x : Wire}
    (hw : GF2Core.AffineW w) (hx : Affine x) : GF2Core.AffineW (w.push x) := by
  intro i hi
  by_cases h : i < n
  · rw [Vector.getElem_push_lt h]; exact hw i h
  · have heq : i = n := by omega
    subst heq; rw [Vector.getElem_push_eq]; exact hx

private theorem reads_push {k n : ℕ} {w : Word n} {x : Wire}
    (hw : ReadsW k w) (hx : Reads k x) : ReadsW k (w.push x) := by
  intro i hi
  by_cases h : i < n
  · rw [Vector.getElem_push_lt h]; exact hw i h
  · have heq : i = n := by omega
    subst heq; rw [Vector.getElem_push_eq]; exact hx

/-- Cost of the paired multiplier. -/
def karatsubaMul8PairCost : ℕ → ℕ
  | 0 => 2 * schoolMul8Cost
  | d + 1 => 3 * karatsubaMul8PairCost d + 25 * wLen8 d

/-- Compute both `a * b` and `a' * b`, sharing all `b`-side sums. -/
def karatsubaMul8Pair : (d : ℕ) → Word (wLen8 d) → Word (wLen8 d) → Word (wLen8 d) →
    Circuit K (Word (2 * wLen8 d) × Word (2 * wLen8 d))
  | 0, a, a', b => do
      let z ← schoolMul8 a b
      let z' ← schoolMul8 a' b
      pure (z, z')
  | d + 1, a, a', b => do
      let m := wLen8 d
      let a0 := sliceWord a 0 m (by rw [wLen8_succ]; omega)
      let a1 := sliceWord a m m (by rw [wLen8_succ]; omega)
      let a0' := sliceWord a' 0 m (by rw [wLen8_succ]; omega)
      let a1' := sliceWord a' m m (by rw [wLen8_succ]; omega)
      let b0 := sliceWord b 0 m (by rw [wLen8_succ]; omega)
      let b1 := sliceWord b m m (by rw [wLen8_succ]; omega)
      let (z0, z0') ← karatsubaMul8Pair d a0 a0' b0
      let (z2, z2') ← karatsubaMul8Pair d a1 a1' b1
      let (sa_lo, ca) ← rippleAddCin a0 a1 0
      let (sa'_lo, ca') ← rippleAddCin a0' a1' 0
      let (sb_lo, cb) ← rippleAddCin b0 b1 0
      let (p_lo, p_lo') ← karatsubaMul8Pair d sa_lo sa'_lo sb_lo
      let t1 ← maskWord ca sb_lo
      let t2 ← maskWord cb sa_lo
      let c12 ← andGate ca cb
      let (t12, c_t) ← rippleAddCin t1 t2 0
      let (z1_lo, z1_c) ← rippleAddCin (sliceWord p_lo m m (by omega)) t12 0
      let z1 : Word (2 * m + 1) :=
        (sliceWord p_lo 0 m (by omega) ++ (z1_lo.push (z1_c + (c_t + c12)))).cast (by omega)
      let t1' ← maskWord ca' sb_lo
      let t2' ← maskWord cb sa'_lo
      let c12' ← andGate ca' cb
      let (t12', c_t') ← rippleAddCin t1' t2' 0
      let (z1_lo', z1_c') ← rippleAddCin (sliceWord p_lo' m m (by omega)) t12' 0
      let z1' : Word (2 * m + 1) :=
        (sliceWord p_lo' 0 m (by omega) ++ (z1_lo'.push (z1_c' + (c_t' + c12')))).cast (by omega)
      let res ← karatsubaCombine m (by have := wLen8_ge_8 d; omega) z0 z2 z1
      let res' ← karatsubaCombine m (by have := wLen8_ge_8 d; omega) z0' z2' z1'
      pure (res.cast (by rw [wLen8_succ]; omega), res'.cast (by rw [wLen8_succ]; omega))

theorem karatsubaMul8PairCost4 : karatsubaMul8PairCost 4 = 32440 := by decide

theorem karatsubaMul8Pair_cost : ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
    CostIs (karatsubaMul8Pair d a a' b)
      ⟨karatsubaMul8PairCost d, karatsubaMul8PairCost d⟩
  | 0, a, a', b =>
    costIs_eq
      (CostIs.bind (schoolMul8_cost a b) fun _ =>
       CostIs.bind (schoolMul8_cost a' b) fun _ => CostIs.pure (_, _))
      (by
        simp only [karatsubaMul8PairCost, count_add_mk, count_add_zero]
        rw [Count.mk.injEq]
        constructor <;> omega)
  | d + 1, a, a', b =>
    costIs_eq
      (CostIs.bind (karatsubaMul8Pair_cost d _ _ _) fun _ =>
       CostIs.bind (karatsubaMul8Pair_cost d _ _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (karatsubaMul8Pair_cost d _ _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (andGate_cost _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (andGate_cost _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (karatsubaCombine_cost (wLen8 d) _ _ _ _) fun _ =>
       CostIs.bind (karatsubaCombine_cost (wLen8 d) _ _ _ _) fun _ =>
       CostIs.pure (_, _))
      (by
        have hw := wLen8_ge_8 d
        simp only [karatsubaMul8PairCost, count_add_zero, count_add_mk]
        rw [Count.mk.injEq]
        constructor <;> omega)

theorem karatsubaMul8Pair_elab : ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
    ElabSpec (karatsubaMul8Pair d a a' b) (karatsubaMul8PairCost d)
  | 0, a, a', b =>
    ElabSpec.eq
      (ElabSpec.bind (schoolMul8_elab a b) fun _ =>
       ElabSpec.bind (schoolMul8_elab a' b) fun _ => ElabSpec.pure (_, _))
      (by simp only [karatsubaMul8PairCost]; omega)
  | d + 1, a, a', b =>
    ElabSpec.eq
      (ElabSpec.bind (karatsubaMul8Pair_elab d _ _ _) fun _ =>
       ElabSpec.bind (karatsubaMul8Pair_elab d _ _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (karatsubaMul8Pair_elab d _ _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (andGate_elab _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (andGate_elab _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (karatsubaCombine_elab (wLen8 d) _ _ _ _) fun _ =>
       ElabSpec.bind (karatsubaCombine_elab (wLen8 d) _ _ _ _) fun _ =>
       ElabSpec.pure (_, _))
      (by
        have hw := wLen8_ge_8 d
        simp only [karatsubaMul8PairCost]
        omega)

theorem combine_product_sound (env : Environment K) (d : ℕ)
    (a0 a1 b0 b1 : Word (wLen8 d))
    (z0 z2 : Word (2 * wLen8 d)) (z1 : Word (2 * wLen8 d + 1)) (mid : ℕ)
    (hz0 : wordVal env z0 = wordVal env a0 * wordVal env b0)
    (hz2 : wordVal env z2 = wordVal env a1 * wordVal env b1)
    (hmid : mid = wordVal env a0 * wordVal env b1 + wordVal env a1 * wordVal env b0)
    (hmod : wordVal env z1 =
      (wordVal env z0 + wordVal env z2 + mid) % 2 ^ (2 * wLen8 d + 1)) :
    soundJudge env (karatsubaCombine (wLen8 d) (by have := wLen8_ge_8 d; omega) z0 z2 z1)
      (fun res => wordVal env res =
        (wordVal env a0 + 2 ^ wLen8 d * wordVal env a1) *
        (wordVal env b0 + 2 ^ wLen8 d * wordVal env b1)) := by
  let m := wLen8 d
  have hm : 2 ≤ m := by have := wLen8_ge_8 d; omega
  have hmid_lt : mid < 2 ^ (2 * m + 1) := by
    rw [hmid]
    exact cross_bound env m a0 a1 b0 b1
  have hlt : wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 < 2 ^ (4 * m) := by
    have h0 := wordVal_lt env a0; have h1 := wordVal_lt env a1
    have hb0 := wordVal_lt env b0; have hb1 := wordVal_lt env b1
    have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
    have hA : wordVal env a0 + 2 ^ m * wordVal env a1 < 2 ^ (2 * m) := by
      rw [hpow2]; nlinarith [h0, h1]
    have hB : wordVal env b0 + 2 ^ m * wordVal env b1 < 2 ^ (2 * m) := by
      rw [hpow2]; nlinarith [hb0, hb1]
    rw [hz0, hz2, hmid]
    have hprod := Nat.mul_lt_mul'' hA hB
    have hpow4 : 2 ^ (4 * m) = 2 ^ (2 * m) * 2 ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow4]
    have hEq : wordVal env a0 * wordVal env b0 +
        2 ^ m * (wordVal env a0 * wordVal env b1 + wordVal env a1 * wordVal env b0) +
        2 ^ (2 * m) * (wordVal env a1 * wordVal env b1) =
        (wordVal env a0 + 2 ^ m * wordVal env a1) *
        (wordVal env b0 + 2 ^ m * wordVal env b1) := by
      rw [hpow2]; ring
    rw [hEq]; exact hprod
  refine soundJudge.weaken
    (karatsubaCombine_sound env m hm z0 z2 z1 mid hmid_lt hmod hlt) ?_
  intro res hres
  have hkar : wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 =
      (wordVal env a0 + 2 ^ m * wordVal env a1) *
      (wordVal env b0 + 2 ^ m * wordVal env b1) := by
    rw [hz0, hz2, hmid]
    have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
    rw [hpow2]; ring
  rw [hres, hkar]

theorem combine_product_complete (env : ProverEnvironment K) (d : ℕ)
    (a0 a1 b0 b1 : Word (wLen8 d))
    (z0 z2 : Word (2 * wLen8 d)) (z1 : Word (2 * wLen8 d + 1)) (mid : ℕ)
    (hz0 : wordVal env.toEnvironment z0 = wordVal env.toEnvironment a0 * wordVal env.toEnvironment b0)
    (hz2 : wordVal env.toEnvironment z2 = wordVal env.toEnvironment a1 * wordVal env.toEnvironment b1)
    (hmid : mid = wordVal env.toEnvironment a0 * wordVal env.toEnvironment b1 +
      wordVal env.toEnvironment a1 * wordVal env.toEnvironment b0)
    (hmod : wordVal env.toEnvironment z1 =
      (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 + mid) %
        2 ^ (2 * wLen8 d + 1)) :
    completeJudge env (karatsubaCombine (wLen8 d) (by have := wLen8_ge_8 d; omega) z0 z2 z1)
      (fun res => wordVal env.toEnvironment res =
        (wordVal env.toEnvironment a0 + 2 ^ wLen8 d * wordVal env.toEnvironment a1) *
        (wordVal env.toEnvironment b0 + 2 ^ wLen8 d * wordVal env.toEnvironment b1)) := by
  let m := wLen8 d
  have hm : 2 ≤ m := by have := wLen8_ge_8 d; omega
  have hmid_lt : mid < 2 ^ (2 * m + 1) := by
    rw [hmid]
    exact cross_bound env.toEnvironment m a0 a1 b0 b1
  have hlt : wordVal env.toEnvironment z0 + 2 ^ m * mid +
      2 ^ (2 * m) * wordVal env.toEnvironment z2 < 2 ^ (4 * m) := by
    have h0 := wordVal_lt env.toEnvironment a0; have h1 := wordVal_lt env.toEnvironment a1
    have hb0 := wordVal_lt env.toEnvironment b0; have hb1 := wordVal_lt env.toEnvironment b1
    have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
    have hA : wordVal env.toEnvironment a0 + 2 ^ m * wordVal env.toEnvironment a1 < 2 ^ (2 * m) := by
      rw [hpow2]; nlinarith [h0, h1]
    have hB : wordVal env.toEnvironment b0 + 2 ^ m * wordVal env.toEnvironment b1 < 2 ^ (2 * m) := by
      rw [hpow2]; nlinarith [hb0, hb1]
    rw [hz0, hz2, hmid]
    have hprod := Nat.mul_lt_mul'' hA hB
    have hpow4 : 2 ^ (4 * m) = 2 ^ (2 * m) * 2 ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow4]
    have hEq : wordVal env.toEnvironment a0 * wordVal env.toEnvironment b0 +
        2 ^ m * (wordVal env.toEnvironment a0 * wordVal env.toEnvironment b1 +
          wordVal env.toEnvironment a1 * wordVal env.toEnvironment b0) +
        2 ^ (2 * m) * (wordVal env.toEnvironment a1 * wordVal env.toEnvironment b1) =
        (wordVal env.toEnvironment a0 + 2 ^ m * wordVal env.toEnvironment a1) *
        (wordVal env.toEnvironment b0 + 2 ^ m * wordVal env.toEnvironment b1) := by
      rw [hpow2]; ring
    rw [hEq]; exact hprod
  refine completeJudge.weaken
    (karatsubaCombine_complete env m hm z0 z2 z1 mid hmid_lt hmod hlt) ?_
  intro res hres
  have hkar : wordVal env.toEnvironment z0 + 2 ^ m * mid +
      2 ^ (2 * m) * wordVal env.toEnvironment z2 =
      (wordVal env.toEnvironment a0 + 2 ^ m * wordVal env.toEnvironment a1) *
      (wordVal env.toEnvironment b0 + 2 ^ m * wordVal env.toEnvironment b1) := by
    rw [hz0, hz2, hmid]
    have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
    rw [hpow2]; ring
  rw [hres, hkar]

theorem karatsubaMul8Pair_sound (env : Environment K) :
    ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
      soundJudge env (karatsubaMul8Pair d a a' b) (fun out =>
        wordVal env out.1 = wordVal env a * wordVal env b ∧
        wordVal env out.2 = wordVal env a' * wordVal env b)
  | 0, a, a', b =>
    soundJudge.bind (schoolMul8_sound env a b) fun z hz =>
    soundJudge.bind (schoolMul8_sound env a' b) fun z' hz' =>
    soundJudge.pure (z, z') ⟨hz, hz'⟩
  | d + 1, a, a', b =>
    let m := wLen8 d
    soundJudge.bind (karatsubaMul8Pair_sound env d _ _ _) fun p0 hp0 =>
    soundJudge.bind (karatsubaMul8Pair_sound env d _ _ _) fun p2 hp2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rsa hrsa =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rsa' hrsa' =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rsb hrsb =>
    soundJudge.bind (karatsubaMul8Pair_sound env d _ _ _) fun pLo hpLo =>
    soundJudge.bind (maskWord_sound env _ _) fun t1 ht1 =>
    soundJudge.bind (maskWord_sound env _ _) fun t2 ht2 =>
    soundJudge.bind (andGate_sound env _ _) fun c12 hc12 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rt12 hrt12 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rz1 hrz1 =>
    soundJudge.bind (maskWord_sound env _ _) fun t1' ht1' =>
    soundJudge.bind (maskWord_sound env _ _) fun t2' ht2' =>
    soundJudge.bind (andGate_sound env _ _) fun c12' hc12' =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rt12' hrt12' =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rz1' hrz1' =>
    soundJudge.bind
      (combine_product_sound env d
        (sliceWord a 0 m (by rw [wLen8_succ]; omega))
        (sliceWord a m m (by rw [wLen8_succ]; omega))
        (sliceWord b 0 m (by rw [wLen8_succ]; omega))
        (sliceWord b m m (by rw [wLen8_succ]; omega))
        p0.1 p2.1
        ((sliceWord pLo.1 0 m (by omega) ++
          (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega))
        (wordVal env (sliceWord a 0 m (by rw [wLen8_succ]; omega)) *
            wordVal env (sliceWord b m m (by rw [wLen8_succ]; omega)) +
          wordVal env (sliceWord a m m (by rw [wLen8_succ]; omega)) *
            wordVal env (sliceWord b 0 m (by rw [wLen8_succ]; omega)))
        hp0.1 hp2.1 rfl
        (by
          have hz1 := karatsubaMul8_z1_val env m
            (sliceWord a 0 m (by rw [wLen8_succ]; omega))
            (sliceWord a m m (by rw [wLen8_succ]; omega))
            (sliceWord b 0 m (by rw [wLen8_succ]; omega))
            (sliceWord b m m (by rw [wLen8_succ]; omega))
            rsa rsb pLo.1 t1 t2 c12 rt12 rz1 hrsa hrsb hpLo.1 ht1 ht2 hc12 hrt12 hrz1
          rw [hz1, hp0.1, hp2.1]
          congr 1
          ring)) fun res hres =>
    soundJudge.bind
      (combine_product_sound env d
        (sliceWord a' 0 m (by rw [wLen8_succ]; omega))
        (sliceWord a' m m (by rw [wLen8_succ]; omega))
        (sliceWord b 0 m (by rw [wLen8_succ]; omega))
        (sliceWord b m m (by rw [wLen8_succ]; omega))
        p0.2 p2.2
        ((sliceWord pLo.2 0 m (by omega) ++
          (rz1'.1.push (rz1'.2 + (rt12'.2 + c12')))).cast (by omega))
        (wordVal env (sliceWord a' 0 m (by rw [wLen8_succ]; omega)) *
            wordVal env (sliceWord b m m (by rw [wLen8_succ]; omega)) +
          wordVal env (sliceWord a' m m (by rw [wLen8_succ]; omega)) *
            wordVal env (sliceWord b 0 m (by rw [wLen8_succ]; omega)))
        hp0.2 hp2.2 rfl
        (by
          have hz1' := karatsubaMul8_z1_val env m
            (sliceWord a' 0 m (by rw [wLen8_succ]; omega))
            (sliceWord a' m m (by rw [wLen8_succ]; omega))
            (sliceWord b 0 m (by rw [wLen8_succ]; omega))
            (sliceWord b m m (by rw [wLen8_succ]; omega))
            rsa' rsb pLo.2 t1' t2' c12' rt12' rz1' hrsa' hrsb hpLo.2 ht1' ht2' hc12' hrt12' hrz1'
          rw [hz1', hp0.2, hp2.2]
          congr 1
          ring)) fun res' hres' =>
    soundJudge.pure _ (by
      refine ⟨?_, ?_⟩
      · rw [wordVal_cast, hres, wordVal_split_double env d a, wordVal_split_double env d b]
      · rw [wordVal_cast, hres', wordVal_split_double env d a', wordVal_split_double env d b])

theorem karatsubaMul8Pair_complete (env : ProverEnvironment K) :
    ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
      completeJudge env (karatsubaMul8Pair d a a' b) (fun out =>
        wordVal env.toEnvironment out.1 =
          wordVal env.toEnvironment a * wordVal env.toEnvironment b ∧
        wordVal env.toEnvironment out.2 =
          wordVal env.toEnvironment a' * wordVal env.toEnvironment b)
  | 0, a, a', b =>
    completeJudge.bind (schoolMul8_complete env a b) fun z hz =>
    completeJudge.bind (schoolMul8_complete env a' b) fun z' hz' =>
    completeJudge.pure (z, z') ⟨hz, hz'⟩
  | d + 1, a, a', b =>
    let m := wLen8 d
    completeJudge.bind (karatsubaMul8Pair_complete env d _ _ _) fun p0 hp0 =>
    completeJudge.bind (karatsubaMul8Pair_complete env d _ _ _) fun p2 hp2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rsa hrsa =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rsa' hrsa' =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rsb hrsb =>
    completeJudge.bind (karatsubaMul8Pair_complete env d _ _ _) fun pLo hpLo =>
    completeJudge.bind (maskWord_complete env _ _) fun t1 ht1 =>
    completeJudge.bind (maskWord_complete env _ _) fun t2 ht2 =>
    completeJudge.bind (andGate_complete env _ _) fun c12 hc12 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rt12 hrt12 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rz1 hrz1 =>
    completeJudge.bind (maskWord_complete env _ _) fun t1' ht1' =>
    completeJudge.bind (maskWord_complete env _ _) fun t2' ht2' =>
    completeJudge.bind (andGate_complete env _ _) fun c12' hc12' =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rt12' hrt12' =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rz1' hrz1' =>
    completeJudge.bind
      (combine_product_complete env d
        (sliceWord a 0 m (by rw [wLen8_succ]; omega))
        (sliceWord a m m (by rw [wLen8_succ]; omega))
        (sliceWord b 0 m (by rw [wLen8_succ]; omega))
        (sliceWord b m m (by rw [wLen8_succ]; omega))
        p0.1 p2.1
        ((sliceWord pLo.1 0 m (by omega) ++
          (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega))
        (wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen8_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord b m m (by rw [wLen8_succ]; omega)) +
          wordVal env.toEnvironment (sliceWord a m m (by rw [wLen8_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord b 0 m (by rw [wLen8_succ]; omega)))
        hp0.1 hp2.1 rfl
        (by
          have hz1 := karatsubaMul8_z1_val env.toEnvironment m
            (sliceWord a 0 m (by rw [wLen8_succ]; omega))
            (sliceWord a m m (by rw [wLen8_succ]; omega))
            (sliceWord b 0 m (by rw [wLen8_succ]; omega))
            (sliceWord b m m (by rw [wLen8_succ]; omega))
            rsa rsb pLo.1 t1 t2 c12 rt12 rz1 hrsa hrsb hpLo.1 ht1 ht2 hc12 hrt12 hrz1
          rw [hz1, hp0.1, hp2.1]
          congr 1
          ring)) fun res hres =>
    completeJudge.bind
      (combine_product_complete env d
        (sliceWord a' 0 m (by rw [wLen8_succ]; omega))
        (sliceWord a' m m (by rw [wLen8_succ]; omega))
        (sliceWord b 0 m (by rw [wLen8_succ]; omega))
        (sliceWord b m m (by rw [wLen8_succ]; omega))
        p0.2 p2.2
        ((sliceWord pLo.2 0 m (by omega) ++
          (rz1'.1.push (rz1'.2 + (rt12'.2 + c12')))).cast (by omega))
        (wordVal env.toEnvironment (sliceWord a' 0 m (by rw [wLen8_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord b m m (by rw [wLen8_succ]; omega)) +
          wordVal env.toEnvironment (sliceWord a' m m (by rw [wLen8_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord b 0 m (by rw [wLen8_succ]; omega)))
        hp0.2 hp2.2 rfl
        (by
          have hz1' := karatsubaMul8_z1_val env.toEnvironment m
            (sliceWord a' 0 m (by rw [wLen8_succ]; omega))
            (sliceWord a' m m (by rw [wLen8_succ]; omega))
            (sliceWord b 0 m (by rw [wLen8_succ]; omega))
            (sliceWord b m m (by rw [wLen8_succ]; omega))
            rsa' rsb pLo.2 t1' t2' c12' rt12' rz1' hrsa' hrsb hpLo.2 ht1' ht2' hc12' hrt12' hrz1'
          rw [hz1', hp0.2, hp2.2]
          congr 1
          ring)) fun res' hres' =>
    completeJudge.pure _ (by
      refine ⟨?_, ?_⟩
      · rw [wordVal_cast, hres, wordVal_split_double env.toEnvironment d a,
          wordVal_split_double env.toEnvironment d b]
      · rw [wordVal_cast, hres', wordVal_split_double env.toEnvironment d a',
          wordVal_split_double env.toEnvironment d b])


theorem karatsubaMul8Pair_checked {aff : Prop} :
    ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
      (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW a') → (aff → GF2Core.AffineW b) →
      Checked aff (karatsubaMul8Pair d a a' b)
        (fun out => GF2Core.AffineW out.1 ∧ GF2Core.AffineW out.2)
  | 0, a, a', b, ha, ha', hb =>
      Checked.bind (schoolMul8_checked a b ha hb) fun z hz =>
      Checked.bind (schoolMul8_checked a' b ha' hb) fun z' hz' =>
      Checked.pure (z, z') fun h => ⟨hz h, hz' h⟩
  | d + 1, a, a', b, ha, ha', hb =>
    let m := wLen8 d
    let ha0 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) 0 m (by rw [wLen8_succ]; omega)
    let ha1 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) m m (by rw [wLen8_succ]; omega)
    let ha0' : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha' h) 0 m (by rw [wLen8_succ]; omega)
    let ha1' : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha' h) m m (by rw [wLen8_succ]; omega)
    let hb0 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (hb h) 0 m (by rw [wLen8_succ]; omega)
    let hb1 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (hb h) m m (by rw [wLen8_succ]; omega)
    Checked.bind (karatsubaMul8Pair_checked d _ _ _ ha0 ha0' hb0) fun p0 hp0 =>
    Checked.bind (karatsubaMul8Pair_checked d _ _ _ ha1 ha1' hb1) fun p2 hp2 =>
    Checked.bind (rippleAddCin_checked _ _ 0 ha0 ha1 (fun _ => affine_const 0)) fun rsa hrsa =>
    Checked.bind (rippleAddCin_checked _ _ 0 ha0' ha1' (fun _ => affine_const 0)) fun rsa' hrsa' =>
    Checked.bind (rippleAddCin_checked _ _ 0 hb0 hb1 (fun _ => affine_const 0)) fun rsb hrsb =>
    Checked.bind (karatsubaMul8Pair_checked d _ _ _
      (fun h => (hrsa h).1) (fun h => (hrsa' h).1) (fun h => (hrsb h).1)) fun pLo hpLo =>
    Checked.bind (maskWord_checked rsa.2 rsb.1 (fun h => (hrsa h).2) (fun h => (hrsb h).1)) fun t1 ht1 =>
    Checked.bind (maskWord_checked rsb.2 rsa.1 (fun h => (hrsb h).2) (fun h => (hrsa h).1)) fun t2 ht2 =>
    Checked.bind (andGate_checked rsa.2 rsb.2 (fun h => (hrsa h).2) (fun h => (hrsb h).2)) fun c12 hc12 =>
    Checked.bind (rippleAddCin_checked t1 t2 0 ht1 ht2 (fun _ => affine_const 0)) fun rt12 hrt12 =>
    Checked.bind (rippleAddCin_checked
      (sliceWord pLo.1 m m (by omega)) rt12.1 0
      (fun h => affine_sliceWord (hpLo h).1 m m (by omega))
      (fun h => (hrt12 h).1)
      (fun _ => affine_const 0)) fun rz1 hrz1 =>
    Checked.bind (maskWord_checked rsa'.2 rsb.1 (fun h => (hrsa' h).2) (fun h => (hrsb h).1)) fun t1' ht1' =>
    Checked.bind (maskWord_checked rsb.2 rsa'.1 (fun h => (hrsb h).2) (fun h => (hrsa' h).1)) fun t2' ht2' =>
    Checked.bind (andGate_checked rsa'.2 rsb.2 (fun h => (hrsa' h).2) (fun h => (hrsb h).2)) fun c12' hc12' =>
    Checked.bind (rippleAddCin_checked t1' t2' 0 ht1' ht2' (fun _ => affine_const 0)) fun rt12' hrt12' =>
    Checked.bind (rippleAddCin_checked
      (sliceWord pLo.2 m m (by omega)) rt12'.1 0
      (fun h => affine_sliceWord (hpLo h).2 m m (by omega))
      (fun h => (hrt12' h).1)
      (fun _ => affine_const 0)) fun rz1' hrz1' =>
    let hz1 : aff → GF2Core.AffineW
        ((sliceWord pLo.1 0 m (by omega) ++
          (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * m + 1)) := fun h =>
      affine_cast (affine_append
        (affine_sliceWord (hpLo h).1 0 m (by omega))
        (affine_push (hrz1 h).1 (affine_add (hrz1 h).2
          (affine_add (hrt12 h).2 (hc12 h))))) _
    let hz1' : aff → GF2Core.AffineW
        ((sliceWord pLo.2 0 m (by omega) ++
          (rz1'.1.push (rz1'.2 + (rt12'.2 + c12')))).cast (by omega) : Word (2 * m + 1)) := fun h =>
      affine_cast (affine_append
        (affine_sliceWord (hpLo h).2 0 m (by omega))
        (affine_push (hrz1' h).1 (affine_add (hrz1' h).2
          (affine_add (hrt12' h).2 (hc12' h))))) _
    Checked.bind (karatsubaCombine_checked m (by have := wLen8_ge_8 d; omega) p0.1 p2.1
      ((sliceWord pLo.1 0 m (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * m + 1))
      (fun h => (hp0 h).1) (fun h => (hp2 h).1) hz1) fun res hres =>
    Checked.bind (karatsubaCombine_checked m (by have := wLen8_ge_8 d; omega) p0.2 p2.2
      ((sliceWord pLo.2 0 m (by omega) ++
        (rz1'.1.push (rz1'.2 + (rt12'.2 + c12')))).cast (by omega) : Word (2 * m + 1))
      (fun h => (hp0 h).2) (fun h => (hp2 h).2) hz1') fun res' hres' =>
    Checked.pure _ fun h =>
      ⟨affine_cast (hres h) (by rw [wLen8_succ]; omega),
       affine_cast (hres' h) (by rw [wLen8_succ]; omega)⟩

theorem karatsubaMul8Pair_safe : ∀ (d : ℕ) {k : ℕ} (a a' b : Word (wLen8 d)),
    ReadsW k a → ReadsW k a' → ReadsW k b →
    Safe k (karatsubaMul8Pair d a a' b)
      (fun k' out => ReadsW k' out.1 ∧ ReadsW k' out.2)
  | 0, k, a, a', b, ha, ha', hb =>
      Safe.bind (schoolMul8_safe a b ha hb) fun k1 hk1 z hz =>
      Safe.bind (schoolMul8_safe a' b (ha'.mono hk1) (hb.mono hk1)) fun k2 hk2 z' hz' =>
      Safe.pure (z, z') fun _ hk => ⟨hz.mono (le_trans hk2 hk), hz'.mono hk⟩
  | d + 1, k, a, a', b, ha, ha', hb =>
    let ha0 := reads_sliceWord ha 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let ha1 := reads_sliceWord ha (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    let ha0' := reads_sliceWord ha' 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let ha1' := reads_sliceWord ha' (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    let hb0 := reads_sliceWord hb 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let hb1 := reads_sliceWord hb (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    Safe.bind (karatsubaMul8Pair_safe d _ _ _ ha0 ha0' hb0) fun k1 hk1 p0 hp0 =>
    Safe.bind (karatsubaMul8Pair_safe d _ _ _
      (ha1.mono hk1) (ha1'.mono hk1) (hb1.mono hk1)) fun k2 hk2 p2 hp2 =>
    Safe.bind (rippleAddCin_safe _ _ 0 (ha0.mono (by omega)) (ha1.mono (by omega))
      (Reads.const k2 0)) fun k3 hk3 rsa hrsa =>
    Safe.bind (rippleAddCin_safe _ _ 0 (ha0'.mono (by omega)) (ha1'.mono (by omega))
      (Reads.const k3 0)) fun k4 hk4 rsa' hrsa' =>
    Safe.bind (rippleAddCin_safe _ _ 0 (hb0.mono (by omega)) (hb1.mono (by omega))
      (Reads.const k4 0)) fun k5 hk5 rsb hrsb =>
    Safe.bind (karatsubaMul8Pair_safe d _ _ _
      (fun i hi => (hrsa.1 i hi).mono (by omega))
      (fun i hi => (hrsa'.1 i hi).mono (by omega))
      (fun i hi => (hrsb.1 i hi).mono (by omega))) fun k6 hk6 pLo hpLo =>
    Safe.bind (maskWord_safe rsa.2 rsb.1 (hrsa.2.mono (by omega))
      (fun i hi => (hrsb.1 i hi).mono (by omega))) fun k7 hk7 t1 ht1 =>
    Safe.bind (maskWord_safe rsb.2 rsa.1 (hrsb.2.mono (by omega))
      (fun i hi => (hrsa.1 i hi).mono (by omega))) fun k8 hk8 t2 ht2 =>
    Safe.bind (andGate_safe rsa.2 rsb.2 (hrsa.2.mono (by omega))
      (hrsb.2.mono (by omega))) fun k9 hk9 c12 hc12 =>
    Safe.bind (rippleAddCin_safe t1 t2 0 (ht1.mono (by omega)) (ht2.mono (by omega))
      (Reads.const k9 0)) fun k10 hk10 rt12 hrt12 =>
    Safe.bind (rippleAddCin_safe
      (sliceWord pLo.1 (wLen8 d) (wLen8 d) (by omega)) rt12.1 0
      (reads_sliceWord (hpLo.1.mono (by omega)) (wLen8 d) (wLen8 d) (by omega))
      (fun i hi => (hrt12.1 i hi).mono (by omega))
      (Reads.const k10 0)) fun k11 hk11 rz1 hrz1 =>
    Safe.bind (maskWord_safe rsa'.2 rsb.1 (hrsa'.2.mono (by omega))
      (fun i hi => (hrsb.1 i hi).mono (by omega))) fun k12 hk12 t1' ht1' =>
    Safe.bind (maskWord_safe rsb.2 rsa'.1 (hrsb.2.mono (by omega))
      (fun i hi => (hrsa'.1 i hi).mono (by omega))) fun k13 hk13 t2' ht2' =>
    Safe.bind (andGate_safe rsa'.2 rsb.2 (hrsa'.2.mono (by omega))
      (hrsb.2.mono (by omega))) fun k14 hk14 c12' hc12' =>
    Safe.bind (rippleAddCin_safe t1' t2' 0 (ht1'.mono (by omega)) (ht2'.mono (by omega))
      (Reads.const k14 0)) fun k15 hk15 rt12' hrt12' =>
    Safe.bind (rippleAddCin_safe
      (sliceWord pLo.2 (wLen8 d) (wLen8 d) (by omega)) rt12'.1 0
      (reads_sliceWord (hpLo.2.mono (by omega)) (wLen8 d) (wLen8 d) (by omega))
      (fun i hi => (hrt12'.1 i hi).mono (by omega))
      (Reads.const k15 0)) fun k16 hk16 rz1' hrz1' =>
    have hz1read : ReadsW k16 ((sliceWord pLo.1 0 (wLen8 d) (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * wLen8 d + 1)) :=
      reads_cast (n := wLen8 d + (wLen8 d + 1)) (m := 2 * wLen8 d + 1)
        (reads_append
          (reads_sliceWord (hpLo.1.mono (by omega)) 0 (wLen8 d) (by omega))
          (reads_push (fun i hi => (hrz1.1 i hi).mono (by omega))
            ((hrz1.2.mono (by omega)).add
              (((hrt12.2.mono (by omega)).add ((hc12.mono (by omega)))))))) (by omega)
    Safe.bind (karatsubaCombine_safe (wLen8 d) (by have := wLen8_ge_8 d; omega)
      p0.1 p2.1 ((sliceWord pLo.1 0 (wLen8 d) (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * wLen8 d + 1))
      (fun i hi => (hp0.1 i hi).mono (by omega))
      (fun i hi => (hp2.1 i hi).mono (by omega)) hz1read) fun k17 hk17 res hres =>
    have hz1read' : ReadsW k17 ((sliceWord pLo.2 0 (wLen8 d) (by omega) ++
        (rz1'.1.push (rz1'.2 + (rt12'.2 + c12')))).cast (by omega) : Word (2 * wLen8 d + 1)) :=
      reads_cast (n := wLen8 d + (wLen8 d + 1)) (m := 2 * wLen8 d + 1)
        (reads_append
          (reads_sliceWord (hpLo.2.mono (by omega)) 0 (wLen8 d) (by omega))
          (reads_push (fun i hi => (hrz1'.1 i hi).mono (by omega))
            ((hrz1'.2.mono (by omega)).add
              (((hrt12'.2.mono (by omega)).add ((hc12'.mono (by omega)))))))) (by omega)
    Safe.bind (karatsubaCombine_safe (wLen8 d) (by have := wLen8_ge_8 d; omega)
      p0.2 p2.2 ((sliceWord pLo.2 0 (wLen8 d) (by omega) ++
        (rz1'.1.push (rz1'.2 + (rt12'.2 + c12')))).cast (by omega) : Word (2 * wLen8 d + 1))
      (fun i hi => (hp0.2 i hi).mono (by omega))
      (fun i hi => (hp2.2 i hi).mono (by omega)) hz1read') fun k18 hk18 res' hres' =>
    Safe.pure _ fun _ hk19 =>
      ⟨reads_cast (fun i hi => (hres i hi).mono (by omega)) (by rw [wLen8_succ]; omega),
       reads_cast (fun i hi => (hres' i hi).mono (by omega)) (by rw [wLen8_succ]; omega)⟩

end OptKaratsuba8
