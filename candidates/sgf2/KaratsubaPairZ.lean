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
import Solution.BabyJubJubScalarMulGF2.KaratsubaPair
import Solution.BabyJubJubScalarMulGF2.KaratsubaPairTrunc
import Solution.BabyJubJubScalarMulGF2.KaratsubaPairZTight
import Solution.BabyJubJubScalarMulGF2.NarrowSchoolMul
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

/-!
# Zero-bit paired Karatsuba rightmost path

`karatsubaMul8PairZ d a a' b` computes both products like `karatsubaMul8Pair`,
but follows the high child with zero-aware bounds: `a' < 2^(wLen8 d - 5)` and
`b < 2^(wLen8 d - 2)`.  The low and middle children remain the full paired
multiplier; only the rightmost path uses the bounded recursion, whose leaf is
two zero-aware column-schoolbook multiplies (8x6 and 3x6) costing 118 instead
of 240.  Each primed node also uses the truncated middle assembly and the
`karatsubaCombineTightP` recombination, while the unprimed node uses the
slightly narrower `karatsubaCombineTightU`.
-/

namespace OptKaratsuba8

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps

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

/-- Cost of the bounded rightmost-path pair multiplier. -/
def karatsubaMul8PairZCost : ℕ → ℕ
  | 0 => schoolMulNarrowCost 8 6 + schoolMulNarrowCost 3 6
  | d + 1 => karatsubaMul8PairCost d + karatsubaMul8PairTruncCost d + karatsubaMul8PairZCost d + 25 * wLen8 d - 20

/-- Compute both `a * b` and `a' * b`, following the zero-aware rightmost path. -/
def karatsubaMul8PairZ : (d : ℕ) → Word (wLen8 d) → Word (wLen8 d) → Word (wLen8 d) →
    Circuit K (Word (2 * wLen8 d) × Word (2 * wLen8 d))
  | 0, a, a', b => do
      let b6 := GF2RnsOps.sliceWord 0 6 b
      let z ← schoolMulNarrow 8 6 a b6
      let z' ← schoolMulNarrow 3 6 (GF2RnsOps.sliceWord 0 3 a') b6
      pure (zextWord z 2, zextWord z' 7)
  | d + 1, a, a', b => do
      let m := wLen8 d
      let a0 := sliceWord a 0 m (by rw [wLen8_succ]; omega)
      let a1 := sliceWord a m m (by rw [wLen8_succ]; omega)
      let a0' := sliceWord a' 0 m (by rw [wLen8_succ]; omega)
      let a1' := sliceWord a' m m (by rw [wLen8_succ]; omega)
      let b0 := sliceWord b 0 m (by rw [wLen8_succ]; omega)
      let b1 := sliceWord b m m (by rw [wLen8_succ]; omega)
      let (z0, z0') ← karatsubaMul8Pair d a0 a0' b0
      let (z2, z2') ← karatsubaMul8PairZ d a1 a1' b1
      let (sa_lo, ca) ← rippleAddCin a0 a1 0
      let (sa'_lo, ca') ← rippleAddCin a0' a1' 0
      let (sb_lo, cb) ← rippleAddCin b0 b1 0
      let (p_lo, p_lo') ← karatsubaMul8PairTrunc d sa_lo sa'_lo sb_lo
      let t1 ← maskWord ca sb_lo
      let t2 ← maskWord cb sa_lo
      let c12 ← andGate ca cb
      let (t12, c_t) ← rippleAddCin t1 t2 0
      let (z1_lo, z1_c) ← rippleAddCin (sliceWord p_lo m m (by omega)) t12 0
      let z1 : Word (2 * m + 1) :=
        (sliceWord p_lo 0 m (by omega) ++ (z1_lo.push (z1_c + (c_t + c12)))).cast (by omega)
      let t1' ← maskWord ca' (sliceWord sb_lo 0 (m - 1) (by omega))
      let t2' ← maskWord cb (sliceWord sa'_lo 0 (m - 1) (by omega))
      let t12' ← OptOrderWindow7BTrunc.addWordTrunc t1' t2'
      let z1_lo' ← OptOrderWindow7BTrunc.addWordTrunc
        (sliceWord p_lo' m (m - 1) (by omega)) t12'
      let z1low' : Word (2 * m - 1) :=
        (sliceWord p_lo' 0 m (by omega) ++ z1_lo').cast (by omega)
      let res ← karatsubaCombineTightU m (by have := wLen8_ge_8 d; omega) z0 z2 z1
      let res' ← karatsubaCombineTightP m (by have := wLen8_ge_8 d; omega) z0' z2' z1low'
      pure (res.cast (by rw [wLen8_succ]; omega), res'.cast (by rw [wLen8_succ]; omega))

theorem karatsubaMul8PairZCost4 : karatsubaMul8PairZCost 4 = 32234 := by decide

theorem karatsubaMul8PairZ_cost : ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
    CostIs (karatsubaMul8PairZ d a a' b)
      ⟨karatsubaMul8PairZCost d, karatsubaMul8PairZCost d⟩
  | 0, a, a', b =>
    costIs_eq
      (CostIs.bind (schoolMulNarrow_cost 8 6 a (GF2RnsOps.sliceWord 0 6 b)) fun z =>
       CostIs.bind (schoolMulNarrow_cost 3 6 (GF2RnsOps.sliceWord 0 3 a')
          (GF2RnsOps.sliceWord 0 6 b)) fun z' =>
       CostIs.pure (zextWord z 2, zextWord z' 7))
      (by
        simp only [karatsubaMul8PairZCost, schoolMulNarrowCost_8_6, schoolMulNarrowCost_3_6]
        decide)
  | d + 1, a, a', b =>
    costIs_eq
      (CostIs.bind (karatsubaMul8Pair_cost d _ _ _) fun _ =>
       CostIs.bind (karatsubaMul8PairZ_cost d _ _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (karatsubaMul8PairTrunc_cost d _ _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (andGate_cost _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (OptOrderWindow7BTrunc.addWordTrunc_cost _ _) fun _ =>
       CostIs.bind (OptOrderWindow7BTrunc.addWordTrunc_cost _ _) fun _ =>
       CostIs.bind (karatsubaCombineTightU_cost (wLen8 d) (by have := wLen8_ge_8 d; omega) _ _ _) fun _ =>
       CostIs.bind (karatsubaCombineTightP_cost (wLen8 d) (by have := wLen8_ge_8 d; omega) _ _ _) fun _ =>
       CostIs.pure (_, _))
      (by
        have hw := wLen8_ge_8 d
        simp only [karatsubaMul8PairZCost, count_add_zero, count_add_mk]
        rw [Count.mk.injEq]
        constructor <;> omega)

theorem karatsubaMul8PairZ_elab : ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
    ElabSpec (karatsubaMul8PairZ d a a' b) (karatsubaMul8PairZCost d)
  | 0, a, a', b =>
    ElabSpec.eq
      (ElabSpec.bind (schoolMulNarrow_elab 8 6 a (GF2RnsOps.sliceWord 0 6 b)) fun z =>
       ElabSpec.bind (schoolMulNarrow_elab 3 6 (GF2RnsOps.sliceWord 0 3 a')
          (GF2RnsOps.sliceWord 0 6 b)) fun z' =>
       ElabSpec.pure (zextWord z 2, zextWord z' 7))
      (by simp only [karatsubaMul8PairZCost, schoolMulNarrowCost_8_6, schoolMulNarrowCost_3_6])
  | d + 1, a, a', b =>
    ElabSpec.eq
      (ElabSpec.bind (karatsubaMul8Pair_elab d _ _ _) fun _ =>
       ElabSpec.bind (karatsubaMul8PairZ_elab d _ _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (karatsubaMul8PairTrunc_elab d _ _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (andGate_elab _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (OptOrderWindow7BTrunc.addWordTrunc_elab _ _) fun _ =>
       ElabSpec.bind (OptOrderWindow7BTrunc.addWordTrunc_elab _ _) fun _ =>
       ElabSpec.bind (karatsubaCombineTightU_elab (wLen8 d) (by have := wLen8_ge_8 d; omega) _ _ _) fun _ =>
       ElabSpec.bind (karatsubaCombineTightP_elab (wLen8 d) (by have := wLen8_ge_8 d; omega) _ _ _) fun _ =>
       ElabSpec.pure (_, _))
      (by
        have hw := wLen8_ge_8 d
        simp only [karatsubaMul8PairZCost]
        omega)

theorem karatsubaMul8PairZ_checked {aff : Prop} :
    ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
      (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW a') → (aff → GF2Core.AffineW b) →
      Checked aff (karatsubaMul8PairZ d a a' b)
        (fun out => GF2Core.AffineW out.1 ∧ GF2Core.AffineW out.2)
  | 0, a, a', b, ha, ha', hb =>
      Checked.bind (schoolMulNarrow_checked 8 6 a (GF2RnsOps.sliceWord 0 6 b) ha
        (fun h => affine_sliceWord 0 6 (hb h))) fun z hz =>
      Checked.bind (schoolMulNarrow_checked 3 6 (GF2RnsOps.sliceWord 0 3 a')
        (GF2RnsOps.sliceWord 0 6 b)
        (fun h => affine_sliceWord 0 3 (ha' h))
        (fun h => affine_sliceWord 0 6 (hb h))) fun z' hz' =>
      Checked.pure (zextWord z 2, zextWord z' 7) fun h =>
        ⟨affine_zextWord (hz h) 2, affine_zextWord (hz' h) 7⟩
  | d + 1, a, a', b, ha, ha', hb =>
    let m := wLen8 d
    let ha0 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) 0 m (by rw [wLen8_succ]; omega)
    let ha1 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) m m (by rw [wLen8_succ]; omega)
    let ha0' : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha' h) 0 m (by rw [wLen8_succ]; omega)
    let ha1' : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha' h) m m (by rw [wLen8_succ]; omega)
    let hb0 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (hb h) 0 m (by rw [wLen8_succ]; omega)
    let hb1 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (hb h) m m (by rw [wLen8_succ]; omega)
    Checked.bind (karatsubaMul8Pair_checked d _ _ _ ha0 ha0' hb0) fun p0 hp0 =>
    Checked.bind (karatsubaMul8PairZ_checked d _ _ _ ha1 ha1' hb1) fun p2 hp2 =>
    Checked.bind (rippleAddCin_checked _ _ 0 ha0 ha1 (fun _ => affine_const 0)) fun rsa hrsa =>
    Checked.bind (rippleAddCin_checked _ _ 0 ha0' ha1' (fun _ => affine_const 0)) fun rsa' hrsa' =>
    Checked.bind (rippleAddCin_checked _ _ 0 hb0 hb1 (fun _ => affine_const 0)) fun rsb hrsb =>
    Checked.bind (karatsubaMul8PairTrunc_checked d _ _ _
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
    Checked.bind (maskWord_checked rsa'.2 (sliceWord rsb.1 0 (m - 1) (by omega))
      (fun h => (hrsa' h).2)
      (fun h => affine_sliceWord (hrsb h).1 0 (m - 1) (by omega))) fun t1' ht1' =>
    Checked.bind (maskWord_checked rsb.2 (sliceWord rsa'.1 0 (m - 1) (by omega))
      (fun h => (hrsb h).2)
      (fun h => affine_sliceWord (hrsa' h).1 0 (m - 1) (by omega))) fun t2' ht2' =>
    Checked.bind (OptOrderWindow7BTrunc.addWordTrunc_checked t1' t2' ht1' ht2') fun t12' ht12' =>
    Checked.bind (OptOrderWindow7BTrunc.addWordTrunc_checked
      (sliceWord pLo.2 m (m - 1) (by omega)) t12'
      (fun h => affine_sliceWord (hpLo h).2 m (m - 1) (by omega))
      ht12') fun z1_lo' hz1_lo' =>
    let hz1 : aff → GF2Core.AffineW
        ((sliceWord pLo.1 0 m (by omega) ++
          (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * m + 1)) := fun h =>
      affine_cast (affine_append
        (affine_sliceWord (hpLo h).1 0 m (by omega))
        (affine_push (hrz1 h).1 (affine_add (hrz1 h).2
          (affine_add (hrt12 h).2 (hc12 h))))) (by omega)
    let z1low' : Word (2 * m - 1) :=
      (sliceWord pLo.2 0 m (by omega) ++ z1_lo').cast (by omega)
    let hz1low' : aff → GF2Core.AffineW z1low' := fun h =>
      affine_cast (affine_append
        (affine_sliceWord (hpLo h).2 0 m (by omega)) (hz1_lo' h)) (by omega)
    Checked.bind (karatsubaCombineTightU_checked m (by have := wLen8_ge_8 d; omega) p0.1 p2.1
      ((sliceWord pLo.1 0 m (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * m + 1))
      (fun h => (hp0 h).1) (fun h => (hp2 h).1) hz1) fun res hres =>
    Checked.bind (karatsubaCombineTightP_checked m (by have := wLen8_ge_8 d; omega) p0.2 p2.2 z1low'
      (fun h => (hp0 h).2) (fun h => (hp2 h).2) hz1low') fun res' hres' =>
    Checked.pure _ fun h =>
      ⟨affine_cast (hres h) (by rw [wLen8_succ]; omega),
       affine_cast (hres' h) (by rw [wLen8_succ]; omega)⟩

theorem karatsubaMul8PairZ_safe : ∀ (d : ℕ) {k : ℕ} (a a' b : Word (wLen8 d)),
    ReadsW k a → ReadsW k a' → ReadsW k b →
    Safe k (karatsubaMul8PairZ d a a' b)
      (fun k' out => ReadsW k' out.1 ∧ ReadsW k' out.2)
  | 0, k, a, a', b, ha, ha', hb =>
      Safe.bind (schoolMulNarrow_safe 8 6 a (GF2RnsOps.sliceWord 0 6 b) ha
        (reads_sliceWord 0 6 hb)) fun k1 hk1 z hz =>
      Safe.bind (schoolMulNarrow_safe 3 6 (sliceWord 0 3 a') (GF2RnsOps.sliceWord 0 6 b)
        (reads_sliceWord 0 3 (ha'.mono hk1))
        (reads_sliceWord 0 6 (hb.mono hk1))) fun k2 hk2 z' hz' =>
      Safe.pure (zextWord z 2, zextWord z' 7) fun _ hk =>
        ⟨reads_zextWord (hz.mono (le_trans hk2 hk)) 2,
         reads_zextWord (hz'.mono hk) 7⟩
  | d + 1, k, a, a', b, ha, ha', hb =>
    let m := wLen8 d
    let ha0 := reads_sliceWord ha 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let ha1 := reads_sliceWord ha (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    let ha0' := reads_sliceWord ha' 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let ha1' := reads_sliceWord ha' (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    let hb0 := reads_sliceWord hb 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let hb1 := reads_sliceWord hb (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    Safe.bind (karatsubaMul8Pair_safe d _ _ _ ha0 ha0' hb0) fun k1 hk1 p0 hp0 =>
    Safe.bind (karatsubaMul8PairZ_safe d _ _ _
      (ha1.mono hk1) (ha1'.mono hk1) (hb1.mono hk1)) fun k2 hk2 p2 hp2 =>
    Safe.bind (rippleAddCin_safe _ _ 0 (ha0.mono (by omega)) (ha1.mono (by omega))
      (Reads.const k2 0)) fun k3 hk3 rsa hrsa =>
    Safe.bind (rippleAddCin_safe _ _ 0 (ha0'.mono (by omega)) (ha1'.mono (by omega))
      (Reads.const k3 0)) fun k4 hk4 rsa' hrsa' =>
    Safe.bind (rippleAddCin_safe _ _ 0 (hb0.mono (by omega)) (hb1.mono (by omega))
      (Reads.const k4 0)) fun k5 hk5 rsb hrsb =>
    Safe.bind (karatsubaMul8PairTrunc_safe d _ _ _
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
    Safe.bind (maskWord_safe rsa'.2 (sliceWord rsb.1 0 (m - 1) (by omega))
      (hrsa'.2.mono (by omega))
      (reads_sliceWord (hrsb.1.mono (by omega)) 0 (m - 1) (by omega))) fun k12 hk12 t1' ht1' =>
    Safe.bind (maskWord_safe rsb.2 (sliceWord rsa'.1 0 (m - 1) (by omega))
      (hrsb.2.mono (by omega))
      (reads_sliceWord (hrsa'.1.mono (by omega)) 0 (m - 1) (by omega))) fun k13 hk13 t2' ht2' =>
    Safe.bind (OptOrderWindow7BTrunc.addWordTrunc_safe t1' t2'
      (ht1'.mono (by omega)) (ht2'.mono (by omega))) fun k14 hk14 t12' ht12' =>
    Safe.bind (OptOrderWindow7BTrunc.addWordTrunc_safe
      (sliceWord pLo.2 m (m - 1) (by omega)) t12'
      (reads_sliceWord (hpLo.2.mono (by omega)) m (m - 1) (by omega))
      (ht12'.mono (by omega))) fun k15 hk15 z1_lo' hz1_lo' =>
    have hz1read : ReadsW k15 ((sliceWord pLo.1 0 (wLen8 d) (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * wLen8 d + 1)) :=
      reads_cast (n := wLen8 d + (wLen8 d + 1)) (m := 2 * wLen8 d + 1)
        (reads_append
          (reads_sliceWord (hpLo.1.mono (by omega)) 0 (wLen8 d) (by omega))
          (reads_push (fun i hi => (hrz1.1 i hi).mono (by omega))
            ((hrz1.2.mono (by omega)).add
              (((hrt12.2.mono (by omega)).add ((hc12.mono (by omega)))))))) (by omega)
    Safe.bind (karatsubaCombineTightU_safe m (by have := wLen8_ge_8 d; omega)
      p0.1 p2.1 ((sliceWord pLo.1 0 m (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * m + 1))
      (fun i hi => (hp0.1 i hi).mono (by omega))
      (fun i hi => (hp2.1 i hi).mono (by omega)) hz1read) fun k16 hk16 res hres =>
    have hz1low' : ReadsW k16 ((sliceWord pLo.2 0 m (by omega) ++ z1_lo').cast (by omega) : Word (2 * m - 1)) :=
      reads_cast (n := m + (m - 1)) (m := 2 * m - 1)
        (reads_append
          (reads_sliceWord (hpLo.2.mono (by omega)) 0 m (by omega))
          (hz1_lo'.mono (by omega))) (by omega)
    Safe.bind (karatsubaCombineTightP_safe m (by have := wLen8_ge_8 d; omega)
      p0.2 p2.2 ((sliceWord pLo.2 0 m (by omega) ++ z1_lo').cast (by omega) : Word (2 * m - 1))
      (fun i hi => (hp0.2 i hi).mono (by omega))
      (fun i hi => (hp2.2 i hi).mono (by omega)) hz1low') fun k17 hk17 res' hres' =>
    Safe.pure _ fun _ hk18 =>
      ⟨reads_cast (fun i hi => (hres i hi).mono (by omega)) (by rw [wLen8_succ]; omega),
       reads_cast (fun i hi => (hres' i hi).mono (by omega)) (by rw [wLen8_succ]; omega)⟩

private theorem slice_zero_eq_of_lt (env : Environment K) {N w : ℕ} (a : Word N)
    (hw : w ≤ N) (h : wordVal env a < 2 ^ w) :
    wordVal env (sliceWord 0 w a) = wordVal env a := by
  have hm : wordVal env (sliceWord 0 w a) ≡ wordVal env a [MOD 2 ^ w] := by
    exact_mod_cast wordVal_sliceWord_zero env w a hw
  exact Nat.ModEq.eq_of_lt_of_lt hm (wordVal_lt env _) h

private theorem sliceWord_C_eq_R {N w : ℕ} (a : Word N) (off : ℕ)
    (h : off + w ≤ N) :
    GF2ConstMulQ.sliceWord a off w h = GF2RnsOps.sliceWord off w a := by
  ext i hi
  simp only [GF2ConstMulQ.sliceWord, GF2RnsOps.sliceWord, Vector.getElem_ofFn]
  split_ifs with hlt
  · rfl
  · exfalso; exact hlt (by omega)

private theorem slice_high_lt (env : Environment K) {N m k : ℕ} (hN : N = 2 * m)
    (hkm : k ≤ m) (u : Word N) (h : wordVal env u < 2 ^ (2 * m - k)) :
    wordVal env (GF2ConstMulQ.sliceWord u m m (by omega)) < 2 ^ (m - k) := by
  subst hN
  have hsplit := wordVal_split2w env u
  rw [← sliceWord_C_eq_R u 0 (by omega), ← sliceWord_C_eq_R u m (by omega)] at hsplit
  have hpow : 2 ^ (2 * m - k) = 2 ^ m * 2 ^ (m - k) := by
    rw [← pow_add]; congr 1; omega
  by_contra hge
  have hge' : 2 ^ (m - k) ≤ wordVal env (GF2ConstMulQ.sliceWord u m m (by omega)) := by omega
  have hmul := Nat.mul_le_mul_left (2 ^ m) hge'
  rw [← hpow] at hmul
  omega






theorem karatsubaMul8PairZ_sound (env : Environment K) :
    ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
      wordVal env a' < 2 ^ (wLen8 d - 5) →
      wordVal env b < 2 ^ (wLen8 d - 2) →
      soundJudge env (karatsubaMul8PairZ d a a' b) (fun out =>
        wordVal env out.1 = wordVal env a * wordVal env b ∧
        wordVal env out.2 = wordVal env a' * wordVal env b)
  | 0, a, a', b, ha', hb => by
      have hw0 : wLen8 0 = 8 := by decide
      have hp3 : 2 ^ (wLen8 0 - 5) = 2 ^ 3 := by rw [hw0]
      have hp6 : 2 ^ (wLen8 0 - 2) = 2 ^ 6 := by rw [hw0]
      have ha3 : wordVal env a' < 2 ^ 3 := by simpa [hp3] using ha'
      have hb6 : wordVal env b < 2 ^ 6 := by simpa [hp6] using hb
      have hb6e : wordVal env (GF2RnsOps.sliceWord 0 6 b) = wordVal env b :=
        slice_zero_eq_of_lt env b (by simp [wLen8]) hb6
      have ha3e : wordVal env (GF2RnsOps.sliceWord 0 3 a') = wordVal env a' :=
        slice_zero_eq_of_lt env a' (by simp [wLen8]) ha3
      apply soundJudge.bind (schoolMulNarrow_sound env 8 6 a (GF2RnsOps.sliceWord 0 6 b)
        colCarryLenN_8_6); intro z hz
      apply soundJudge.bind (schoolMulNarrow_sound env 3 6 (GF2RnsOps.sliceWord 0 3 a')
        (GF2RnsOps.sliceWord 0 6 b) colCarryLenN_3_6); intro z' hz'
      apply soundJudge.pure
      constructor
      · rw [wordVal_zextWord, hz, hb6e]
      · rw [wordVal_zextWord, hz', ha3e, hb6e]
  | d + 1, a, a', b, ha', hb => by
      let m := wLen8 d
      have hm : 8 ≤ m := wLen8_ge_8 d
      have hlen : wLen8 (d + 1) = 2 * m := by rw [wLen8_succ]
      have hp5 : 2 ^ (wLen8 (d + 1) - 5) = 2 ^ (2 * m - 5) := by rw [hlen]
      have hp2 : 2 ^ (wLen8 (d + 1) - 2) = 2 ^ (2 * m - 2) := by rw [hlen]
      have ha'2 : wordVal env a' < 2 ^ (2 * m - 5) := by simpa [hp5] using ha'
      have hb2 : wordVal env b < 2 ^ (2 * m - 2) := by simpa [hp2] using hb
      have ha1' : wordVal env (sliceWord a' m m (by rw [wLen8_succ]; omega)) < 2 ^ (m - 5) :=
        slice_high_lt env (N := wLen8 (d + 1)) hlen (by omega) a' ha'2
      have hb1 : wordVal env (sliceWord b m m (by rw [wLen8_succ]; omega)) < 2 ^ (m - 2) :=
        slice_high_lt env (N := wLen8 (d + 1)) hlen (by omega) b hb2
      apply soundJudge.bind (karatsubaMul8Pair_sound env d _ _ _); intro p0 hp0
      apply soundJudge.bind (karatsubaMul8PairZ_sound env d _ _ _ ha1' hb1); intro p2 hp2
      apply soundJudge.bind (rippleAddCin_sound env _ _ 0); intro rsa hrsa
      apply soundJudge.bind (rippleAddCin_sound env _ _ 0); intro rsa' hrsa'
      apply soundJudge.bind (rippleAddCin_sound env _ _ 0); intro rsb hrsb
      apply soundJudge.bind (karatsubaMul8PairTrunc_sound env d _ _ _); intro pLo hpLo
      apply soundJudge.bind (maskWord_sound env _ _); intro t1 ht1
      apply soundJudge.bind (maskWord_sound env _ _); intro t2 ht2
      apply soundJudge.bind (andGate_sound env _ _); intro c12 hc12
      apply soundJudge.bind (rippleAddCin_sound env _ _ 0); intro rt12 hrt12
      apply soundJudge.bind (rippleAddCin_sound env _ _ 0); intro rz1 hrz1
      apply soundJudge.bind (maskWord_sound env _ _); intro t1' ht1'
      apply soundJudge.bind (maskWord_sound env _ _); intro t2' ht2'
      apply soundJudge.bind (addWordTrunc_mod_sound env _ _); intro rt12' hrt12'
      apply soundJudge.bind (addWordTrunc_mod_sound env _ _); intro rz1' hrz1'
      have hz2low : wordVal env p2.1 < 2 ^ (2 * m - 2) := by
        rw [hp2.1]
        have ha1v := wordVal_lt env (sliceWord a m m (by rw [wLen8_succ]; omega))
        have hp := Nat.mul_lt_mul'' ha1v hb1
        have hpow : 2 ^ m * 2 ^ (m - 2) = 2 ^ (2 * m - 2) := by
          rw [← pow_add]; congr 1; omega
        rwa [hpow] at hp
      have hz2high : wordVal env p2.2 < 2 ^ (2 * m - 7) := by
        rw [hp2.2]
        have hp := Nat.mul_lt_mul'' ha1' hb1
        have hpow : 2 ^ (m - 5) * 2 ^ (m - 2) = 2 ^ (2 * m - 7) := by
          rw [← pow_add]; congr 1; omega
        rwa [hpow] at hp
      apply soundJudge.bind
        (combine_product_soundTightU env d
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
            ring) hb1); intro res hres
      let mid' := wordVal env (sliceWord a' 0 m (by rw [wLen8_succ]; omega)) *
          wordVal env (sliceWord b m m (by rw [wLen8_succ]; omega)) +
        wordVal env (sliceWord a' m m (by rw [wLen8_succ]; omega)) *
          wordVal env (sliceWord b 0 m (by rw [wLen8_succ]; omega))
      have hz1low_val := z1_low_val_trunc env m hm
        (sliceWord a' 0 m (by rw [wLen8_succ]; omega))
        (sliceWord a' m m (by rw [wLen8_succ]; omega))
        (sliceWord b 0 m (by rw [wLen8_succ]; omega))
        (sliceWord b m m (by rw [wLen8_succ]; omega))
        rsa' rsb pLo.2 t1' t2' rt12' rz1' hrsa' hrsb hpLo.2 ht1' ht2' hrt12' hrz1'
      have hmod' : wordVal env ((sliceWord pLo.2 0 m (by omega) ++ rz1').cast (by omega) :
          Word (2 * m - 1)) =
          (wordVal env p0.2 + wordVal env p2.2 + mid') % 2 ^ (2 * m - 1) := by
        rw [hz1low_val, hp0.2, hp2.2]
        congr 1
        dsimp only [mid']; ring
      apply soundJudge.bind
        (combine_product_soundTightP env d
          (sliceWord a' 0 m (by rw [wLen8_succ]; omega))
          (sliceWord a' m m (by rw [wLen8_succ]; omega))
          (sliceWord b 0 m (by rw [wLen8_succ]; omega))
          (sliceWord b m m (by rw [wLen8_succ]; omega))
          p0.2 p2.2
          ((sliceWord pLo.2 0 m (by omega) ++ rz1').cast (by omega))
          mid'
          hp0.2 hp2.2 rfl hmod' ha1' hb1); intro res' hres'
      apply soundJudge.pure
      constructor
      · rw [wordVal_cast, hres, wordVal_split_double env d a, wordVal_split_double env d b]
      · rw [wordVal_cast, hres', wordVal_split_double env d a', wordVal_split_double env d b]

theorem karatsubaMul8PairZ_complete (env : ProverEnvironment K) :
    ∀ (d : ℕ) (a a' b : Word (wLen8 d)),
      wordVal env.toEnvironment a' < 2 ^ (wLen8 d - 5) →
      wordVal env.toEnvironment b < 2 ^ (wLen8 d - 2) →
      completeJudge env (karatsubaMul8PairZ d a a' b) (fun out =>
        wordVal env.toEnvironment out.1 =
          wordVal env.toEnvironment a * wordVal env.toEnvironment b ∧
        wordVal env.toEnvironment out.2 =
          wordVal env.toEnvironment a' * wordVal env.toEnvironment b)
  | 0, a, a', b, ha', hb => by
      have hw0 : wLen8 0 = 8 := by decide
      have hp3 : 2 ^ (wLen8 0 - 5) = 2 ^ 3 := by rw [hw0]
      have hp6 : 2 ^ (wLen8 0 - 2) = 2 ^ 6 := by rw [hw0]
      have ha3 : wordVal env.toEnvironment a' < 2 ^ 3 := by simpa [hp3] using ha'
      have hb6 : wordVal env.toEnvironment b < 2 ^ 6 := by simpa [hp6] using hb
      have hb6e : wordVal env.toEnvironment (GF2RnsOps.sliceWord 0 6 b) =
          wordVal env.toEnvironment b :=
        slice_zero_eq_of_lt env.toEnvironment b (by simp [wLen8]) hb6
      have ha3e : wordVal env.toEnvironment (GF2RnsOps.sliceWord 0 3 a') =
          wordVal env.toEnvironment a' :=
        slice_zero_eq_of_lt env.toEnvironment a' (by simp [wLen8]) ha3
      apply completeJudge.bind (schoolMulNarrow_complete env 8 6 a (GF2RnsOps.sliceWord 0 6 b)
        colCarryLenN_8_6); intro z hz
      apply completeJudge.bind (schoolMulNarrow_complete env 3 6 (GF2RnsOps.sliceWord 0 3 a')
        (GF2RnsOps.sliceWord 0 6 b) colCarryLenN_3_6); intro z' hz'
      apply completeJudge.pure
      constructor
      · rw [wordVal_zextWord, hz, hb6e]
      · rw [wordVal_zextWord, hz', ha3e, hb6e]
  | d + 1, a, a', b, ha', hb => by
      let m := wLen8 d
      have hm : 8 ≤ m := wLen8_ge_8 d
      have hlen : wLen8 (d + 1) = 2 * m := by rw [wLen8_succ]
      have hp5 : 2 ^ (wLen8 (d + 1) - 5) = 2 ^ (2 * m - 5) := by rw [hlen]
      have hp2 : 2 ^ (wLen8 (d + 1) - 2) = 2 ^ (2 * m - 2) := by rw [hlen]
      have ha'2 : wordVal env.toEnvironment a' < 2 ^ (2 * m - 5) := by simpa [hp5] using ha'
      have hb2 : wordVal env.toEnvironment b < 2 ^ (2 * m - 2) := by simpa [hp2] using hb
      have ha1' : wordVal env.toEnvironment (sliceWord a' m m (by rw [wLen8_succ]; omega)) <
          2 ^ (m - 5) :=
        slice_high_lt env.toEnvironment (N := wLen8 (d + 1)) hlen (by omega) a' ha'2
      have hb1 : wordVal env.toEnvironment (sliceWord b m m (by rw [wLen8_succ]; omega)) <
          2 ^ (m - 2) :=
        slice_high_lt env.toEnvironment (N := wLen8 (d + 1)) hlen (by omega) b hb2
      apply completeJudge.bind (karatsubaMul8Pair_complete env d _ _ _); intro p0 hp0
      apply completeJudge.bind (karatsubaMul8PairZ_complete env d _ _ _ ha1' hb1); intro p2 hp2
      apply completeJudge.bind (rippleAddCin_complete env _ _ 0); intro rsa hrsa
      apply completeJudge.bind (rippleAddCin_complete env _ _ 0); intro rsa' hrsa'
      apply completeJudge.bind (rippleAddCin_complete env _ _ 0); intro rsb hrsb
      apply completeJudge.bind (karatsubaMul8PairTrunc_complete env d _ _ _); intro pLo hpLo
      apply completeJudge.bind (maskWord_complete env _ _); intro t1 ht1
      apply completeJudge.bind (maskWord_complete env _ _); intro t2 ht2
      apply completeJudge.bind (andGate_complete env _ _); intro c12 hc12
      apply completeJudge.bind (rippleAddCin_complete env _ _ 0); intro rt12 hrt12
      apply completeJudge.bind (rippleAddCin_complete env _ _ 0); intro rz1 hrz1
      apply completeJudge.bind (maskWord_complete env _ _); intro t1' ht1'
      apply completeJudge.bind (maskWord_complete env _ _); intro t2' ht2'
      apply completeJudge.bind (addWordTrunc_mod_complete env _ _); intro rt12' hrt12'
      apply completeJudge.bind (addWordTrunc_mod_complete env _ _); intro rz1' hrz1'
      have hz2low : wordVal env.toEnvironment p2.1 < 2 ^ (2 * m - 2) := by
        rw [hp2.1]
        have ha1v := wordVal_lt env.toEnvironment (sliceWord a m m (by rw [wLen8_succ]; omega))
        have hp := Nat.mul_lt_mul'' ha1v hb1
        have hpow : 2 ^ m * 2 ^ (m - 2) = 2 ^ (2 * m - 2) := by
          rw [← pow_add]; congr 1; omega
        rwa [hpow] at hp
      have hz2high : wordVal env.toEnvironment p2.2 < 2 ^ (2 * m - 7) := by
        rw [hp2.2]
        have hp := Nat.mul_lt_mul'' ha1' hb1
        have hpow : 2 ^ (m - 5) * 2 ^ (m - 2) = 2 ^ (2 * m - 7) := by
          rw [← pow_add]; congr 1; omega
        rwa [hpow] at hp
      apply completeJudge.bind
        (combine_product_completeTightU env d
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
            ring) hb1); intro res hres
      let mid' := wordVal env.toEnvironment (sliceWord a' 0 m (by rw [wLen8_succ]; omega)) *
          wordVal env.toEnvironment (sliceWord b m m (by rw [wLen8_succ]; omega)) +
        wordVal env.toEnvironment (sliceWord a' m m (by rw [wLen8_succ]; omega)) *
          wordVal env.toEnvironment (sliceWord b 0 m (by rw [wLen8_succ]; omega))
      have hz1low_val := z1_low_val_trunc env.toEnvironment m hm
        (sliceWord a' 0 m (by rw [wLen8_succ]; omega))
        (sliceWord a' m m (by rw [wLen8_succ]; omega))
        (sliceWord b 0 m (by rw [wLen8_succ]; omega))
        (sliceWord b m m (by rw [wLen8_succ]; omega))
        rsa' rsb pLo.2 t1' t2' rt12' rz1' hrsa' hrsb hpLo.2 ht1' ht2' hrt12' hrz1'
      have hmod' : wordVal env.toEnvironment ((sliceWord pLo.2 0 m (by omega) ++ rz1').cast
          (by omega) : Word (2 * m - 1)) =
          (wordVal env.toEnvironment p0.2 + wordVal env.toEnvironment p2.2 + mid') %
            2 ^ (2 * m - 1) := by
        rw [hz1low_val, hp0.2, hp2.2]
        congr 1
        dsimp only [mid']; ring
      apply completeJudge.bind
        (combine_product_completeTightP env d
          (sliceWord a' 0 m (by rw [wLen8_succ]; omega))
          (sliceWord a' m m (by rw [wLen8_succ]; omega))
          (sliceWord b 0 m (by rw [wLen8_succ]; omega))
          (sliceWord b m m (by rw [wLen8_succ]; omega))
          p0.2 p2.2
          ((sliceWord pLo.2 0 m (by omega) ++ rz1').cast (by omega))
          mid'
          hp0.2 hp2.2 rfl hmod' ha1' hb1); intro res' hres'
      apply completeJudge.pure
      constructor
      · rw [wordVal_cast, hres, wordVal_split_double env.toEnvironment d a,
          wordVal_split_double env.toEnvironment d b]
      · rw [wordVal_cast, hres', wordVal_split_double env.toEnvironment d a',
          wordVal_split_double env.toEnvironment d b]

end OptKaratsuba8
