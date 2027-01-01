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
import Solution.BabyJubJubScalarMulGF2.KaratsubaTruncWord
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SchoolMul8

/-!
# Base-8 recursive Karatsuba multiplier

This is the library `karatsubaMul` construction with base-8 `schoolMul8`
leaves instead of base-16 `schoolMul16` leaves, and truncated recombination at
every node: the middle difference uses `subWordTrunc` at width `2*m+1`, the
final high addition uses `addWordTrunc`, and the middle-product low part is
assembled at width `2*m+1` without the unused top carry.  For width
`8 * 2^d` the cost is `karatsubaMul8Cost d`; in particular
`karatsubaMul8Cost 4 = 16,480` for a 128x128 product, 2,157 below the library's
18,637.
-/

namespace OptKaratsuba8

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2Karatsuba

private theorem count_add_mk (a b c d : ℕ) :
    (⟨a, b⟩ : Count) + ⟨c, d⟩ = ⟨a + c, b + d⟩ := rfl

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; rfl

private theorem wordVal_cast (env : Environment K) {n m : ℕ} (w : Word n) (h : n = m) :
    wordVal env (w.cast h) = wordVal env w := by
  subst h; rfl

private theorem wordVal_singleton (env : Environment K) (x : Wire) :
    wordVal env #v[x] = (x.eval env).val := by
  rw [wordVal_pop]; simp [wordVal_zero_n]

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

private theorem affine_zero1 : GF2Core.AffineW #v[(0 : Wire)] := by
  intro i hi
  have : i = 0 := by omega
  subst this; exact affine_const 0

private theorem reads_zero1 (k : ℕ) : ReadsW k #v[(0 : Wire)] := by
  intro i hi
  have : i = 0 := by omega
  subst this; exact Reads.const k 0

private theorem reads_push {k n : ℕ} {w : Word n} {x : Wire}
    (hw : ReadsW k w) (hx : Reads k x) : ReadsW k (w.push x) := by
  intro i hi
  by_cases h : i < n
  · rw [Vector.getElem_push_lt h]; exact hw i h
  · have heq : i = n := by omega
    subst heq; rw [Vector.getElem_push_eq]; exact hx

/-! ## 1. Shared Karatsuba recombination gadget (`karatsubaCombine`) -/

/-- Given `z0, z2 : Word (2 * m)` and `z1 : Word (2 * m + 1)` holding the low
    `2*m+1` bits of the middle product, together with the exact middle product
    `mid < 2^(2*m+1)`, the congruence `z1 = (z0 + z2 + mid) mod 2^(2*m+1)` and
    `z0 + 2^m * mid + 2^(2*m) * z2 < 2^(4*m)`, computes the exact `Word (4 * m)`
    using `7 * m - 1` ANDs (for `m ≥ 2`). -/
def karatsubaCombine (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) : Circuit K (Word (4 * m)) := do
  let (z02_lo, c02) ← rippleAddCin z0 z2 0
  let z02 : Word (2 * m + 1) := z02_lo.push c02
  let mid ← OptOrderWindow7BTrunc.subWordTrunc z1 z02
  let z0_lo := sliceWord z0 0 m (by omega)
  let z0_hi := sliceWord z0 m m (by omega)
  let hi_base : Word (3 * m) := (z0_hi ++ z2).cast (by omega)
  let mid_pad : Word (3 * m) := (zextWord mid (m - 1)).cast (by omega)
  let out_hi ← OptOrderWindow7BTrunc.addWordTrunc hi_base mid_pad
  pure ((z0_lo ++ out_hi).cast (by omega))

theorem karatsubaCombine_cost (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) :
    CostIs (karatsubaCombine m hm z0 z2 z1) ⟨7 * m - 1, 7 * m - 1⟩ :=
  costIs_eq
    (CostIs.bind (rippleAddCin_cost z0 z2 0) fun r02 =>
     CostIs.bind (OptOrderWindow7BTrunc.subWordTrunc_cost z1 (r02.1.push r02.2)) fun _ =>
     CostIs.bind (OptOrderWindow7BTrunc.addWordTrunc_cost _ _) fun _ =>
     CostIs.pure _)
    (by simp [count_add_zero, count_add_mk]; omega)

theorem karatsubaCombine_elab (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) :
    ElabSpec (karatsubaCombine m hm z0 z2 z1) (7 * m - 1) :=
  ElabSpec.eq
    (ElabSpec.bind (rippleAddCin_elab z0 z2 0) fun _ =>
     ElabSpec.bind (OptOrderWindow7BTrunc.subWordTrunc_elab z1 _) fun _ =>
     ElabSpec.bind (OptOrderWindow7BTrunc.addWordTrunc_elab _ _) fun _ =>
     ElabSpec.pure _)
    (by omega)

theorem karatsubaCombine_checked {aff : Prop} (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1))
    (h0 : aff → GF2Core.AffineW z0) (h2 : aff → GF2Core.AffineW z2)
    (h1 : aff → GF2Core.AffineW z1) :
    Checked aff (karatsubaCombine m hm z0 z2 z1) GF2Core.AffineW :=
  Checked.bind (rippleAddCin_checked z0 z2 0 h0 h2 (fun _ => affine_const 0)) fun r02 hr02 =>
  Checked.bind (OptOrderWindow7BTrunc.subWordTrunc_checked z1 (r02.1.push r02.2) h1
    (fun h => affine_push (hr02 h).1 (hr02 h).2)) fun rmid hmid =>
  Checked.bind (OptOrderWindow7BTrunc.addWordTrunc_checked
    ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m))
    ((zextWord rmid (m - 1)).cast (by omega) : Word (3 * m))
    (fun h => affine_cast (affine_append (affine_sliceWord (h0 h) m m (by omega)) (h2 h)) _)
    (fun h => affine_cast (affine_zextWord (hmid h) (m - 1)) _)) fun rhi hhi =>
  Checked.pure _ fun h =>
    affine_cast (affine_append (affine_sliceWord (h0 h) 0 m (by omega)) (hhi h)) _

theorem karatsubaCombine_safe {k : ℕ} (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1))
    (h0 : ReadsW k z0) (h2 : ReadsW k z2) (h1 : ReadsW k z1) :
    Safe k (karatsubaCombine m hm z0 z2 z1) (fun k' out => ReadsW k' out) :=
  Safe.bind (rippleAddCin_safe z0 z2 0 h0 h2 (Reads.const k 0)) fun k1 hk1 r02 hr02 =>
  Safe.bind (OptOrderWindow7BTrunc.subWordTrunc_safe z1 (r02.1.push r02.2)
    (fun i hi => (h1 i hi).mono hk1)
    (reads_push hr02.1 hr02.2)) fun k2 hk2 rmid hmid =>
  Safe.bind (OptOrderWindow7BTrunc.addWordTrunc_safe
    ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m))
    ((zextWord rmid (m - 1)).cast (by omega) : Word (3 * m))
    (reads_cast (reads_append (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hk1 hk2)) m m (by omega))
      (fun i hi => (h2 i hi).mono (le_trans hk1 hk2))) _)
    (reads_cast (reads_zextWord hmid (m - 1)) _)) fun _ hk3 rhi hhi =>
  Safe.pure _ fun _ hk4 =>
    reads_cast (reads_append
      (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hk1 (le_trans hk2 (le_trans hk3 hk4)))) 0 m (by omega))
      (fun i hi => (hhi i hi).mono hk4)) _

theorem combine_mid_eq (m : ℕ) (z0 z2 z1 mid : ℕ)
    (hmid_lt : mid < 2 ^ (2 * m + 1))
    (hz02_lt : z0 + z2 < 2 ^ (2 * m + 1))
    (hmod : z1 = (z0 + z2 + mid) % 2 ^ (2 * m + 1)) :
    (z1 + 2 ^ (2 * m + 1) - (z0 + z2)) % 2 ^ (2 * m + 1) = mid := by
  have hA : z0 + z2 ≤ 2 ^ (2 * m + 1) := by omega
  have h1 : z1 ≡ z0 + z2 + mid [MOD 2 ^ (2 * m + 1)] := by
    rw [hmod]
    exact Nat.mod_modEq (z0 + z2 + mid) (2 ^ (2 * m + 1))
  have h2 : z1 + (2 ^ (2 * m + 1) - (z0 + z2)) ≡
      (z0 + z2 + mid) + (2 ^ (2 * m + 1) - (z0 + z2)) [MOD 2 ^ (2 * m + 1)] :=
    h1.add (Nat.ModEq.refl _)
  have hsum : (z0 + z2 + mid) + (2 ^ (2 * m + 1) - (z0 + z2)) =
      mid + 2 ^ (2 * m + 1) := by omega
  have h3 : mid + 2 ^ (2 * m + 1) ≡ mid [MOD 2 ^ (2 * m + 1)] := by
    rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hmid_lt]
  have h4 : z1 + 2 ^ (2 * m + 1) - (z0 + z2) =
      z1 + (2 ^ (2 * m + 1) - (z0 + z2)) := by omega
  rw [h4]
  have h5 : z1 + (2 ^ (2 * m + 1) - (z0 + z2)) ≡ mid [MOD 2 ^ (2 * m + 1)] := by
    have h2' : z1 + (2 ^ (2 * m + 1) - (z0 + z2)) ≡
        mid + 2 ^ (2 * m + 1) [MOD 2 ^ (2 * m + 1)] := by
      rw [← hsum]; exact h2
    exact h2'.trans h3
  rw [Nat.ModEq] at h5
  rw [h5, Nat.mod_eq_of_lt hmid_lt]

theorem combine_mid_value (env : Environment K) (m : ℕ)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) (mid : ℕ)
    (hmid_lt : mid < 2 ^ (2 * m + 1))
    (hmod : wordVal env z1 = (wordVal env z0 + wordVal env z2 + mid) % 2 ^ (2 * m + 1))
    (r02 : Word (2 * m) × Wire) (rmid : Word (2 * m + 1))
    (hr02 : wordVal env z0 + wordVal env z2 + ((0 : Wire).eval env).val =
      wordVal env r02.1 + 2 ^ (2 * m) * (r02.2.eval env).val)
    (hmid_sub : wordVal env rmid = (wordVal env z1 + 2 ^ (2 * m + 1) -
      wordVal env (r02.1.push r02.2)) % 2 ^ (2 * m + 1)) :
    wordVal env rmid = mid := by
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hr02
  have hz02_val : wordVal env (r02.1.push r02.2) = wordVal env z0 + wordVal env z2 := by
    rw [wordVal_push]; exact hr02.symm
  rw [hmid_sub, hz02_val]
  exact combine_mid_eq m (wordVal env z0) (wordVal env z2) (wordVal env z1) mid
    hmid_lt (by have := wordVal_lt env z0; have := wordVal_lt env z2; omega) hmod

private theorem combine_hi_bound (env : Environment K) (m : ℕ)
    (z0 z2 : Word (2 * m)) (mid : ℕ)
    (hlt : wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 < 2 ^ (4 * m)) :
    wordVal env (sliceWord z0 m m (by omega)) + 2 ^ m * wordVal env z2 + mid < 2 ^ (3 * m) := by
  have hz0_split : wordVal env z0 =
      wordVal env (sliceWord z0 0 m (by omega)) +
        2 ^ m * wordVal env (sliceWord z0 m m (by omega)) := by
    have hsp := wordVal_slice_split env z0 0 m m (by omega)
    have hfull : wordVal env (sliceWord z0 0 (m + m) (by omega)) = wordVal env z0 := by
      have heq : m + m = 2 * m := by omega
      calc wordVal env (sliceWord z0 0 (m + m) (by omega))
          = wordVal env ((sliceWord z0 0 (m + m) (by omega)).cast heq) :=
            (wordVal_cast env _ heq).symm
        _ = wordVal env z0 := by apply wordVal_ext; intro i hi; simp [sliceWord]
    simpa [hfull] using hsp
  have hpow : 2 ^ (4 * m) = 2 ^ m * 2 ^ (3 * m) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by
    rw [← pow_add]; congr 1; omega
  by_contra hge
  have hge' : 2 ^ (3 * m) ≤ wordVal env (sliceWord z0 m m (by omega)) +
      2 ^ m * wordVal env z2 + mid := by omega
  have hmul : 2 ^ (4 * m) ≤ 2 ^ m *
      (wordVal env (sliceWord z0 m m (by omega)) + mid + 2 ^ m * wordVal env z2) := by
    rw [hpow]
    have h := Nat.mul_le_mul_left (2 ^ m) hge'
    have hEq : 2 ^ m * (wordVal env (sliceWord z0 m m (by omega)) +
        2 ^ m * wordVal env z2 + mid) =
        2 ^ m * (wordVal env (sliceWord z0 m m (by omega)) + mid +
          2 ^ m * wordVal env z2) := by ring
    rw [hEq] at h
    exact h
  have hlt' : wordVal env (sliceWord z0 0 m (by omega)) +
      2 ^ m * (wordVal env (sliceWord z0 m m (by omega)) + mid +
        2 ^ m * wordVal env z2) < 2 ^ (4 * m) := by
    have hEq : wordVal env (sliceWord z0 0 m (by omega)) +
        2 ^ m * (wordVal env (sliceWord z0 m m (by omega)) + mid +
          2 ^ m * wordVal env z2) =
        wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 := by
      rw [hz0_split, hpow2]; ring
    rw [hEq]; exact hlt
  have hlo := Nat.zero_le (wordVal env (sliceWord z0 0 m (by omega)))
  omega

private theorem karatsubaCombine_arith (env : Environment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (mid : ℕ)
    (rmid : Word (2 * m + 1)) (rhi : Word (3 * m))
    (hmid_eq : wordVal env rmid = mid)
    (hhi : wordVal env rhi =
      wordVal env ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m)) +
      wordVal env ((zextWord rmid (m - 1)).cast (by omega) : Word (3 * m))) :
    wordVal env ((sliceWord z0 0 m (by omega) ++ rhi).cast (by omega) : Word (4 * m)) =
      wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 := by
  have hz0_split : wordVal env z0 =
      wordVal env (sliceWord z0 0 m (by omega)) +
        2 ^ m * wordVal env (sliceWord z0 m m (by omega)) := by
    have hsp := wordVal_slice_split env z0 0 m m (by omega)
    have hfull : wordVal env (sliceWord z0 0 (m + m) (by omega)) = wordVal env z0 := by
      have heq : m + m = 2 * m := by omega
      calc wordVal env (sliceWord z0 0 (m + m) (by omega))
          = wordVal env ((sliceWord z0 0 (m + m) (by omega)).cast heq) :=
            (wordVal_cast env _ heq).symm
        _ = wordVal env z0 := by apply wordVal_ext; intro i hi; simp [sliceWord]
    simpa [hfull] using hsp
  have hbase_val : wordVal env ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m)) =
      wordVal env (sliceWord z0 m m (by omega)) + 2 ^ m * wordVal env z2 := by
    rw [wordVal_cast, wordVal_append]
  have hmidpad_val : wordVal env ((zextWord rmid (m - 1)).cast (by omega) : Word (3 * m)) =
      wordVal env rmid := by
    rw [wordVal_cast, wordVal_zextWord]
  rw [wordVal_cast, wordVal_append]
  rw [hhi, hbase_val, hmidpad_val, hmid_eq, hz0_split]
  have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by
    rw [← pow_add]; congr 1; omega
  rw [hpow2]; ring

theorem karatsubaCombine_sound (env : Environment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) (mid : ℕ)
    (hmid_lt : mid < 2 ^ (2 * m + 1))
    (hmod : wordVal env z1 =
      (wordVal env z0 + wordVal env z2 + mid) % 2 ^ (2 * m + 1))
    (hlt : wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 < 2 ^ (4 * m)) :
    soundJudge env (karatsubaCombine m hm z0 z2 z1) (fun out =>
      wordVal env out = wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2) :=
  soundJudge.bind (rippleAddCin_sound env z0 z2 0) fun r02 hr02 =>
  soundJudge.bind (subWordTrunc_mod_sound env z1 (r02.1.push r02.2)) fun rmid hmid_sub =>
  have hmid_eq := combine_mid_value env m z0 z2 z1 mid hmid_lt hmod r02 rmid hr02 hmid_sub
  have hbase_val : wordVal env ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m)) =
      wordVal env (sliceWord z0 m m (by omega)) + 2 ^ m * wordVal env z2 := by
    rw [wordVal_cast, wordVal_append]
  have hmidpad_val : wordVal env ((zextWord rmid (m - 1)).cast (by omega) : Word (3 * m)) =
      wordVal env rmid := by
    rw [wordVal_cast, wordVal_zextWord]
  have hsum_lt : wordVal env ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m)) +
      wordVal env ((zextWord rmid (m - 1)).cast (by omega) : Word (3 * m)) < 2 ^ (3 * m) := by
    rw [hbase_val, hmidpad_val, hmid_eq]
    exact combine_hi_bound env m z0 z2 mid hlt
  soundJudge.bind (OptOrderWindow7BTrunc.addWordTrunc_sound env _ _ hsum_lt) fun rhi hhi =>
  soundJudge.pure _ (karatsubaCombine_arith env m hm z0 z2 mid rmid rhi hmid_eq hhi)

theorem karatsubaCombine_complete (env : ProverEnvironment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) (mid : ℕ)
    (hmid_lt : mid < 2 ^ (2 * m + 1))
    (hmod : wordVal env.toEnvironment z1 =
      (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 + mid) % 2 ^ (2 * m + 1))
    (hlt : wordVal env.toEnvironment z0 + 2 ^ m * mid +
      2 ^ (2 * m) * wordVal env.toEnvironment z2 < 2 ^ (4 * m)) :
    completeJudge env (karatsubaCombine m hm z0 z2 z1) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment z0 + 2 ^ m * mid +
          2 ^ (2 * m) * wordVal env.toEnvironment z2) :=
  completeJudge.bind (rippleAddCin_complete env z0 z2 0) fun r02 hr02 =>
  completeJudge.bind (subWordTrunc_mod_complete env z1 (r02.1.push r02.2)) fun rmid hmid_sub =>
  have hmid_eq := combine_mid_value env.toEnvironment m z0 z2 z1 mid hmid_lt hmod r02 rmid hr02 hmid_sub
  have hbase_val : wordVal env.toEnvironment ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m)) =
      wordVal env.toEnvironment (sliceWord z0 m m (by omega)) + 2 ^ m * wordVal env.toEnvironment z2 := by
    rw [wordVal_cast, wordVal_append]
  have hmidpad_val : wordVal env.toEnvironment ((zextWord rmid (m - 1)).cast (by omega) : Word (3 * m)) =
      wordVal env.toEnvironment rmid := by
    rw [wordVal_cast, wordVal_zextWord]
  have hsum_lt : wordVal env.toEnvironment ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m)) +
      wordVal env.toEnvironment ((zextWord rmid (m - 1)).cast (by omega) : Word (3 * m)) < 2 ^ (3 * m) := by
    rw [hbase_val, hmidpad_val, hmid_eq]
    exact combine_hi_bound env.toEnvironment m z0 z2 mid hlt
  completeJudge.bind (OptOrderWindow7BTrunc.addWordTrunc_complete env _ _ hsum_lt) fun rhi hhi =>
  completeJudge.pure _ (karatsubaCombine_arith env.toEnvironment m hm z0 z2 mid rmid rhi hmid_eq hhi)

/-! ## 2. `karatsubaMul8`: `16 * 2^d`-bit recursive Karatsuba multiplier -/

abbrev wLen8 (d : ℕ) : ℕ := 8 * 2 ^ d

theorem wLen8_ge_8 (d : ℕ) : 8 ≤ wLen8 d := by
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; simp only [wLen8]; omega

theorem wLen8_succ (d : ℕ) : wLen8 (d + 1) = 2 * wLen8 d := by
  simp only [wLen8, pow_succ']; ring

def karatsubaMul8Cost : ℕ → ℕ
  | 0 => schoolMul8Cost
  | d + 1 => 3 * karatsubaMul8Cost d + 13 * wLen8 d

def karatsubaMul8 : (d : ℕ) → Word (wLen8 d) → Word (wLen8 d) → Circuit K (Word (2 * wLen8 d))
  | 0, a, b => schoolMul8 a b
  | d + 1, a, b => do
    let m := wLen8 d
    let a0 := sliceWord a 0 m (by rw [wLen8_succ]; omega)
    let a1 := sliceWord a m m (by rw [wLen8_succ]; omega)
    let b0 := sliceWord b 0 m (by rw [wLen8_succ]; omega)
    let b1 := sliceWord b m m (by rw [wLen8_succ]; omega)
    let z0 ← karatsubaMul8 d a0 b0
    let z2 ← karatsubaMul8 d a1 b1
    let (sa_lo, ca) ← rippleAddCin a0 a1 0
    let (sb_lo, cb) ← rippleAddCin b0 b1 0
    let p_lo ← karatsubaMul8 d sa_lo sb_lo
    let t1 ← maskWord ca sb_lo
    let t2 ← maskWord cb sa_lo
    let c12 ← andGate ca cb
    let (t12, c_t) ← rippleAddCin t1 t2 0
    let ch0 : Wire := c_t + c12
    let (z1_lo, z1_c) ← rippleAddCin (sliceWord p_lo m m (by omega)) t12 0
    let z1_top : Word (m + 1) := z1_lo.push (z1_c + ch0)
    let z1 : Word (2 * m + 1) := (sliceWord p_lo 0 m (by omega) ++ z1_top).cast (by omega)
    let res ← karatsubaCombine m (by have := wLen8_ge_8 d; omega) z0 z2 z1
    pure (res.cast (by rw [wLen8_succ]; omega))

theorem karatsubaMul8_cost : ∀ (d : ℕ) (a b : Word (wLen8 d)),
    CostIs (karatsubaMul8 d a b) ⟨karatsubaMul8Cost d, karatsubaMul8Cost d⟩
  | 0, a, b => schoolMul8_cost a b
  | d + 1, a, b =>
    costIs_eq
      (CostIs.bind (karatsubaMul8_cost d _ _) fun _ =>
       CostIs.bind (karatsubaMul8_cost d _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (karatsubaMul8_cost d _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (andGate_cost _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (karatsubaCombine_cost (wLen8 d) _ _ _ _) fun _ =>
       CostIs.pure _)
      (by
        have hw := wLen8_ge_8 d
        simp only [karatsubaMul8Cost, count_add_zero, count_add_mk]
        rw [Count.mk.injEq]
        constructor <;> omega)

theorem karatsubaMul8_elab : ∀ (d : ℕ) (a b : Word (wLen8 d)),
    ElabSpec (karatsubaMul8 d a b) (karatsubaMul8Cost d)
  | 0, a, b => schoolMul8_elab a b
  | d + 1, a, b =>
    ElabSpec.eq
      (ElabSpec.bind (karatsubaMul8_elab d _ _) fun _ =>
       ElabSpec.bind (karatsubaMul8_elab d _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (karatsubaMul8_elab d _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (andGate_elab _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (karatsubaCombine_elab (wLen8 d) _ _ _ _) fun _ =>
       ElabSpec.pure _)
      (by
        have hw := wLen8_ge_8 d
        simp only [karatsubaMul8Cost]
        omega)

theorem karatsubaMul8_checked {aff : Prop} : ∀ (d : ℕ) (a b : Word (wLen8 d)),
    (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW b) →
    Checked aff (karatsubaMul8 d a b) GF2Core.AffineW
  | 0, a, b, ha, hb => schoolMul8_checked a b ha hb
  | d + 1, a, b, ha, hb =>
    let ha0 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let ha1 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    let hb0 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (hb h) 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let hb1 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (hb h) (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    Checked.bind (karatsubaMul8_checked d _ _ ha0 hb0) fun z0 hz0 =>
    Checked.bind (karatsubaMul8_checked d _ _ ha1 hb1) fun z2 hz2 =>
    Checked.bind (rippleAddCin_checked _ _ 0 ha0 ha1 (fun _ => affine_const 0)) fun rsa hrsa =>
    Checked.bind (rippleAddCin_checked _ _ 0 hb0 hb1 (fun _ => affine_const 0)) fun rsb hrsb =>
    Checked.bind (karatsubaMul8_checked d rsa.1 rsb.1 (fun h => (hrsa h).1) (fun h => (hrsb h).1)) fun plo hplo =>
    Checked.bind (maskWord_checked rsa.2 rsb.1 (fun h => (hrsa h).2) (fun h => (hrsb h).1)) fun t1 ht1 =>
    Checked.bind (maskWord_checked rsb.2 rsa.1 (fun h => (hrsb h).2) (fun h => (hrsa h).1)) fun t2 ht2 =>
    Checked.bind (andGate_checked rsa.2 rsb.2 (fun h => (hrsa h).2) (fun h => (hrsb h).2)) fun c12 hc12 =>
    Checked.bind (rippleAddCin_checked t1 t2 0 ht1 ht2 (fun _ => affine_const 0)) fun rt12 hrt12 =>
    Checked.bind (rippleAddCin_checked
      (sliceWord plo (wLen8 d) (wLen8 d) (by omega)) rt12.1 0
      (fun h => affine_sliceWord (hplo h) (wLen8 d) (wLen8 d) (by omega))
      (fun h => (hrt12 h).1)
      (fun _ => affine_const 0)) fun rz1 hrz1 =>
    let ch0 : Wire := rt12.2 + c12
    let z1_top : Word (wLen8 d + 1) := rz1.1.push (rz1.2 + ch0)
    have hz1top : aff → GF2Core.AffineW z1_top := fun h =>
      affine_push (hrz1 h).1 (affine_add (hrz1 h).2 (affine_add (hrt12 h).2 (hc12 h)))
    Checked.bind (karatsubaCombine_checked (wLen8 d) _ z0 z2
      ((sliceWord plo 0 (wLen8 d) (by omega) ++ z1_top).cast (by omega))
      hz0 hz2 (fun h => affine_cast (affine_append
        (affine_sliceWord (hplo h) 0 (wLen8 d) (by omega)) (hz1top h)) _))
      fun res hres =>
    Checked.pure _ fun h => affine_cast (hres h) _

theorem karatsubaMul8_safe : ∀ (d : ℕ) {k : ℕ} (a b : Word (wLen8 d)),
    ReadsW k a → ReadsW k b → Safe k (karatsubaMul8 d a b) (fun k' out => ReadsW k' out)
  | 0, _, a, b, ha, hb => schoolMul8_safe a b ha hb
  | d + 1, k, a, b, ha, hb =>
    let ha0 := reads_sliceWord ha 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let ha1 := reads_sliceWord ha (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    let hb0 := reads_sliceWord hb 0 (wLen8 d) (by rw [wLen8_succ]; omega)
    let hb1 := reads_sliceWord hb (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
    Safe.bind (karatsubaMul8_safe d _ _ ha0 hb0) fun k1 hk1 z0 hz0 =>
    Safe.bind (karatsubaMul8_safe d _ _ (fun i hi => (ha1 i hi).mono hk1)
      (fun i hi => (hb1 i hi).mono hk1)) fun k2 hk2 z2 hz2 =>
    Safe.bind (rippleAddCin_safe _ _ 0 (fun i hi => (ha0 i hi).mono (le_trans hk1 hk2))
      (fun i hi => (ha1 i hi).mono (le_trans hk1 hk2)) (Reads.const k2 0)) fun k3 hk3 rsa hrsa =>
    Safe.bind (rippleAddCin_safe _ _ 0 (fun i hi => (hb0 i hi).mono (le_trans hk1 (le_trans hk2 hk3)))
      (fun i hi => (hb1 i hi).mono (le_trans hk1 (le_trans hk2 hk3))) (Reads.const k3 0)) fun k4 hk4 rsb hrsb =>
    Safe.bind (karatsubaMul8_safe d rsa.1 rsb.1 (fun i hi => (hrsa.1 i hi).mono hk4) hrsb.1) fun k5 hk5 plo hplo =>
    Safe.bind (maskWord_safe rsa.2 rsb.1 (hrsa.2.mono (le_trans hk4 hk5))
      (fun i hi => (hrsb.1 i hi).mono hk5)) fun k6 hk6 t1 ht1 =>
    Safe.bind (maskWord_safe rsb.2 rsa.1 (hrsb.2.mono (le_trans hk5 hk6))
      (fun i hi => (hrsa.1 i hi).mono (le_trans hk4 (le_trans hk5 hk6)))) fun k7 hk7 t2 ht2 =>
    Safe.bind (andGate_safe rsa.2 rsb.2 (hrsa.2.mono (le_trans hk4 (le_trans hk5 (le_trans hk6 hk7))))
      (hrsb.2.mono (le_trans hk5 (le_trans hk6 hk7)))) fun k8 hk8 c12 hc12 =>
    Safe.bind (rippleAddCin_safe t1 t2 0 (fun i hi => (ht1 i hi).mono (le_trans hk7 hk8))
      (fun i hi => (ht2 i hi).mono hk8) (Reads.const k8 0)) fun k9 hk9 rt12 hrt12 =>
    Safe.bind (rippleAddCin_safe
      (sliceWord plo (wLen8 d) (wLen8 d) (by omega)) rt12.1 0
      (reads_sliceWord (fun i hi => (hplo i hi).mono
        (le_trans hk6 (le_trans hk7 (le_trans hk8 hk9)))) (wLen8 d) (wLen8 d) (by omega))
      (fun i hi => (hrt12.1 i hi))
      (Reads.const k9 0)) fun k10 hk10 rz1 hrz1 =>
    have hz1read : ReadsW k10 (((sliceWord plo 0 (wLen8 d) (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * wLen8 d + 1))) :=
      reads_cast (n := wLen8 d + (wLen8 d + 1)) (m := 2 * wLen8 d + 1)
        (reads_append
          (reads_sliceWord (fun i hi => (hplo i hi).mono
            (le_trans hk6 (le_trans hk7 (le_trans hk8 (le_trans hk9 hk10))))) 0 (wLen8 d) (by omega))
          (reads_push (fun i hi => (hrz1.1 i hi))
            (((hrz1.2)).add
              (((hrt12.2).mono hk10).add
                ((hc12).mono (le_trans hk9 hk10))))))
        (by omega)
    Safe.bind (karatsubaCombine_safe (wLen8 d) _ z0 z2
      ((sliceWord plo 0 (wLen8 d) (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega))
      (fun i hi => (hz0 i hi).mono (le_trans hk2 (le_trans hk3 (le_trans hk4 (le_trans hk5
        (le_trans hk6 (le_trans hk7 (le_trans hk8 (le_trans hk9 hk10)))))))))
      (fun i hi => (hz2 i hi).mono (le_trans hk3 (le_trans hk4 (le_trans hk5
        (le_trans hk6 (le_trans hk7 (le_trans hk8 (le_trans hk9 hk10))))))))
      hz1read) fun _ _ res hres =>
    Safe.pure _ fun _ hk11 => reads_cast (fun i hi => (hres i hi).mono hk11) _

theorem wordVal_split_double (env : Environment K) (d : ℕ) (w : Word (wLen8 (d + 1))) :
    wordVal env w =
      wordVal env (sliceWord w 0 (wLen8 d) (by rw [wLen8_succ]; omega)) +
      2 ^ (wLen8 d) * wordVal env (sliceWord w (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)) := by
  have hsp := wordVal_slice_split env w 0 (wLen8 d) (wLen8 d) (by rw [wLen8_succ]; omega)
  have hfull : wordVal env (sliceWord w 0 (wLen8 d + wLen8 d) (by rw [wLen8_succ]; omega)) = wordVal env w := by
    have heq : wLen8 d + wLen8 d = wLen8 (d + 1) := by rw [wLen8_succ]; omega
    calc wordVal env (sliceWord w 0 (wLen8 d + wLen8 d) (by rw [wLen8_succ]; omega))
        = wordVal env ((sliceWord w 0 (wLen8 d + wLen8 d) (by rw [wLen8_succ]; omega)).cast heq) :=
            (wordVal_cast env _ heq).symm
      _ = wordVal env w := by apply wordVal_ext; intro i hi; simp [sliceWord]
  simpa [hfull] using hsp


private theorem z1_combine_alg (P pb ph r1 rz1 ct z1c ca cb : ℕ)
    (hrz1 : ph + r1 = rz1 + P * z1c) :
    pb + P * ph + P * (r1 + P * ct) + (P * P) * (ca * cb) =
      pb + P * rz1 + (P * P) * (z1c + ct + ca * cb) := by
  have hrz1P : P * ph + P * r1 = P * rz1 + (P * P) * z1c := by
    calc P * ph + P * r1 = P * (ph + r1) := by rw [Nat.mul_add]
      _ = P * (rz1 + P * z1c) := by rw [hrz1]
      _ = P * rz1 + (P * P) * z1c := by rw [Nat.mul_add, Nat.mul_assoc]
  calc pb + P * ph + P * (r1 + P * ct) + (P * P) * (ca * cb)
      = pb + (P * ph + P * r1) + (P * P) * ct + (P * P) * (ca * cb) := by
        rw [Nat.mul_add P r1 (P * ct), Nat.mul_assoc]; ring
    _ = pb + (P * rz1 + (P * P) * z1c) + (P * P) * ct + (P * P) * (ca * cb) := by
        rw [hrz1P]
    _ = pb + P * rz1 + (P * P) * (z1c + ct + ca * cb) := by
        rw [Nat.mul_add (P * P) (z1c + ct) (ca * cb), Nat.mul_add (P * P) z1c ct]; ring

theorem karatsubaMul8_z1_val (env : Environment K) (m : ℕ)
    (a0 a1 b0 b1 : Word m)
    (rsa rsb : Word m × Wire) (plo : Word (2 * m))
    (t1 t2 : Word m) (c12 : Wire) (rt12 : Word m × Wire) (rz1 : Word m × Wire)
    (hrsa : wordVal env a0 + wordVal env a1 + ((0 : Wire).eval env).val =
      wordVal env rsa.1 + 2 ^ m * (rsa.2.eval env).val)
    (hrsb : wordVal env b0 + wordVal env b1 + ((0 : Wire).eval env).val =
      wordVal env rsb.1 + 2 ^ m * (rsb.2.eval env).val)
    (hplo : wordVal env plo = wordVal env rsa.1 * wordVal env rsb.1)
    (ht1 : wordVal env t1 = (rsa.2.eval env).val * wordVal env rsb.1)
    (ht2 : wordVal env t2 = (rsb.2.eval env).val * wordVal env rsa.1)
    (hc12 : c12.eval env = rsa.2.eval env * rsb.2.eval env)
    (hrt12 : wordVal env t1 + wordVal env t2 + ((0 : Wire).eval env).val =
      wordVal env rt12.1 + 2 ^ m * (rt12.2.eval env).val)
    (hrz1 : wordVal env (sliceWord plo m m (by omega)) +
      wordVal env rt12.1 + ((0 : Wire).eval env).val =
      wordVal env rz1.1 + 2 ^ m * (rz1.2.eval env).val) :
    wordVal env ((sliceWord plo 0 m (by omega) ++
      (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * m + 1)) =
      ((wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1)) % 2 ^ (2 * m + 1) := by
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hrsa hrsb hrt12 hrz1
  have hc12v : (c12.eval env).val = (rsa.2.eval env).val * (rsb.2.eval env).val := by
    rw [hc12, f2_and_val]
  have hplo_sp : wordVal env plo =
      wordVal env (sliceWord plo 0 m (by omega)) + 2 ^ m * wordVal env (sliceWord plo m m (by omega)) := by
    have hsp := wordVal_slice_split env plo 0 m m (by omega)
    have hfull : wordVal env (sliceWord plo 0 (m + m) (by omega)) = wordVal env plo := by
      have heq : m + m = 2 * m := by omega
      calc wordVal env (sliceWord plo 0 (m + m) (by omega))
          = wordVal env ((sliceWord plo 0 (m + m) (by omega)).cast heq) :=
            (wordVal_cast env _ heq).symm
        _ = wordVal env plo := by apply wordVal_ext; intro i hi; simp [sliceWord]
    simpa [hfull] using hsp
  let S := (rz1.2.eval env).val + (rt12.2.eval env).val + (c12.eval env).val
  have hAB : (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) =
      wordVal env (sliceWord plo 0 m (by omega)) + 2 ^ m * wordVal env rz1.1 +
        2 ^ (2 * m) * S := by
    have hmul : (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) =
        wordVal env plo + 2 ^ m * (wordVal env t1 + wordVal env t2) +
          2 ^ (2 * m) * ((rsa.2.eval env).val * (rsb.2.eval env).val) := by
      rw [hrsa, hrsb, hplo, ht1, ht2]
      ring
    rw [hmul, hplo_sp, hrt12]
    have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
    dsimp only [S]
    rw [hpow2, hc12v]
    exact z1_combine_alg (2 ^ m) _ _ _ _ _ _ _ _ hrz1
  have htop_val : ((rz1.2 + (rt12.2 + c12)).eval env).val = S % 2 := by
    have hsum3 : ((rz1.2 + (rt12.2 + c12)).eval env).val =
        ((rz1.2.eval env).val + (rt12.2.eval env).val + (c12.eval env).val) % 2 := by
      have h := f2_sum3_val_mod (rz1.2.eval env) (rt12.2.eval env) (c12.eval env)
      simpa only [Expression.eval, add_assoc] using h
    dsimp only [S]
    exact hsum3
  have hout : wordVal env ((sliceWord plo 0 m (by omega) ++
      (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * m + 1)) =
      wordVal env (sliceWord plo 0 m (by omega)) + 2 ^ m * wordVal env rz1.1 +
        2 ^ (2 * m) * (S % 2) := by
    rw [wordVal_cast, wordVal_append, wordVal_push, htop_val]
    have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
    rw [hpow2]; ring
  have hT_lt : wordVal env (sliceWord plo 0 m (by omega)) + 2 ^ m * wordVal env rz1.1 <
      2 ^ (2 * m) := by
    have hb := wordVal_lt env (sliceWord plo 0 m (by omega))
    have hz := wordVal_lt env rz1.1
    have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
    nlinarith
  rw [hout]
  rw [← add_pow_mod (wordVal env (sliceWord plo 0 m (by omega)) + 2 ^ m * wordVal env rz1.1)
    S (2 * m) hT_lt]
  rw [← hAB]

theorem cross_bound (env : Environment K) (m : ℕ)
    (a0 a1 b0 b1 : Word m) :
    wordVal env a0 * wordVal env b1 + wordVal env a1 * wordVal env b0 <
      2 ^ (2 * m + 1) := by
  have ha0 := wordVal_lt env a0
  have ha1 := wordVal_lt env a1
  have hb0 := wordVal_lt env b0
  have hb1 := wordVal_lt env b1
  have hpow : 2 ^ (2 * m + 1) = 2 ^ (2 * m) * 2 := by rw [pow_succ']; ring
  have hsq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
  have hp1 : wordVal env a0 * wordVal env b1 ≤ (2 ^ m - 1) * (2 ^ m - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hp2 : wordVal env a1 * wordVal env b0 ≤ (2 ^ m - 1) * (2 ^ m - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hpow, hsq]
  nlinarith

theorem karatsubaMul8_sound (env : Environment K) :
    ∀ (d : ℕ) (a b : Word (wLen8 d)),
      soundJudge env (karatsubaMul8 d a b) (fun out =>
        wordVal env out = wordVal env a * wordVal env b)
  | 0, a, b => schoolMul8_sound env a b
  | d + 1, a, b =>
    let m := wLen8 d
    soundJudge.bind (karatsubaMul8_sound env d _ _) fun z0 hz0 =>
    soundJudge.bind (karatsubaMul8_sound env d _ _) fun z2 hz2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rsa hrsa =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rsb hrsb =>
    soundJudge.bind (karatsubaMul8_sound env d rsa.1 rsb.1) fun plo hplo =>
    soundJudge.bind (maskWord_sound env rsa.2 rsb.1) fun t1 ht1 =>
    soundJudge.bind (maskWord_sound env rsb.2 rsa.1) fun t2 ht2 =>
    soundJudge.bind (andGate_sound env rsa.2 rsb.2) fun c12 hc12 =>
    soundJudge.bind (rippleAddCin_sound env t1 t2 0) fun rt12 hrt12 =>
    soundJudge.bind (rippleAddCin_sound env (sliceWord plo m m (by omega)) rt12.1 0) fun rz1 hrz1 =>
    have hz1 := karatsubaMul8_z1_val env m
      (sliceWord a 0 m (by rw [wLen8_succ]; omega))
      (sliceWord a m m (by rw [wLen8_succ]; omega))
      (sliceWord b 0 m (by rw [wLen8_succ]; omega))
      (sliceWord b m m (by rw [wLen8_succ]; omega))
      rsa rsb plo t1 t2 c12 rt12 rz1 hrsa hrsb hplo ht1 ht2 hc12 hrt12 hrz1
    let mid := wordVal env (sliceWord a 0 m (by rw [wLen8_succ]; omega)) *
        wordVal env (sliceWord b m m (by rw [wLen8_succ]; omega)) +
      wordVal env (sliceWord a m m (by rw [wLen8_succ]; omega)) *
        wordVal env (sliceWord b 0 m (by rw [wLen8_succ]; omega))
    have hmid_lt : mid < 2 ^ (2 * m + 1) :=
      cross_bound env m _ _ _ _
    have hmod : wordVal env ((sliceWord plo 0 m (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * m + 1)) =
        (wordVal env z0 + wordVal env z2 + mid) % 2 ^ (2 * m + 1) := by
      rw [hz1, hz0, hz2]
      congr 1
      dsimp only [mid]
      ring
    have hkar : wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 =
        wordVal env a * wordVal env b := by
      rw [hz0, hz2, wordVal_split_double env d a, wordVal_split_double env d b]
      dsimp only [mid]
      have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
      rw [hpow2]; ring
    have hlt : wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 < 2 ^ (4 * m) := by
      rw [hkar]
      have ha := wordVal_lt env a; have hb := wordVal_lt env b
      calc wordVal env a * wordVal env b < 2 ^ wLen8 (d + 1) * 2 ^ wLen8 (d + 1) :=
            Nat.mul_lt_mul'' ha hb
        _ = 2 ^ (4 * m) := by rw [← pow_add, wLen8_succ]; congr 1; omega
    soundJudge.bind (karatsubaCombine_sound env m _ z0 z2
      ((sliceWord plo 0 m (by omega) ++ (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega))
      mid hmid_lt hmod hlt) fun res hres =>
    soundJudge.pure _ (by rw [wordVal_cast, hres, hkar])

theorem karatsubaMul8_complete (env : ProverEnvironment K) :
    ∀ (d : ℕ) (a b : Word (wLen8 d)),
      completeJudge env (karatsubaMul8 d a b) (fun out =>
        wordVal env.toEnvironment out = wordVal env.toEnvironment a * wordVal env.toEnvironment b)
  | 0, a, b => schoolMul8_complete env a b
  | d + 1, a, b =>
    let m := wLen8 d
    completeJudge.bind (karatsubaMul8_complete env d _ _) fun z0 hz0 =>
    completeJudge.bind (karatsubaMul8_complete env d _ _) fun z2 hz2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rsa hrsa =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rsb hrsb =>
    completeJudge.bind (karatsubaMul8_complete env d rsa.1 rsb.1) fun plo hplo =>
    completeJudge.bind (maskWord_complete env rsa.2 rsb.1) fun t1 ht1 =>
    completeJudge.bind (maskWord_complete env rsb.2 rsa.1) fun t2 ht2 =>
    completeJudge.bind (andGate_complete env rsa.2 rsb.2) fun c12 hc12 =>
    completeJudge.bind (rippleAddCin_complete env t1 t2 0) fun rt12 hrt12 =>
    completeJudge.bind (rippleAddCin_complete env (sliceWord plo m m (by omega)) rt12.1 0) fun rz1 hrz1 =>
    have hz1 := karatsubaMul8_z1_val env.toEnvironment m
      (sliceWord a 0 m (by rw [wLen8_succ]; omega))
      (sliceWord a m m (by rw [wLen8_succ]; omega))
      (sliceWord b 0 m (by rw [wLen8_succ]; omega))
      (sliceWord b m m (by rw [wLen8_succ]; omega))
      rsa rsb plo t1 t2 c12 rt12 rz1 hrsa hrsb hplo ht1 ht2 hc12 hrt12 hrz1
    let mid := wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen8_succ]; omega)) *
        wordVal env.toEnvironment (sliceWord b m m (by rw [wLen8_succ]; omega)) +
      wordVal env.toEnvironment (sliceWord a m m (by rw [wLen8_succ]; omega)) *
        wordVal env.toEnvironment (sliceWord b 0 m (by rw [wLen8_succ]; omega))
    have hmid_lt : mid < 2 ^ (2 * m + 1) :=
      cross_bound env.toEnvironment m _ _ _ _
    have hmod : wordVal env.toEnvironment ((sliceWord plo 0 m (by omega) ++
        (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega) : Word (2 * m + 1)) =
        (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 + mid) %
          2 ^ (2 * m + 1) := by
      rw [hz1, hz0, hz2]
      congr 1
      dsimp only [mid]
      ring
    have hkar : wordVal env.toEnvironment z0 + 2 ^ m * mid +
        2 ^ (2 * m) * wordVal env.toEnvironment z2 =
        wordVal env.toEnvironment a * wordVal env.toEnvironment b := by
      rw [hz0, hz2, wordVal_split_double env.toEnvironment d a,
          wordVal_split_double env.toEnvironment d b]
      dsimp only [mid]
      have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
      rw [hpow2]; ring
    have hlt : wordVal env.toEnvironment z0 + 2 ^ m * mid +
        2 ^ (2 * m) * wordVal env.toEnvironment z2 < 2 ^ (4 * m) := by
      rw [hkar]
      have ha := wordVal_lt env.toEnvironment a; have hb := wordVal_lt env.toEnvironment b
      calc wordVal env.toEnvironment a * wordVal env.toEnvironment b
            < 2 ^ wLen8 (d + 1) * 2 ^ wLen8 (d + 1) := Nat.mul_lt_mul'' ha hb
        _ = 2 ^ (4 * m) := by rw [← pow_add, wLen8_succ]; congr 1; omega
    completeJudge.bind (karatsubaCombine_complete env m _ z0 z2
      ((sliceWord plo 0 m (by omega) ++ (rz1.1.push (rz1.2 + (rt12.2 + c12)))).cast (by omega))
      mid hmid_lt hmod hlt) fun res hres =>
    completeJudge.pure _ (by rw [wordVal_cast, hres, hkar])

theorem karatsubaMul8Cost4 : karatsubaMul8Cost 4 = 16480 := by decide

end OptKaratsuba8
