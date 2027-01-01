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
import Solution.BabyJubJubScalarMulGF2.KaratsubaMul8
import Solution.BabyJubJubScalarMulGF2.KaratsubaTruncWord
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

/-!
# Tighter bounded Karatsuba recombination

Two recombination gadgets for the zero-aware rightmost path of the paired
Karatsuba tree.  The unprimed product has `z2 < 2^(2m-2)` and its high sum
fits in `3m-2` bits (one bit below `karatsubaCombineZ`).  The primed product
has `z2 < 2^(2m-7)` and its middle term fits in `2m-1` bits, so the middle
subtraction and the final high adder are both narrowed.
-/

namespace OptKaratsuba8

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open OptOrderWindow7 OptOrderWindow7B OptOrderWindow7BTrunc

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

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

private theorem sliceWord_C_eq_R {N w : ℕ} (a : Word N) (off : ℕ)
    (h : off + w ≤ N) :
    GF2ConstMulQ.sliceWord a off w h = GF2RnsOps.sliceWord off w a := by
  ext i hi
  simp only [GF2ConstMulQ.sliceWord, GF2RnsOps.sliceWord, Vector.getElem_ofFn]
  split_ifs with hlt
  · rfl
  · exfalso; exact hlt (by omega)

private theorem sliceC_zero_eq_of_lt (env : Environment K) {N w : ℕ} (a : Word N)
    (hw : w ≤ N) (h : wordVal env a < 2 ^ w) :
    wordVal env (GF2ConstMulQ.sliceWord a 0 w (by omega)) = wordVal env a := by
  rw [sliceWord_C_eq_R a 0 (by omega)]
  have hm : wordVal env (GF2RnsOps.sliceWord 0 w a) ≡ wordVal env a [MOD 2 ^ w] := by
    exact_mod_cast wordVal_sliceWord_zero env w a hw
  exact Nat.ModEq.eq_of_lt_of_lt hm (wordVal_lt env _) h

private theorem sliceC_mod (env : Environment K) {N w : ℕ} (a : Word N) (hw : w ≤ N) :
    wordVal env (GF2ConstMulQ.sliceWord a 0 w (by omega)) ≡ wordVal env a [MOD 2 ^ w] := by
  rw [sliceWord_C_eq_R a 0 (by omega)]
  exact_mod_cast wordVal_sliceWord_zero env w a hw

private theorem mid_eq_mod (M z0 z2 z1 z02 mid : ℕ) (hM : 0 < M)
    (hmid : mid < M)
    (hz02 : z02 = (z0 + z2) % M)
    (hmod : z1 = (z0 + z2 + mid) % M) :
    (z1 + M - z02) % M = mid := by
  rw [hz02, hmod]
  set r := (z0 + z2) % M
  have hr : r < M := Nat.mod_lt _ hM
  have hrmod : (z0 + z2 + mid) % M = (r + mid) % M := by
    rw [show z0 + z2 + mid = (z0 + z2) + mid by omega, Nat.add_mod,
      show (z0 + z2) % M = r from rfl, Nat.mod_eq_of_lt hmid]
  rw [hrmod]
  by_cases h : r + mid < M
  · rw [Nat.mod_eq_of_lt h]
    have heq : r + mid + M - r = mid + M := by omega
    rw [heq, show mid + M = mid + 1 * M by ring, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hmid]
  · have hge : M ≤ r + mid := by omega
    have hlt2 : r + mid < 2 * M := by omega
    have hmod2 : (r + mid) % M = r + mid - M := by
      have hsplit : r + mid = (r + mid - M) + M := by omega
      conv_lhs => rw [hsplit, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod2]
    have heq : r + mid - M + M - r = mid := by omega
    rw [heq, Nat.mod_eq_of_lt hmid]

/-! ## Unprimed tight recombination -/

def hiBaseU (m : ℕ) (hm : 8 ≤ m) (z0 z2 : Word (2 * m)) : Word (3 * m - 2) :=
  (GF2ConstMulQ.sliceWord z0 m m (by omega) ++
    GF2ConstMulQ.sliceWord z2 0 (2 * m - 2) (by omega)).cast (by omega)

theorem wordVal_hiBaseU (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (hz2 : wordVal env z2 < 2 ^ (2 * m - 2)) :
    wordVal env (hiBaseU m hm z0 z2) =
      wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
        2 ^ m * wordVal env z2 := by
  unfold hiBaseU
  rw [wordVal_cast, wordVal_append,
    sliceC_zero_eq_of_lt env z2 (by omega) hz2]

def midPadU (m : ℕ) (hm : 8 ≤ m) (mid : Word (2 * m + 1)) : Word (3 * m - 2) :=
  (zextWord mid (m - 3)).cast (by omega)

theorem wordVal_midPadU (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (mid : Word (2 * m + 1)) :
    wordVal env (midPadU m hm mid) = wordVal env mid := by
  unfold midPadU
  rw [wordVal_cast, wordVal_zextWord]

def outU (m : ℕ) (hm : 8 ≤ m) (z0_lo : Word m) (out_hi : Word (3 * m - 2)) :
    Word (4 * m) :=
  (z0_lo ++ ((out_hi ++ zeroWord 2).cast (by omega) : Word (3 * m))).cast (by omega)

theorem wordVal_outU (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (z0_lo : Word m) (out_hi : Word (3 * m - 2)) :
    wordVal env (outU m hm z0_lo out_hi) =
      wordVal env z0_lo + 2 ^ m * wordVal env out_hi := by
  unfold outU
  rw [wordVal_cast, wordVal_append, wordVal_cast, wordVal_append,
    wordVal_zeroWord, Nat.mul_zero, Nat.add_zero]

/-- Tight unprimed recombination.  Cost `7*m - 3`. -/
def karatsubaCombineTightU (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) : Circuit K (Word (4 * m)) := do
  let (z02_lo, c02) ← rippleAddCin z0 z2 0
  let z02 : Word (2 * m + 1) := z02_lo.push c02
  let mid ← OptOrderWindow7BTrunc.subWordTrunc z1 z02
  let z0_lo := GF2ConstMulQ.sliceWord z0 0 m (by omega)
  let out_hi ← OptOrderWindow7BTrunc.addWordTrunc (hiBaseU m hm z0 z2) (midPadU m hm mid)
  pure (outU m hm z0_lo out_hi)

theorem karatsubaCombineTightU_cost (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) :
    CostIs (karatsubaCombineTightU m hm z0 z2 z1) ⟨7 * m - 3, 7 * m - 3⟩ :=
  costIs_eq
    (CostIs.bind (rippleAddCin_cost z0 z2 0) fun r02 =>
     CostIs.bind (OptOrderWindow7BTrunc.subWordTrunc_cost z1 (r02.1.push r02.2)) fun _ =>
     CostIs.bind (OptOrderWindow7BTrunc.addWordTrunc_cost _ _) fun _ =>
     CostIs.pure _)
    (by simp [count_add_zero, count_add_mk]; omega)

theorem karatsubaCombineTightU_elab (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) :
    ElabSpec (karatsubaCombineTightU m hm z0 z2 z1) (7 * m - 3) :=
  ElabSpec.eq
    (ElabSpec.bind (rippleAddCin_elab z0 z2 0) fun _ =>
     ElabSpec.bind (OptOrderWindow7BTrunc.subWordTrunc_elab z1 _) fun _ =>
     ElabSpec.bind (OptOrderWindow7BTrunc.addWordTrunc_elab _ _) fun _ =>
     ElabSpec.pure _)
    (by omega)

theorem karatsubaCombineTightU_checked {aff : Prop} (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1))
    (h0 : aff → GF2Core.AffineW z0) (h2 : aff → GF2Core.AffineW z2)
    (h1 : aff → GF2Core.AffineW z1) :
    Checked aff (karatsubaCombineTightU m hm z0 z2 z1) GF2Core.AffineW :=
  Checked.bind (rippleAddCin_checked z0 z2 0 h0 h2 (fun _ => affine_const 0)) fun r02 hr02 =>
  Checked.bind (OptOrderWindow7BTrunc.subWordTrunc_checked z1 (r02.1.push r02.2) h1
    (fun h => affine_push (hr02 h).1 (hr02 h).2)) fun rmid hmid =>
  Checked.bind (OptOrderWindow7BTrunc.addWordTrunc_checked
    (hiBaseU m hm z0 z2) (midPadU m hm rmid)
    (fun h => by
      unfold hiBaseU
      exact affine_cast
        (affine_append
          (affine_sliceWord (h0 h) m m (by omega))
          (affine_sliceWord (h2 h) 0 (2 * m - 2) (by omega)))
        (by omega))
    (fun h => by
      unfold midPadU
      exact affine_cast (affine_zextWord (hmid h) (m - 3)) (by omega))) fun rhi hhi =>
  Checked.pure _ fun h => by
    unfold outU
    exact affine_cast
      (affine_append
        (affine_sliceWord (h0 h) 0 m (by omega))
        (affine_cast
          (affine_append (hhi h) (affine_zeroWord 2))
          (by omega)))
      (by omega)

theorem karatsubaCombineTightU_safe {r : ℕ} (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1))
    (h0 : ReadsW r z0) (h2 : ReadsW r z2) (h1 : ReadsW r z1) :
    Safe r (karatsubaCombineTightU m hm z0 z2 z1) (fun r' out => ReadsW r' out) :=
  Safe.bind (rippleAddCin_safe z0 z2 0 h0 h2 (Reads.const r 0)) fun r1 hr1 r02 hr02 =>
  Safe.bind (OptOrderWindow7BTrunc.subWordTrunc_safe z1 (r02.1.push r02.2)
    (fun i hi => (h1 i hi).mono hr1)
    (reads_push hr02.1 hr02.2)) fun r2 hr2 rmid hmid =>
  Safe.bind (OptOrderWindow7BTrunc.addWordTrunc_safe
    (hiBaseU m hm z0 z2) (midPadU m hm rmid)
    (by
      unfold hiBaseU
      exact reads_cast
        (reads_append
          (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hr1 hr2)) m m (by omega))
          (reads_sliceWord (fun i hi => (h2 i hi).mono (le_trans hr1 hr2)) 0 (2 * m - 2) (by omega)))
        (by omega))
    (by
      unfold midPadU
      exact reads_cast (reads_zextWord hmid (m - 3)) (by omega))) fun r3 hr3 rhi hhi =>
  Safe.pure _ fun r' hr' => by
    unfold outU
    exact reads_cast
      (reads_append
        (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hr1 (le_trans hr2 (le_trans hr3 hr')))) 0 m (by omega))
        (reads_cast
          (reads_append (hhi.mono hr') (reads_zeroWord r' 2))
          (by omega)))
      (by omega)

private theorem combineTightU_arith (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (mid : ℕ) (rmid : Word (2 * m + 1))
    (rhi : Word (3 * m - 2)) (hz2 : wordVal env z2 < 2 ^ (2 * m - 2))
    (hmid_eq : wordVal env rmid = mid)
    (hhi : wordVal env rhi = wordVal env (hiBaseU m hm z0 z2) +
      wordVal env (midPadU m hm rmid)) :
    wordVal env (outU m hm (GF2ConstMulQ.sliceWord z0 0 m (by omega)) rhi) =
      wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 := by
  have hz0_split : wordVal env z0 =
      wordVal env (GF2ConstMulQ.sliceWord z0 0 m (by omega)) +
        2 ^ m * wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) := by
    have hsp := wordVal_slice_split env z0 0 m m (by omega)
    have hfull : wordVal env (GF2ConstMulQ.sliceWord z0 0 (m + m) (by omega)) =
        wordVal env z0 := by
      have heq : m + m = 2 * m := by omega
      calc wordVal env (GF2ConstMulQ.sliceWord z0 0 (m + m) (by omega))
          = wordVal env ((GF2ConstMulQ.sliceWord z0 0 (m + m) (by omega)).cast heq) :=
            (wordVal_cast env _ heq).symm
        _ = wordVal env z0 := by
            apply wordVal_ext; intro i hi; simp [GF2ConstMulQ.sliceWord]
    simpa [hfull] using hsp
  rw [wordVal_outU, hhi, wordVal_hiBaseU env m hm z0 z2 hz2,
    wordVal_midPadU env m hm rmid, hmid_eq, hz0_split]
  have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
  rw [hpow2]; ring

theorem karatsubaCombineTightU_sound (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) (mid : ℕ)
    (hz2 : wordVal env z2 < 2 ^ (2 * m - 2))
    (hmid_lt : mid < 2 ^ (2 * m + 1))
    (hmod : wordVal env z1 =
      (wordVal env z0 + wordVal env z2 + mid) % 2 ^ (2 * m + 1))
    (hout : wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
      2 ^ m * wordVal env z2 + mid < 2 ^ (3 * m - 2)) :
    soundJudge env (karatsubaCombineTightU m hm z0 z2 z1) (fun out =>
      wordVal env out = wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2) :=
  soundJudge.bind (rippleAddCin_sound env z0 z2 0) fun r02 hr02 =>
  soundJudge.bind (subWordTrunc_mod_sound env z1 (r02.1.push r02.2))
    fun rmid hmid_sub =>
  have hmid_eq : wordVal env rmid = mid := by
    have hz02_val : wordVal env (r02.1.push r02.2) = wordVal env z0 + wordVal env z2 := by
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hr02
      rw [wordVal_push]; exact hr02.symm
    rw [hmid_sub, hz02_val]
    exact combine_mid_eq m (wordVal env z0) (wordVal env z2) (wordVal env z1) mid hmid_lt
      (by have := wordVal_lt env z0; have := wordVal_lt env z2; omega) hmod
  have hbase_val := wordVal_hiBaseU env m hm z0 z2 hz2
  have hmidpad_val := wordVal_midPadU env m hm rmid
  have hsum_lt : wordVal env (hiBaseU m hm z0 z2) +
      wordVal env (midPadU m hm rmid) < 2 ^ (3 * m - 2) := by
    rw [hbase_val, hmidpad_val, hmid_eq]; exact hout
  soundJudge.bind (OptOrderWindow7BTrunc.addWordTrunc_sound env _ _ hsum_lt) fun rhi hhi =>
  soundJudge.pure _ (combineTightU_arith env m hm z0 z2 mid rmid rhi hz2 hmid_eq hhi)

theorem karatsubaCombineTightU_complete (env : ProverEnvironment K) (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) (mid : ℕ)
    (hz2 : wordVal env.toEnvironment z2 < 2 ^ (2 * m - 2))
    (hmid_lt : mid < 2 ^ (2 * m + 1))
    (hmod : wordVal env.toEnvironment z1 =
      (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 + mid) % 2 ^ (2 * m + 1))
    (hout : wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
      2 ^ m * wordVal env.toEnvironment z2 + mid < 2 ^ (3 * m - 2)) :
    completeJudge env (karatsubaCombineTightU m hm z0 z2 z1) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment z0 + 2 ^ m * mid +
          2 ^ (2 * m) * wordVal env.toEnvironment z2) :=
  completeJudge.bind (rippleAddCin_complete env z0 z2 0) fun r02 hr02 =>
  completeJudge.bind (subWordTrunc_mod_complete env z1 (r02.1.push r02.2))
    fun rmid hmid_sub =>
  have hmid_eq : wordVal env.toEnvironment rmid = mid := by
    have hz02_val : wordVal env.toEnvironment (r02.1.push r02.2) =
        wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 := by
      simp only [Expression.eval, ZMod.val_zero, add_zero] at hr02
      rw [wordVal_push]; exact hr02.symm
    rw [hmid_sub, hz02_val]
    exact combine_mid_eq m (wordVal env.toEnvironment z0) (wordVal env.toEnvironment z2)
      (wordVal env.toEnvironment z1) mid hmid_lt
      (by have := wordVal_lt env.toEnvironment z0; have := wordVal_lt env.toEnvironment z2; omega) hmod
  have hbase_val := wordVal_hiBaseU env.toEnvironment m hm z0 z2 hz2
  have hmidpad_val := wordVal_midPadU env.toEnvironment m hm rmid
  have hsum_lt : wordVal env.toEnvironment (hiBaseU m hm z0 z2) +
      wordVal env.toEnvironment (midPadU m hm rmid) < 2 ^ (3 * m - 2) := by
    rw [hbase_val, hmidpad_val, hmid_eq]; exact hout
  completeJudge.bind (OptOrderWindow7BTrunc.addWordTrunc_complete env _ _ hsum_lt) fun rhi hhi =>
  completeJudge.pure _ (combineTightU_arith env.toEnvironment m hm z0 z2 mid rmid rhi hz2 hmid_eq hhi)

/-! ## Primed tight recombination -/

def hiBaseP (m : ℕ) (hm : 8 ≤ m) (z0 z2 : Word (2 * m)) : Word (3 * m - 7) :=
  (GF2ConstMulQ.sliceWord z0 m m (by omega) ++
    GF2ConstMulQ.sliceWord z2 0 (2 * m - 7) (by omega)).cast (by omega)

theorem wordVal_hiBaseP (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (hz2 : wordVal env z2 < 2 ^ (2 * m - 7)) :
    wordVal env (hiBaseP m hm z0 z2) =
      wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
        2 ^ m * wordVal env z2 := by
  unfold hiBaseP
  rw [wordVal_cast, wordVal_append,
    sliceC_zero_eq_of_lt env z2 (by omega) hz2]

def midPadP (m : ℕ) (hm : 8 ≤ m) (mid : Word (2 * m - 1)) : Word (3 * m - 7) :=
  (zextWord mid (m - 6)).cast (by omega)

theorem wordVal_midPadP (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (mid : Word (2 * m - 1)) :
    wordVal env (midPadP m hm mid) = wordVal env mid := by
  unfold midPadP
  rw [wordVal_cast, wordVal_zextWord]

def outP (m : ℕ) (hm : 8 ≤ m) (z0_lo : Word m) (out_hi : Word (3 * m - 7)) :
    Word (4 * m) :=
  (z0_lo ++ ((out_hi ++ zeroWord 7).cast (by omega) : Word (3 * m))).cast (by omega)

theorem wordVal_outP (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (z0_lo : Word m) (out_hi : Word (3 * m - 7)) :
    wordVal env (outP m hm z0_lo out_hi) =
      wordVal env z0_lo + 2 ^ m * wordVal env out_hi := by
  unfold outP
  rw [wordVal_cast, wordVal_append, wordVal_cast, wordVal_append,
    wordVal_zeroWord, Nat.mul_zero, Nat.add_zero]

/-- Tight primed recombination.  Cost `7*m - 12`. -/
def karatsubaCombineTightP (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m - 1)) : Circuit K (Word (4 * m)) := do
  let z02_low ← OptOrderWindow7BTrunc.addWordTrunc
    (GF2ConstMulQ.sliceWord z0 0 (2 * m - 1) (by omega))
    (GF2ConstMulQ.sliceWord z2 0 (2 * m - 1) (by omega))
  let mid ← OptOrderWindow7BTrunc.subWordTrunc z1 z02_low
  let z0_lo := GF2ConstMulQ.sliceWord z0 0 m (by omega)
  let out_hi ← OptOrderWindow7BTrunc.addWordTrunc (hiBaseP m hm z0 z2) (midPadP m hm mid)
  pure (outP m hm z0_lo out_hi)

theorem karatsubaCombineTightP_cost (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m - 1)) :
    CostIs (karatsubaCombineTightP m hm z0 z2 z1) ⟨7 * m - 12, 7 * m - 12⟩ :=
  costIs_eq
    (CostIs.bind (OptOrderWindow7BTrunc.addWordTrunc_cost _ _) fun _ =>
     CostIs.bind (OptOrderWindow7BTrunc.subWordTrunc_cost z1 _) fun _ =>
     CostIs.bind (OptOrderWindow7BTrunc.addWordTrunc_cost _ _) fun _ =>
     CostIs.pure _)
    (by simp [count_add_zero, count_add_mk]; omega)

theorem karatsubaCombineTightP_elab (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m - 1)) :
    ElabSpec (karatsubaCombineTightP m hm z0 z2 z1) (7 * m - 12) :=
  ElabSpec.eq
    (ElabSpec.bind (OptOrderWindow7BTrunc.addWordTrunc_elab _ _) fun _ =>
     ElabSpec.bind (OptOrderWindow7BTrunc.subWordTrunc_elab z1 _) fun _ =>
     ElabSpec.bind (OptOrderWindow7BTrunc.addWordTrunc_elab _ _) fun _ =>
     ElabSpec.pure _)
    (by omega)

theorem karatsubaCombineTightP_checked {aff : Prop} (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m - 1))
    (h0 : aff → GF2Core.AffineW z0) (h2 : aff → GF2Core.AffineW z2)
    (h1 : aff → GF2Core.AffineW z1) :
    Checked aff (karatsubaCombineTightP m hm z0 z2 z1) GF2Core.AffineW :=
  Checked.bind (OptOrderWindow7BTrunc.addWordTrunc_checked
    (GF2ConstMulQ.sliceWord z0 0 (2 * m - 1) (by omega))
    (GF2ConstMulQ.sliceWord z2 0 (2 * m - 1) (by omega))
    (fun h => affine_sliceWord (h0 h) 0 (2 * m - 1) (by omega))
    (fun h => affine_sliceWord (h2 h) 0 (2 * m - 1) (by omega))) fun z02 hz02 =>
  Checked.bind (OptOrderWindow7BTrunc.subWordTrunc_checked z1 z02 h1 hz02) fun rmid hmid =>
  Checked.bind (OptOrderWindow7BTrunc.addWordTrunc_checked
    (hiBaseP m hm z0 z2) (midPadP m hm rmid)
    (fun h => by
      unfold hiBaseP
      exact affine_cast
        (affine_append
          (affine_sliceWord (h0 h) m m (by omega))
          (affine_sliceWord (h2 h) 0 (2 * m - 7) (by omega)))
        (by omega))
    (fun h => by
      unfold midPadP
      exact affine_cast (affine_zextWord (hmid h) (m - 6)) (by omega))) fun rhi hhi =>
  Checked.pure _ fun h => by
    unfold outP
    exact affine_cast
      (affine_append
        (affine_sliceWord (h0 h) 0 m (by omega))
        (affine_cast
          (affine_append (hhi h) (affine_zeroWord 7))
          (by omega)))
      (by omega)

theorem karatsubaCombineTightP_safe {r : ℕ} (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m - 1))
    (h0 : ReadsW r z0) (h2 : ReadsW r z2) (h1 : ReadsW r z1) :
    Safe r (karatsubaCombineTightP m hm z0 z2 z1) (fun r' out => ReadsW r' out) :=
  Safe.bind (OptOrderWindow7BTrunc.addWordTrunc_safe
    (GF2ConstMulQ.sliceWord z0 0 (2 * m - 1) (by omega))
    (GF2ConstMulQ.sliceWord z2 0 (2 * m - 1) (by omega))
    (reads_sliceWord (fun i hi => h0 i hi) 0 (2 * m - 1) (by omega))
    (reads_sliceWord (fun i hi => h2 i hi) 0 (2 * m - 1) (by omega))) fun r1 hr1 z02 hz02 =>
  Safe.bind (OptOrderWindow7BTrunc.subWordTrunc_safe z1 z02
    (fun i hi => (h1 i hi).mono hr1) hz02) fun r2 hr2 rmid hmid =>
  Safe.bind (OptOrderWindow7BTrunc.addWordTrunc_safe
    (hiBaseP m hm z0 z2) (midPadP m hm rmid)
    (by
      unfold hiBaseP
      exact reads_cast
        (reads_append
          (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hr1 hr2)) m m (by omega))
          (reads_sliceWord (fun i hi => (h2 i hi).mono (le_trans hr1 hr2)) 0 (2 * m - 7) (by omega)))
        (by omega))
    (by
      unfold midPadP
      exact reads_cast (reads_zextWord hmid (m - 6)) (by omega))) fun r3 hr3 rhi hhi =>
  Safe.pure _ fun r' hr' => by
    unfold outP
    exact reads_cast
      (reads_append
        (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hr1 (le_trans hr2 (le_trans hr3 hr')))) 0 m (by omega))
        (reads_cast
          (reads_append (hhi.mono hr') (reads_zeroWord r' 7))
          (by omega)))
      (by omega)

private theorem combineTightP_arith (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (mid : ℕ) (rmid : Word (2 * m - 1))
    (rhi : Word (3 * m - 7)) (hz2 : wordVal env z2 < 2 ^ (2 * m - 7))
    (hmid_eq : wordVal env rmid = mid)
    (hhi : wordVal env rhi = wordVal env (hiBaseP m hm z0 z2) +
      wordVal env (midPadP m hm rmid)) :
    wordVal env (outP m hm (GF2ConstMulQ.sliceWord z0 0 m (by omega)) rhi) =
      wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2 := by
  have hz0_split : wordVal env z0 =
      wordVal env (GF2ConstMulQ.sliceWord z0 0 m (by omega)) +
        2 ^ m * wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) := by
    have hsp := wordVal_slice_split env z0 0 m m (by omega)
    have hfull : wordVal env (GF2ConstMulQ.sliceWord z0 0 (m + m) (by omega)) =
        wordVal env z0 := by
      have heq : m + m = 2 * m := by omega
      calc wordVal env (GF2ConstMulQ.sliceWord z0 0 (m + m) (by omega))
          = wordVal env ((GF2ConstMulQ.sliceWord z0 0 (m + m) (by omega)).cast heq) :=
            (wordVal_cast env _ heq).symm
        _ = wordVal env z0 := by
            apply wordVal_ext; intro i hi; simp [GF2ConstMulQ.sliceWord]
    simpa [hfull] using hsp
  rw [wordVal_outP, hhi, wordVal_hiBaseP env m hm z0 z2 hz2,
    wordVal_midPadP env m hm rmid, hmid_eq, hz0_split]
  have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
  rw [hpow2]; ring

theorem karatsubaCombineTightP_sound (env : Environment K) (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m - 1)) (mid : ℕ)
    (hz2 : wordVal env z2 < 2 ^ (2 * m - 7))
    (hmid_lt : mid < 2 ^ (2 * m - 1))
    (hmod : wordVal env z1 =
      (wordVal env z0 + wordVal env z2 + mid) % 2 ^ (2 * m - 1))
    (hout : wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
      2 ^ m * wordVal env z2 + mid < 2 ^ (3 * m - 7)) :
    soundJudge env (karatsubaCombineTightP m hm z0 z2 z1) (fun out =>
      wordVal env out = wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2) :=
  soundJudge.bind (addWordTrunc_mod_sound env _ _) fun z02 hz02raw =>
  have hz02 : wordVal env z02 =
      (wordVal env z0 + wordVal env z2) % 2 ^ (2 * m - 1) := by
    rw [hz02raw]
    have h1 : wordVal env (GF2ConstMulQ.sliceWord z0 0 (2 * m - 1) (by omega)) ≡
        wordVal env z0 [MOD 2 ^ (2 * m - 1)] := sliceC_mod env z0 (by omega)
    have h2 : wordVal env (GF2ConstMulQ.sliceWord z2 0 (2 * m - 1) (by omega)) ≡
        wordVal env z2 [MOD 2 ^ (2 * m - 1)] := sliceC_mod env z2 (by omega)
    exact h1.add h2
  soundJudge.bind (subWordTrunc_mod_sound env z1 z02) fun rmid hmid_sub =>
  have hmid_eq : wordVal env rmid = mid := by
    rw [hmid_sub]
    exact mid_eq_mod (2 ^ (2 * m - 1)) (wordVal env z0) (wordVal env z2)
      (wordVal env z1) (wordVal env z02) mid (Nat.two_pow_pos _) hmid_lt hz02 hmod
  have hbase_val := wordVal_hiBaseP env m hm z0 z2 hz2
  have hmidpad_val := wordVal_midPadP env m hm rmid
  have hsum_lt : wordVal env (hiBaseP m hm z0 z2) +
      wordVal env (midPadP m hm rmid) < 2 ^ (3 * m - 7) := by
    rw [hbase_val, hmidpad_val, hmid_eq]; exact hout
  soundJudge.bind (OptOrderWindow7BTrunc.addWordTrunc_sound env _ _ hsum_lt) fun rhi hhi =>
  soundJudge.pure _ (combineTightP_arith env m hm z0 z2 mid rmid rhi hz2 hmid_eq hhi)

theorem karatsubaCombineTightP_complete (env : ProverEnvironment K) (m : ℕ) (hm : 8 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m - 1)) (mid : ℕ)
    (hz2 : wordVal env.toEnvironment z2 < 2 ^ (2 * m - 7))
    (hmid_lt : mid < 2 ^ (2 * m - 1))
    (hmod : wordVal env.toEnvironment z1 =
      (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 + mid) %
        2 ^ (2 * m - 1))
    (hout : wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
      2 ^ m * wordVal env.toEnvironment z2 + mid < 2 ^ (3 * m - 7)) :
    completeJudge env (karatsubaCombineTightP m hm z0 z2 z1) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment z0 + 2 ^ m * mid +
          2 ^ (2 * m) * wordVal env.toEnvironment z2) :=
  completeJudge.bind (addWordTrunc_mod_complete env _ _) fun z02 hz02raw =>
  have hz02 : wordVal env.toEnvironment z02 =
      (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2) % 2 ^ (2 * m - 1) := by
    rw [hz02raw]
    have h1 : wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z0 0 (2 * m - 1) (by omega)) ≡
        wordVal env.toEnvironment z0 [MOD 2 ^ (2 * m - 1)] := sliceC_mod env.toEnvironment z0 (by omega)
    have h2 : wordVal env.toEnvironment (GF2ConstMulQ.sliceWord z2 0 (2 * m - 1) (by omega)) ≡
        wordVal env.toEnvironment z2 [MOD 2 ^ (2 * m - 1)] := sliceC_mod env.toEnvironment z2 (by omega)
    exact h1.add h2
  completeJudge.bind (subWordTrunc_mod_complete env z1 z02) fun rmid hmid_sub =>
  have hmid_eq : wordVal env.toEnvironment rmid = mid := by
    rw [hmid_sub]
    exact mid_eq_mod (2 ^ (2 * m - 1)) (wordVal env.toEnvironment z0) (wordVal env.toEnvironment z2)
      (wordVal env.toEnvironment z1) (wordVal env.toEnvironment z02) mid
      (Nat.two_pow_pos _) hmid_lt hz02 hmod
  have hbase_val := wordVal_hiBaseP env.toEnvironment m hm z0 z2 hz2
  have hmidpad_val := wordVal_midPadP env.toEnvironment m hm rmid
  have hsum_lt : wordVal env.toEnvironment (hiBaseP m hm z0 z2) +
      wordVal env.toEnvironment (midPadP m hm rmid) < 2 ^ (3 * m - 7) := by
    rw [hbase_val, hmidpad_val, hmid_eq]; exact hout
  completeJudge.bind (OptOrderWindow7BTrunc.addWordTrunc_complete env _ _ hsum_lt) fun rhi hhi =>
  completeJudge.pure _ (combineTightP_arith env.toEnvironment m hm z0 z2 mid rmid rhi hz2 hmid_eq hhi)

end OptKaratsuba8
