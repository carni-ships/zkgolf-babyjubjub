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
# Top-truncated Karatsuba recombination

`karatsubaCombineTrunc m hm z0 z2 z1` computes the low `4m-1` bits of
`z0 + 2^m * mid + 2^(2m) * z2`, where `z1 = (z0 + z2 + mid) mod 2^(2m+1)` and
`mid < 2^(2m+1)`.  It narrows the final high adder to width `3m-1`, dropping
the unused top output bit and saving one gate over `karatsubaCombine`:
cost `7m-2` instead of `7m-1`.  Soundness and completeness are unconditional
modular statements.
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

private theorem sliceC_eq_mod (env : Environment K) {N w : ℕ} (a : Word N) (hw : w ≤ N) :
    wordVal env (GF2ConstMulQ.sliceWord a 0 w (by omega)) = wordVal env a % 2 ^ w := by
  rw [sliceWord_C_eq_R a 0 (by omega)]
  have hm : wordVal env (GF2RnsOps.sliceWord 0 w a) ≡ wordVal env a [MOD 2 ^ w] := by
    exact_mod_cast wordVal_sliceWord_zero env w a hw
  have hm2 : wordVal env (GF2RnsOps.sliceWord 0 w a) ≡ wordVal env a % 2 ^ w [MOD 2 ^ w] :=
    hm.trans (Nat.mod_modEq (wordVal env a) (2 ^ w)).symm
  exact Nat.ModEq.eq_of_lt_of_lt hm2 (wordVal_lt env _) (Nat.mod_lt _ (Nat.two_pow_pos w))

private theorem z0_split (env : Environment K) (m : ℕ) (z0 : Word (2 * m)) :
    wordVal env z0 =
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

private def hiBaseT (m : ℕ) (hm : 2 ≤ m) (z0 z2 : Word (2 * m)) : Word (3 * m - 1) :=
  (GF2ConstMulQ.sliceWord z0 m m (by omega) ++
    GF2ConstMulQ.sliceWord z2 0 (2 * m - 1) (by omega)).cast (by omega)

private def midPadT (m : ℕ) (hm : 2 ≤ m) (mid : Word (2 * m + 1)) : Word (3 * m - 1) :=
  (zextWord mid (m - 2)).cast (by omega)

private def outT (m : ℕ) (hm : 2 ≤ m) (z0_lo : Word m) (out_hi : Word (3 * m - 1)) :
    Word (4 * m - 1) :=
  (z0_lo ++ out_hi).cast (by omega)

private theorem wordVal_hiBaseT (env : Environment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) :
    wordVal env (hiBaseT m hm z0 z2) =
      wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega)) +
        2 ^ m * (wordVal env z2 % 2 ^ (2 * m - 1)) := by
  unfold hiBaseT
  rw [wordVal_cast, wordVal_append, sliceC_eq_mod env z2 (by omega)]

private theorem wordVal_midPadT (env : Environment K) (m : ℕ) (hm : 2 ≤ m)
    (mid : Word (2 * m + 1)) :
    wordVal env (midPadT m hm mid) = wordVal env mid := by
  unfold midPadT
  rw [wordVal_cast, wordVal_zextWord]

private theorem wordVal_outT (env : Environment K) (m : ℕ) (hm : 2 ≤ m)
    (z0_lo : Word m) (out_hi : Word (3 * m - 1)) :
    wordVal env (outT m hm z0_lo out_hi) =
      wordVal env z0_lo + 2 ^ m * wordVal env out_hi := by
  unfold outT
  rw [wordVal_cast, wordVal_append]

/-- Top-truncated recombination.  Cost `7*m - 2`. -/
def karatsubaCombineTrunc (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) : Circuit K (Word (4 * m - 1)) := do
  let (z02_lo, c02) ← rippleAddCin z0 z2 0
  let z02 : Word (2 * m + 1) := z02_lo.push c02
  let mid ← OptOrderWindow7BTrunc.subWordTrunc z1 z02
  let z0_lo := GF2ConstMulQ.sliceWord z0 0 m (by omega)
  let out_hi ← OptOrderWindow7BTrunc.addWordTrunc
    (hiBaseT m hm z0 z2) (midPadT m hm mid)
  pure (outT m hm z0_lo out_hi)

theorem karatsubaCombineTrunc_cost (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) :
    CostIs (karatsubaCombineTrunc m hm z0 z2 z1) ⟨7 * m - 2, 7 * m - 2⟩ :=
  costIs_eq
    (CostIs.bind (rippleAddCin_cost z0 z2 0) fun r02 =>
     CostIs.bind (OptOrderWindow7BTrunc.subWordTrunc_cost z1 (r02.1.push r02.2)) fun _ =>
     CostIs.bind (OptOrderWindow7BTrunc.addWordTrunc_cost _ _) fun _ =>
     CostIs.pure _)
    (by simp [count_add_zero, count_add_mk]; omega)

theorem karatsubaCombineTrunc_elab (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) :
    ElabSpec (karatsubaCombineTrunc m hm z0 z2 z1) (7 * m - 2) :=
  ElabSpec.eq
    (ElabSpec.bind (rippleAddCin_elab z0 z2 0) fun _ =>
     ElabSpec.bind (OptOrderWindow7BTrunc.subWordTrunc_elab z1 _) fun _ =>
     ElabSpec.bind (OptOrderWindow7BTrunc.addWordTrunc_elab _ _) fun _ =>
     ElabSpec.pure _)
    (by omega)

theorem karatsubaCombineTrunc_checked {aff : Prop} (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1))
    (h0 : aff → GF2Core.AffineW z0) (h2 : aff → GF2Core.AffineW z2)
    (h1 : aff → GF2Core.AffineW z1) :
    Checked aff (karatsubaCombineTrunc m hm z0 z2 z1) GF2Core.AffineW :=
  Checked.bind (rippleAddCin_checked z0 z2 0 h0 h2 (fun _ => affine_const 0)) fun r02 hr02 =>
  Checked.bind (OptOrderWindow7BTrunc.subWordTrunc_checked z1 (r02.1.push r02.2) h1
    (fun h => affine_push (hr02 h).1 (hr02 h).2)) fun rmid hmid =>
  Checked.bind (OptOrderWindow7BTrunc.addWordTrunc_checked
    (hiBaseT m hm z0 z2) (midPadT m hm rmid)
    (fun h => by
      unfold hiBaseT
      exact affine_cast
        (affine_append
          (affine_sliceWord (h0 h) m m (by omega))
          (affine_sliceWord (h2 h) 0 (2 * m - 1) (by omega)))
        (by omega))
    (fun h => by
      unfold midPadT
      exact affine_cast (affine_zextWord (hmid h) (m - 2)) (by omega))) fun rhi hhi =>
  Checked.pure _ fun h => by
    unfold outT
    exact affine_cast
      (affine_append (affine_sliceWord (h0 h) 0 m (by omega)) (hhi h))
      (by omega)

theorem karatsubaCombineTrunc_safe {r : ℕ} (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1))
    (h0 : ReadsW r z0) (h2 : ReadsW r z2) (h1 : ReadsW r z1) :
    Safe r (karatsubaCombineTrunc m hm z0 z2 z1) (fun r' out => ReadsW r' out) :=
  Safe.bind (rippleAddCin_safe z0 z2 0 h0 h2 (Reads.const r 0)) fun r1 hr1 r02 hr02 =>
  Safe.bind (OptOrderWindow7BTrunc.subWordTrunc_safe z1 (r02.1.push r02.2)
    (fun i hi => (h1 i hi).mono hr1)
    (reads_push hr02.1 hr02.2)) fun r2 hr2 rmid hmid =>
  Safe.bind (OptOrderWindow7BTrunc.addWordTrunc_safe
    (hiBaseT m hm z0 z2) (midPadT m hm rmid)
    (by
      unfold hiBaseT
      exact reads_cast
        (reads_append
          (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hr1 hr2)) m m (by omega))
          (reads_sliceWord (fun i hi => (h2 i hi).mono (le_trans hr1 hr2)) 0 (2 * m - 1) (by omega)))
        (by omega))
    (by
      unfold midPadT
      exact reads_cast (reads_zextWord hmid (m - 2)) (by omega))) fun r3 hr3 rhi hhi =>
  Safe.pure _ fun r' hr' => by
    unfold outT
    exact reads_cast
      (reads_append
        (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hr1 (le_trans hr2 (le_trans hr3 hr')))) 0 m (by omega))
        (hhi.mono hr'))
      (by omega)

private theorem combineTrunc_arith (env : Environment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (mid : ℕ) (rmid : Word (2 * m + 1))
    (rhi : Word (3 * m - 1))
    (hmid_eq : wordVal env rmid = mid)
    (hhi : wordVal env rhi = (wordVal env (hiBaseT m hm z0 z2) +
      wordVal env (midPadT m hm rmid)) % 2 ^ (3 * m - 1)) :
    wordVal env (outT m hm (GF2ConstMulQ.sliceWord z0 0 m (by omega)) rhi) =
      (wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2) % 2 ^ (4 * m - 1) := by
  let P := 2 ^ m
  let W := 2 ^ (3 * m - 1)
  let Q := 2 ^ (4 * m - 1)
  let Mlow := 2 ^ (2 * m - 1)
  let z0lo := wordVal env (GF2ConstMulQ.sliceWord z0 0 m (by omega))
  let z0hi := wordVal env (GF2ConstMulQ.sliceWord z0 m m (by omega))
  let Z2 := wordVal env z2
  have hz0s := z0_split env m z0
  have hhi' : wordVal env rhi = (z0hi + P * (Z2 % Mlow) + mid) % W := by
    rw [hhi, wordVal_hiBaseT env m hm z0 z2, wordVal_midPadT env m hm rmid, hmid_eq]
  have hout : wordVal env (outT m hm (GF2ConstMulQ.sliceWord z0 0 m (by omega)) rhi) =
      z0lo + P * ((z0hi + P * (Z2 % Mlow) + mid) % W) := by
    rw [wordVal_outT env m hm, hhi']
  let U := z0hi + P * (Z2 % Mlow) + mid
  let T := z0hi + P * Z2 + mid
  have hPML : P * Mlow = W := by
    dsimp only [P, Mlow, W]; rw [← pow_add]; congr 1; omega
  have hZ2 : P * Z2 = P * (Z2 % Mlow) + W * (Z2 / Mlow) := by
    have hdiv := Nat.div_add_mod Z2 Mlow
    calc P * Z2 = P * (Mlow * (Z2 / Mlow) + Z2 % Mlow) := by rw [hdiv]
      _ = P * (Z2 % Mlow) + (P * Mlow) * (Z2 / Mlow) := by ring
      _ = P * (Z2 % Mlow) + W * (Z2 / Mlow) := by rw [hPML]
  have hTU : T = U + W * (Z2 / Mlow) := by
    dsimp only [T, U]; rw [hZ2]; ring
  have hmod_eq : U % W = T % W := by
    rw [hTU, Nat.add_mul_mod_self_left]
  have hout' : wordVal env (outT m hm (GF2ConstMulQ.sliceWord z0 0 m (by omega)) rhi) =
      z0lo + P * (T % W) := by
    rw [hout, hmod_eq]
  have hPWT : P * W = Q := by
    dsimp only [P, W, Q]; rw [← pow_add]; congr 1; omega
  have hlt : z0lo + P * (T % W) < Q := by
    have hz0l : z0lo < P := wordVal_lt env _
    have hWpos : 0 < W := Nat.two_pow_pos (3 * m - 1)
    have hmodlt : T % W < W := Nat.mod_lt T hWpos
    have hmul : P * (T % W) ≤ P * (W - 1) :=
      Nat.mul_le_mul_left P (by omega)
    have h1 : z0lo + P * (T % W) < P + P * (W - 1) :=
      Nat.add_lt_add_of_lt_of_le hz0l hmul
    have hle : P ≤ Q := by
      rw [← hPWT]; exact Nat.le_mul_of_pos_right P hWpos
    have h2 : P + P * (W - 1) = Q := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, hPWT]
      exact Nat.add_sub_of_le hle
    exact h2 ▸ h1
  have hEq : z0lo + P * T =
      (z0lo + P * (T % W)) + Q * (T / W) := by
    have hT_eq : T = W * (T / W) + T % W := (Nat.div_add_mod T W).symm
    have hPT : P * T = P * (W * (T / W)) + P * (T % W) := by
      calc P * T = P * (W * (T / W) + T % W) := by nth_rw 1 [hT_eq]
        _ = P * (W * (T / W)) + P * (T % W) := by rw [Nat.mul_add]
    have hPT2 : P * (W * (T / W)) = Q * (T / W) := by
      rw [← Nat.mul_assoc, hPWT]
    rw [hPT, hPT2]
    ring
  have houtQ : z0lo + P * (T % W) = (z0lo + P * T) % Q := by
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hR : wordVal env z0 + P * mid + 2 ^ (2 * m) * Z2 = z0lo + P * T := by
    have hP2 : 2 ^ (2 * m) = P * P := by
      dsimp only [P]; rw [← pow_add]; congr 1; omega
    dsimp only [T]
    rw [hz0s, hP2]
    ring
  rw [hout', houtQ, ← hR]

theorem karatsubaCombineTrunc_sound (env : Environment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) (mid : ℕ)
    (hmid_lt : mid < 2 ^ (2 * m + 1))
    (hmod : wordVal env z1 =
      (wordVal env z0 + wordVal env z2 + mid) % 2 ^ (2 * m + 1)) :
    soundJudge env (karatsubaCombineTrunc m hm z0 z2 z1) (fun out =>
      wordVal env out =
        (wordVal env z0 + 2 ^ m * mid + 2 ^ (2 * m) * wordVal env z2) % 2 ^ (4 * m - 1)) :=
  soundJudge.bind (rippleAddCin_sound env z0 z2 0) fun r02 hr02 =>
  soundJudge.bind (subWordTrunc_mod_sound env z1 (r02.1.push r02.2)) fun rmid hmid_sub =>
  have hz02_val : wordVal env (r02.1.push r02.2) = wordVal env z0 + wordVal env z2 := by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr02
    rw [wordVal_push]; exact hr02.symm
  have hmid_eq : wordVal env rmid = mid := by
    rw [hmid_sub, hz02_val]
    exact combine_mid_eq m (wordVal env z0) (wordVal env z2) (wordVal env z1) mid hmid_lt
      (by have := wordVal_lt env z0; have := wordVal_lt env z2; omega) hmod
  have hhi_eq := wordVal_hiBaseT env m hm z0 z2
  have hmidpad_val := wordVal_midPadT env m hm rmid
  soundJudge.bind (addWordTrunc_mod_sound env (hiBaseT m hm z0 z2) (midPadT m hm rmid))
    fun rhi hhi =>
  soundJudge.pure _ (combineTrunc_arith env m hm z0 z2 mid rmid rhi hmid_eq hhi)

theorem karatsubaCombineTrunc_complete (env : ProverEnvironment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 1)) (mid : ℕ)
    (hmid_lt : mid < 2 ^ (2 * m + 1))
    (hmod : wordVal env.toEnvironment z1 =
      (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 + mid) %
        2 ^ (2 * m + 1)) :
    completeJudge env (karatsubaCombineTrunc m hm z0 z2 z1) (fun out =>
      wordVal env.toEnvironment out =
        (wordVal env.toEnvironment z0 + 2 ^ m * mid +
          2 ^ (2 * m) * wordVal env.toEnvironment z2) % 2 ^ (4 * m - 1)) :=
  completeJudge.bind (rippleAddCin_complete env z0 z2 0) fun r02 hr02 =>
  completeJudge.bind (subWordTrunc_mod_complete env z1 (r02.1.push r02.2)) fun rmid hmid_sub =>
  have hz02_val : wordVal env.toEnvironment (r02.1.push r02.2) =
      wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 := by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hr02
    rw [wordVal_push]; exact hr02.symm
  have hmid_eq : wordVal env.toEnvironment rmid = mid := by
    rw [hmid_sub, hz02_val]
    exact combine_mid_eq m (wordVal env.toEnvironment z0) (wordVal env.toEnvironment z2)
      (wordVal env.toEnvironment z1) mid hmid_lt
      (by have := wordVal_lt env.toEnvironment z0; have := wordVal_lt env.toEnvironment z2; omega) hmod
  have hmidpad_val := wordVal_midPadT env.toEnvironment m hm rmid
  completeJudge.bind (addWordTrunc_mod_complete env (hiBaseT m hm z0 z2) (midPadT m hm rmid))
    fun rhi hhi =>
  completeJudge.pure _ (combineTrunc_arith env.toEnvironment m hm z0 z2 mid rmid rhi hmid_eq hhi)

end OptKaratsuba8
