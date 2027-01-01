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
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.TangentSelectiveAssert

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

/-! ## Zero-cost slope-scaled doubling with a visible zero low bit -/

private def rotPairsShift : {ws : List ℕ} → PairVec ws → PairVec ws
  | [], .nil => .nil
  | _ :: _, .cons m f r => .cons (rotl1 m) f (rotPairsShift r)

private theorem scale_m_shift : ∀ w ∈ pairWs,
    (1 : ℤ) ≡ slopeD [ZMOD (modVal .mers w : ℤ)] := by decide

private theorem scale_f_shift : ∀ w ∈ pairWs ++ fermWs,
    (1 : ℤ) ≡ (slopeD : ℤ) * 2 [ZMOD (modVal .ferm w : ℤ)] := by decide

private theorem rotPairsShift_represents (env : Environment K) (v : ℤ) :
    ∀ {ws : List ℕ} {a : PairVec ws}, (∀ w ∈ ws, w ∈ pairWs) →
      PairRepresents env a v →
      PairRepresents env (rotPairsShift a) ((slopeD : ℤ) * (2 * v))
  | [], .nil, _, _ => trivial
  | w :: ws, .cons m f r, hsub, ha => by
    have hw : w ∈ pairWs := hsub w (List.mem_cons_self ..)
    have hrot := wordVal_carryShift_mod .mers env (pairWs_pos w hw) m
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hrot
    refine ⟨(hrot.trans (ha.1.mul_left 2)).trans ?_,
      ha.2.1.trans ?_, rotPairsShift_represents env v
        (fun u hu => hsub u (List.mem_cons_of_mem w hu)) ha.2.2⟩
    · simpa only [one_mul] using (scale_m_shift w hw).mul_right (2*v)
    · simpa only [one_mul, mul_assoc] using
        (scale_f_shift w (List.mem_append_left _ hw)).mul_right v

private theorem keep_ferm_represents (env : Environment K) (v : ℤ) :
    ∀ {ws : List ℕ} {a : FermVec ws}, (∀ w ∈ ws, w ∈ fermWs) →
      FermRepresents env a v →
      FermRepresents env a ((slopeD : ℤ) * (2 * v))
  | [], .nil, _, _ => trivial
  | w :: ws, .cons f r, hsub, ha => by
    have hw : w ∈ fermWs := hsub w (List.mem_cons_self ..)
    refine ⟨ha.1.trans ?_, keep_ferm_represents env v
      (fun u hu => hsub u (List.mem_cons_of_mem w hu)) ha.2⟩
    simpa only [one_mul, mul_assoc] using
      (scale_f_shift w (List.mem_append_right _ hw)).mul_right v

private theorem thinDoubleShift_p2 (env : Environment K) {a : RnsVal} {v : ℤ}
    (ha : RnsRepresents env a v) :
    (wordVal env (shl1Trunc a.p2) : ℤ) ≡ (slopeD : ℤ) * (2*v) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  have hsh := wordVal_carryShift_mod .pow2 env pow2W_pos a.p2
  simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hsh
  refine (hsh.trans (ha.1.mul_left 2)).trans ?_
  have hd : (1 : ℤ) ≡ slopeD [ZMOD (modVal .pow2 pow2W : ℤ)] := by decide
  simpa only [one_mul] using hd.mul_right (2*v)

def thinDoubleShift (a : RnsVal) : Circuit K RnsVal :=
  pure ⟨shl1Trunc a.p2, rotPairsShift a.pairs, a.ferms⟩

def thinDoubleShiftCost : Count := Count.zero
def thinDoubleShiftElab : ℕ := 0

theorem thinDoubleShift_cost (a : RnsVal) : CostIs (thinDoubleShift a) thinDoubleShiftCost :=
  costIs_eq (CostIs.pure _) rfl
theorem thinDoubleShift_elab (a : RnsVal) : ElabSpec (thinDoubleShift a) thinDoubleShiftElab :=
  ElabSpec.pure _

private theorem rotPairsShift_affine : ∀ {ws : List ℕ} {a : PairVec ws},
    PairAffine a → PairAffine (rotPairsShift a)
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _ _, ha => ⟨affine_rotl1 ha.1, ha.2.1, rotPairsShift_affine ha.2.2⟩

private theorem rotPairsShift_reads {n : ℕ} : ∀ {ws : List ℕ} {a : PairVec ws},
    PairReads n a → PairReads n (rotPairsShift a)
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _ _, ha => ⟨reads_rotl1 ha.1, ha.2.1, rotPairsShift_reads ha.2.2⟩

theorem thinDoubleShift_checked {aff : Prop} {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (thinDoubleShift a) RnsAffine :=
  Checked.pure _ fun h => ⟨affine_shl1Trunc (ha h).1, rotPairsShift_affine (ha h).2.1, (ha h).2.2⟩

theorem thinDoubleShift_safe {n : ℕ} {a : RnsVal} (ha : RnsReads n a) :
    Safe n (thinDoubleShift a) (fun m v => RnsReads m v) :=
  Safe.pure _ fun k hk =>
    ⟨(reads_shl1Trunc ha.1).mono hk, pairReads_mono hk (rotPairsShift_reads ha.2.1),
      fermReads_mono hk ha.2.2⟩

theorem thinDoubleShift_sound (env : Environment K) {a : RnsVal} {v : ℤ} (ha : RnsRepresents env a v) :
    soundJudge env (thinDoubleShift a) (fun r =>
      RnsRepresents env r ((slopeD : ℤ) * (2 * v)) ∧
      (r.p2[0]'(by simp [pow2W])).eval env = 0) :=
  soundJudge.pure _ ⟨⟨thinDoubleShift_p2 env ha,
    rotPairsShift_represents env v (fun _ h => h) ha.2.1,
    keep_ferm_represents env v (fun _ h => h) ha.2.2⟩,
    by simp [thinDoubleShift, shl1Trunc, Expression.eval]⟩

theorem thinDoubleShift_complete (env : ProverEnvironment K) {a : RnsVal} {v : ℤ}
    (ha : RnsRepresents env.toEnvironment a v) :
    completeJudge env (thinDoubleShift a) (fun r =>
      RnsRepresents env.toEnvironment r ((slopeD : ℤ) * (2 * v)) ∧
      (r.p2[0]).eval env.toEnvironment = 0) := by
  refine completeJudge.pure _ ⟨?_, ?_⟩
  · exact ⟨thinDoubleShift_p2 env.toEnvironment ha,
      rotPairsShift_represents env.toEnvironment v (fun _ h => h) ha.2.1,
      keep_ferm_represents env.toEnvironment v (fun _ h => h) ha.2.2⟩
  · simp [shl1Trunc, Expression.eval]

/-! ## Pow2 multiplication where one factor has a zero low bit -/

def shl1Pad {w : ℕ} (a : Word w) : Word (w+1) :=
  Vector.ofFn fun i : Fin (w+1) =>
    if h : i.val = 0 then (0 : Wire) else a[i.val - 1]'(by omega)

theorem affine_shl1Pad {w : ℕ} {a : Word w}
    (ha : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW a) :
    Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (shl1Pad a) := by
  intro i hi; simp only [shl1Pad, Vector.getElem_ofFn]
  split_ifs with h0
  · exact affine_const 0
  · exact ha (i - 1) (by omega)

theorem reads_shl1Pad {n w : ℕ} {a : Word w}
    (ha : Solution.BabyJubJubScalarMulGF2.GF2Core.ReadsW n a) :
    Solution.BabyJubJubScalarMulGF2.GF2Core.ReadsW n (shl1Pad a) := by
  intro i hi; simp only [shl1Pad, Vector.getElem_ofFn]
  split_ifs with h0
  · exact Reads.const n 0
  · exact ha (i - 1) (by omega)

theorem wordVal_shl1Pad (env : Environment K) {w : ℕ} (a : Word w) :
    wordVal env (shl1Pad a) = 2 * wordVal env a := by
  rw [wordVal_eq_sum_fin, wordVal_eq_sum_fin, Fin.sum_univ_succ]
  have h0 : ((shl1Pad a)[0]).eval env = 0 := by simp [shl1Pad, Expression.eval]
  have hval : (((shl1Pad a)[0]).eval env).val = 0 := by rw [h0]; rfl
  simp only [Fin.val_zero, pow_zero, mul_one, hval, zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hbit : (shl1Pad a)[(Fin.succ i).val] = a[i.val] := by
    simp [shl1Pad, Fin.val_succ]
  rw [hbit]
  simp only [Fin.val_succ]
  rw [pow_succ]
  ring

theorem listWordSum_map_shl1Pad (env : Environment K) {w : ℕ} (rows : List (Word w)) :
    listWordSum env (rows.map shl1Pad) = 2 * listWordSum env rows := by
  induction rows with
  | nil => simp [listWordSum]
  | cons r rs ih =>
    simp only [List.map_cons, listWordSum, wordVal_shl1Pad, ih, Nat.cast_mul, Nat.cast_ofNat]
    ring

theorem wordVal_eq_two_mul_slice {w : ℕ} (env : Environment K) (b : Word (w+1))
    (h0 : (b[0]).eval env = 0) :
    wordVal env b = 2 * wordVal env (sliceWord 1 w b) := by
  rw [wordVal_eq_sum_fin, wordVal_eq_sum_fin, Fin.sum_univ_succ]
  have hval : ((b[0]).eval env).val = 0 := by rw [h0]; rfl
  simp only [Fin.val_zero, pow_zero, mul_one, hval, zero_add]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hslice : (sliceWord 1 w b)[i.val] = b[i.val + 1] := by
    simp only [sliceWord, Vector.getElem_ofFn]
    have hlt : 1 + i.val < w + 1 := by omega
    simp [hlt, Nat.add_comm]
  rw [hslice]
  simp only [Fin.val_succ]
  rw [pow_succ]
  ring

theorem wordVal_mul_shift1_mod {w : ℕ} (env : Environment K) (a b : Word (w+1))
    (h0 : (b[0]).eval env = 0) :
    (wordVal env a : ℤ) * wordVal env b ≡
      2 * ((wordVal env (sliceWord 0 w a) : ℤ) * (wordVal env (sliceWord 1 w b) : ℤ))
      [ZMOD (2^(w+1) : ℤ)] := by
  have hb : (wordVal env b : ℤ) = 2 * (wordVal env (sliceWord 1 w b) : ℤ) := by
    exact_mod_cast wordVal_eq_two_mul_slice env b h0
  have ha := wordVal_sliceWord_zero env w a (by omega : w ≤ w+1)
  rw [Int.modEq_iff_dvd] at ha
  rcases ha with ⟨k, hk⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k * (wordVal env (sliceWord 1 w b) : ℤ)), ?_⟩
  have ha_eq : (wordVal env a : ℤ) =
      (wordVal env (sliceWord 0 w a) : ℤ) + (2:ℤ)^w * k := by linarith [hk]
  rw [hb, ha_eq, show (2:ℤ)^(w+1) = 2^w * 2 by rw [pow_succ]]
  ring

def xorMulPow2RowsShift1 {w : ℕ} (a b : Word (w+1)) : Circuit K (List (Word (w+1))) := do
  assertEqWire (b[0]) 0
  let rows ← xorMulPow2Rows (sliceWord 0 w a) (sliceWord 1 w b)
  return rows.map shl1Pad

def xorMulPow2RowsShift1Cost (w : ℕ) : Count :=
  (⟨0, 1⟩ : Count) + ⟨xorMulPow2Cost w, xorMulPow2Cost w⟩

def xorMulPow2RowsShift1Elab (w : ℕ) : ℕ := xorMulPow2Cost w

theorem xorMulPow2RowsShift1_cost {w : ℕ} (a b : Word (w+1)) :
    CostIs (xorMulPow2RowsShift1 a b) (xorMulPow2RowsShift1Cost w) := by
  unfold xorMulPow2RowsShift1 xorMulPow2RowsShift1Cost
  refine costIs_eq (CostIs.bind (assertEqWire_cost (b[0]) 0) fun _ =>
    CostIs.bind (xorMulPow2Rows_cost (sliceWord 0 w a) (sliceWord 1 w b)) fun _ =>
      CostIs.pure _) ?_
  cases xorMulPow2Cost w <;> rfl

theorem xorMulPow2RowsShift1_elab {w : ℕ} (a b : Word (w+1)) :
    ElabSpec (xorMulPow2RowsShift1 a b) (xorMulPow2RowsShift1Elab w) := by
  unfold xorMulPow2RowsShift1 xorMulPow2RowsShift1Elab
  refine ElabSpec.eq (ElabSpec.bind (assertEqWire_elab (b[0]) 0) fun _ =>
    ElabSpec.bind (xorMulPow2Rows_elab (sliceWord 0 w a) (sliceWord 1 w b)) fun _ =>
      ElabSpec.pure _) ?_
  simp

theorem xorMulPow2RowsShift1_checked {aff : Prop} {w : ℕ} (a b : Word (w+1))
    (ha : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW a)
    (hb : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW b) :
    Checked aff (xorMulPow2RowsShift1 a b)
      (fun rs => ∀ x ∈ rs, Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x) := by
  unfold xorMulPow2RowsShift1
  refine Checked.bind (assertEqWire_checked (b[0]) 0 (fun h => hb h 0 (by omega)) (fun _ => affine_const 0)) fun _ _ => ?_
  refine Checked.bind (xorMulPow2Rows_checked (sliceWord 0 w a) (sliceWord 1 w b)
    (fun h => affine_sliceWord 0 w (ha h)) (fun h => affine_sliceWord 1 w (hb h))) fun rows hrows => ?_
  refine Checked.pure _ fun h x hx => ?_
  simp only [List.mem_map] at hx
  rcases hx with ⟨r, hr, rfl⟩
  exact affine_shl1Pad ((hrows h).2 r hr)

theorem xorMulPow2RowsShift1_safe {n w : ℕ} (a b : Word (w+1))
    (ha : Solution.BabyJubJubScalarMulGF2.GF2Core.ReadsW n a)
    (hb : Solution.BabyJubJubScalarMulGF2.GF2Core.ReadsW n b) :
    Safe n (xorMulPow2RowsShift1 a b)
      (fun m rs => ∀ x ∈ rs, Solution.BabyJubJubScalarMulGF2.GF2Core.ReadsW m x) := by
  unfold xorMulPow2RowsShift1
  refine Safe.bind (assertEqWire_safe n (b[0]) 0) fun _ hm1 _ _ => ?_
  refine Safe.bind (xorMulPow2Rows_safe (sliceWord 0 w a) (sliceWord 1 w b)
    (reads_sliceWord 0 w (ha.mono hm1)) (reads_sliceWord 1 w (hb.mono hm1)))
    fun _ hm2 rows hrows => ?_
  refine Safe.pure _ fun _ hm3 x hx => ?_
  simp only [List.mem_map] at hx
  rcases hx with ⟨r, hr, rfl⟩
  exact reads_shl1Pad ((hrows.2 r hr).mono hm3)

private theorem modEq_double_pow {w : ℕ} {x y : ℤ}
    (h : x ≡ y [ZMOD (2:ℤ)^w]) : 2 * x ≡ 2 * y [ZMOD (2:ℤ)^(w+1)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [pow_succ]
  linarith

theorem xorMulPow2RowsShift1_sound (env : Environment K) {w : ℕ} (a b : Word (w+1)) :
    soundJudge env (xorMulPow2RowsShift1 a b) (fun rs =>
      (wordVal env a : ℤ) * wordVal env b ≡ listWordSum env rs [ZMOD (2^(w+1) : ℤ)]) := by
  unfold xorMulPow2RowsShift1
  refine soundJudge.bind (assertEqWire_sound env (b[0]) 0) fun _ h0 => ?_
  have h0' : (b[0]).eval env = 0 := by simpa [Expression.eval] using h0
  refine soundJudge.bind (xorMulPow2Rows_sound env (sliceWord 0 w a) (sliceWord 1 w b)) fun rows hrows => ?_
  refine soundJudge.pure _ ?_
  rcases hrows with ⟨_, hrows⟩
  have hrows' : listWordSum env rows ≡
      (wordVal env (sliceWord 0 w a) : ℤ) * wordVal env (sliceWord 1 w b) [ZMOD (2:ℤ)^w] := by
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hrows
  have hsum : listWordSum env (rows.map shl1Pad) = 2 * listWordSum env rows :=
    listWordSum_map_shl1Pad env rows
  have hrow2 : listWordSum env (rows.map shl1Pad) ≡
      2 * ((wordVal env (sliceWord 0 w a) : ℤ) * (wordVal env (sliceWord 1 w b) : ℤ))
      [ZMOD (2:ℤ)^(w+1)] := by
    rw [hsum]
    exact modEq_double_pow hrows'
  exact (wordVal_mul_shift1_mod env a b h0').trans hrow2.symm

theorem xorMulPow2RowsShift1_complete (env : ProverEnvironment K) {w : ℕ} (a b : Word (w+1))
    (h0 : (b[0]).eval env.toEnvironment = 0) :
    completeJudge env (xorMulPow2RowsShift1 a b) (fun rs =>
      (wordVal env.toEnvironment a : ℤ) * wordVal env.toEnvironment b ≡
        listWordSum env.toEnvironment rs [ZMOD (2^(w+1) : ℤ)]) := by
  unfold xorMulPow2RowsShift1
  refine completeJudge.bind (assertEqWire_complete env (b[0]) 0 h0) fun _ _ => ?_
  refine completeJudge.bind (xorMulPow2Rows_complete env (sliceWord 0 w a) (sliceWord 1 w b)) fun rows hrows => ?_
  refine completeJudge.pure _ ?_
  rcases hrows with ⟨_, hrows⟩
  have hrows' : listWordSum env.toEnvironment rows ≡
      (wordVal env.toEnvironment (sliceWord 0 w a) : ℤ) *
        wordVal env.toEnvironment (sliceWord 1 w b) [ZMOD (2:ℤ)^w] := by
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hrows
  have hsum : listWordSum env.toEnvironment (rows.map shl1Pad) =
      2 * listWordSum env.toEnvironment rows := listWordSum_map_shl1Pad env.toEnvironment rows
  have hrow2 : listWordSum env.toEnvironment (rows.map shl1Pad) ≡
      2 * ((wordVal env.toEnvironment (sliceWord 0 w a) : ℤ) *
        (wordVal env.toEnvironment (sliceWord 1 w b) : ℤ)) [ZMOD (2:ℤ)^(w+1)] := by
    rw [hsum]
    exact modEq_double_pow hrows'
  exact (wordVal_mul_shift1_mod env.toEnvironment a b h0).trans hrow2.symm



theorem xorMulPow2RowsShift1_output_len {w : ℕ} (a b : Word (w+1)) (n : ℕ) :
    ((xorMulPow2RowsShift1 a b).output n).length = 2 := by
  unfold xorMulPow2RowsShift1
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_map]
  exact xorMulPow2Rows_output_len (sliceWord 0 w a) (sliceWord 1 w b) n

/-! ### Low-bit-zero specialized pow2 multiplication (no low-bit assertion) -/

def xorMulPow2RowsShift1Zero {w : ℕ} (a b : Word (w+1)) : Circuit K (List (Word (w+1))) := do
  let rows ← xorMulPow2Rows (sliceWord 0 w a) (sliceWord 1 w b)
  return rows.map shl1Pad

def xorMulPow2RowsShift1ZeroCost (w : ℕ) : Count :=
  ⟨xorMulPow2Cost w, xorMulPow2Cost w⟩

def xorMulPow2RowsShift1ZeroElab (w : ℕ) : ℕ := xorMulPow2Cost w

theorem xorMulPow2RowsShift1Zero_cost {w : ℕ} (a b : Word (w+1)) :
    CostIs (xorMulPow2RowsShift1Zero a b) (xorMulPow2RowsShift1ZeroCost w) := by
  unfold xorMulPow2RowsShift1Zero xorMulPow2RowsShift1ZeroCost
  refine costIs_eq (CostIs.bind (xorMulPow2Rows_cost (sliceWord 0 w a) (sliceWord 1 w b)) fun _ =>
    CostIs.pure _) ?_
  cases xorMulPow2Cost w <;> rfl

theorem xorMulPow2RowsShift1Zero_elab {w : ℕ} (a b : Word (w+1)) :
    ElabSpec (xorMulPow2RowsShift1Zero a b) (xorMulPow2RowsShift1ZeroElab w) := by
  unfold xorMulPow2RowsShift1Zero xorMulPow2RowsShift1ZeroElab
  refine ElabSpec.eq (ElabSpec.bind (xorMulPow2Rows_elab (sliceWord 0 w a) (sliceWord 1 w b)) fun _ =>
    ElabSpec.pure _) ?_
  simp

theorem xorMulPow2RowsShift1Zero_checked {aff : Prop} {w : ℕ} (a b : Word (w+1))
    (ha : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW a)
    (hb : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW b) :
    Checked aff (xorMulPow2RowsShift1Zero a b)
      (fun rs => ∀ x ∈ rs, Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x) := by
  unfold xorMulPow2RowsShift1Zero
  refine Checked.bind (xorMulPow2Rows_checked (sliceWord 0 w a) (sliceWord 1 w b)
    (fun h => affine_sliceWord 0 w (ha h)) (fun h => affine_sliceWord 1 w (hb h))) fun rows hrows => ?_
  refine Checked.pure _ fun h x hx => ?_
  simp only [List.mem_map] at hx
  rcases hx with ⟨r, hr, rfl⟩
  exact affine_shl1Pad ((hrows h).2 r hr)

theorem xorMulPow2RowsShift1Zero_safe {n w : ℕ} (a b : Word (w+1))
    (ha : Solution.BabyJubJubScalarMulGF2.GF2Core.ReadsW n a)
    (hb : Solution.BabyJubJubScalarMulGF2.GF2Core.ReadsW n b) :
    Safe n (xorMulPow2RowsShift1Zero a b)
      (fun m rs => ∀ x ∈ rs, Solution.BabyJubJubScalarMulGF2.GF2Core.ReadsW m x) := by
  unfold xorMulPow2RowsShift1Zero
  refine Safe.bind (xorMulPow2Rows_safe (sliceWord 0 w a) (sliceWord 1 w b)
    (reads_sliceWord 0 w ha) (reads_sliceWord 1 w hb)) fun _ hm rows hrows => ?_
  refine Safe.pure _ fun _ hm3 x hx => ?_
  simp only [List.mem_map] at hx
  rcases hx with ⟨r, hr, rfl⟩
  exact reads_shl1Pad ((hrows.2 r hr).mono hm3)

theorem xorMulPow2RowsShift1Zero_sound (env : Environment K) {w : ℕ} (a b : Word (w+1))
    (h0 : (b[0]).eval env = 0) :
    soundJudge env (xorMulPow2RowsShift1Zero a b) (fun rs =>
      (wordVal env a : ℤ) * wordVal env b ≡ listWordSum env rs [ZMOD (2^(w+1) : ℤ)]) := by
  unfold xorMulPow2RowsShift1Zero
  refine soundJudge.bind (xorMulPow2Rows_sound env (sliceWord 0 w a) (sliceWord 1 w b)) fun rows hrows => ?_
  refine soundJudge.pure _ ?_
  rcases hrows with ⟨_, hrows⟩
  have hrows' : listWordSum env rows ≡
      (wordVal env (sliceWord 0 w a) : ℤ) * wordVal env (sliceWord 1 w b) [ZMOD (2:ℤ)^w] := by
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hrows
  have hsum : listWordSum env (rows.map shl1Pad) = 2 * listWordSum env rows :=
    listWordSum_map_shl1Pad env rows
  have hrow2 : listWordSum env (rows.map shl1Pad) ≡
      2 * ((wordVal env (sliceWord 0 w a) : ℤ) * (wordVal env (sliceWord 1 w b) : ℤ))
      [ZMOD (2:ℤ)^(w+1)] := by
    rw [hsum]
    exact modEq_double_pow hrows'
  exact (wordVal_mul_shift1_mod env a b h0).trans hrow2.symm

theorem xorMulPow2RowsShift1Zero_complete (env : ProverEnvironment K) {w : ℕ} (a b : Word (w+1))
    (h0 : (b[0]).eval env.toEnvironment = 0) :
    completeJudge env (xorMulPow2RowsShift1Zero a b) (fun rs =>
      (wordVal env.toEnvironment a : ℤ) * wordVal env.toEnvironment b ≡
        listWordSum env.toEnvironment rs [ZMOD (2^(w+1) : ℤ)]) := by
  unfold xorMulPow2RowsShift1Zero
  refine completeJudge.bind (xorMulPow2Rows_complete env (sliceWord 0 w a) (sliceWord 1 w b)) fun rows hrows => ?_
  refine completeJudge.pure _ ?_
  rcases hrows with ⟨_, hrows⟩
  have hrows' : listWordSum env.toEnvironment rows ≡
      (wordVal env.toEnvironment (sliceWord 0 w a) : ℤ) *
        wordVal env.toEnvironment (sliceWord 1 w b) [ZMOD (2:ℤ)^w] := by
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hrows
  have hsum : listWordSum env.toEnvironment (rows.map shl1Pad) =
      2 * listWordSum env.toEnvironment rows := listWordSum_map_shl1Pad env.toEnvironment rows
  have hrow2 : listWordSum env.toEnvironment (rows.map shl1Pad) ≡
      2 * ((wordVal env.toEnvironment (sliceWord 0 w a) : ℤ) *
        (wordVal env.toEnvironment (sliceWord 1 w b) : ℤ)) [ZMOD (2:ℤ)^(w+1)] := by
    rw [hsum]
    exact modEq_double_pow hrows'
  exact (wordVal_mul_shift1_mod env.toEnvironment a b h0).trans hrow2.symm

theorem xorMulPow2RowsShift1Zero_output_len {w : ℕ} (a b : Word (w+1)) (n : ℕ) :
    ((xorMulPow2RowsShift1Zero a b).output n).length = 2 := by
  unfold xorMulPow2RowsShift1Zero
  simp only [Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_map]
  exact xorMulPow2Rows_output_len (sliceWord 0 w a) (sliceWord 1 w b) n

private theorem pow2_quad_lin_neg2c_congr_trunc_shift (env : Environment K)
    {qrows : List (Word 32)} {k x1 x2 : Word 32}
    {qConst c1 c2 : ℕ} {cBias vq vk vx1 vx2 : ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 32 : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hx1 : (wordVal env x1 : ℤ) ≡ vx1 [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hx2 : (wordVal env x2 : ℤ) ≡ vx2 [ZMOD (modVal .pow2 pow2W : ℤ)]) :
    listWordSum env (qrows ++ nafPow2Rows (negModConst .pow2 32 qConst) (truncPow2 (by simp [pow2W]) k) ++
        nafPow2Rows (negModConst .pow2 32 c1) (truncPow2 (by simp [pow2W]) x1) ++
        nafPow2Rows (negModConst .pow2 32 c2) (truncPow2 (by simp [pow2W]) x2)) -
      (nafPow2Bias 32 (negModConst .pow2 32 qConst) + nafPow2Bias 32 (negModConst .pow2 32 c1) +
        nafPow2Bias 32 (negModConst .pow2 32 c2) - cBias) ≡
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias [ZMOD (modVal .pow2 32 : ℤ)] := by
  simp only [listWordSum_append]
  have hcm0 := (listWordSum_nafPow2Rows env (negModConst .pow2 32 qConst) (truncPow2 (by simp [pow2W]) k)).trans
    ((negModConst_mod .pow2 (by decide : 1 ≤ 32) qConst).mul (wordVal_truncPow2_mod env (by simp [pow2W]) k hk))
  have hcm1 := (listWordSum_nafPow2Rows env (negModConst .pow2 32 c1) (truncPow2 (by simp [pow2W]) x1)).trans
    ((negModConst_mod .pow2 (by decide : 1 ≤ 32) c1).mul (wordVal_truncPow2_mod env (by simp [pow2W]) x1 hx1))
  have hcm2 := (listWordSum_nafPow2Rows env (negModConst .pow2 32 c2) (truncPow2 (by simp [pow2W]) x2)).trans
    ((negModConst_mod .pow2 (by decide : 1 ≤ 32) c2).mul (wordVal_truncPow2_mod env (by simp [pow2W]) x2 hx2))
  have h1 := (((hq.add hcm0).add hcm1).add hcm2).sub_right (-cBias)
  convert h1 using 1 <;> ring

def rnsAssertQuadLinNeg2CZeroP2SkipShift32 (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← xorMulPow2RowsShift1 (w := 31)
    (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2)
  let qNeg := negModConst .pow2 32 qConst
  let c1Neg := negModConst .pow2 32 c1
  let c2Neg := negModConst .pow2 32 c2
  let p2rows := qrows ++ nafPow2Rows qNeg (truncPow2 (by simp [pow2W]) k.p2) ++
    nafPow2Rows c1Neg (truncPow2 (by simp [pow2W]) x1.p2) ++
    nafPow2Rows c2Neg (truncPow2 (by simp [pow2W]) x2.p2)
  let p2bias := nafPow2Bias 32 qNeg + nafPow2Bias 32 c1Neg + nafPow2Bias 32 c2Neg - cBias
  assertZeroModRows .pow2 (by decide : 1 ≤ 32) p2rows p2bias
  assertPairQuadLinNeg2CZeroSkip skip pairWs_pos (.mul a.pairs b.pairs)
    k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
  assertFermVecQuadLinNeg2CZero fermWs_pos (.mul a.ferms b.ferms)
    k.ferms x1.ferms x2.ferms qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroP2SkipShift32Cost (skip : ℕ) (qConst c1 c2 : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 32 qConst
  let c1Neg := negModConst .pow2 32 c1
  let c2Neg := negModConst .pow2 32 c2
  let nP2 := xorMulPow2RowCount 31 + nafPow2RowCount 32 qNeg +
    nafPow2RowCount 32 c1Neg + nafPow2RowCount 32 c2Neg
  let p2bias := nafPow2Bias 32 qNeg + nafPow2Bias 32 c1Neg + nafPow2Bias 32 c2Neg - cBias
  xorMulPow2RowsShift1Cost 31 +
  assertZeroModRowsCost .pow2 32 nP2 p2bias +
  assertPairQuadLinNeg2CZeroSkipCost skip pairWs .mul qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroCost fermWs .mul qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroP2SkipShift32Elab (skip : ℕ) (qConst c1 c2 : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 32 qConst
  let c1Neg := negModConst .pow2 32 c1
  let c2Neg := negModConst .pow2 32 c2
  let nP2 := xorMulPow2RowCount 31 + nafPow2RowCount 32 qNeg +
    nafPow2RowCount 32 c1Neg + nafPow2RowCount 32 c2Neg
  let p2bias := nafPow2Bias 32 qNeg + nafPow2Bias 32 c1Neg + nafPow2Bias 32 c2Neg - cBias
  xorMulPow2RowsShift1Elab 31 +
  assertZeroModRowsElab .pow2 32 nP2 p2bias +
  assertPairQuadLinNeg2CZeroSkipElab skip pairWs .mul qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroElab fermWs .mul qConst c1 c2 cBias

private theorem count_add_assoc_sh (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32_cost (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinNeg2CZeroP2SkipShift32 skip a b k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipShift32Cost skip qConst c1 c2 cBias) :=
  costIs_eq
    (costIs_bind_pred (xorMulPow2RowsShift1_cost (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (xorMulPow2RowsShift1_output_len _ _) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 32
       (xorMulPow2RowCount 31 + nafPow2RowCount 32 (negModConst .pow2 32 qConst) +
         nafPow2RowCount 32 (negModConst .pow2 32 c1) + nafPow2RowCount 32 (negModConst .pow2 32 c2))
       (nafPow2Bias 32 (negModConst .pow2 32 qConst) + nafPow2Bias 32 (negModConst .pow2 32 c1) +
         nafPow2Bias 32 (negModConst .pow2 32 c2) - cBias))
       (assertZeroModRows_cost .pow2 (by decide : 1 ≤ 32) _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc, xorMulPow2RowCount])) fun _ =>
     CostIs.bind (assertPairQuadLinNeg2CZeroSkip_cost skip pairWs_pos (.mul a.pairs b.pairs) _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_cost fermWs_pos (.mul a.ferms b.ferms) _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipShift32Cost, xorMulPow2RowsShift1Cost, count_add_assoc_sh, add_assoc, PairQuad.kind, FermQuad.kind])

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32_elab (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinNeg2CZeroP2SkipShift32 skip a b k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipShift32Elab skip qConst c1 c2 cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (xorMulPow2RowsShift1_elab (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (xorMulPow2RowsShift1_output_len _ _) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 32
       (xorMulPow2RowCount 31 + nafPow2RowCount 32 (negModConst .pow2 32 qConst) +
         nafPow2RowCount 32 (negModConst .pow2 32 c1) + nafPow2RowCount 32 (negModConst .pow2 32 c2))
       (nafPow2Bias 32 (negModConst .pow2 32 qConst) + nafPow2Bias 32 (negModConst .pow2 32 c1) +
         nafPow2Bias 32 (negModConst .pow2 32 c2) - cBias))
       (assertZeroModRows_elab .pow2 (by decide : 1 ≤ 32) _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc, xorMulPow2RowCount])) fun _ =>
     ElabSpec.bind (assertPairQuadLinNeg2CZeroSkip_elab skip pairWs_pos (.mul a.pairs b.pairs) _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_elab fermWs_pos (.mul a.ferms b.ferms) _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipShift32Elab, xorMulPow2RowsShift1Elab, add_assoc, PairQuad.kind, FermQuad.kind])

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32_checked {aff : Prop} (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b)
    (hk : aff → RnsAffine k) (hx1 : aff → RnsAffine x1) (hx2 : aff → RnsAffine x2) :
    Checked aff (rnsAssertQuadLinNeg2CZeroP2SkipShift32 skip a b k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32
  refine Checked.bind (xorMulPow2RowsShift1_checked (w := 31)
    (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2)
    (fun h => affine_truncPow2 (by simp [pow2W]) (ha h).1)
    (fun h => affine_truncPow2 (by simp [pow2W]) (hb h).1)) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 (by decide : 1 ≤ 32) _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr h x hqmem
    · exact affine_nafPow2Rows _ (affine_truncPow2 (by simp [pow2W]) (hk h).1) x hknaf
    · exact affine_nafPow2Rows _ (affine_truncPow2 (by simp [pow2W]) (hx1 h).1) x hx1naf
    · exact affine_nafPow2Rows _ (affine_truncPow2 (by simp [pow2W]) (hx2 h).1) x hx2naf
  · refine Checked.bind (assertPairQuadLinNeg2CZeroSkip_checked skip pairWs_pos (.mul a.pairs b.pairs)
      k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
      (fun h => ⟨(ha h).2.1, (hb h).2.1⟩)
      (fun h => (hk h).2.1) (fun h => (hx1 h).2.1) (fun h => (hx2 h).2.1)) fun _ _ => ?_
    exact assertFermVecQuadLinNeg2CZero_checked fermWs_pos (.mul a.ferms b.ferms)
      k.ferms x1.ferms x2.ferms qConst c1 c2 cBias
      (fun h => ⟨(ha h).2.2, (hb h).2.2⟩)
      (fun h => (hk h).2.2) (fun h => (hx1 h).2.2) (fun h => (hx2 h).2.2)

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32_safe {n : ℕ} (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (ha : RnsReads n a) (hb : RnsReads n b)
    (hk : RnsReads n k) (hx1 : RnsReads n x1) (hx2 : RnsReads n x2) :
    Safe n (rnsAssertQuadLinNeg2CZeroP2SkipShift32 skip a b k x1 x2 qConst c1 c2 cBias) (fun _ _ => True) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32
  refine Safe.bind (xorMulPow2RowsShift1_safe (w := 31)
    (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2)
    (reads_truncPow2 (by simp [pow2W]) ha.1) (reads_truncPow2 (by simp [pow2W]) hb.1))
    fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 (by decide : 1 ≤ 32) _ _ fun x hx => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr x hqmem
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 (by simp [pow2W]) hk.1 i hi).mono hm1) x hknaf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 (by simp [pow2W]) hx1.1 i hi).mono hm1) x hx1naf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 (by simp [pow2W]) hx2.1 i hi).mono hm1) x hx2naf
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairQuadLinNeg2CZeroSkip_safe skip pairWs_pos (.mul a.pairs b.pairs)
      k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
      ⟨pairReads_mono hm12 ha.2.1, pairReads_mono hm12 hb.2.1⟩
      (pairReads_mono hm12 hk.2.1) (pairReads_mono hm12 hx1.2.1) (pairReads_mono hm12 hx2.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermVecQuadLinNeg2CZero_safe fermWs_pos (.mul a.ferms b.ferms)
      k.ferms x1.ferms x2.ferms qConst c1 c2 cBias
      ⟨fermReads_mono hm123 ha.2.2, fermReads_mono hm123 hb.2.2⟩
      (fermReads_mono hm123 hk.2.2) (fermReads_mono hm123 hx1.2.2) (fermReads_mono hm123 hx2.2.2)

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32_sound (env : Environment K) (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias va vb vk vx1 vx2 : ℤ)
    (ha : RnsRepresentsSkip skip env a va)
    (hb : RnsRepresentsSkip skip env b vb)
    (hk : RnsRepresentsSkip skip env k vk)
    (hx1 : RnsRepresentsSkip skip env x1 vx1)
    (hx2 : RnsRepresentsSkip skip env x2 vx2) :
    soundJudge env (rnsAssertQuadLinNeg2CZeroP2SkipShift32 skip a b k x1 x2 qConst c1 c2 cBias)
      (fun _ => ∀ m ∈ (2 ^ 32 :: (pairModListSkip skip pairWs ++ fermModList fermWs)),
        (m : ℤ) ∣ (va * vb - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias)) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32
  have hqP2 : soundJudge env (xorMulPow2RowsShift1 (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (fun qrows => listWordSum env qrows ≡ va * vb [ZMOD (modVal .pow2 32 : ℤ)]) := by
    refine soundJudge.weaken (xorMulPow2RowsShift1_sound env _ _) fun _ h =>
      (h.symm.trans ?_)
    have hpa := wordVal_truncPow2_mod env (pw := 32) (by simp [pow2W]) a.p2 ha.1
    have hpb := wordVal_truncPow2_mod env (pw := 32) (by simp [pow2W]) b.p2 hb.1
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hpa.mul hpb
  refine soundJudge.bind hqP2 fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env (by decide : 1 ≤ 32) _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairQuadLinNeg2CZeroSkip_sound env skip pairWs_pos
    (.mul a.pairs b.pairs) k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
    (va * vb) vk vx1 vx2
    ⟨va, vb, ha.2.1, hb.2.1, rfl⟩ hk.2.1 hx1.2.1 hx2.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinNeg2CZero_sound env fermWs_pos
    (.mul a.ferms b.ferms) k.ferms x1.ferms x2.ferms qConst c1 c2 cBias
    (va * vb) vk vx1 vx2
    ⟨va, vb, ha.2.2, hb.2.2, rfl⟩ hk.2.2 hx1.2.2 hx2.2.2) fun _ hferm => ?_
  intro m hmem
  simp only [List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | hmem | hmem
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp
      ((pow2_quad_lin_neg2c_congr_trunc_shift env (qConst := qConst) (c1 := c1) (c2 := c2)
        (cBias := cBias) hqr hk.1 hx1.1 hx2.1).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32_complete (env : ProverEnvironment K) (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias va vb vk vx1 vx2 : ℤ)
    (ha : RnsRepresentsSkip skip env.toEnvironment a va)
    (hb : RnsRepresentsSkip skip env.toEnvironment b vb)
    (hk : RnsRepresentsSkip skip env.toEnvironment k vk)
    (hx1 : RnsRepresentsSkip skip env.toEnvironment x1 vx1)
    (hx2 : RnsRepresentsSkip skip env.toEnvironment x2 vx2)
    (hbit0 : (b.p2[0]'(by simp [pow2W])).eval env.toEnvironment = 0)
    (hzero : va * vb - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) :
    completeJudge env (rnsAssertQuadLinNeg2CZeroP2SkipShift32 skip a b k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32
  have hbit0' : ((truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide)).eval env.toEnvironment = 0 := by
    have heq : (truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide) =
        b.p2[0]'(by simp [pow2W]) := by
      apply Vector.getElem_ofFn
    rw [heq]
    exact hbit0
  have hqP2 : completeJudge env (xorMulPow2RowsShift1 (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (fun qrows => listWordSum env.toEnvironment qrows ≡ va * vb [ZMOD (modVal .pow2 32 : ℤ)]) := by
    refine completeJudge.weaken (xorMulPow2RowsShift1_complete env _ _ hbit0') fun _ h =>
      (h.symm.trans ?_)
    have hpa := wordVal_truncPow2_mod env.toEnvironment (pw := 32) (by simp [pow2W]) a.p2 ha.1
    have hpb := wordVal_truncPow2_mod env.toEnvironment (pw := 32) (by simp [pow2W]) b.p2 hb.1
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hpa.mul hpb
  refine completeJudge.bind hqP2 fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env (by decide : 1 ≤ 32) _ _ (by
    have hcon := pow2_quad_lin_neg2c_congr_trunc_shift env.toEnvironment
      (qConst := qConst) (c1 := c1) (c2 := c2) (cBias := cBias) hqr hk.1 hx1.1 hx2.1
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairQuadLinNeg2CZeroSkip_complete env skip pairWs_pos
    (.mul a.pairs b.pairs) k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
    (va * vb) vk vx1 vx2
    ⟨va, vb, ha.2.1, hb.2.1, rfl⟩ hk.2.1 hx1.2.1 hx2.2.1 hzero) fun _ _ => ?_
  exact assertFermVecQuadLinNeg2CZero_complete env fermWs_pos (.mul a.ferms b.ferms)
    k.ferms x1.ferms x2.ferms qConst c1 c2 cBias (va * vb) vk vx1 vx2
    ⟨va, vb, ha.2.2, hb.2.2, rfl⟩ hk.2.2 hx1.2.2 hx2.2.2 hzero

/-! ## Shift-32 assertion with a structurally zero low bit of the second operand -/

def rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← xorMulPow2RowsShift1Zero (w := 31)
    (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2)
  let qNeg := negModConst .pow2 32 qConst
  let c1Neg := negModConst .pow2 32 c1
  let c2Neg := negModConst .pow2 32 c2
  let p2rows := qrows ++ nafPow2Rows qNeg (truncPow2 (by simp [pow2W]) k.p2) ++
    nafPow2Rows c1Neg (truncPow2 (by simp [pow2W]) x1.p2) ++
    nafPow2Rows c2Neg (truncPow2 (by simp [pow2W]) x2.p2)
  let p2bias := nafPow2Bias 32 qNeg + nafPow2Bias 32 c1Neg + nafPow2Bias 32 c2Neg - cBias
  assertZeroModRows .pow2 (by decide : 1 ≤ 32) p2rows p2bias
  assertPairQuadLinNeg2CZeroSkip skip pairWs_pos (.mul a.pairs b.pairs)
    k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
  assertFermVecQuadLinNeg2CZero fermWs_pos (.mul a.ferms b.ferms)
    k.ferms x1.ferms x2.ferms qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroP2SkipShift32ZeroCost (skip : ℕ) (qConst c1 c2 : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 32 qConst
  let c1Neg := negModConst .pow2 32 c1
  let c2Neg := negModConst .pow2 32 c2
  let nP2 := xorMulPow2RowCount 31 + nafPow2RowCount 32 qNeg +
    nafPow2RowCount 32 c1Neg + nafPow2RowCount 32 c2Neg
  let p2bias := nafPow2Bias 32 qNeg + nafPow2Bias 32 c1Neg + nafPow2Bias 32 c2Neg - cBias
  xorMulPow2RowsShift1ZeroCost 31 +
  assertZeroModRowsCost .pow2 32 nP2 p2bias +
  assertPairQuadLinNeg2CZeroSkipCost skip pairWs .mul qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroCost fermWs .mul qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroP2SkipShift32ZeroElab (skip : ℕ) (qConst c1 c2 : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 32 qConst
  let c1Neg := negModConst .pow2 32 c1
  let c2Neg := negModConst .pow2 32 c2
  let nP2 := xorMulPow2RowCount 31 + nafPow2RowCount 32 qNeg +
    nafPow2RowCount 32 c1Neg + nafPow2RowCount 32 c2Neg
  let p2bias := nafPow2Bias 32 qNeg + nafPow2Bias 32 c1Neg + nafPow2Bias 32 c2Neg - cBias
  xorMulPow2RowsShift1ZeroElab 31 +
  assertZeroModRowsElab .pow2 32 nP2 p2bias +
  assertPairQuadLinNeg2CZeroSkipElab skip pairWs .mul qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroElab fermWs .mul qConst c1 c2 cBias

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero_cost (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero skip a b k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipShift32ZeroCost skip qConst c1 c2 cBias) :=
  costIs_eq
    (costIs_bind_pred (xorMulPow2RowsShift1Zero_cost (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (xorMulPow2RowsShift1Zero_output_len _ _) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 32
       (xorMulPow2RowCount 31 + nafPow2RowCount 32 (negModConst .pow2 32 qConst) +
         nafPow2RowCount 32 (negModConst .pow2 32 c1) + nafPow2RowCount 32 (negModConst .pow2 32 c2))
       (nafPow2Bias 32 (negModConst .pow2 32 qConst) + nafPow2Bias 32 (negModConst .pow2 32 c1) +
         nafPow2Bias 32 (negModConst .pow2 32 c2) - cBias))
       (assertZeroModRows_cost .pow2 (by decide : 1 ≤ 32) _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc, xorMulPow2RowCount])) fun _ =>
     CostIs.bind (assertPairQuadLinNeg2CZeroSkip_cost skip pairWs_pos (.mul a.pairs b.pairs) _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_cost fermWs_pos (.mul a.ferms b.ferms) _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipShift32ZeroCost, xorMulPow2RowsShift1ZeroCost, count_add_assoc_sh, add_assoc, PairQuad.kind, FermQuad.kind])

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero_elab (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero skip a b k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipShift32ZeroElab skip qConst c1 c2 cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (xorMulPow2RowsShift1Zero_elab (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (xorMulPow2RowsShift1Zero_output_len _ _) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 32
       (xorMulPow2RowCount 31 + nafPow2RowCount 32 (negModConst .pow2 32 qConst) +
         nafPow2RowCount 32 (negModConst .pow2 32 c1) + nafPow2RowCount 32 (negModConst .pow2 32 c2))
       (nafPow2Bias 32 (negModConst .pow2 32 qConst) + nafPow2Bias 32 (negModConst .pow2 32 c1) +
         nafPow2Bias 32 (negModConst .pow2 32 c2) - cBias))
       (assertZeroModRows_elab .pow2 (by decide : 1 ≤ 32) _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc, xorMulPow2RowCount])) fun _ =>
     ElabSpec.bind (assertPairQuadLinNeg2CZeroSkip_elab skip pairWs_pos (.mul a.pairs b.pairs) _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_elab fermWs_pos (.mul a.ferms b.ferms) _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipShift32ZeroElab, xorMulPow2RowsShift1ZeroElab, add_assoc, PairQuad.kind, FermQuad.kind])

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero_checked {aff : Prop} (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b)
    (hk : aff → RnsAffine k) (hx1 : aff → RnsAffine x1) (hx2 : aff → RnsAffine x2) :
    Checked aff (rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero skip a b k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero
  refine Checked.bind (xorMulPow2RowsShift1Zero_checked (w := 31)
    (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2)
    (fun h => affine_truncPow2 (by simp [pow2W]) (ha h).1)
    (fun h => affine_truncPow2 (by simp [pow2W]) (hb h).1)) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 (by decide : 1 ≤ 32) _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr h x hqmem
    · exact affine_nafPow2Rows _ (affine_truncPow2 (by simp [pow2W]) (hk h).1) x hknaf
    · exact affine_nafPow2Rows _ (affine_truncPow2 (by simp [pow2W]) (hx1 h).1) x hx1naf
    · exact affine_nafPow2Rows _ (affine_truncPow2 (by simp [pow2W]) (hx2 h).1) x hx2naf
  · refine Checked.bind (assertPairQuadLinNeg2CZeroSkip_checked skip pairWs_pos (.mul a.pairs b.pairs)
      k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
      (fun h => ⟨(ha h).2.1, (hb h).2.1⟩)
      (fun h => (hk h).2.1) (fun h => (hx1 h).2.1) (fun h => (hx2 h).2.1)) fun _ _ => ?_
    exact assertFermVecQuadLinNeg2CZero_checked fermWs_pos (.mul a.ferms b.ferms)
      k.ferms x1.ferms x2.ferms qConst c1 c2 cBias
      (fun h => ⟨(ha h).2.2, (hb h).2.2⟩)
      (fun h => (hk h).2.2) (fun h => (hx1 h).2.2) (fun h => (hx2 h).2.2)

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero_safe {n : ℕ} (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (ha : RnsReads n a) (hb : RnsReads n b)
    (hk : RnsReads n k) (hx1 : RnsReads n x1) (hx2 : RnsReads n x2) :
    Safe n (rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero skip a b k x1 x2 qConst c1 c2 cBias) (fun _ _ => True) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero
  refine Safe.bind (xorMulPow2RowsShift1Zero_safe (w := 31)
    (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2)
    (reads_truncPow2 (by simp [pow2W]) ha.1) (reads_truncPow2 (by simp [pow2W]) hb.1))
    fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 (by decide : 1 ≤ 32) _ _ fun x hx => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr x hqmem
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 (by simp [pow2W]) hk.1 i hi).mono hm1) x hknaf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 (by simp [pow2W]) hx1.1 i hi).mono hm1) x hx1naf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 (by simp [pow2W]) hx2.1 i hi).mono hm1) x hx2naf
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairQuadLinNeg2CZeroSkip_safe skip pairWs_pos (.mul a.pairs b.pairs)
      k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
      ⟨pairReads_mono hm12 ha.2.1, pairReads_mono hm12 hb.2.1⟩
      (pairReads_mono hm12 hk.2.1) (pairReads_mono hm12 hx1.2.1) (pairReads_mono hm12 hx2.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermVecQuadLinNeg2CZero_safe fermWs_pos (.mul a.ferms b.ferms)
      k.ferms x1.ferms x2.ferms qConst c1 c2 cBias
      ⟨fermReads_mono hm123 ha.2.2, fermReads_mono hm123 hb.2.2⟩
      (fermReads_mono hm123 hk.2.2) (fermReads_mono hm123 hx1.2.2) (fermReads_mono hm123 hx2.2.2)

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero_sound (env : Environment K) (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias va vb vk vx1 vx2 : ℤ)
    (ha : RnsRepresentsSkip skip env a va)
    (hb : RnsRepresentsSkip skip env b vb)
    (hk : RnsRepresentsSkip skip env k vk)
    (hx1 : RnsRepresentsSkip skip env x1 vx1)
    (hx2 : RnsRepresentsSkip skip env x2 vx2)
    (hbit0 : (b.p2[0]'(by simp [pow2W])).eval env = 0) :
    soundJudge env (rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero skip a b k x1 x2 qConst c1 c2 cBias)
      (fun _ => ∀ m ∈ (2 ^ 32 :: (pairModListSkip skip pairWs ++ fermModList fermWs)),
        (m : ℤ) ∣ (va * vb - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias)) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero
  have hbit0' : ((truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide)).eval env = 0 := by
    have heq : (truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide) =
        b.p2[0]'(by simp [pow2W]) := by
      apply Vector.getElem_ofFn
    rw [heq]
    exact hbit0
  have hqP2 : soundJudge env (xorMulPow2RowsShift1Zero (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (fun qrows => listWordSum env qrows ≡ va * vb [ZMOD (modVal .pow2 32 : ℤ)]) := by
    refine soundJudge.weaken (xorMulPow2RowsShift1Zero_sound env _ _ hbit0') fun _ h =>
      (h.symm.trans ?_)
    have hpa := wordVal_truncPow2_mod env (pw := 32) (by simp [pow2W]) a.p2 ha.1
    have hpb := wordVal_truncPow2_mod env (pw := 32) (by simp [pow2W]) b.p2 hb.1
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hpa.mul hpb
  refine soundJudge.bind hqP2 fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env (by decide : 1 ≤ 32) _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairQuadLinNeg2CZeroSkip_sound env skip pairWs_pos
    (.mul a.pairs b.pairs) k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
    (va * vb) vk vx1 vx2
    ⟨va, vb, ha.2.1, hb.2.1, rfl⟩ hk.2.1 hx1.2.1 hx2.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinNeg2CZero_sound env fermWs_pos
    (.mul a.ferms b.ferms) k.ferms x1.ferms x2.ferms qConst c1 c2 cBias
    (va * vb) vk vx1 vx2
    ⟨va, vb, ha.2.2, hb.2.2, rfl⟩ hk.2.2 hx1.2.2 hx2.2.2) fun _ hferm => ?_
  intro m hmem
  simp only [List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | hmem | hmem
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp
      ((pow2_quad_lin_neg2c_congr_trunc_shift env (qConst := qConst) (c1 := c1) (c2 := c2)
        (cBias := cBias) hqr hk.1 hx1.1 hx2.1).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero_complete (env : ProverEnvironment K) (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias va vb vk vx1 vx2 : ℤ)
    (ha : RnsRepresentsSkip skip env.toEnvironment a va)
    (hb : RnsRepresentsSkip skip env.toEnvironment b vb)
    (hk : RnsRepresentsSkip skip env.toEnvironment k vk)
    (hx1 : RnsRepresentsSkip skip env.toEnvironment x1 vx1)
    (hx2 : RnsRepresentsSkip skip env.toEnvironment x2 vx2)
    (hbit0 : (b.p2[0]'(by simp [pow2W])).eval env.toEnvironment = 0)
    (hzero : va * vb - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) :
    completeJudge env (rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero skip a b k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32Zero
  have hbit0' : ((truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide)).eval env.toEnvironment = 0 := by
    have heq : (truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide) =
        b.p2[0]'(by simp [pow2W]) := by
      apply Vector.getElem_ofFn
    rw [heq]
    exact hbit0
  have hqP2 : completeJudge env (xorMulPow2RowsShift1Zero (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (fun qrows => listWordSum env.toEnvironment qrows ≡ va * vb [ZMOD (modVal .pow2 32 : ℤ)]) := by
    refine completeJudge.weaken (xorMulPow2RowsShift1Zero_complete env _ _ hbit0') fun _ h =>
      (h.symm.trans ?_)
    have hpa := wordVal_truncPow2_mod env.toEnvironment (pw := 32) (by simp [pow2W]) a.p2 ha.1
    have hpb := wordVal_truncPow2_mod env.toEnvironment (pw := 32) (by simp [pow2W]) b.p2 hb.1
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hpa.mul hpb
  refine completeJudge.bind hqP2 fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env (by decide : 1 ≤ 32) _ _ (by
    have hcon := pow2_quad_lin_neg2c_congr_trunc_shift env.toEnvironment
      (qConst := qConst) (c1 := c1) (c2 := c2) (cBias := cBias) hqr hk.1 hx1.1 hx2.1
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairQuadLinNeg2CZeroSkip_complete env skip pairWs_pos
    (.mul a.pairs b.pairs) k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
    (va * vb) vk vx1 vx2
    ⟨va, vb, ha.2.1, hb.2.1, rfl⟩ hk.2.1 hx1.2.1 hx2.2.1 hzero) fun _ _ => ?_
  exact assertFermVecQuadLinNeg2CZero_complete env fermWs_pos (.mul a.ferms b.ferms)
    k.ferms x1.ferms x2.ferms qConst c1 c2 cBias (va * vb) vk vx1 vx2
    ⟨va, vb, ha.2.2, hb.2.2, rfl⟩ hk.2.2 hx1.2.2 hx2.2.2 hzero

/-! ## Specialized two-row Fermat linear-term shifted assertion (c1 = slopeD * 3, c2 = 0) -/

def rnsAssertQuadLinNeg2CZeroP2SkipShift32C1 (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← xorMulPow2RowsShift1Zero (w := 31)
    (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2)
  let qNeg := negModConst .pow2 32 qConst
  let c1Neg := negModConst .pow2 32 (slopeD * 3)
  let c2Neg := negModConst .pow2 32 0
  let p2rows := qrows ++ nafPow2Rows qNeg (truncPow2 (by simp [pow2W]) k.p2) ++
    nafPow2Rows c1Neg (truncPow2 (by simp [pow2W]) x1.p2) ++
    nafPow2Rows c2Neg (truncPow2 (by simp [pow2W]) x2.p2)
  let p2bias := nafPow2Bias 32 qNeg + nafPow2Bias 32 c1Neg + nafPow2Bias 32 c2Neg - cBias
  assertZeroModRows .pow2 (by decide : 1 ≤ 32) p2rows p2bias
  assertPairMulQuadLinNeg2CZeroSkipC1 skip pairWs_pos pairWs_allC1
    a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias
  assertFermMulQuadLinNeg2CZeroC1List fermWs_pos fermWs_allC1
    a.ferms b.ferms k.ferms x1.ferms qConst cBias

def rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Cost (skip : ℕ) (qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 32 qConst
  let c1Neg := negModConst .pow2 32 (slopeD * 3)
  let c2Neg := negModConst .pow2 32 0
  let nP2 := xorMulPow2RowCount 31 + nafPow2RowCount 32 qNeg +
    nafPow2RowCount 32 c1Neg + nafPow2RowCount 32 c2Neg
  let p2bias := nafPow2Bias 32 qNeg + nafPow2Bias 32 c1Neg + nafPow2Bias 32 c2Neg - cBias
  xorMulPow2RowsShift1ZeroCost 31 +
  assertZeroModRowsCost .pow2 32 nP2 p2bias +
  assertPairMulQuadLinNeg2CZeroSkipC1Cost skip pairWs qConst cBias +
  assertFermMulQuadLinNeg2CZeroC1ListCost fermWs qConst cBias

def rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Elab (skip : ℕ) (qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 32 qConst
  let c1Neg := negModConst .pow2 32 (slopeD * 3)
  let c2Neg := negModConst .pow2 32 0
  let nP2 := xorMulPow2RowCount 31 + nafPow2RowCount 32 qNeg +
    nafPow2RowCount 32 c1Neg + nafPow2RowCount 32 c2Neg
  let p2bias := nafPow2Bias 32 qNeg + nafPow2Bias 32 c1Neg + nafPow2Bias 32 c2Neg - cBias
  xorMulPow2RowsShift1ZeroElab 31 +
  assertZeroModRowsElab .pow2 32 nP2 p2bias +
  assertPairMulQuadLinNeg2CZeroSkipC1Elab skip pairWs qConst cBias +
  assertFermMulQuadLinNeg2CZeroC1ListElab fermWs qConst cBias

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_cost (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1 skip a b k x1 x2 qConst cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Cost skip qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (xorMulPow2RowsShift1Zero_cost (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (xorMulPow2RowsShift1Zero_output_len _ _) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 32
       (xorMulPow2RowCount 31 + nafPow2RowCount 32 (negModConst .pow2 32 qConst) +
         nafPow2RowCount 32 (negModConst .pow2 32 (slopeD * 3)) + nafPow2RowCount 32 (negModConst .pow2 32 0))
       (nafPow2Bias 32 (negModConst .pow2 32 qConst) + nafPow2Bias 32 (negModConst .pow2 32 (slopeD * 3)) +
         nafPow2Bias 32 (negModConst .pow2 32 0) - cBias))
       (assertZeroModRows_cost .pow2 (by decide : 1 ≤ 32) _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc, xorMulPow2RowCount])) fun _ =>
     CostIs.bind (assertPairMulQuadLinNeg2CZeroSkipC1_cost skip pairWs_pos pairWs_allC1 a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias) fun _ =>
     assertFermMulQuadLinNeg2CZeroC1List_cost fermWs_pos fermWs_allC1 a.ferms b.ferms k.ferms x1.ferms qConst cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Cost, xorMulPow2RowsShift1ZeroCost, count_add_assoc_sh, add_assoc])

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_elab (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1 skip a b k x1 x2 qConst cBias)
      (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Elab skip qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (xorMulPow2RowsShift1Zero_elab (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (xorMulPow2RowsShift1Zero_output_len _ _) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 32
       (xorMulPow2RowCount 31 + nafPow2RowCount 32 (negModConst .pow2 32 qConst) +
         nafPow2RowCount 32 (negModConst .pow2 32 (slopeD * 3)) + nafPow2RowCount 32 (negModConst .pow2 32 0))
       (nafPow2Bias 32 (negModConst .pow2 32 qConst) + nafPow2Bias 32 (negModConst .pow2 32 (slopeD * 3)) +
         nafPow2Bias 32 (negModConst .pow2 32 0) - cBias))
       (assertZeroModRows_elab .pow2 (by decide : 1 ≤ 32) _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc, xorMulPow2RowCount])) fun _ =>
     ElabSpec.bind (assertPairMulQuadLinNeg2CZeroSkipC1_elab skip pairWs_pos pairWs_allC1 a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias) fun _ =>
     assertFermMulQuadLinNeg2CZeroC1List_elab fermWs_pos fermWs_allC1 a.ferms b.ferms k.ferms x1.ferms qConst cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2SkipShift32C1Elab, xorMulPow2RowsShift1ZeroElab, add_assoc])

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_checked {aff : Prop} (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b)
    (hk : aff → RnsAffine k) (hx1 : aff → RnsAffine x1) (hx2 : aff → RnsAffine x2) :
    Checked aff (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1 skip a b k x1 x2 qConst cBias) (fun _ => True) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32C1
  refine Checked.bind (xorMulPow2RowsShift1Zero_checked (w := 31)
    (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2)
    (fun h => affine_truncPow2 (by simp [pow2W]) (ha h).1)
    (fun h => affine_truncPow2 (by simp [pow2W]) (hb h).1)) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 (by decide : 1 ≤ 32) _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr h x hqmem
    · exact affine_nafPow2Rows _ (affine_truncPow2 (by simp [pow2W]) (hk h).1) x hknaf
    · exact affine_nafPow2Rows _ (affine_truncPow2 (by simp [pow2W]) (hx1 h).1) x hx1naf
    · exact affine_nafPow2Rows _ (affine_truncPow2 (by simp [pow2W]) (hx2 h).1) x hx2naf
  · refine Checked.bind (assertPairMulQuadLinNeg2CZeroSkipC1_checked skip pairWs_pos pairWs_allC1
      a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias
      (fun h => (ha h).2.1) (fun h => (hb h).2.1) (fun h => (hk h).2.1)
      (fun h => (hx1 h).2.1) (fun h => (hx2 h).2.1)) fun _ _ => ?_
    exact assertFermMulQuadLinNeg2CZeroC1List_checked fermWs_pos fermWs_allC1
      a.ferms b.ferms k.ferms x1.ferms qConst cBias
      (fun h => (ha h).2.2) (fun h => (hb h).2.2) (fun h => (hk h).2.2) (fun h => (hx1 h).2.2)

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_safe {n : ℕ} (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (ha : RnsReads n a) (hb : RnsReads n b)
    (hk : RnsReads n k) (hx1 : RnsReads n x1) (hx2 : RnsReads n x2) :
    Safe n (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1 skip a b k x1 x2 qConst cBias) (fun _ _ => True) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32C1
  refine Safe.bind (xorMulPow2RowsShift1Zero_safe (w := 31)
    (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2)
    (reads_truncPow2 (by simp [pow2W]) ha.1) (reads_truncPow2 (by simp [pow2W]) hb.1))
    fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 (by decide : 1 ≤ 32) _ _ fun x hx => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hqmem | hknaf) | hx1naf) | hx2naf)
    · exact hqr x hqmem
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 (by simp [pow2W]) hk.1 i hi).mono hm1) x hknaf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 (by simp [pow2W]) hx1.1 i hi).mono hm1) x hx1naf
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 (by simp [pow2W]) hx2.1 i hi).mono hm1) x hx2naf
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairMulQuadLinNeg2CZeroSkipC1_safe skip pairWs_pos pairWs_allC1
      a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias
      (pairReads_mono hm12 ha.2.1) (pairReads_mono hm12 hb.2.1) (pairReads_mono hm12 hk.2.1)
      (pairReads_mono hm12 hx1.2.1) (pairReads_mono hm12 hx2.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermMulQuadLinNeg2CZeroC1List_safe fermWs_pos fermWs_allC1
      a.ferms b.ferms k.ferms x1.ferms qConst cBias
      (fermReads_mono hm123 ha.2.2) (fermReads_mono hm123 hb.2.2)
      (fermReads_mono hm123 hk.2.2) (fermReads_mono hm123 hx1.2.2)

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_sound (env : Environment K) (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias va vb vk vx1 vx2 : ℤ)
    (ha : RnsRepresentsSkip skip env a va)
    (hb : RnsRepresentsSkip skip env b vb)
    (hk : RnsRepresentsSkip skip env k vk)
    (hx1 : RnsRepresentsSkip skip env x1 vx1)
    (hx2 : RnsRepresentsSkip skip env x2 vx2)
    (hbit0 : (b.p2[0]'(by simp [pow2W])).eval env = 0) :
    soundJudge env (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1 skip a b k x1 x2 qConst cBias)
      (fun _ => ∀ m ∈ (2 ^ 32 :: (pairModListSkip skip pairWs ++ fermModList fermWs)),
        (m : ℤ) ∣ (va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias)) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32C1
  have hbit0' : ((truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide)).eval env = 0 := by
    have heq : (truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide) =
        b.p2[0]'(by simp [pow2W]) := by
      apply Vector.getElem_ofFn
    rw [heq]
    exact hbit0
  have hqP2 : soundJudge env (xorMulPow2RowsShift1Zero (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (fun qrows => listWordSum env qrows ≡ va * vb [ZMOD (modVal .pow2 32 : ℤ)]) := by
    refine soundJudge.weaken (xorMulPow2RowsShift1Zero_sound env _ _ hbit0') fun _ h =>
      (h.symm.trans ?_)
    have hpa := wordVal_truncPow2_mod env (pw := 32) (by simp [pow2W]) a.p2 ha.1
    have hpb := wordVal_truncPow2_mod env (pw := 32) (by simp [pow2W]) b.p2 hb.1
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hpa.mul hpb
  refine soundJudge.bind hqP2 fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env (by decide : 1 ≤ 32) _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairMulQuadLinNeg2CZeroSkipC1_sound env skip pairWs_pos pairWs_allC1
    a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias va vb vk vx1 vx2
    ha.2.1 hb.2.1 hk.2.1 hx1.2.1 hx2.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermMulQuadLinNeg2CZeroC1List_sound env fermWs_pos fermWs_allC1
    a.ferms b.ferms k.ferms x1.ferms qConst cBias va vb vk vx1
    ha.2.2 hb.2.2 hk.2.2 hx1.2.2) fun _ hferm => ?_
  intro m hmem
  simp only [List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | hmem | hmem
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hcon := pow2_quad_lin_neg2c_congr_trunc_shift env (qConst := qConst)
      (c1 := slopeD * 3) (c2 := 0) (cBias := cBias) hqr hk.1 hx1.1 hx2.1
    have hcon' : listWordSum env (qrows ++ nafPow2Rows (negModConst .pow2 32 qConst) (truncPow2 (by simp [pow2W]) k.p2) ++
        nafPow2Rows (negModConst .pow2 32 (slopeD * 3)) (truncPow2 (by simp [pow2W]) x1.p2) ++
        nafPow2Rows (negModConst .pow2 32 0) (truncPow2 (by simp [pow2W]) x2.p2)) -
        (nafPow2Bias 32 (negModConst .pow2 32 qConst) + nafPow2Bias 32 (negModConst .pow2 32 (slopeD * 3)) +
          nafPow2Bias 32 (negModConst .pow2 32 0) - cBias) ≡
        va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias [ZMOD (modVal .pow2 32 : ℤ)] := by
      simpa [Nat.cast_zero, zero_mul, sub_zero] using hcon
    have hd := Int.modEq_zero_iff_dvd.mp (hcon'.symm.trans h0)
    simpa [modVal] using hd
  · rw [pairModListSkip_eq_C1 skip pairWs] at hmem
    exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertQuadLinNeg2CZeroP2SkipShift32C1_complete (env : ProverEnvironment K) (skip : ℕ)
    (a b k x1 x2 : RnsVal) (qConst : ℕ) (cBias va vb vk vx1 vx2 : ℤ)
    (ha : RnsRepresentsSkip skip env.toEnvironment a va)
    (hb : RnsRepresentsSkip skip env.toEnvironment b vb)
    (hk : RnsRepresentsSkip skip env.toEnvironment k vk)
    (hx1 : RnsRepresentsSkip skip env.toEnvironment x1 vx1)
    (hx2 : RnsRepresentsSkip skip env.toEnvironment x2 vx2)
    (hbit0 : (b.p2[0]'(by simp [pow2W])).eval env.toEnvironment = 0)
    (hzero : va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias = 0) :
    completeJudge env (rnsAssertQuadLinNeg2CZeroP2SkipShift32C1 skip a b k x1 x2 qConst cBias) (fun _ => True) := by
  unfold rnsAssertQuadLinNeg2CZeroP2SkipShift32C1
  have hbit0' : ((truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide)).eval env.toEnvironment = 0 := by
    have heq : (truncPow2 (pw := 32) (by simp [pow2W]) b.p2)[0]'(by decide) =
        b.p2[0]'(by simp [pow2W]) := by
      apply Vector.getElem_ofFn
    rw [heq]
    exact hbit0
  have hqP2 : completeJudge env (xorMulPow2RowsShift1Zero (w := 31)
      (truncPow2 (by simp [pow2W]) a.p2) (truncPow2 (by simp [pow2W]) b.p2))
      (fun qrows => listWordSum env.toEnvironment qrows ≡ va * vb [ZMOD (modVal .pow2 32 : ℤ)]) := by
    refine completeJudge.weaken (xorMulPow2RowsShift1Zero_complete env _ _ hbit0') fun _ h =>
      (h.symm.trans ?_)
    have hpa := wordVal_truncPow2_mod env.toEnvironment (pw := 32) (by simp [pow2W]) a.p2 ha.1
    have hpb := wordVal_truncPow2_mod env.toEnvironment (pw := 32) (by simp [pow2W]) b.p2 hb.1
    simpa only [modVal, Nat.cast_pow, Nat.cast_ofNat] using hpa.mul hpb
  refine completeJudge.bind hqP2 fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env (by decide : 1 ≤ 32) _ _ (by
    have hcon := pow2_quad_lin_neg2c_congr_trunc_shift env.toEnvironment (qConst := qConst)
      (c1 := slopeD * 3) (c2 := 0) (cBias := cBias) hqr hk.1 hx1.1 hx2.1
    have hcon' : listWordSum env.toEnvironment (qrows ++ nafPow2Rows (negModConst .pow2 32 qConst) (truncPow2 (by simp [pow2W]) k.p2) ++
        nafPow2Rows (negModConst .pow2 32 (slopeD * 3)) (truncPow2 (by simp [pow2W]) x1.p2) ++
        nafPow2Rows (negModConst .pow2 32 0) (truncPow2 (by simp [pow2W]) x2.p2)) -
        (nafPow2Bias 32 (negModConst .pow2 32 qConst) + nafPow2Bias 32 (negModConst .pow2 32 (slopeD * 3)) +
          nafPow2Bias 32 (negModConst .pow2 32 0) - cBias) ≡
        va * vb - (qConst : ℤ) * vk - ((slopeD * 3 : ℕ) : ℤ) * vx1 + cBias [ZMOD (modVal .pow2 32 : ℤ)] := by
      simpa [Nat.cast_zero, zero_mul, sub_zero] using hcon
    rw [hzero] at hcon'
    exact Int.modEq_zero_iff_dvd.mp hcon')) fun _ _ => ?_
  refine completeJudge.bind (assertPairMulQuadLinNeg2CZeroSkipC1_complete env skip pairWs_pos pairWs_allC1
    a.pairs b.pairs k.pairs x1.pairs x2.pairs qConst cBias va vb vk vx1 vx2
    ha.2.1 hb.2.1 hk.2.1 hx1.2.1 hx2.2.1 hzero) fun _ _ => ?_
  exact assertFermMulQuadLinNeg2CZeroC1List_complete env fermWs_pos fermWs_allC1
    a.ferms b.ferms k.ferms x1.ferms qConst cBias va vb vk vx1
    ha.2.2 hb.2.2 hk.2.2 hx1.2.2 hzero

end GF2BatchTileTree.HighWindow
