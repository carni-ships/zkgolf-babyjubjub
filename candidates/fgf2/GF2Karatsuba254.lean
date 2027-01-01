import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Karatsuba

/-!
# Recursive Karatsuba Multiplier & Squarer (256-bit / 254-bit)

- `karatsubaMul d`: `16 * 2^d`-bit exact multiplier (`d = 4` → 256×256 in ~51.5k ANDs).
- `karatsubaSqr d`: `16 * 2^d`-bit exact squarer (`d = 4` → 256² in ~29.2k ANDs).
- `mul254`, `sqr254`: exact 254-bit wrappers returning `Word 508`.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Karatsuba254

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Karatsuba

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

/-- Given `z0, z2 : Word (2 * m)` and `z1 : Word (2 * m + 2)` with `z0 + z2 ≤ z1` and
    `z0 + 2^m * (z1 - z0 - z2) + 2^(2*m) * z2 < 2^(4*m)`, computes the exact `Word (4 * m)`
    using `7 * m + 2` ANDs (for `m ≥ 2`). -/
def karatsubaCombine (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 2)) : Circuit K (Word (4 * m)) := do
  let (z02_lo, c02) ← rippleAddCin z0 z2 0
  let z02 : Word (2 * m + 2) := (z02_lo.push c02).push 0
  let (mid, _) ← subWord z1 z02
  let z0_lo := sliceWord z0 0 m (by omega)
  let z0_hi := sliceWord z0 m m (by omega)
  let hi_base : Word (3 * m) := (z0_hi ++ z2).cast (by omega)
  let mid_pad : Word (3 * m) := (zextWord mid (m - 2)).cast (by omega)
  let (out_hi, _) ← rippleAddCin hi_base mid_pad 0
  pure ((z0_lo ++ out_hi).cast (by omega))

theorem karatsubaCombine_cost (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 2)) :
    CostIs (karatsubaCombine m hm z0 z2 z1) ⟨7 * m + 2, 7 * m + 2⟩ :=
  costIs_eq
    (CostIs.bind (rippleAddCin_cost z0 z2 0) fun _ =>
     CostIs.bind (subWord_cost z1 _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
     CostIs.pure _)
    (by simp [count_add_zero, count_add_mk]; ring)

theorem karatsubaCombine_elab (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 2)) :
    ElabSpec (karatsubaCombine m hm z0 z2 z1) (7 * m + 2) :=
  ElabSpec.eq
    (ElabSpec.bind (rippleAddCin_elab z0 z2 0) fun _ =>
     ElabSpec.bind (subWord_elab z1 _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
     ElabSpec.pure _)
    (by omega)

theorem karatsubaCombine_checked {aff : Prop} (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 2))
    (h0 : aff → GF2Core.AffineW z0) (h2 : aff → GF2Core.AffineW z2)
    (h1 : aff → GF2Core.AffineW z1) :
    Checked aff (karatsubaCombine m hm z0 z2 z1) GF2Core.AffineW :=
  Checked.bind (rippleAddCin_checked z0 z2 0 h0 h2 (fun _ => affine_const 0)) fun r02 hr02 =>
  Checked.bind (subWord_checked z1 ((r02.1.push r02.2).push 0) h1
    (fun h => affine_push (affine_push (hr02 h).1 (hr02 h).2) (affine_const 0))) fun rmid hmid =>
  Checked.bind (rippleAddCin_checked
    ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m))
    ((zextWord rmid.1 (m - 2)).cast (by omega) : Word (3 * m)) 0
    (fun h => affine_cast (affine_append (affine_sliceWord (h0 h) m m (by omega)) (h2 h)) _)
    (fun h => affine_cast (affine_zextWord (hmid h).1 (m - 2)) _)
    (fun _ => affine_const 0)) fun rhi hhi =>
  Checked.pure _ fun h =>
    affine_cast (affine_append (affine_sliceWord (h0 h) 0 m (by omega)) (hhi h).1) _

theorem karatsubaCombine_safe {k : ℕ} (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 2))
    (h0 : ReadsW k z0) (h2 : ReadsW k z2) (h1 : ReadsW k z1) :
    Safe k (karatsubaCombine m hm z0 z2 z1) (fun k' out => ReadsW k' out) :=
  Safe.bind (rippleAddCin_safe z0 z2 0 h0 h2 (Reads.const k 0)) fun k1 hk1 r02 hr02 =>
  Safe.bind (subWord_safe z1 ((r02.1.push r02.2).push 0)
    (fun i hi => (h1 i hi).mono hk1)
    (reads_push (reads_push hr02.1 hr02.2) (Reads.const k1 0))) fun k2 hk2 rmid hmid =>
  Safe.bind (rippleAddCin_safe
    ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m))
    ((zextWord rmid.1 (m - 2)).cast (by omega) : Word (3 * m)) 0
    (reads_cast (reads_append (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hk1 hk2)) m m (by omega))
      (fun i hi => (h2 i hi).mono (le_trans hk1 hk2))) _)
    (reads_cast (reads_zextWord hmid.1 (m - 2)) _)
    (Reads.const k2 0)) fun _ hk3 rhi hhi =>
  Safe.pure _ fun _ hk4 =>
    reads_cast (reads_append
      (reads_sliceWord (fun i hi => (h0 i hi).mono (le_trans hk1 (le_trans hk2 (le_trans hk3 hk4)))) 0 m (by omega))
      (fun i hi => (hhi.1 i hi).mono hk4)) _

private theorem karatsubaCombine_arith (env : Environment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 2))
    (r02 : Word (2 * m) × Wire) (rmid : Word (2 * m + 2) × Wire) (rhi : Word (3 * m) × Wire)
    (hle : wordVal env z0 + wordVal env z2 ≤ wordVal env z1)
    (hlt : wordVal env z0 + 2 ^ m * (wordVal env z1 - (wordVal env z0 + wordVal env z2)) +
      2 ^ (2 * m) * wordVal env z2 < 2 ^ (4 * m))
    (hr02 : wordVal env z0 + wordVal env z2 + ((0 : Wire).eval env).val =
      wordVal env r02.1 + 2 ^ (2 * m) * (r02.2.eval env).val)
    (hmid : wordVal env z1 + 2 ^ (2 * m + 2) =
      wordVal env rmid.1 + wordVal env ((r02.1.push r02.2).push 0) +
      2 ^ (2 * m + 2) * (rmid.2.eval env).val)
    (hhi : wordVal env ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m)) +
      wordVal env ((zextWord rmid.1 (m - 2)).cast (by omega) : Word (3 * m)) + ((0 : Wire).eval env).val =
      wordVal env rhi.1 + 2 ^ (3 * m) * (rhi.2.eval env).val) :
    wordVal env ((sliceWord z0 0 m (by omega) ++ rhi.1).cast (by omega) : Word (4 * m)) =
      wordVal env z0 + 2 ^ m * (wordVal env z1 - (wordVal env z0 + wordVal env z2)) +
      2 ^ (2 * m) * wordVal env z2 := by
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hr02 hhi
  have hz02 : wordVal env ((r02.1.push r02.2).push 0) = wordVal env z0 + wordVal env z2 := by
    rw [wordVal_push, wordVal_push]; simp only [Expression.eval, ZMod.val_zero, Nat.mul_zero, add_zero]
    exact hr02.symm
  rw [hz02] at hmid
  have hz1_lt := wordVal_lt env z1
  have hmid_lt := wordVal_lt env rmid.1
  have hmid_val : wordVal env rmid.1 = wordVal env z1 - (wordVal env z0 + wordVal env z2) := by
    have hcb : (rmid.2.eval env).val = 1 := by
      rcases f2_cases (rmid.2.eval env) with h0 | h1
      · rw [h0] at hmid; simp at hmid; omega
      · rw [h1]; decide
    rw [hcb, Nat.mul_one] at hmid
    omega
  have hz0_split : wordVal env z0 =
      wordVal env (sliceWord z0 0 m (by omega)) + 2 ^ m * wordVal env (sliceWord z0 m m (by omega)) := by
    have hsp := wordVal_slice_split env z0 0 m m (by omega)
    have hfull : wordVal env (sliceWord z0 0 (m + m) (by omega)) = wordVal env z0 := by
      have heq : m + m = 2 * m := by omega
      calc wordVal env (sliceWord z0 0 (m + m) (by omega))
          = wordVal env ((sliceWord z0 0 (m + m) (by omega)).cast heq) := (wordVal_cast env _ heq).symm
        _ = wordVal env z0 := by apply wordVal_ext; intro i hi; simp [sliceWord]
    simpa [hfull] using hsp
  rw [wordVal_cast, wordVal_append, wordVal_cast, wordVal_zextWord, hmid_val] at hhi
  have hbase_lt : wordVal env (sliceWord z0 m m (by omega)) + 2 ^ m * wordVal env z2 +
      (wordVal env z1 - (wordVal env z0 + wordVal env z2)) < 2 ^ (3 * m) := by
    have hpow4 : 2 ^ (4 * m) = 2 ^ m * 2 ^ (3 * m) := by rw [← pow_add]; congr 1; omega
    have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
    have hlo_nonneg : 0 ≤ wordVal env (sliceWord z0 0 m (by omega)) := Nat.zero_le _
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    nlinarith
  have hc_hi : (rhi.2.eval env).val = 0 := by
    by_contra hne
    have hge : 1 ≤ (rhi.2.eval env).val := by omega
    have : 2 ^ (3 * m) ≤ 2 ^ (3 * m) * (rhi.2.eval env).val := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hc_hi, Nat.mul_zero, add_zero] at hhi
  rw [wordVal_cast, wordVal_append, ← hhi]
  have hpow2 : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [← pow_add]; congr 1; omega
  rw [hz0_split, hpow2]; ring

theorem karatsubaCombine_sound (env : Environment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 2))
    (hle : wordVal env z0 + wordVal env z2 ≤ wordVal env z1)
    (hlt : wordVal env z0 + 2 ^ m * (wordVal env z1 - (wordVal env z0 + wordVal env z2)) +
      2 ^ (2 * m) * wordVal env z2 < 2 ^ (4 * m)) :
    soundJudge env (karatsubaCombine m hm z0 z2 z1) (fun out =>
      wordVal env out = wordVal env z0 + 2 ^ m * (wordVal env z1 - (wordVal env z0 + wordVal env z2)) +
        2 ^ (2 * m) * wordVal env z2) :=
  soundJudge.bind (rippleAddCin_sound env z0 z2 0) fun r02 hr02 =>
  soundJudge.bind (subWord_sound env z1 ((r02.1.push r02.2).push 0)) fun rmid hmid =>
  soundJudge.bind (rippleAddCin_sound env
    ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m))
    ((zextWord rmid.1 (m - 2)).cast (by omega) : Word (3 * m)) 0) fun rhi hhi =>
  soundJudge.pure _ (karatsubaCombine_arith env m hm z0 z2 z1 r02 rmid rhi hle hlt hr02 hmid hhi)

theorem karatsubaCombine_complete (env : ProverEnvironment K) (m : ℕ) (hm : 2 ≤ m)
    (z0 z2 : Word (2 * m)) (z1 : Word (2 * m + 2))
    (hle : wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 ≤ wordVal env.toEnvironment z1)
    (hlt : wordVal env.toEnvironment z0 +
      2 ^ m * (wordVal env.toEnvironment z1 - (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2)) +
      2 ^ (2 * m) * wordVal env.toEnvironment z2 < 2 ^ (4 * m)) :
    completeJudge env (karatsubaCombine m hm z0 z2 z1) (fun out =>
      wordVal env.toEnvironment out =
        wordVal env.toEnvironment z0 +
        2 ^ m * (wordVal env.toEnvironment z1 - (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2)) +
        2 ^ (2 * m) * wordVal env.toEnvironment z2) :=
  completeJudge.bind (rippleAddCin_complete env z0 z2 0) fun r02 hr02 =>
  completeJudge.bind (subWord_complete env z1 ((r02.1.push r02.2).push 0)) fun rmid hmid =>
  completeJudge.bind (rippleAddCin_complete env
    ((sliceWord z0 m m (by omega) ++ z2).cast (by omega) : Word (3 * m))
    ((zextWord rmid.1 (m - 2)).cast (by omega) : Word (3 * m)) 0) fun rhi hhi =>
  completeJudge.pure _ (karatsubaCombine_arith env.toEnvironment m hm z0 z2 z1 r02 rmid rhi hle hlt hr02 hmid hhi)

/-! ## 2. `karatsubaMul`: `16 * 2^d`-bit recursive Karatsuba multiplier -/

abbrev wLen (d : ℕ) : ℕ := 16 * 2 ^ d

theorem wLen_ge_16 (d : ℕ) : 16 ≤ wLen d := by
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; simp only [wLen]; omega

theorem wLen_succ (d : ℕ) : wLen (d + 1) = 2 * wLen d := by
  simp only [wLen, pow_succ']; ring

def karatsubaMulCost : ℕ → ℕ
  | 0 => schoolMul16Cost
  | d + 1 => 3 * karatsubaMulCost d + 13 * wLen d + 6

def karatsubaMul : (d : ℕ) → Word (wLen d) → Word (wLen d) → Circuit K (Word (2 * wLen d))
  | 0, a, b => schoolMul16 a b
  | d + 1, a, b => do
    let m := wLen d
    let a0 := sliceWord a 0 m (by rw [wLen_succ]; omega)
    let a1 := sliceWord a m m (by rw [wLen_succ]; omega)
    let b0 := sliceWord b 0 m (by rw [wLen_succ]; omega)
    let b1 := sliceWord b m m (by rw [wLen_succ]; omega)
    let z0 ← karatsubaMul d a0 b0
    let z2 ← karatsubaMul d a1 b1
    let (sa_lo, ca) ← rippleAddCin a0 a1 0
    let (sb_lo, cb) ← rippleAddCin b0 b1 0
    let p_lo ← karatsubaMul d sa_lo sb_lo
    let t1 ← maskWord ca sb_lo
    let t2 ← maskWord cb sa_lo
    let c12 ← andGate ca cb
    let (t12, c_t) ← rippleAddCin t1 t2 0
    let (ch0, ch1) ← halfAdder c_t c12
    let extra : Word (m + 2) := (t12.push ch0).push ch1
    let p_bot := sliceWord p_lo 0 m (by omega)
    let p_top := zextWord (sliceWord p_lo m m (by omega)) 2
    let (z1_top, _) ← rippleAddCin p_top extra 0
    let z1 : Word (2 * m + 2) := (p_bot ++ z1_top).cast (by omega)
    let res ← karatsubaCombine m (by have := wLen_ge_16 d; omega) z0 z2 z1
    pure (res.cast (by rw [wLen_succ]; omega))

theorem karatsubaMul_cost : ∀ (d : ℕ) (a b : Word (wLen d)),
    CostIs (karatsubaMul d a b) ⟨karatsubaMulCost d, karatsubaMulCost d⟩
  | 0, a, b => schoolMul16_cost a b
  | d + 1, a, b =>
    costIs_eq
      (CostIs.bind (karatsubaMul_cost d _ _) fun _ =>
       CostIs.bind (karatsubaMul_cost d _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (karatsubaMul_cost d _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (andGate_cost _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (halfAdder_cost _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (karatsubaCombine_cost (wLen d) _ _ _ _) fun _ =>
       CostIs.pure _)
      (by simp [karatsubaMulCost, count_add_zero, count_add_mk]; ring)

theorem karatsubaMul_elab : ∀ (d : ℕ) (a b : Word (wLen d)),
    ElabSpec (karatsubaMul d a b) (karatsubaMulCost d)
  | 0, a, b => schoolMul16_elab a b
  | d + 1, a, b =>
    ElabSpec.eq
      (ElabSpec.bind (karatsubaMul_elab d _ _) fun _ =>
       ElabSpec.bind (karatsubaMul_elab d _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (karatsubaMul_elab d _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (andGate_elab _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (halfAdder_elab _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (karatsubaCombine_elab (wLen d) _ _ _ _) fun _ =>
       ElabSpec.pure _)
      (by simp [karatsubaMulCost]; ring)

theorem karatsubaMul_checked {aff : Prop} : ∀ (d : ℕ) (a b : Word (wLen d)),
    (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW b) →
    Checked aff (karatsubaMul d a b) GF2Core.AffineW
  | 0, a, b, ha, hb => schoolMul16_checked a b ha hb
  | d + 1, a, b, ha, hb =>
    let ha0 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) 0 (wLen d) (by rw [wLen_succ]; omega)
    let ha1 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) (wLen d) (wLen d) (by rw [wLen_succ]; omega)
    let hb0 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (hb h) 0 (wLen d) (by rw [wLen_succ]; omega)
    let hb1 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (hb h) (wLen d) (wLen d) (by rw [wLen_succ]; omega)
    Checked.bind (karatsubaMul_checked d _ _ ha0 hb0) fun z0 hz0 =>
    Checked.bind (karatsubaMul_checked d _ _ ha1 hb1) fun z2 hz2 =>
    Checked.bind (rippleAddCin_checked _ _ 0 ha0 ha1 (fun _ => affine_const 0)) fun rsa hrsa =>
    Checked.bind (rippleAddCin_checked _ _ 0 hb0 hb1 (fun _ => affine_const 0)) fun rsb hrsb =>
    Checked.bind (karatsubaMul_checked d rsa.1 rsb.1 (fun h => (hrsa h).1) (fun h => (hrsb h).1)) fun plo hplo =>
    Checked.bind (maskWord_checked rsa.2 rsb.1 (fun h => (hrsa h).2) (fun h => (hrsb h).1)) fun t1 ht1 =>
    Checked.bind (maskWord_checked rsb.2 rsa.1 (fun h => (hrsb h).2) (fun h => (hrsa h).1)) fun t2 ht2 =>
    Checked.bind (andGate_checked rsa.2 rsb.2 (fun h => (hrsa h).2) (fun h => (hrsb h).2)) fun c12 hc12 =>
    Checked.bind (rippleAddCin_checked t1 t2 0 ht1 ht2 (fun _ => affine_const 0)) fun rt12 hrt12 =>
    Checked.bind (halfAdder_checked rt12.2 c12 (fun h => (hrt12 h).2) hc12) fun rch hrch =>
    Checked.bind (rippleAddCin_checked
      (zextWord (sliceWord plo (wLen d) (wLen d) (by omega)) 2)
      ((rt12.1.push rch.1).push rch.2) 0
      (fun h => affine_zextWord (affine_sliceWord (hplo h) (wLen d) (wLen d) (by omega)) 2)
      (fun h => affine_push (affine_push (hrt12 h).1 (hrch h).1) (hrch h).2)
      (fun _ => affine_const 0)) fun rz1 hrz1 =>
    Checked.bind (karatsubaCombine_checked (wLen d) _ z0 z2
      ((sliceWord plo 0 (wLen d) (by omega) ++ rz1.1).cast (by omega))
      hz0 hz2 (fun h => affine_cast (affine_append (affine_sliceWord (hplo h) 0 (wLen d) (by omega)) (hrz1 h).1) _))
      fun res hres =>
    Checked.pure _ fun h => affine_cast (hres h) _

theorem karatsubaMul_safe : ∀ (d : ℕ) {k : ℕ} (a b : Word (wLen d)),
    ReadsW k a → ReadsW k b → Safe k (karatsubaMul d a b) (fun k' out => ReadsW k' out)
  | 0, _, a, b, ha, hb => schoolMul16_safe a b ha hb
  | d + 1, k, a, b, ha, hb =>
    let ha0 := reads_sliceWord ha 0 (wLen d) (by rw [wLen_succ]; omega)
    let ha1 := reads_sliceWord ha (wLen d) (wLen d) (by rw [wLen_succ]; omega)
    let hb0 := reads_sliceWord hb 0 (wLen d) (by rw [wLen_succ]; omega)
    let hb1 := reads_sliceWord hb (wLen d) (wLen d) (by rw [wLen_succ]; omega)
    Safe.bind (karatsubaMul_safe d _ _ ha0 hb0) fun k1 hk1 z0 hz0 =>
    Safe.bind (karatsubaMul_safe d _ _ (fun i hi => (ha1 i hi).mono hk1)
      (fun i hi => (hb1 i hi).mono hk1)) fun k2 hk2 z2 hz2 =>
    Safe.bind (rippleAddCin_safe _ _ 0 (fun i hi => (ha0 i hi).mono (le_trans hk1 hk2))
      (fun i hi => (ha1 i hi).mono (le_trans hk1 hk2)) (Reads.const k2 0)) fun k3 hk3 rsa hrsa =>
    Safe.bind (rippleAddCin_safe _ _ 0 (fun i hi => (hb0 i hi).mono (le_trans hk1 (le_trans hk2 hk3)))
      (fun i hi => (hb1 i hi).mono (le_trans hk1 (le_trans hk2 hk3))) (Reads.const k3 0)) fun k4 hk4 rsb hrsb =>
    Safe.bind (karatsubaMul_safe d rsa.1 rsb.1 (fun i hi => (hrsa.1 i hi).mono hk4) hrsb.1) fun k5 hk5 plo hplo =>
    Safe.bind (maskWord_safe rsa.2 rsb.1 (hrsa.2.mono (le_trans hk4 hk5))
      (fun i hi => (hrsb.1 i hi).mono hk5)) fun k6 hk6 t1 ht1 =>
    Safe.bind (maskWord_safe rsb.2 rsa.1 (hrsb.2.mono (le_trans hk5 hk6))
      (fun i hi => (hrsa.1 i hi).mono (le_trans hk4 (le_trans hk5 hk6)))) fun k7 hk7 t2 ht2 =>
    Safe.bind (andGate_safe rsa.2 rsb.2 (hrsa.2.mono (le_trans hk4 (le_trans hk5 (le_trans hk6 hk7))))
      (hrsb.2.mono (le_trans hk5 (le_trans hk6 hk7)))) fun k8 hk8 c12 hc12 =>
    Safe.bind (rippleAddCin_safe t1 t2 0 (fun i hi => (ht1 i hi).mono (le_trans hk7 hk8))
      (fun i hi => (ht2 i hi).mono hk8) (Reads.const k8 0)) fun k9 hk9 rt12 hrt12 =>
    Safe.bind (halfAdder_safe rt12.2 c12 hrt12.2 (hc12.mono hk9)) fun k10 hk10 rch hrch =>
    Safe.bind (rippleAddCin_safe
      (zextWord (sliceWord plo (wLen d) (wLen d) (by omega)) 2)
      ((rt12.1.push rch.1).push rch.2) 0
      (reads_zextWord (reads_sliceWord (fun i hi => (hplo i hi).mono
        (le_trans hk6 (le_trans hk7 (le_trans hk8 (le_trans hk9 hk10))))) (wLen d) (wLen d) (by omega)) 2)
      (reads_push (reads_push (fun i hi => (hrt12.1 i hi).mono hk10) hrch.1) hrch.2)
      (Reads.const k10 0)) fun k11 hk11 rz1 hrz1 =>
    Safe.bind (karatsubaCombine_safe (wLen d) _ z0 z2
      ((sliceWord plo 0 (wLen d) (by omega) ++ rz1.1).cast (by omega))
      (fun i hi => (hz0 i hi).mono (le_trans hk2 (le_trans hk3 (le_trans hk4 (le_trans hk5
        (le_trans hk6 (le_trans hk7 (le_trans hk8 (le_trans hk9 (le_trans hk10 hk11))))))))))
      (fun i hi => (hz2 i hi).mono (le_trans hk3 (le_trans hk4 (le_trans hk5
        (le_trans hk6 (le_trans hk7 (le_trans hk8 (le_trans hk9 (le_trans hk10 hk11)))))))))
      (reads_cast (reads_append (reads_sliceWord (fun i hi => (hplo i hi).mono
        (le_trans hk6 (le_trans hk7 (le_trans hk8 (le_trans hk9 (le_trans hk10 hk11)))))) 0 (wLen d) (by omega))
        hrz1.1) _)) fun _ _ res hres =>
    Safe.pure _ fun _ hk12 => reads_cast (fun i hi => (hres i hi).mono hk12) _

private theorem karatsubaMul_z1_val (env : Environment K) (m : ℕ)
    (a0 a1 b0 b1 : Word m)
    (rsa rsb : Word m × Wire) (plo : Word (2 * m))
    (t1 t2 : Word m) (c12 : Wire) (rt12 : Word m × Wire) (rch : Wire × Wire)
    (rz1 : Word (m + 2) × Wire)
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
    (hrch : (rt12.2.eval env).val + (c12.eval env).val =
      (rch.1.eval env).val + 2 * (rch.2.eval env).val)
    (hrz1 : wordVal env (zextWord (sliceWord plo m m (by omega)) 2) +
      wordVal env ((rt12.1.push rch.1).push rch.2) + ((0 : Wire).eval env).val =
      wordVal env rz1.1 + 2 ^ (m + 2) * (rz1.2.eval env).val) :
    wordVal env ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) =
      (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) := by
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hrsa hrsb hrt12 hrz1
  have hc12_val : (c12.eval env).val = (rsa.2.eval env).val * (rsb.2.eval env).val := by
    rw [hc12, f2_and_val]
  have hextra : wordVal env ((rt12.1.push rch.1).push rch.2) =
      (rsa.2.eval env).val * wordVal env rsb.1 + (rsb.2.eval env).val * wordVal env rsa.1 +
      2 ^ m * ((rsa.2.eval env).val * (rsb.2.eval env).val) := by
    rw [wordVal_push, wordVal_push, pow_succ']
    have h1 : 2 ^ m * ((rt12.2.eval env).val + (c12.eval env).val) =
        2 ^ m * ((rch.1.eval env).val + 2 * (rch.2.eval env).val) := by rw [hrch]
    rw [hc12_val] at h1
    linarith [ht1, ht2, hrt12]
  have hplo_sp : wordVal env plo =
      wordVal env (sliceWord plo 0 m (by omega)) + 2 ^ m * wordVal env (sliceWord plo m m (by omega)) := by
    have hsp := wordVal_slice_split env plo 0 m m (by omega)
    have hfull : wordVal env (sliceWord plo 0 (m + m) (by omega)) = wordVal env plo := by
      have heq : m + m = 2 * m := by omega
      calc wordVal env (sliceWord plo 0 (m + m) (by omega))
          = wordVal env ((sliceWord plo 0 (m + m) (by omega)).cast heq) := (wordVal_cast env _ heq).symm
        _ = wordVal env plo := by apply wordVal_ext; intro i hi; simp [sliceWord]
    simpa [hfull] using hsp
  have hprod_eq : (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) =
      wordVal env (sliceWord plo 0 m (by omega)) +
      2 ^ m * (wordVal env (sliceWord plo m m (by omega)) +
        wordVal env ((rt12.1.push rch.1).push rch.2)) := by
    rw [hrsa, hrsb, hextra]
    have h2 : wordVal env (sliceWord plo 0 m (by omega)) +
        2 ^ m * wordVal env (sliceWord plo m m (by omega)) =
        wordVal env rsa.1 * wordVal env rsb.1 := by rw [← hplo_sp, hplo]
    have hmul : (wordVal env rsa.1 + 2 ^ m * (rsa.2.eval env).val) *
        (wordVal env rsb.1 + 2 ^ m * (rsb.2.eval env).val) =
        wordVal env rsa.1 * wordVal env rsb.1 +
        2 ^ m * ((rsa.2.eval env).val * wordVal env rsb.1 +
                 (rsb.2.eval env).val * wordVal env rsa.1 +
                 2 ^ m * ((rsa.2.eval env).val * (rsb.2.eval env).val)) := by ring
    linarith
  have hprod_lt : (wordVal env a0 + wordVal env a1) * (wordVal env b0 + wordVal env b1) <
      2 ^ (2 * m + 2) := by
    have ha0 := wordVal_lt env a0; have ha1 := wordVal_lt env a1
    have hb0 := wordVal_lt env b0; have hb1 := wordVal_lt env b1
    have hpow : 2 ^ (2 * m + 2) = (2 * 2 ^ m) * (2 * 2 ^ m) := by
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add, pow_succ']
    rw [hpow]
    exact Nat.mul_lt_mul'' (by omega) (by omega)
  rw [wordVal_zextWord] at hrz1
  have hc_z1 : (rz1.2.eval env).val = 0 := by
    by_contra hne
    have hge : 1 ≤ (rz1.2.eval env).val := by omega
    have hpow : 2 ^ (2 * m + 2) = 2 ^ m * 2 ^ (m + 2) := by rw [← pow_add, show m + (m + 2) = 2 * m + 2 by omega]
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hbig : 2 ^ (m + 2) ≤ wordVal env (sliceWord plo m m (by omega)) +
        wordVal env ((rt12.1.push rch.1).push rch.2) := by
      have : 2 ^ (m + 2) ≤ 2 ^ (m + 2) * (rz1.2.eval env).val := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hbig2 : 2 ^ (2 * m + 2) ≤ 2 ^ m * (wordVal env (sliceWord plo m m (by omega)) +
        wordVal env ((rt12.1.push rch.1).push rch.2)) := by
      rw [hpow]; exact Nat.mul_le_mul_left _ hbig
    omega
  rw [hc_z1, Nat.mul_zero, add_zero] at hrz1
  rw [wordVal_cast, wordVal_append, ← hrz1, hprod_eq]

private theorem wordVal_split_double (env : Environment K) (d : ℕ) (w : Word (wLen (d + 1))) :
    wordVal env w =
      wordVal env (sliceWord w 0 (wLen d) (by rw [wLen_succ]; omega)) +
      2 ^ (wLen d) * wordVal env (sliceWord w (wLen d) (wLen d) (by rw [wLen_succ]; omega)) := by
  have hsp := wordVal_slice_split env w 0 (wLen d) (wLen d) (by rw [wLen_succ]; omega)
  have hfull : wordVal env (sliceWord w 0 (wLen d + wLen d) (by rw [wLen_succ]; omega)) = wordVal env w := by
    have heq : wLen d + wLen d = wLen (d + 1) := by rw [wLen_succ]; omega
    calc wordVal env (sliceWord w 0 (wLen d + wLen d) (by rw [wLen_succ]; omega))
        = wordVal env ((sliceWord w 0 (wLen d + wLen d) (by rw [wLen_succ]; omega)).cast heq) :=
            (wordVal_cast env _ heq).symm
      _ = wordVal env w := by apply wordVal_ext; intro i hi; simp [sliceWord]
  simpa [hfull] using hsp

theorem karatsubaMul_sound (env : Environment K) :
    ∀ (d : ℕ) (a b : Word (wLen d)),
      soundJudge env (karatsubaMul d a b) (fun out =>
        wordVal env out = wordVal env a * wordVal env b)
  | 0, a, b => schoolMul16_sound env a b
  | d + 1, a, b =>
    let m := wLen d
    soundJudge.bind (karatsubaMul_sound env d _ _) fun z0 hz0 =>
    soundJudge.bind (karatsubaMul_sound env d _ _) fun z2 hz2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rsa hrsa =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rsb hrsb =>
    soundJudge.bind (karatsubaMul_sound env d rsa.1 rsb.1) fun plo hplo =>
    soundJudge.bind (maskWord_sound env rsa.2 rsb.1) fun t1 ht1 =>
    soundJudge.bind (maskWord_sound env rsb.2 rsa.1) fun t2 ht2 =>
    soundJudge.bind (andGate_sound env rsa.2 rsb.2) fun c12 hc12 =>
    soundJudge.bind (rippleAddCin_sound env t1 t2 0) fun rt12 hrt12 =>
    soundJudge.bind (halfAdder_sound env rt12.2 c12) fun rch hrch =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rz1 hrz1 =>
    have hz1 := karatsubaMul_z1_val env m _ _ _ _ rsa rsb plo t1 t2 c12 rt12 rch rz1
      hrsa hrsb hplo ht1 ht2 hc12 hrt12 hrch hrz1
    have hle : wordVal env z0 + wordVal env z2 ≤
        wordVal env ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) := by
      rw [hz0, hz2, hz1]; nlinarith
    have hkar : wordVal env z0 +
        2 ^ m * (wordVal env ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) -
          (wordVal env z0 + wordVal env z2)) +
        2 ^ (2 * m) * wordVal env z2 = wordVal env a * wordVal env b := by
      rw [hz0, hz2, hz1, wordVal_split_double env d a, wordVal_split_double env d b]
      have hsub : (wordVal env (sliceWord a 0 m (by rw [wLen_succ]; omega)) +
            wordVal env (sliceWord a m m (by rw [wLen_succ]; omega))) *
          (wordVal env (sliceWord b 0 m (by rw [wLen_succ]; omega)) +
            wordVal env (sliceWord b m m (by rw [wLen_succ]; omega))) -
          (wordVal env (sliceWord a 0 m (by rw [wLen_succ]; omega)) *
            wordVal env (sliceWord b 0 m (by rw [wLen_succ]; omega)) +
           wordVal env (sliceWord a m m (by rw [wLen_succ]; omega)) *
            wordVal env (sliceWord b m m (by rw [wLen_succ]; omega))) =
          wordVal env (sliceWord a 0 m (by rw [wLen_succ]; omega)) *
            wordVal env (sliceWord b m m (by rw [wLen_succ]; omega)) +
          wordVal env (sliceWord a m m (by rw [wLen_succ]; omega)) *
            wordVal env (sliceWord b 0 m (by rw [wLen_succ]; omega)) := by
        apply Nat.sub_eq_of_eq_add; ring
      rw [hsub, show 2 ^ (2 * m) = 2 ^ m * 2 ^ m by rw [← pow_add]; congr 1; omega]; ring
    have hlt : wordVal env z0 +
        2 ^ m * (wordVal env ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) -
          (wordVal env z0 + wordVal env z2)) +
        2 ^ (2 * m) * wordVal env z2 < 2 ^ (4 * m) := by
      rw [hkar]
      have ha := wordVal_lt env a; have hb := wordVal_lt env b
      calc wordVal env a * wordVal env b < 2 ^ wLen (d + 1) * 2 ^ wLen (d + 1) :=
            Nat.mul_lt_mul'' ha hb
        _ = 2 ^ (4 * m) := by rw [← pow_add, wLen_succ]; congr 1; omega
    soundJudge.bind (karatsubaCombine_sound env m _ z0 z2 _ hle hlt) fun res hres =>
    soundJudge.pure _ (by rw [wordVal_cast, hres, hkar])

theorem karatsubaMul_complete (env : ProverEnvironment K) :
    ∀ (d : ℕ) (a b : Word (wLen d)),
      completeJudge env (karatsubaMul d a b) (fun out =>
        wordVal env.toEnvironment out = wordVal env.toEnvironment a * wordVal env.toEnvironment b)
  | 0, a, b => schoolMul16_complete env a b
  | d + 1, a, b =>
    let m := wLen d
    completeJudge.bind (karatsubaMul_complete env d _ _) fun z0 hz0 =>
    completeJudge.bind (karatsubaMul_complete env d _ _) fun z2 hz2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rsa hrsa =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rsb hrsb =>
    completeJudge.bind (karatsubaMul_complete env d rsa.1 rsb.1) fun plo hplo =>
    completeJudge.bind (maskWord_complete env rsa.2 rsb.1) fun t1 ht1 =>
    completeJudge.bind (maskWord_complete env rsb.2 rsa.1) fun t2 ht2 =>
    completeJudge.bind (andGate_complete env rsa.2 rsb.2) fun c12 hc12 =>
    completeJudge.bind (rippleAddCin_complete env t1 t2 0) fun rt12 hrt12 =>
    completeJudge.bind (halfAdder_complete env rt12.2 c12) fun rch hrch =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rz1 hrz1 =>
    have hz1 := karatsubaMul_z1_val env.toEnvironment m _ _ _ _ rsa rsb plo t1 t2 c12 rt12 rch rz1
      hrsa hrsb hplo ht1 ht2 hc12 hrt12 hrch hrz1
    have hle : wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 ≤
        wordVal env.toEnvironment ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) := by
      rw [hz0, hz2, hz1]; nlinarith
    have hkar : wordVal env.toEnvironment z0 +
        2 ^ m * (wordVal env.toEnvironment ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) -
          (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2)) +
        2 ^ (2 * m) * wordVal env.toEnvironment z2 =
        wordVal env.toEnvironment a * wordVal env.toEnvironment b := by
      rw [hz0, hz2, hz1, wordVal_split_double env.toEnvironment d a,
          wordVal_split_double env.toEnvironment d b]
      have hsub : (wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen_succ]; omega)) +
            wordVal env.toEnvironment (sliceWord a m m (by rw [wLen_succ]; omega))) *
          (wordVal env.toEnvironment (sliceWord b 0 m (by rw [wLen_succ]; omega)) +
            wordVal env.toEnvironment (sliceWord b m m (by rw [wLen_succ]; omega))) -
          (wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord b 0 m (by rw [wLen_succ]; omega)) +
           wordVal env.toEnvironment (sliceWord a m m (by rw [wLen_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord b m m (by rw [wLen_succ]; omega))) =
          wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord b m m (by rw [wLen_succ]; omega)) +
          wordVal env.toEnvironment (sliceWord a m m (by rw [wLen_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord b 0 m (by rw [wLen_succ]; omega)) := by
        apply Nat.sub_eq_of_eq_add; ring
      rw [hsub, show 2 ^ (2 * m) = 2 ^ m * 2 ^ m by rw [← pow_add]; congr 1; omega]; ring
    have hlt : wordVal env.toEnvironment z0 +
        2 ^ m * (wordVal env.toEnvironment ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) -
          (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2)) +
        2 ^ (2 * m) * wordVal env.toEnvironment z2 < 2 ^ (4 * m) := by
      rw [hkar]
      have ha := wordVal_lt env.toEnvironment a; have hb := wordVal_lt env.toEnvironment b
      calc wordVal env.toEnvironment a * wordVal env.toEnvironment b
            < 2 ^ wLen (d + 1) * 2 ^ wLen (d + 1) := Nat.mul_lt_mul'' ha hb
        _ = 2 ^ (4 * m) := by rw [← pow_add, wLen_succ]; congr 1; omega
    completeJudge.bind (karatsubaCombine_complete env m _ z0 z2 _ hle hlt) fun res hres =>
    completeJudge.pure _ (by rw [wordVal_cast, hres, hkar])

/-! ## 3. `karatsubaSqr`: `16 * 2^d`-bit recursive Karatsuba squarer -/

def karatsubaSqrCost : ℕ → ℕ
  | 0 => schoolSqr16Cost
  | d + 1 => 3 * karatsubaSqrCost d + 10 * wLen d + 5

def karatsubaSqr : (d : ℕ) → Word (wLen d) → Circuit K (Word (2 * wLen d))
  | 0, a => schoolSqr16 a
  | d + 1, a => do
    let m := wLen d
    let a0 := sliceWord a 0 m (by rw [wLen_succ]; omega)
    let a1 := sliceWord a m m (by rw [wLen_succ]; omega)
    let z0 ← karatsubaSqr d a0
    let z2 ← karatsubaSqr d a1
    let (sa_lo, ca) ← rippleAddCin a0 a1 0
    let p_lo ← karatsubaSqr d sa_lo
    let t ← maskWord ca sa_lo
    let (sm, cm) ← halfAdder (t[m - 1]'(by have := wLen_ge_16 d; omega)) ca
    let extra : Word (m + 2) :=
      (((#v[(0 : Wire)] ++ sliceWord t 0 (m - 1) (by have := wLen_ge_16 d; omega)).push sm).push cm).cast
        (by have := wLen_ge_16 d; omega)
    let p_bot := sliceWord p_lo 0 m (by omega)
    let p_top := zextWord (sliceWord p_lo m m (by omega)) 2
    let (z1_top, _) ← rippleAddCin p_top extra 0
    let z1 : Word (2 * m + 2) := (p_bot ++ z1_top).cast (by omega)
    let res ← karatsubaCombine m (by have := wLen_ge_16 d; omega) z0 z2 z1
    pure (res.cast (by rw [wLen_succ]; omega))

theorem karatsubaSqr_cost : ∀ (d : ℕ) (a : Word (wLen d)),
    CostIs (karatsubaSqr d a) ⟨karatsubaSqrCost d, karatsubaSqrCost d⟩
  | 0, a => schoolSqr16_cost a
  | d + 1, a =>
    costIs_eq
      (CostIs.bind (karatsubaSqr_cost d _) fun _ =>
       CostIs.bind (karatsubaSqr_cost d _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (karatsubaSqr_cost d _) fun _ =>
       CostIs.bind (maskWord_cost _ _) fun _ =>
       CostIs.bind (halfAdder_cost _ _) fun _ =>
       CostIs.bind (rippleAddCin_cost _ _ 0) fun _ =>
       CostIs.bind (karatsubaCombine_cost (wLen d) _ _ _ _) fun _ =>
       CostIs.pure _)
      (by simp [karatsubaSqrCost, count_add_zero, count_add_mk]; ring)

theorem karatsubaSqr_elab : ∀ (d : ℕ) (a : Word (wLen d)),
    ElabSpec (karatsubaSqr d a) (karatsubaSqrCost d)
  | 0, a => schoolSqr16_elab a
  | d + 1, a =>
    ElabSpec.eq
      (ElabSpec.bind (karatsubaSqr_elab d _) fun _ =>
       ElabSpec.bind (karatsubaSqr_elab d _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (karatsubaSqr_elab d _) fun _ =>
       ElabSpec.bind (maskWord_elab _ _) fun _ =>
       ElabSpec.bind (halfAdder_elab _ _) fun _ =>
       ElabSpec.bind (rippleAddCin_elab _ _ 0) fun _ =>
       ElabSpec.bind (karatsubaCombine_elab (wLen d) _ _ _ _) fun _ =>
       ElabSpec.pure _)
      (by simp [karatsubaSqrCost]; ring)

theorem karatsubaSqr_checked {aff : Prop} : ∀ (d : ℕ) (a : Word (wLen d)),
    (aff → GF2Core.AffineW a) → Checked aff (karatsubaSqr d a) GF2Core.AffineW
  | 0, a, ha => schoolSqr16_checked a ha
  | d + 1, a, ha =>
    let m := wLen d
    let ha0 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) 0 m (by rw [wLen_succ]; omega)
    let ha1 : aff → GF2Core.AffineW _ := fun h => affine_sliceWord (ha h) m m (by rw [wLen_succ]; omega)
    Checked.bind (karatsubaSqr_checked d _ ha0) fun z0 hz0 =>
    Checked.bind (karatsubaSqr_checked d _ ha1) fun z2 hz2 =>
    Checked.bind (rippleAddCin_checked _ _ 0 ha0 ha1 (fun _ => affine_const 0)) fun rsa hrsa =>
    Checked.bind (karatsubaSqr_checked d rsa.1 (fun h => (hrsa h).1)) fun plo hplo =>
    Checked.bind (maskWord_checked rsa.2 rsa.1 (fun h => (hrsa h).2) (fun h => (hrsa h).1)) fun t ht =>
    Checked.bind (halfAdder_checked (t[m - 1]'(by have := wLen_ge_16 d; omega)) rsa.2
      (fun h => ht h (m - 1) (by have := wLen_ge_16 d; omega)) (fun h => (hrsa h).2)) fun rsm hrsm =>
    Checked.bind (rippleAddCin_checked
      (zextWord (sliceWord plo m m (by omega)) 2)
      ((((#v[(0 : Wire)] ++ sliceWord t 0 (m - 1) (by have := wLen_ge_16 d; omega)).push rsm.1).push rsm.2).cast _) 0
      (fun h => affine_zextWord (affine_sliceWord (hplo h) m m (by omega)) 2)
      (fun h => affine_cast (affine_push (affine_push
        (affine_append affine_zero1
          (affine_sliceWord (ht h) 0 (m - 1) (by have := wLen_ge_16 d; omega)))
        (hrsm h).1) (hrsm h).2) _)
      (fun _ => affine_const 0)) fun rz1 hrz1 =>
    Checked.bind (karatsubaCombine_checked m _ z0 z2
      ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2))
      hz0 hz2 (fun h => affine_cast (affine_append (affine_sliceWord (hplo h) 0 m (by omega)) (hrz1 h).1) _))
      fun res hres =>
    Checked.pure _ fun h => affine_cast (hres h) _

theorem karatsubaSqr_safe : ∀ (d : ℕ) {k : ℕ} (a : Word (wLen d)),
    ReadsW k a → Safe k (karatsubaSqr d a) (fun k' out => ReadsW k' out)
  | 0, _, a, ha => schoolSqr16_safe a ha
  | d + 1, k, a, ha =>
    let m := wLen d
    let ha0 := reads_sliceWord ha 0 m (by rw [wLen_succ]; omega)
    let ha1 := reads_sliceWord ha m m (by rw [wLen_succ]; omega)
    Safe.bind (karatsubaSqr_safe d _ ha0) fun k1 hk1 z0 hz0 =>
    Safe.bind (karatsubaSqr_safe d _ (fun i hi => (ha1 i hi).mono hk1)) fun k2 hk2 z2 hz2 =>
    Safe.bind (rippleAddCin_safe _ _ 0 (fun i hi => (ha0 i hi).mono (le_trans hk1 hk2))
      (fun i hi => (ha1 i hi).mono (le_trans hk1 hk2)) (Reads.const k2 0)) fun k3 hk3 rsa hrsa =>
    Safe.bind (karatsubaSqr_safe d rsa.1 hrsa.1) fun k4 hk4 plo hplo =>
    Safe.bind (maskWord_safe rsa.2 rsa.1 (hrsa.2.mono hk4)
      (fun i hi => (hrsa.1 i hi).mono hk4)) fun k5 hk5 t ht =>
    Safe.bind (halfAdder_safe (t[m - 1]'(by have := wLen_ge_16 d; omega)) rsa.2
      (ht (m - 1) (by have := wLen_ge_16 d; omega)) (hrsa.2.mono (le_trans hk4 hk5))) fun k6 hk6 rsm hrsm =>
    Safe.bind (rippleAddCin_safe
      (zextWord (sliceWord plo m m (by omega)) 2)
      ((((#v[(0 : Wire)] ++ sliceWord t 0 (m - 1) (by have := wLen_ge_16 d; omega)).push rsm.1).push rsm.2).cast _) 0
      (reads_zextWord (reads_sliceWord (fun i hi => (hplo i hi).mono (le_trans hk5 hk6)) m m (by omega)) 2)
      (reads_cast (reads_push (reads_push
        (reads_append (reads_zero1 k6)
          (reads_sliceWord (fun i hi => (ht i hi).mono hk6) 0 (m - 1) (by have := wLen_ge_16 d; omega)))
        hrsm.1) hrsm.2) _)
      (Reads.const k6 0)) fun k7 hk7 rz1 hrz1 =>
    Safe.bind (karatsubaCombine_safe m _ z0 z2
      ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2))
      (fun i hi => (hz0 i hi).mono (le_trans hk2 (le_trans hk3 (le_trans hk4 (le_trans hk5 (le_trans hk6 hk7))))))
      (fun i hi => (hz2 i hi).mono (le_trans hk3 (le_trans hk4 (le_trans hk5 (le_trans hk6 hk7)))))
      (reads_cast (reads_append (reads_sliceWord (fun i hi => (hplo i hi).mono
        (le_trans hk5 (le_trans hk6 hk7))) 0 m (by omega)) hrz1.1) _)) fun _ _ res hres =>
    Safe.pure _ fun _ hk8 => reads_cast (fun i hi => (hres i hi).mono hk8) _

private theorem karatsubaSqr_z1_val (env : Environment K) (m : ℕ) (hm : 16 ≤ m)
    (a0 a1 : Word m) (rsa : Word m × Wire) (plo : Word (2 * m))
    (t : Word m) (rsm : Wire × Wire) (rz1 : Word (m + 2) × Wire)
    (hrsa : wordVal env a0 + wordVal env a1 + ((0 : Wire).eval env).val =
      wordVal env rsa.1 + 2 ^ m * (rsa.2.eval env).val)
    (hplo : wordVal env plo = wordVal env rsa.1 * wordVal env rsa.1)
    (ht : wordVal env t = (rsa.2.eval env).val * wordVal env rsa.1)
    (hrsm : ((t[m - 1]'(by omega)).eval env).val + (rsa.2.eval env).val =
      (rsm.1.eval env).val + 2 * (rsm.2.eval env).val)
    (hrz1 : wordVal env (zextWord (sliceWord plo m m (by omega)) 2) +
      wordVal env ((((#v[(0 : Wire)] ++ sliceWord t 0 (m - 1) (by omega)).push rsm.1).push rsm.2).cast (by omega) : Word (m + 2)) +
      ((0 : Wire).eval env).val =
      wordVal env rz1.1 + 2 ^ (m + 2) * (rz1.2.eval env).val) :
    wordVal env ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) =
      (wordVal env a0 + wordVal env a1) * (wordVal env a0 + wordVal env a1) := by
  simp only [Expression.eval, ZMod.val_zero, add_zero] at hrsa hrz1
  have ht_sp : wordVal env t =
      wordVal env (sliceWord t 0 (m - 1) (by omega)) +
      2 ^ (m - 1) * ((t[m - 1]'(by omega)).eval env).val := by
    have hsp := wordVal_slice_split env t 0 (m - 1) 1 (by omega)
    have hfull : wordVal env (sliceWord t 0 ((m - 1) + 1) (by omega)) = wordVal env t := by
      have heq : (m - 1) + 1 = m := by omega
      calc wordVal env (sliceWord t 0 ((m - 1) + 1) (by omega))
          = wordVal env ((sliceWord t 0 ((m - 1) + 1) (by omega)).cast heq) := (wordVal_cast env _ heq).symm
        _ = wordVal env t := by apply wordVal_ext; intro i hi; simp [sliceWord]
    have h1b : wordVal env (sliceWord t (0 + (m - 1)) 1 (by omega)) = ((t[m - 1]'(by omega)).eval env).val := by
      rw [wordVal_pop]; simp [wordVal_zero_n, sliceWord]
    rw [hfull, h1b] at hsp; exact hsp
  have hca_sq : (rsa.2.eval env).val * (rsa.2.eval env).val = (rsa.2.eval env).val := by
    rcases f2_cases (rsa.2.eval env) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have hextra : wordVal env ((((#v[(0 : Wire)] ++ sliceWord t 0 (m - 1) (by omega)).push rsm.1).push rsm.2).cast (by omega) : Word (m + 2)) =
      2 * ((rsa.2.eval env).val * wordVal env rsa.1) + 2 ^ m * (rsa.2.eval env).val := by
    rw [wordVal_cast, wordVal_push, wordVal_push, wordVal_append, wordVal_singleton]
    simp only [Expression.eval, ZMod.val_zero, zero_add]
    have hpow1 : 2 ^ (1 + (m - 1)) = 2 ^ m := by congr 1; omega
    have hpow2 : 2 ^ (1 + (m - 1) + 1) = 2 * 2 ^ m := by
      rw [show 1 + (m - 1) + 1 = m + 1 by omega, pow_succ']
    have hpow3 : 2 * 2 ^ (m - 1) = 2 ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hpow1, hpow2]
    have h1 : 2 ^ m * (((t[m - 1]'(by omega)).eval env).val + (rsa.2.eval env).val) =
        2 ^ m * ((rsm.1.eval env).val + 2 * (rsm.2.eval env).val) := by rw [hrsm]
    have h2t : 2 * wordVal env t =
        2 * wordVal env (sliceWord t 0 (m - 1) (by omega)) +
        2 ^ m * ((t[m - 1]'(by omega)).eval env).val := by
      rw [ht_sp, ← hpow3]; ring
    linarith [ht, h2t, h1]
  have hplo_sp : wordVal env plo =
      wordVal env (sliceWord plo 0 m (by omega)) + 2 ^ m * wordVal env (sliceWord plo m m (by omega)) := by
    have hsp := wordVal_slice_split env plo 0 m m (by omega)
    have hfull : wordVal env (sliceWord plo 0 (m + m) (by omega)) = wordVal env plo := by
      have heq : m + m = 2 * m := by omega
      calc wordVal env (sliceWord plo 0 (m + m) (by omega))
          = wordVal env ((sliceWord plo 0 (m + m) (by omega)).cast heq) := (wordVal_cast env _ heq).symm
        _ = wordVal env plo := by apply wordVal_ext; intro i hi; simp [sliceWord]
    simpa [hfull] using hsp
  have hprod_eq : (wordVal env a0 + wordVal env a1) * (wordVal env a0 + wordVal env a1) =
      wordVal env (sliceWord plo 0 m (by omega)) +
      2 ^ m * (wordVal env (sliceWord plo m m (by omega)) +
        wordVal env ((((#v[(0 : Wire)] ++ sliceWord t 0 (m - 1) (by omega)).push rsm.1).push rsm.2).cast (by omega) : Word (m + 2))) := by
    rw [hrsa, hextra]
    have h2 : wordVal env (sliceWord plo 0 m (by omega)) +
        2 ^ m * wordVal env (sliceWord plo m m (by omega)) =
        wordVal env rsa.1 * wordVal env rsa.1 := by rw [← hplo_sp, hplo]
    have hmul : (wordVal env rsa.1 + 2 ^ m * (rsa.2.eval env).val) *
        (wordVal env rsa.1 + 2 ^ m * (rsa.2.eval env).val) =
        wordVal env rsa.1 * wordVal env rsa.1 +
        2 ^ m * (2 * ((rsa.2.eval env).val * wordVal env rsa.1) +
                 2 ^ m * ((rsa.2.eval env).val * (rsa.2.eval env).val)) := by ring
    rw [hca_sq] at hmul
    linarith
  have hprod_lt : (wordVal env a0 + wordVal env a1) * (wordVal env a0 + wordVal env a1) <
      2 ^ (2 * m + 2) := by
    have ha0 := wordVal_lt env a0; have ha1 := wordVal_lt env a1
    have hpow : 2 ^ (2 * m + 2) = (2 * 2 ^ m) * (2 * 2 ^ m) := by
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega, pow_add, pow_succ']
    rw [hpow]; exact Nat.mul_lt_mul'' (by omega) (by omega)
  rw [wordVal_zextWord] at hrz1
  have hc_z1 : (rz1.2.eval env).val = 0 := by
    by_contra hne
    have hge : 1 ≤ (rz1.2.eval env).val := by omega
    have hpow : 2 ^ (2 * m + 2) = 2 ^ m * 2 ^ (m + 2) := by rw [← pow_add, show m + (m + 2) = 2 * m + 2 by omega]
    have hbig : 2 ^ (m + 2) ≤ wordVal env (sliceWord plo m m (by omega)) +
        wordVal env ((((#v[(0 : Wire)] ++ sliceWord t 0 (m - 1) (by omega)).push rsm.1).push rsm.2).cast (by omega) : Word (m + 2)) := by
      have : 2 ^ (m + 2) ≤ 2 ^ (m + 2) * (rz1.2.eval env).val := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hbig2 : 2 ^ (2 * m + 2) ≤ 2 ^ m * (wordVal env (sliceWord plo m m (by omega)) +
        wordVal env ((((#v[(0 : Wire)] ++ sliceWord t 0 (m - 1) (by omega)).push rsm.1).push rsm.2).cast (by omega) : Word (m + 2))) := by
      rw [hpow]; exact Nat.mul_le_mul_left _ hbig
    omega
  rw [hc_z1, Nat.mul_zero, add_zero] at hrz1
  rw [wordVal_cast, wordVal_append, ← hrz1, hprod_eq]

theorem karatsubaSqr_sound (env : Environment K) :
    ∀ (d : ℕ) (a : Word (wLen d)),
      soundJudge env (karatsubaSqr d a) (fun out =>
        wordVal env out = wordVal env a * wordVal env a)
  | 0, a => schoolSqr16_sound env a
  | d + 1, a =>
    let m := wLen d
    soundJudge.bind (karatsubaSqr_sound env d _) fun z0 hz0 =>
    soundJudge.bind (karatsubaSqr_sound env d _) fun z2 hz2 =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rsa hrsa =>
    soundJudge.bind (karatsubaSqr_sound env d rsa.1) fun plo hplo =>
    soundJudge.bind (maskWord_sound env rsa.2 rsa.1) fun t ht =>
    soundJudge.bind (halfAdder_sound env _ rsa.2) fun rsm hrsm =>
    soundJudge.bind (rippleAddCin_sound env _ _ 0) fun rz1 hrz1 =>
    have hz1 := karatsubaSqr_z1_val env m (wLen_ge_16 d) _ _ rsa plo t rsm rz1 hrsa hplo ht hrsm hrz1
    have hle : wordVal env z0 + wordVal env z2 ≤
        wordVal env ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) := by
      rw [hz0, hz2, hz1]; nlinarith
    have hkar : wordVal env z0 +
        2 ^ m * (wordVal env ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) -
          (wordVal env z0 + wordVal env z2)) +
        2 ^ (2 * m) * wordVal env z2 = wordVal env a * wordVal env a := by
      rw [hz0, hz2, hz1, wordVal_split_double env d a]
      have hsub : (wordVal env (sliceWord a 0 m (by rw [wLen_succ]; omega)) +
            wordVal env (sliceWord a m m (by rw [wLen_succ]; omega))) *
          (wordVal env (sliceWord a 0 m (by rw [wLen_succ]; omega)) +
            wordVal env (sliceWord a m m (by rw [wLen_succ]; omega))) -
          (wordVal env (sliceWord a 0 m (by rw [wLen_succ]; omega)) *
            wordVal env (sliceWord a 0 m (by rw [wLen_succ]; omega)) +
           wordVal env (sliceWord a m m (by rw [wLen_succ]; omega)) *
            wordVal env (sliceWord a m m (by rw [wLen_succ]; omega))) =
          2 * (wordVal env (sliceWord a 0 m (by rw [wLen_succ]; omega)) *
            wordVal env (sliceWord a m m (by rw [wLen_succ]; omega))) := by
        apply Nat.sub_eq_of_eq_add; ring
      rw [hsub, show 2 ^ (2 * m) = 2 ^ m * 2 ^ m by rw [← pow_add]; congr 1; omega]; ring
    have hlt : wordVal env z0 +
        2 ^ m * (wordVal env ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) -
          (wordVal env z0 + wordVal env z2)) +
        2 ^ (2 * m) * wordVal env z2 < 2 ^ (4 * m) := by
      rw [hkar]
      have ha := wordVal_lt env a
      calc wordVal env a * wordVal env a < 2 ^ wLen (d + 1) * 2 ^ wLen (d + 1) :=
            Nat.mul_lt_mul'' ha ha
        _ = 2 ^ (4 * m) := by rw [← pow_add, wLen_succ]; congr 1; omega
    soundJudge.bind (karatsubaCombine_sound env m _ z0 z2 _ hle hlt) fun res hres =>
    soundJudge.pure _ (by rw [wordVal_cast, hres, hkar])

theorem karatsubaSqr_complete (env : ProverEnvironment K) :
    ∀ (d : ℕ) (a : Word (wLen d)),
      completeJudge env (karatsubaSqr d a) (fun out =>
        wordVal env.toEnvironment out = wordVal env.toEnvironment a * wordVal env.toEnvironment a)
  | 0, a => schoolSqr16_complete env a
  | d + 1, a =>
    let m := wLen d
    completeJudge.bind (karatsubaSqr_complete env d _) fun z0 hz0 =>
    completeJudge.bind (karatsubaSqr_complete env d _) fun z2 hz2 =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rsa hrsa =>
    completeJudge.bind (karatsubaSqr_complete env d rsa.1) fun plo hplo =>
    completeJudge.bind (maskWord_complete env rsa.2 rsa.1) fun t ht =>
    completeJudge.bind (halfAdder_complete env _ rsa.2) fun rsm hrsm =>
    completeJudge.bind (rippleAddCin_complete env _ _ 0) fun rz1 hrz1 =>
    have hz1 := karatsubaSqr_z1_val env.toEnvironment m (wLen_ge_16 d) _ _ rsa plo t rsm rz1
      hrsa hplo ht hrsm hrz1
    have hle : wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2 ≤
        wordVal env.toEnvironment ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) := by
      rw [hz0, hz2, hz1]; nlinarith
    have hkar : wordVal env.toEnvironment z0 +
        2 ^ m * (wordVal env.toEnvironment ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) -
          (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2)) +
        2 ^ (2 * m) * wordVal env.toEnvironment z2 =
        wordVal env.toEnvironment a * wordVal env.toEnvironment a := by
      rw [hz0, hz2, hz1, wordVal_split_double env.toEnvironment d a]
      have hsub : (wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen_succ]; omega)) +
            wordVal env.toEnvironment (sliceWord a m m (by rw [wLen_succ]; omega))) *
          (wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen_succ]; omega)) +
            wordVal env.toEnvironment (sliceWord a m m (by rw [wLen_succ]; omega))) -
          (wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen_succ]; omega)) +
           wordVal env.toEnvironment (sliceWord a m m (by rw [wLen_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord a m m (by rw [wLen_succ]; omega))) =
          2 * (wordVal env.toEnvironment (sliceWord a 0 m (by rw [wLen_succ]; omega)) *
            wordVal env.toEnvironment (sliceWord a m m (by rw [wLen_succ]; omega))) := by
        apply Nat.sub_eq_of_eq_add; ring
      rw [hsub, show 2 ^ (2 * m) = 2 ^ m * 2 ^ m by rw [← pow_add]; congr 1; omega]; ring
    have hlt : wordVal env.toEnvironment z0 +
        2 ^ m * (wordVal env.toEnvironment ((sliceWord plo 0 m (by omega) ++ rz1.1).cast (by omega) : Word (2 * m + 2)) -
          (wordVal env.toEnvironment z0 + wordVal env.toEnvironment z2)) +
        2 ^ (2 * m) * wordVal env.toEnvironment z2 < 2 ^ (4 * m) := by
      rw [hkar]
      have ha := wordVal_lt env.toEnvironment a
      calc wordVal env.toEnvironment a * wordVal env.toEnvironment a
            < 2 ^ wLen (d + 1) * 2 ^ wLen (d + 1) := Nat.mul_lt_mul'' ha ha
        _ = 2 ^ (4 * m) := by rw [← pow_add, wLen_succ]; congr 1; omega
    completeJudge.bind (karatsubaCombine_complete env m _ z0 z2 _ hle hlt) fun res hres =>
    completeJudge.pure _ (by rw [wordVal_cast, hres, hkar])

/-! ## 4. `mul254` and `sqr254`: exact 254-bit wrappers returning `Word 508` -/

def mul254Cost : ℕ := karatsubaMulCost 4
def sqr254Cost : ℕ := karatsubaSqrCost 4

def mul254 (a b : Word 254) : Circuit K (Word 508) := do
  let out ← karatsubaMul 4 (zextWord a 2) (zextWord b 2)
  pure (sliceWord out 0 508 (by simp [wLen]))

def sqr254 (a : Word 254) : Circuit K (Word 508) := do
  let out ← karatsubaSqr 4 (zextWord a 2)
  pure (sliceWord out 0 508 (by simp [wLen]))

theorem mul254_cost (a b : Word 254) : CostIs (mul254 a b) ⟨mul254Cost, mul254Cost⟩ :=
  costIs_eq (CostIs.bind (karatsubaMul_cost 4 _ _) fun _ => CostIs.pure _)
    (by simp [mul254Cost, count_add_zero])

theorem mul254_elab (a b : Word 254) : ElabSpec (mul254 a b) mul254Cost :=
  ElabSpec.eq (ElabSpec.bind (karatsubaMul_elab 4 _ _) fun _ => ElabSpec.pure _) (by simp [mul254Cost])

theorem mul254_checked {aff : Prop} (a b : Word 254)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (mul254 a b) GF2Core.AffineW :=
  Checked.bind (karatsubaMul_checked 4 _ _ (fun h => affine_zextWord (ha h) 2)
    (fun h => affine_zextWord (hb h) 2)) fun out hout =>
  Checked.pure _ fun h => affine_sliceWord (hout h) 0 508 (by simp [wLen])

theorem mul254_safe {k : ℕ} (a b : Word 254) (ha : ReadsW k a) (hb : ReadsW k b) :
    Safe k (mul254 a b) (fun k' out => ReadsW k' out) :=
  Safe.bind (karatsubaMul_safe 4 _ _ (reads_zextWord ha 2) (reads_zextWord hb 2)) fun _ _ out hout =>
  Safe.pure _ fun _ hk => reads_sliceWord (fun i hi => (hout i hi).mono hk) 0 508 (by simp [wLen])

theorem mul254_sound (env : Environment K) (a b : Word 254) :
    soundJudge env (mul254 a b) (fun out => wordVal env out = wordVal env a * wordVal env b) :=
  soundJudge.bind (karatsubaMul_sound env 4 _ _) fun out hout =>
  soundJudge.pure _ (by
    rw [wordVal_zextWord, wordVal_zextWord] at hout
    rw [wordVal_slice_lt env out (by simp [wLen]) (by
      rw [hout]
      calc wordVal env a * wordVal env b < 2 ^ 254 * 2 ^ 254 :=
            Nat.mul_lt_mul'' (wordVal_lt env a) (wordVal_lt env b)
        _ = 2 ^ 508 := by rw [← pow_add]), hout])

theorem mul254_complete (env : ProverEnvironment K) (a b : Word 254) :
    completeJudge env (mul254 a b) (fun out =>
      wordVal env.toEnvironment out = wordVal env.toEnvironment a * wordVal env.toEnvironment b) :=
  completeJudge.bind (karatsubaMul_complete env 4 _ _) fun out hout =>
  completeJudge.pure _ (by
    rw [wordVal_zextWord, wordVal_zextWord] at hout
    rw [wordVal_slice_lt env.toEnvironment out (by simp [wLen]) (by
      rw [hout]
      calc wordVal env.toEnvironment a * wordVal env.toEnvironment b < 2 ^ 254 * 2 ^ 254 :=
            Nat.mul_lt_mul'' (wordVal_lt env.toEnvironment a) (wordVal_lt env.toEnvironment b)
        _ = 2 ^ 508 := by rw [← pow_add]), hout])

theorem sqr254_cost (a : Word 254) : CostIs (sqr254 a) ⟨sqr254Cost, sqr254Cost⟩ :=
  costIs_eq (CostIs.bind (karatsubaSqr_cost 4 _) fun _ => CostIs.pure _)
    (by simp [sqr254Cost, count_add_zero])

theorem sqr254_elab (a : Word 254) : ElabSpec (sqr254 a) sqr254Cost :=
  ElabSpec.eq (ElabSpec.bind (karatsubaSqr_elab 4 _) fun _ => ElabSpec.pure _) (by simp [sqr254Cost])

theorem sqr254_checked {aff : Prop} (a : Word 254) (ha : aff → GF2Core.AffineW a) :
    Checked aff (sqr254 a) GF2Core.AffineW :=
  Checked.bind (karatsubaSqr_checked 4 _ (fun h => affine_zextWord (ha h) 2)) fun out hout =>
  Checked.pure _ fun h => affine_sliceWord (hout h) 0 508 (by simp [wLen])

theorem sqr254_safe {k : ℕ} (a : Word 254) (ha : ReadsW k a) :
    Safe k (sqr254 a) (fun k' out => ReadsW k' out) :=
  Safe.bind (karatsubaSqr_safe 4 _ (reads_zextWord ha 2)) fun _ _ out hout =>
  Safe.pure _ fun _ hk => reads_sliceWord (fun i hi => (hout i hi).mono hk) 0 508 (by simp [wLen])

theorem sqr254_sound (env : Environment K) (a : Word 254) :
    soundJudge env (sqr254 a) (fun out => wordVal env out = wordVal env a * wordVal env a) :=
  soundJudge.bind (karatsubaSqr_sound env 4 _) fun out hout =>
  soundJudge.pure _ (by
    rw [wordVal_zextWord] at hout
    rw [wordVal_slice_lt env out (by simp [wLen]) (by
      rw [hout]
      calc wordVal env a * wordVal env a < 2 ^ 254 * 2 ^ 254 :=
            Nat.mul_lt_mul'' (wordVal_lt env a) (wordVal_lt env a)
        _ = 2 ^ 508 := by rw [← pow_add]), hout])

theorem sqr254_complete (env : ProverEnvironment K) (a : Word 254) :
    completeJudge env (sqr254 a) (fun out =>
      wordVal env.toEnvironment out = wordVal env.toEnvironment a * wordVal env.toEnvironment a) :=
  completeJudge.bind (karatsubaSqr_complete env 4 _) fun out hout =>
  completeJudge.pure _ (by
    rw [wordVal_zextWord] at hout
    rw [wordVal_slice_lt env.toEnvironment out (by simp [wLen]) (by
      rw [hout]
      calc wordVal env.toEnvironment a * wordVal env.toEnvironment a < 2 ^ 254 * 2 ^ 254 :=
            Nat.mul_lt_mul'' (wordVal_lt env.toEnvironment a) (wordVal_lt env.toEnvironment a)
        _ = 2 ^ 508 := by rw [← pow_add]), hout])

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Karatsuba254
