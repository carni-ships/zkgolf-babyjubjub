import Solution.BabyJubJubScalarMulFixedBaseBLS12381.DeferredX

/-! Two zero tests with one shared carry. For R = 2^83 we use two
different cuts, at R^2 and R. One exact integer carry row forces the two
possible host-field wraps a,b to obey R^2 ∣ a + R*b. Since |a|, |b| < R,
both wraps vanish. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Paired

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

abbrev R : ℕ := 2 ^ 83
abbrev radix (s : Bool) : ℕ := if s then R ^ 2 else R
abbrev offset (s : Bool) : ℕ := if s then 34 else 117
abbrev scale (s : Bool) : ℕ := 2 ^ offset s
abbrev loMass (s : Bool) : ℤ := if s then
  6811323976125956901612467205179460527137866542108867 else 805624669732738551564962573
abbrev hiMass (s : Bool) : ℤ := if s then
  110114567039257579509581931063 else 1491559499425341405211234244183011966872495926997104477
abbrev xCap : ℤ := 5017514388237976600576
abbrev yLo (s : Bool) : ℤ := if s then 2^245 else 2^149
abbrev yHi (s : Bool) : ℤ := if s then 2^122 else 2^246
abbrev low (s : Bool) : ℤ := loMass s * xCap + yLo s
abbrev high (s : Bool) : ℤ := hiMass s * xCap + yHi s

def At (env : Environment Host) (s : Bool) (val : H2) (lb hb : ℤ) (x : Fq) : Prop :=
  ∃ l h : ℤ, val.1.eval env = (l : Host) ∧ val.2.eval env = (h : Host) ∧
    |l| < lb ∧ |h| < hb ∧ ((l + (radix s : ℤ) * h : ℤ) : Fq) = (scale s : Fq) * x

abbrev RowAt (env : Environment Host) (s : Bool) (val : H2) (x : Fq) :=
  At env s val (2*low s) (2*high s) x

abbrev SideAt (env : Environment Host) (s : Bool) (val : H2) (x : Fq) :=
  At env s val (low s) (high s) x

private abbrev qlo (s : Bool) : ℤ :=
  if 2 * (q % radix s) < radix s then ((q % radix s : ℕ) : ℤ)
  else ((q % radix s : ℕ) : ℤ) - (radix s : ℤ)
private abbrev qhi (s : Bool) : ℤ :=
  if 2 * (q % radix s) < radix s then ((q / radix s : ℕ) : ℤ)
  else ((q / radix s : ℕ) : ℤ) + 1

private def quotient (s : Bool) (v : H2) : Wire :=
  constWire ((q : Host)⁻¹).val * (v.1 + constWire (radix s) * v.2)

private def residual (s : Bool) (v : H2) : Wire :=
  v.1 - constWire ((qlo s : Host).val) * quotient s v

private def carry (u v : H2) : Wire :=
  constWire ((radix true : Host)⁻¹).val * (residual true u + constWire R * residual false v)

private def shift (a : ℕ) (w : Wire) : Wire := w + constWire (2 ^ a)

def joint (u v : H2) : Circuit Host Unit := do
  let _ ← compactBits 83 (by decide) (shift 82 (quotient true u))
  let _ ← compactBits 84 (by decide) (shift 83 (quotient false v))
  let _ ← compactBits 83 (by decide) (shift 82 (carry u v))
  return ()

instance jointCost (u v : H2) : Cost.HasCost (joint u v) ⟨247,250⟩ := by
  unfold joint; infer_instance

instance jointMeta (u v : H2) : Metadata.Facts (joint u v) := by
  unfold joint; infer_instance

private theorem quot_affine {s : Bool} {u : H2} (h : H2Affine u) : Affine (quotient s u) :=
  (h.1.add (h.2.fconst_mul _)).fconst_mul _

private theorem quot_reads {s : Bool} {m : ℕ} {u : H2} (h : H2Reads m u) :
    Access.Reads m (quotient s u) :=
  Access.times (Access.constReads m _) (Access.plus h.1 (Access.times (Access.constReads m _) h.2))

theorem joint_checked {aff : Prop} (u v : H2)
    (hu : aff → H2Affine u) (hv : aff → H2Affine v) :
    Shape.Checked aff (joint u v) (fun _ => True) := by
  have hk : aff → Affine (quotient true u) := fun a => quot_affine (hu a)
  have ht : aff → Affine (quotient false v) := fun a => quot_affine (hv a)
  have hc : aff → Affine (carry u v) := fun a =>
    (((hu a).1.sub ((hk a).fconst_mul _)).add (((hv a).1.sub ((ht a).fconst_mul _)).fconst_mul _)).fconst_mul _
  unfold joint
  apply Shape.Checked.bind (compactBits_checked _ _ _ (fun a => (hk a).add (Affine.const _)))
  intro _ _
  apply Shape.Checked.bind (compactBits_checked _ _ _ (fun a => (ht a).add (Affine.const _)))
  intro _ _
  apply Shape.Checked.bind (compactBits_checked _ _ _ (fun a => (hc a).add (Affine.const _)))
  intro _ _
  exact Shape.Checked.pure () (fun _ => trivial)

theorem joint_safe {m : ℕ} {u v : H2} (hu : H2Reads m u) (hv : H2Reads m v) :
    Access.Safe m (joint u v) (fun _ _ => True) := by
  have hk : Access.Reads m (quotient true u) := quot_reads hu
  have ht : Access.Reads m (quotient false v) := quot_reads hv
  have hc : Access.Reads m (carry u v) := Access.times (Access.constReads m _)
    (Access.plus (Access.minus hu.1 (Access.times (Access.constReads m _) hk))
      (Access.times (Access.constReads m _) (Access.minus hv.1 (Access.times (Access.constReads m _) ht))))
  unfold joint
  apply Access.Safe.bind (compactBits_safe _ _ (Access.plus hk (Access.constReads m _)))
  intro j hmj _ _
  apply Access.Safe.bind (compactBits_safe _ _ (Access.plus (Access.readsLater ht hmj) (Access.constReads j _)))
  intro k hjk _ _
  apply Access.Safe.bind (compactBits_safe _ _ (Access.plus (Access.readsLater hc (hmj.trans hjk)) (Access.constReads k _)))
  intro _ _ _ _
  exact Access.Safe.pure () (fun _ _ => trivial)

private theorem unshift (env : Environment Host) (a : ℕ) (w : Wire)
    (h : ((shift a w).eval env).val < 2 ^ (a+1)) :
    ∃ z : ℤ, w.eval env = (z : Host) ∧ |z| ≤ 2 ^ a := by
  let z := (((shift a w).eval env).val : ℤ) - 2 ^ a
  refine ⟨z, ?_, ?_⟩
  · unfold z
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [shift, Expression.eval, constWire]
    push_cast; ring
  · have hh : (((shift a w).eval env).val : ℤ) < 2 ^ (a+1) := by exact_mod_cast h
    rw [pow_succ] at hh
    rw [abs_le]; unfold z; omega

private theorem shifted (env : Environment Host) (a : ℕ) (w : Wire) (z : ℤ)
    (hz : w.eval env = (z : Host)) (hb : |z| < 2 ^ a) :
    ((shift a w).eval env).val < 2 ^ (a+1) := by
  let t := z + 2 ^ a
  have ht : 0 ≤ t := by unfold t; rw [abs_lt] at hb; omega
  have hu : t < (2 ^ (a+1) : ℕ) := by
    unfold t; push_cast; rw [pow_succ, show (2 : ℤ) ^ a * 2 = 2 ^ a + 2 ^ a by ring]
    rw [abs_lt] at hb; omega
  have he : (shift a w).eval env = (t.toNat : Host) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ht]
    simp only [shift, Expression.eval, constWire, hz, t]
    push_cast; rfl
  rw [he, ZMod.val_natCast]
  apply lt_of_le_of_lt (Nat.mod_le _ _)
  omega


private theorem q_ne : (q : Host) ≠ 0 := by decide
private theorem rad_ne : (radix true : Host) ≠ 0 := by decide

private theorem quot_row (env : Environment Host) (s : Bool) (v : H2) :
    (q : Host) * (quotient s v).eval env = v.1.eval env + (radix s : Host) * v.2.eval env := by
  simp only [quotient, Expression.eval, constWire, ZMod.natCast_zmod_val]
  rw [← mul_assoc, mul_inv_cancel₀ q_ne, one_mul]

private theorem carry_row (env : Environment Host) (u v : H2) :
    (radix true : Host) * (carry u v).eval env =
      u.1.eval env - (qlo true : Host) * (quotient true u).eval env +
      (R : Host) * (v.1.eval env - (qlo false : Host) * (quotient false v).eval env) := by
  simp only [carry, residual, Expression.eval, constWire, ZMod.natCast_zmod_val]
  rw [← mul_assoc, mul_inv_cancel₀ rad_ne, one_mul]
  simp only [circuit_norm]

private def row (l m k t c : ℤ) :=
  l - (qlo true : ℤ) * k + (R : ℤ) * (m - (qlo false : ℤ) * t) - (radix true : ℤ) * c

private theorem carry_bound {l m k t c : ℤ}
    (hl : |l| < 2*low true) (hm : |m| < 2*low false)
    (hk : |k| ≤ 2 ^ 82) (ht : |t| ≤ 2 ^ 83) (hc : |c| ≤ 2 ^ 82) :
    |row l m k t c| < (scalarPrime : ℤ) := by
  norm_num [row,abs_lt,abs_le,low,yLo,loMass,xCap,qlo,q,Specs.BabyJubJub.q,radix,R,scalarPrime] at *
  omega

private theorem exists_bound (s : Bool) {l h k : ℤ}
    (hl : |l| < 2*low s) (hh : |h| < 2*high s)
    (hk : l + (radix s : ℤ) * h = (q : ℤ) * k) : |k| < 2 ^ 83 := by
  cases s <;>
    norm_num [abs_lt,low,high,yLo,yHi,loMass,hiMass,xCap,q,Specs.BabyJubJub.q,radix,R] at * <;>
    omega

private theorem exists_bound_first {l h k : ℤ}
    (hl : |l| < 2*low true) (hh : |h| < 2*high true)
    (hk : l + (radix true : ℤ) * h = (q : ℤ) * k) : |k| < 2 ^ 82 := by
  norm_num [abs_lt,low,high,yLo,yHi,loMass,hiMass,xCap,q,Specs.BabyJubJub.q,radix,R] at *
  omega

/-- The carry row, combined with the two exact quotient relations, gives a
multiple-free identity for the carry.  Each of the four terms is then bounded
separately; the sum is below `q * 2^82` even though the box bound is not. -/
private theorem carry_ident {l m h n k t c : ℤ}
    (hk : l + (radix true : ℤ) * h = (q : ℤ) * k)
    (ht : m + (radix false : ℤ) * n = (q : ℤ) * t)
    (hc : row l m k t c = 0) :
    (q : ℤ) * c = l * qhi true - qlo true * h + m * qhi false - qlo false * n := by
  have hk' : (q : ℤ) * k = l + (R : ℤ) * (R : ℤ) * h := by
    have h2 : (radix true : ℤ) = (R : ℤ) * (R : ℤ) := by norm_num [radix, R]
    rw [h2] at hk; linarith
  have ht' : (q : ℤ) * t = m + (R : ℤ) * n := by
    have h2 : (radix false : ℤ) = (R : ℤ) := by simp only [radix, Bool.false_eq_true, if_false]
    rw [h2] at ht; linarith
  have e1 : (q : ℤ) - qlo true = (R : ℤ) * (R : ℤ) * qhi true := by
    unfold qlo qhi; norm_num [q, radix, R]
  have e2 : (q : ℤ) - qlo false = (R : ℤ) * qhi false := by
    unfold qlo qhi; norm_num [q, radix, R]
  have hr2 : (R : ℤ) * (R : ℤ) * c = l - qlo true * k + (R : ℤ) * m - (R : ℤ) * qlo false * t := by
    have h2 : (radix true : ℤ) = (R : ℤ) * (R : ℤ) := by norm_num [radix, R]
    unfold row at hc
    rw [h2] at hc
    linarith
  have hqc : (q : ℤ) * ((R : ℤ) * (R : ℤ) * c)
      = (q : ℤ) * (l - qlo true * k + (R : ℤ) * m - (R : ℤ) * qlo false * t) := by rw [hr2]
  have hrhs : (q : ℤ) * (l - qlo true * k + (R : ℤ) * m - (R : ℤ) * qlo false * t)
      = (R : ℤ) * (R : ℤ) * (l * qhi true - qlo true * h + m * qhi false - qlo false * n) := by
    linear_combination l * e1 - qlo true * hk' + ((R : ℤ) * m) * e2 - ((R : ℤ) * qlo false) * ht'
  have h3 : (R : ℤ) * (R : ℤ) * ((q : ℤ) * c)
      = (R : ℤ) * (R : ℤ) * (l * qhi true - qlo true * h + m * qhi false - qlo false * n) := by
    have h2 : (R : ℤ) * (R : ℤ) * ((q : ℤ) * c) = (q : ℤ) * ((R : ℤ) * (R : ℤ) * c) := by ring
    rw [h2, hqc, hrhs]
  have hR : ((R : ℤ) * (R : ℤ)) ≠ 0 := by norm_num [R]
  exact mul_left_cancel₀ hR h3

private theorem qhi_pos (s : Bool) : (0 : ℤ) < qhi s := by
  cases s <;> (unfold qhi; norm_num [q, radix, R])

private theorem qlo_abs_bound : |qlo true| = -qlo true ∧ |qlo false| = qlo false := by
  constructor <;> (unfold qlo; norm_num [q, radix, R])

private theorem exists_carry_bound {l m h n k t c : ℤ}
    (hl : |l| < 2*low true) (hh : |h| < 2*high true)
    (hm : |m| < 2*low false) (hn : |n| < 2*high false)
    (hk : l + (radix true : ℤ) * h = (q : ℤ) * k)
    (ht : m + (radix false : ℤ) * n = (q : ℤ) * t)
    (hc : row l m k t c = 0) :
    |c| < 2 ^ 82 := by
  have hid := carry_ident hk ht hc
  have hqpos : (0 : ℤ) < (q : ℤ) := by norm_num [q]
  have hqt : |qhi true| = qhi true := by rw [abs_of_pos (qhi_pos true)]
  have hqf : |qhi false| = qhi false := by rw [abs_of_pos (qhi_pos false)]
  have hlo : |qlo true| = -qlo true := qlo_abs_bound.1
  have hlf : |qlo false| = qlo false := qlo_abs_bound.2
  have h1 : |l * qhi true - qlo true * h + m * qhi false - qlo false * n|
      ≤ |l| * |qhi true| + |qlo true| * |h| + |m| * |qhi false| + |qlo false| * |n| := by
    have e : l * qhi true - qlo true * h + m * qhi false - qlo false * n
        = (l * qhi true - qlo true * h) + (m * qhi false - qlo false * n) := by ring
    rw [e]
    calc |(l * qhi true - qlo true * h) + (m * qhi false - qlo false * n)|
        ≤ |l * qhi true - qlo true * h| + |m * qhi false - qlo false * n| := abs_add_le _ _
      _ ≤ (|l * qhi true| + |qlo true * h|) + (|m * qhi false| + |qlo false * n|) := by
          have a1 := abs_sub (l * qhi true) (qlo true * h)
          have a2 := abs_sub (m * qhi false) (qlo false * n)
          linarith
      _ = |l| * |qhi true| + |qlo true| * |h| + |m| * |qhi false| + |qlo false| * |n| := by
          simp only [abs_mul]; ring
  have h2 : |l| * |qhi true| + |qlo true| * |h| + |m| * |qhi false| + |qlo false| * |n|
      < 2*low true * |qhi true| + |qlo true| * (2*high true) + 2*low false * |qhi false|
        + |qlo false| * (2*high false) := by
    have hp1 : (0:ℤ) < |qhi true| := by rw [hqt]; exact qhi_pos true
    have hp2 : (0:ℤ) < |qhi false| := by rw [hqf]; exact qhi_pos false
    have hp3 : (0:ℤ) < |qlo true| := by rw [hlo]; unfold qlo; norm_num [q, radix, R]
    have hp4 : (0:ℤ) < |qlo false| := by rw [hlf]; unfold qlo; norm_num [q, radix, R]
    have hA := mul_lt_mul_of_pos_right hl hp1
    have hB := mul_lt_mul_of_pos_left hh hp3
    have hC := mul_lt_mul_of_pos_right hm hp2
    have hD := mul_lt_mul_of_pos_left hn hp4
    linarith
  have h3 : 2*low true * |qhi true| + |qlo true| * (2*high true) + 2*low false * |qhi false|
      + |qlo false| * (2*high false) < (q : ℤ) * 2 ^ 82 := by
    rw [hqt, hqf, hlo, hlf]
    norm_num [low, high, yLo, yHi, loMass, hiMass, xCap, qlo, qhi, q, Specs.BabyJubJub.q, radix, R]
  have h4 : |(q : ℤ) * c| < (q : ℤ) * 2 ^ 82 := by
    rw [hid]
    exact lt_of_le_of_lt h1 (lt_trans h2 h3)
  rw [abs_mul, abs_of_pos hqpos] at h4
  exact lt_of_mul_lt_mul_left h4 (le_of_lt hqpos)

private theorem wrap_bound (s : Bool) {l h k a : ℤ}
    (hl : |l| < 2*low s) (hh : |h| < 2*high s) (hk : |k| ≤ 2 ^ 83)
    (ha : l + (radix s : ℤ) * h - (q : ℤ) * k = (scalarPrime : ℤ) * a) :
    |a| < (R : ℤ) := by
  cases s <;>
    norm_num [abs_lt,abs_le,low,high,yLo,yHi,loMass,hiMass,xCap,q,Specs.BabyJubJub.q,radix,R,scalarPrime] at * <;>
    omega

private theorem no_wrap {l h m n k t c a b : ℤ}
    (ha : l + (radix true : ℤ) * h - (q : ℤ) * k = (scalarPrime : ℤ) * a)
    (hb : m + (radix false : ℤ) * n - (q : ℤ) * t = (scalarPrime : ℤ) * b)
    (hc : row l m k t c = 0) (ba : |a| < (R : ℤ)) (bb : |b| < (R : ℤ)) :
    a = 0 ∧ b = 0 := by
  let w := c + h - (qhi true : ℤ)*k + n - (qhi false : ℤ)*t
  have hw : (scalarPrime : ℤ)*(a + (R : ℤ)*b) = (radix true : ℤ)*w := by
    unfold w
    norm_num [row,qlo,qhi,q,Specs.BabyJubJub.q,radix,R,scalarPrime] at ha hb hc ⊢
    linear_combination -ha - 9671406556917033397649408 * hb + hc
  let j : ℤ := 59921457366933757870067155566561197602083419717633
  let i : ℤ := 33591671001118280949579593201503081431055394327748061779777705485604594150577
  let z := j*w - i*(a + (R : ℤ)*b)
  have hz : a + (R : ℤ)*b = (radix true : ℤ)*z := by
    unfold z j i
    norm_num [radix,R,scalarPrime] at hw ⊢
    linear_combination 59921457366933757870067155566561197602083419717633 * hw
  have zero {x y : ℤ} (h : |x| < (R : ℤ)) (e : x = (R : ℤ)*y) : x = 0 := by
    norm_num [R,abs_lt] at h e
    omega
  have ha0 : a = 0 := zero (y := (R : ℤ)*z-b) ba (by
    norm_num [radix,R] at hz ⊢
    linear_combination hz)
  refine ⟨ha0,zero (y := z) bb ?_⟩
  rw [ha0,zero_add] at hz
  norm_num [radix,R] at hz ⊢
  exact mul_left_cancel₀ (by decide : (9671406556917033397649408 : ℤ) ≠ 0)
    (by linear_combination hz)


private theorem wrap (env : Environment Host) (s : Bool) (v : H2)
    {l h k : ℤ} (hl : v.1.eval env = (l : Host)) (hh : v.2.eval env = (h : Host))
    (hk : (quotient s v).eval env = (k : Host)) :
    ∃ a : ℤ, l + (radix s : ℤ) * h - (q : ℤ) * k = (scalarPrime : ℤ) * a := by
  have he := quot_row env s v
  rw [hl, hh, hk] at he
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ scalarPrime).mp
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  exact sub_eq_zero.mpr he.symm

private theorem recover (s : Bool) (x : Fq) {l h k : ℤ}
    (he : ((l + (radix s : ℤ) * h : ℤ) : Fq) = (scale s : Fq)*x)
    (hk : l + (radix s : ℤ) * h - (q : ℤ) * k = (scalarPrime : ℤ) * 0) : x = 0 := by
  have hn : (scale s : Fq) ≠ 0 := by cases s <;> decide
  apply mul_left_cancel₀ hn
  rw [← he,mul_zero]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr
  exact ⟨k, sub_eq_zero.mp (by simpa only [mul_zero] using hk)⟩

theorem joint_sound (env : Environment Host) (u v : H2) (x y : Fq)
    (hu : RowAt env true u x) (hv : RowAt env false v y) :
    soundJudge env (joint u v) (fun _ => x = 0 ∧ y = 0) := by
  obtain ⟨l,h,hl,hh,hbl,hbh,hx⟩ := hu
  obtain ⟨m,n,hm,hn,hbm,hbn,hy⟩ := hv
  unfold joint
  apply soundJudge.bind (compactBits_sound env _ _ _)
  intro _ ⟨hk, _⟩
  apply soundJudge.bind (compactBits_sound env _ _ _)
  intro _ ⟨ht, _⟩
  apply soundJudge.bind (compactBits_sound env _ _ _)
  intro _ ⟨hc, _⟩
  apply soundJudge.pure ()
  obtain ⟨k, hke, hkb82⟩ := unshift env 82 _ hk
  have hkb : |k| ≤ 2 ^ 83 := by norm_num at hkb82 ⊢; omega
  obtain ⟨t, hte, htb⟩ := unshift env 83 _ ht
  obtain ⟨c, hce, hcb⟩ := unshift env 82 _ hc
  have hr := carry_row env u v
  rw [hce, hl, hm, hke, hte] at hr
  have hz : row l m k t c = 0 := by
    apply int_eq_zero_of_zmod_and_abs _ (carry_bound hbl hbm hkb82 htb hcb)
    unfold row; push_cast; exact sub_eq_zero.mpr hr.symm
  obtain ⟨a, ha⟩ := wrap env true u hl hh hke
  obtain ⟨b, hb⟩ := wrap env false v hm hn hte
  obtain ⟨rfl, rfl⟩ := no_wrap ha hb hz (wrap_bound true hbl hbh hkb ha) (wrap_bound false hbm hbn htb hb)
  exact ⟨recover true x hx ha, recover false y hy hb⟩

private theorem honest (env : Environment Host) (s : Bool) (v : H2)
    {l h : ℤ} (hl : v.1.eval env = (l : Host)) (hh : v.2.eval env = (h : Host))
    (hx : ((l + (radix s : ℤ)*h : ℤ) : Fq) = 0) :
    ∃ k : ℤ, l + (radix s : ℤ)*h = (q : ℤ)*k ∧ (quotient s v).eval env = (k : Host) := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hx
  refine ⟨k, hk, ?_⟩
  apply mul_left_cancel₀ q_ne
  rw [quot_row, hl, hh]
  have he := congrArg (fun z : ℤ => (z : Host)) hk
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at he
  exact he

theorem joint_complete (env : ProverEnvironment Host) (u v : H2)
    (hu : RowAt env.toEnvironment true u 0) (hv : RowAt env.toEnvironment false v 0) :
    completeJudge env (joint u v) (fun _ => True) := by
  obtain ⟨l,h,hl,hh,hbl,hbh,hx⟩ := hu
  obtain ⟨m,n,hm,hn,hbm,hbn,hy⟩ := hv
  rw [mul_zero] at hx hy
  obtain ⟨k, hk, hke⟩ := honest env.toEnvironment true u hl hh hx
  obtain ⟨t, ht, hte⟩ := honest env.toEnvironment false v hm hn hy
  have hkb82 := exists_bound_first hbl hbh hk
  have hkb := exists_bound true hbl hbh hk
  have htb := exists_bound false hbm hbn ht
  let c := (qhi true : ℤ)*k - h + (qhi false : ℤ)*t - n
  have hc : row l m k t c = 0 := by
    unfold c
    norm_num [row,qlo,qhi,q,Specs.BabyJubJub.q,radix,R] at hk ht ⊢
    linear_combination hk + 9671406556917033397649408 * ht
  have hcb := exists_carry_bound hbl hbh hbm hbn hk ht hc
  have hce : (carry u v).eval env.toEnvironment = (c : Host) := by
    apply mul_left_cancel₀ rad_ne
    rw [carry_row, hl, hm, hke, hte]
    have he := congrArg (fun z : ℤ => (z : Host)) (sub_eq_zero.mp hc)
    push_cast at he
    exact he
  unfold joint
  apply completeJudge.bind (compactBits_complete env _ _ _ (shifted _ 82 _ _ hke hkb82))
  intro _ _
  apply completeJudge.bind (compactBits_complete env _ _ _ (shifted _ 83 _ _ hte htb))
  intro _ _
  apply completeJudge.bind (compactBits_complete env _ _ _ (shifted _ 82 _ _ hce hcb))
  intro _ _
  exact completeJudge.pure () trivial

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Paired
