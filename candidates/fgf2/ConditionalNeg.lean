import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.ConditionalNeg
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Specs.BabyJubJub (q)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

def xorWord (s : Wire) (x : Word 254) : Word 254 := Vector.ofFn fun i => x[i.val] + s

def condNeg (s : Wire) (x : Word 254) : Circuit K (Word 254) := do
  let z ← subConstLeft 0 x
  let t ← andGate s (1 + z.2)
  let r ← addLowZero (xorWord t x) (maskConst 253 t ((q + 1) / 2))
  return r.1

def cost : ℕ := 507

theorem condNeg_cost (s : Wire) (x : Word 254) : CostIs (condNeg s x) ⟨cost, cost⟩ :=
  costIs_eq (CostIs.bind (subConstLeft_cost 0 x) fun z =>
    CostIs.bind (andGate_cost s (1 + z.2)) fun t =>
    CostIs.bind (addLowZero_cost (xorWord t x) (maskConst 253 t ((q + 1) / 2))) fun _ =>
      CostIs.pure _) (by decide)

theorem condNeg_elab (s : Wire) (x : Word 254) : ElabSpec (condNeg s x) cost :=
  (ElabSpec.bind (subConstLeft_elab 0 x) fun z =>
    ElabSpec.bind (andGate_elab s (1 + z.2)) fun t =>
    ElabSpec.bind (addLowZero_elab (xorWord t x) (maskConst 253 t ((q + 1) / 2))) fun _ =>
      ElabSpec.pure _).eq (by decide)

theorem condNeg_checked {aff : Prop} (s : Wire) (x : Word 254)
    (hs : aff → Affine s) (hx : aff → GF2Core.AffineW x) : Checked aff (condNeg s x) GF2Core.AffineW :=
  Checked.bind (subConstLeft_checked 0 x hx) fun z hz =>
  Checked.bind (andGate_checked s (1 + z.2) hs (fun h => affine_add (affine_const 1) (hz h).2)) fun t ht =>
  Checked.bind (addLowZero_checked (xorWord t x) (maskConst 253 t ((q + 1) / 2))
    (fun h i hi => by simpa [xorWord] using affine_add (hx h i hi) (ht h))
    (fun h => affine_maskConst 253 (ht h) ((q + 1) / 2))) fun r hr =>
  Checked.pure r.1 fun h => (hr h).1

theorem condNeg_safe {k : ℕ} (s : Wire) (x : Word 254) (hs : Reads k s) (hx : ReadsW k x) :
    Safe k (condNeg s x) (fun k' w => ReadsW k' w) :=
  Safe.bind (subConstLeft_safe 0 x hx) fun k1 hk1 z hz =>
  Safe.bind (andGate_safe s (1 + z.2) (hs.mono hk1) ((Reads.const k1 1).add hz.2)) fun k2 hk2 t ht =>
  Safe.bind (addLowZero_safe (xorWord t x) (maskConst 253 t ((q + 1) / 2))
    (fun i hi => by simpa [xorWord] using ((hx i hi).mono (le_trans hk1 hk2)).add ht)
    (reads_maskConst 253 ht ((q + 1) / 2))) fun _ _ r hr =>
  Safe.pure r.1 fun _ hm => hr.1.mono hm

private theorem xor_zero (env : Environment K) (x : Word 254) (t : Wire) (ht : t.eval env = 0) :
    wordVal env (xorWord t x) = wordVal env x := by
  apply wordVal_ext
  intro i hi
  simp [xorWord, Expression.eval, ht]

private theorem xor_one (env : Environment K) (x : Word 254) (t : Wire) (ht : t.eval env = 1) :
    wordVal env (xorWord t x) + wordVal env x + 1 = 2^254 := by
  have h : wordVal env (xorWord t x) = wordVal env (notWord x) := by
    apply wordVal_ext
    intro i hi
    simp [xorWord, notWord, Expression.eval, ht, add_comm]
  rw [h]
  exact wordVal_notWord env x

private theorem arithmetic (m p x d r v c carry sign t : ℕ)
    (hp : p + 1 < m) (hx : x < p) (hd : d < m) (hr : r < m)
    (hc : c = 0 ∨ c = 1) (hcarry : carry = 0 ∨ carry = 1)
    (hs : sign = 0 ∨ sign = 1) (ht : t = sign * (1 - c))
    (hsub : m = d + x + m * c)
    (hv0 : t = 0 → v = x) (hv1 : t = 1 → v + x + 1 = m)
    (hsum : v + t * (p + 1) = r + m * carry) :
    r = if sign = 0 ∨ x = 0 then x else p - x := by
  rcases hs with hs | hs <;> rcases hc with hc | hc <;> rcases hcarry with hcarry | hcarry
  all_goals simp only [hs, hc, hcarry, Nat.sub_zero, Nat.sub_self, Nat.mul_zero,
    Nat.mul_one, Nat.zero_mul, Nat.one_mul, Nat.add_zero] at ht hsub hsum ⊢
  all_goals subst t
  all_goals simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero] at hsum
  all_goals simp only [true_or, false_or, if_true, zero_ne_one, one_ne_zero,
    true_implies, false_implies] at hv0 hv1 ⊢
  all_goals (try split_ifs) <;> omega

private theorem qbound : q + 1 < 2^254 := by decide

private theorem val_cases (v : K) : v.val = 0 ∨ v.val = 1 := by
  have h := f2_val_lt v
  omega

private theorem normalize_sum (env : Environment K) (n v : ℕ) (t : Wire) (a : Word n) (r : Word n × Wire)
    (hv : v < 2^n)
    (hr : wordVal env a + wordVal env (maskConst n t v) + ((0 : Wire).eval env).val = wordVal env r.1 + 2^n * (r.2.eval env).val) :
    wordVal env a + (t.eval env).val * v = wordVal env r.1 + 2^n * (r.2.eval env).val := by
  rw [wordVal_maskConst, Nat.mod_eq_of_lt hv] at hr
  change wordVal env a + (t.eval env).val * v + 0 = _ at hr
  simpa only [Nat.add_zero] using hr

private theorem sem (env : Environment K) (s : Wire) (x : Word 254) (z : Word 254 × Wire)
    (t : Wire) (r : Word 254 × Wire)
    (hz : wordVal env (zeroWord 254) + 2^254 = wordVal env z.1 + wordVal env x + 2^254 * (z.2.eval env).val)
    (ht : t.eval env = s.eval env * (1 + z.2).eval env)
    (hr : wordVal env (xorWord t x) + wordVal env (maskConst 254 t (q+1)) + ((0 : Wire).eval env).val = wordVal env r.1 + 2^254 * (r.2.eval env).val) :
    wordVal env x < q → wordVal env r.1 = if s.eval env = 0 ∨ wordVal env x = 0 then wordVal env x else q - wordVal env x := by
  intro hx
  have hq : q + 1 < 2^254 := qbound
  have hd := wordVal_lt env z.1
  have hout := wordVal_lt env r.1
  have hc := val_cases (z.2.eval env)
  have hcarry := val_cases (r.2.eval env)
  rw [wordVal_zeroWord, Nat.zero_add] at hz
  have hs := val_cases (s.eval env)
  have htval : (t.eval env).val = (s.eval env).val * (1 - (z.2.eval env).val) := by
    rcases f2_cases (s.eval env) with hs | hs <;> rcases f2_cases (z.2.eval env) with hc | hc <;>
      simp [Expression.eval, hs, hc, f2_add_self] at ht ⊢ <;> rw [ht] <;> rfl
  have hv0 : (t.eval env).val = 0 → wordVal env (xorWord t x) = wordVal env x := by
    intro ht0
    rcases f2_cases (t.eval env) with h | h
    · exact xor_zero env x t h
    · rw [h] at ht0
      change 1 = 0 at ht0
      exact (Nat.one_ne_zero ht0).elim
  have hv1 : (t.eval env).val = 1 → wordVal env (xorWord t x) + wordVal env x + 1 = 2^254 := by
    intro ht1
    rcases f2_cases (t.eval env) with h | h
    · rw [h] at ht1
      change 0 = 1 at ht1
      exact (Nat.zero_ne_one ht1).elim
    · exact xor_one env x t h
  have hsum : wordVal env (xorWord t x) + (t.eval env).val * (q + 1) =
      wordVal env r.1 + 2^254 * (r.2.eval env).val := normalize_sum env 254 (q+1) t (xorWord t x) r qbound hr
  have hh := arithmetic (2^254) q (wordVal env x) (wordVal env z.1) (wordVal env r.1)
    (wordVal env (xorWord t x)) (z.2.eval env).val (r.2.eval env).val (s.eval env).val
    (t.eval env).val hq hx hd hout hc hcarry hs htval hz hv0 hv1 hsum
  have hs0 : (s.eval env).val = 0 ↔ s.eval env = 0 := by
    rcases f2_cases (s.eval env) with h | h <;> simp [h]
  by_cases h : s.eval env = 0
  · have hv : (s.eval env).val = 0 := hs0.mpr h
    simp only [h, hv, true_or, if_true] at hh ⊢
    exact hh
  · have hv : (s.eval env).val ≠ 0 := fun h0 => h (hs0.mp h0)
    simp only [h, hv, false_or] at hh ⊢
    exact hh

private theorem mask_shift (env : Environment K) (t : Wire) :
    wordVal env (maskConst 254 t (q + 1)) =
      2 * wordVal env (maskConst 253 t ((q + 1) / 2)) := by
  rw [wordVal_maskConst, wordVal_maskConst]
  have hq1 : q + 1 < 2 ^ 254 := by decide
  have hq1mod : (q + 1) % 2 ^ 254 = q + 1 := Nat.mod_eq_of_lt hq1
  have hhalf : (q + 1) / 2 < 2 ^ 253 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
    have : 2 ^ 254 = 2 * 2 ^ 253 := by rw [pow_succ']
    omega
  have hhalfmod : ((q + 1) / 2) % 2 ^ 253 = (q + 1) / 2 := Nat.mod_eq_of_lt hhalf
  rw [hq1mod, hhalfmod]
  have heven : 2 * ((q + 1) / 2) = q + 1 := by
    have : q % 2 = 1 := by decide
    omega
  rw [← heven]
  ring

theorem condNeg_sound (env : Environment K) (s : Wire) (x : Word 254) :
    soundJudge env (condNeg s x) (fun r => wordVal env x < q →
      wordVal env r = if s.eval env = 0 ∨ wordVal env x = 0 then wordVal env x else q - wordVal env x) :=
  soundJudge.bind (subConstLeft_sound env 0 x) fun z hz =>
  soundJudge.bind (andGate_sound env s (1 + z.2)) fun t ht =>
  soundJudge.bind (addLowZero_sound env (xorWord t x) (maskConst 253 t ((q + 1) / 2))) fun r hr =>
  soundJudge.pure r.1 (sem env s x z t r
    (by simpa [wordVal_zeroWord, wordVal_constWord] using hz) ht (by
      have hm := mask_shift env t
      rw [← hm] at hr
      simpa [Expression.eval] using hr))

theorem condNeg_complete (env : ProverEnvironment K) (s : Wire) (x : Word 254) :
    completeJudge env (condNeg s x) (fun r => wordVal env.toEnvironment x < q →
      wordVal env.toEnvironment r = if s.eval env.toEnvironment = 0 ∨ wordVal env.toEnvironment x = 0 then wordVal env.toEnvironment x else q - wordVal env.toEnvironment x) :=
  completeJudge.bind (subConstLeft_complete env 0 x) fun z hz =>
  completeJudge.bind (andGate_complete env s (1 + z.2)) fun t ht =>
  completeJudge.bind (addLowZero_complete env (xorWord t x) (maskConst 253 t ((q + 1) / 2))) fun r hr =>
  completeJudge.pure r.1 (sem env.toEnvironment s x z t r
    (by simpa [wordVal_zeroWord, wordVal_constWord] using hz) ht (by
      have hm := mask_shift env.toEnvironment t
      rw [← hm] at hr
      simpa [Expression.eval] using hr))
end Solution.BabyJubJubScalarMulFixedBaseGF2.ConditionalNeg
