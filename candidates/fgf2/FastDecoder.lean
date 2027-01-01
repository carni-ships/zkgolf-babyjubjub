import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.FastDecoder

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith


/-! A decoder specialized to a constant root enable of one.

At a split of a one-hot vector, only the first `m - 1` upper terms are
multiplied.  The final upper term is the XOR of the high input bit and those
terms (the input vector has odd parity), and the lower terms are XORs with the
corresponding upper terms.  Thus the split costs `m - 1` gates.
-/

def xorWord : {n : ℕ} → Word n → Wire
  | 0, _ => 0
  | n + 1, w => w[n] + xorWord (vpop w)

def splitUpper : {n : ℕ} → Wire → Word (n + 1) → Circuit K (Word (n + 1))
  | 0, bit, _ => pure #v[bit]
  | n + 1, bit, low => do
    let upperPrefix ← maskWord bit (vpop low)
    let upperLast := bit + xorWord upperPrefix
    return (upperPrefix.push upperLast).cast (by omega)

theorem splitUpper_cost : ∀ {n : ℕ} (bit : Wire) (low : Word (n + 1)),
    CostIs (splitUpper bit low) ⟨n, n⟩
  | 0, _, _ => CostIs.pure _
  | n + 1, bit, low =>
    costIs_eq (CostIs.bind
      (maskWord_cost bit (vpop low))
      (fun _ => CostIs.pure _)) (by
        change (⟨n + 1, n + 1⟩ : Count) = ⟨n + 1, n + 1⟩
        rfl)

theorem splitUpper_elab : ∀ {n : ℕ} (bit : Wire) (low : Word (n + 1)),
    ElabSpec (splitUpper bit low) n
  | 0, _, _ => ElabSpec.pure _
  | n + 1, bit, low =>
    (ElabSpec.bind (maskWord_elab bit (vpop low)) fun _ =>
      ElabSpec.pure _).eq (by omega)

theorem xorWord_affine : ∀ {n : ℕ} (w : Word n),
    GF2Core.AffineW w → Affine (xorWord w)
  | 0, _, _ => affine_const _
  | n + 1, w, hw =>
    affine_add (hw n (Nat.lt_succ_self n))
      (xorWord_affine (vpop w) (fun i hi => by simpa using hw i (Nat.lt_succ_of_lt hi)))

theorem splitUpper_checked {aff : Prop} :
    ∀ {n : ℕ} (bit : Wire) (low : Word (n + 1)),
      (aff → Affine bit) → (aff → GF2Core.AffineW low) →
      Checked aff (splitUpper bit low) GF2Core.AffineW
  | 0, bit, _, hbit, _ =>
    Checked.pure #v[bit] (fun h i hi => by
      have : i = 0 := by omega
      subst this
      exact hbit h)
  | n + 1, bit, low, hbit, hlow =>
    Checked.bind (maskWord_checked bit (vpop low) hbit
      (fun h i hi => by simpa using hlow h i (Nat.lt_succ_of_lt hi))) fun masked hmasked =>
    Checked.pure ((masked.push (bit + xorWord masked)).cast (by omega)) (fun h i hi => by
      simp only [Vector.getElem_cast]
      by_cases hip : i < n + 1
      · rw [Vector.getElem_push_lt hip]
        exact hmasked h i hip
      · have heq : i = n + 1 := by omega
        subst heq
        rw [Vector.getElem_push_eq]
        exact affine_add (hbit h) (xorWord_affine masked (hmasked h)))

def fastDecode : {d : ℕ} → Word d → Circuit K (Word (2 ^ d))
  | 0, _ => pure #v[1]
  | d + 1, bits => do
    let low ← fastDecode (vpop bits)
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    have hm : 2 ^ d - 1 + 1 = 2 ^ d := by omega
    let low' : Word ((2 ^ d - 1) + 1) := low.cast hm.symm
    let upper ← splitUpper bits[d] low'
    let upper' : Word (2 ^ d) := upper.cast hm
    let lower := Vector.ofFn fun i : Fin (2 ^ d) => low[i] + upper'[i]
    return (lower ++ upper').cast (by rw [pow_succ', Nat.two_mul])

theorem fastDecode_cost : ∀ {d : ℕ} (bits : Word d),
    CostIs (fastDecode bits) ⟨2 ^ d - 1 - d, 2 ^ d - 1 - d⟩
  | 0, _ => CostIs.pure _
  | d + 1, bits =>
    costIs_eq (CostIs.bind (fastDecode_cost (vpop bits)) fun _ =>
      CostIs.bind (splitUpper_cost bits[d] _) fun _ => CostIs.pure _) (by
        have hp := Nat.two_pow_pos d
        have hp' : 1 ≤ 2 ^ d := by omega
        have hd : d < 2 ^ d := Nat.lt_two_pow_self
        have hdm : d ≤ 2 ^ d - 1 := by omega
        have hdm' : d + 1 ≤ 2 ^ d := by omega
        rw [Count.add_zero]
        simp only [Count.add, Count.zero, pow_succ']
        change (⟨(2 ^ d - 1 - d) + (2 ^ d - 1),
          (2 ^ d - 1 - d) + (2 ^ d - 1)⟩ : Count) =
          ⟨2 * 2 ^ d - 1 - (d + 1), 2 * 2 ^ d - 1 - (d + 1)⟩
        apply congrArg₂ (fun a b : ℕ => (⟨a, b⟩ : Count))
        all_goals omega)

theorem fastDecode_elab : ∀ {d : ℕ} (bits : Word d),
    ElabSpec (fastDecode bits) (2 ^ d - 1 - d)
  | 0, _ => ElabSpec.pure _
  | d + 1, bits =>
    (ElabSpec.bind (fastDecode_elab (vpop bits)) fun _ =>
      ElabSpec.bind (splitUpper_elab bits[d] _) fun _ =>
        ElabSpec.pure _).eq (by
      have hp := Nat.two_pow_pos d
      have hd : d < 2 ^ d := Nat.lt_two_pow_self
      have hdm : d ≤ 2 ^ d - 1 := by omega
      have hdm' : d + 1 ≤ 2 ^ d := by omega
      rw [pow_succ']
      omega)

theorem fastDecode_checked {aff : Prop} :
    ∀ {d : ℕ} (bits : Word d),
      (aff → GF2Core.AffineW bits) →
      Checked aff (fastDecode bits) GF2Core.AffineW
  | 0, bits, hbits =>
    Checked.pure #v[1] (fun _ i hi => by
      have : i = 0 := by omega
      subst this
      exact affine_const _)
  | d + 1, bits, hbits =>
    Checked.bind (fastDecode_checked (vpop bits)
      (fun h i hi => by simpa using hbits h i (Nat.lt_succ_of_lt hi))) fun low hlow =>
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    have hm : 2 ^ d - 1 + 1 = 2 ^ d := by omega
    let low' : Word ((2 ^ d - 1) + 1) := low.cast hm.symm
    Checked.bind (splitUpper_checked bits[d] low'
      (fun h => hbits h d (Nat.lt_succ_self d))
      (fun h i hi => by
        exact hlow h i (by omega))) fun upper hupper =>
    let upper' : Word (2 ^ d) := upper.cast hm
    let lower := Vector.ofFn fun i : Fin (2 ^ d) => low[i] + upper'[i]
    Checked.pure ((lower ++ upper').cast (by rw [pow_succ', Nat.two_mul]))
      (fun h i hi => by
        simp only [Vector.getElem_cast]
        by_cases hlo : i < 2 ^ d
        · rw [Vector.getElem_append_left hlo]
          simpa [lower, upper'] using
            (affine_add (hlow h i hlo) (hupper h i (by omega)))
        · rw [Vector.getElem_append_right (by rw [pow_succ'] at hi; omega) (by omega)]
          exact hupper h (i - 2 ^ d) (by rw [pow_succ'] at hi; omega))

theorem xorWord_reads : ∀ {n k : ℕ} (w : Word n),
    ReadsW k w → Reads k (xorWord w)
  | 0, _, _, _ => Reads.const _ _
  | n + 1, k, w, hw =>
    Reads.add (hw n (Nat.lt_succ_self n))
      (xorWord_reads (vpop w) (fun i hi => by simpa using hw i (Nat.lt_succ_of_lt hi)))

theorem splitUpper_safe : ∀ {n k : ℕ} (bit : Wire) (low : Word (n + 1)),
    Reads k bit → ReadsW k low → Safe k (splitUpper bit low)
      (fun k' w => ReadsW k' w)
  | 0, k, bit, _, hbit, _ =>
    Safe.pure #v[bit] (fun k' hk' i hi => by
      have : i = 0 := by omega
      subst this
      exact hbit.mono hk')
  | n + 1, k, bit, low, hbit, hlow =>
    Safe.bind (maskWord_safe bit (vpop low) hbit
      (fun i hi => by simpa using (hlow i (Nat.lt_succ_of_lt hi)))) fun k1 hk1 masked hmasked =>
    Safe.pure ((masked.push (bit + xorWord masked)).cast (by omega)) (fun k2 hk2 i hi => by
      simp only [Vector.getElem_cast]
      by_cases hip : i < n + 1
      · rw [Vector.getElem_push_lt hip]
        exact (hmasked i hip).mono hk2
      · have heq : i = n + 1 := by omega
        subst heq
        rw [Vector.getElem_push_eq]
        exact (hbit.mono (le_trans hk1 hk2)).add
          ((xorWord_reads masked hmasked).mono hk2))

theorem fastDecode_safe : ∀ {d k : ℕ} (bits : Word d),
    ReadsW k bits → Safe k (fastDecode bits) (fun k' w => ReadsW k' w)
  | 0, k, bits, hbits =>
    Safe.pure #v[1] (fun _ _ i hi => by
      have : i = 0 := by omega
      subst this
      exact Reads.const _ _)
  | d + 1, k, bits, hbits =>
    Safe.bind (fastDecode_safe (vpop bits)
      (fun i hi => by simpa using hbits i (Nat.lt_succ_of_lt hi))) fun k1 hk1 low hlow =>
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    have hm : 2 ^ d - 1 + 1 = 2 ^ d := by omega
    let low' : Word ((2 ^ d - 1) + 1) := low.cast hm.symm
    Safe.bind (splitUpper_safe bits[d] low'
      ((hbits d (Nat.lt_succ_self d)).mono hk1)
      (fun i hi => by
        exact (hlow i (by omega)).mono le_rfl)) fun k2 hk2 upper hupper =>
    let upper' : Word (2 ^ d) := upper.cast hm
    let lower := Vector.ofFn fun i : Fin (2 ^ d) => low[i] + upper'[i]
    Safe.pure ((lower ++ upper').cast (by rw [pow_succ', Nat.two_mul]))
      (fun k3 hk3 i hi => by
        simp only [Vector.getElem_cast]
        by_cases hlo : i < 2 ^ d
        · rw [Vector.getElem_append_left hlo]
          simpa [lower, upper'] using
            ((hlow i hlo).mono (le_trans hk2 hk3)).add
              ((hupper i (by omega)).mono hk3)
        · rw [Vector.getElem_append_right (by rw [pow_succ'] at hi; omega) (by omega)]
          exact (hupper (i - 2 ^ d) (by rw [pow_succ'] at hi; omega)).mono hk3)

open scoped BigOperators

theorem parity_onehot (n : ℕ) (j : Fin (n + 1)) (b : K) :
    (∑ i : Fin n, (if i.castSucc = j then b else 0)) +
      (if Fin.last n = j then b else 0) = b := by
  have h : (∑ i : Fin (n + 1), if i = j then b else 0) = b := by simp
  rw [Fin.sum_univ_castSucc] at h
  exact h

theorem parity_last (n : ℕ) (j : Fin (n + 1)) (b : K) :
    b + (∑ i : Fin n, (if i.castSucc = j then b else 0)) =
      (if Fin.last n = j then b else 0) := by
  have h := parity_onehot n j b
  have hh := congrArg (fun x : K => x + (∑ i : Fin n, (if i.castSucc = j then b else 0))) h
  simpa [add_assoc, add_comm, add_left_comm, f2_add_self] using hh.symm

theorem xorWord_eval (env : Environment K) : ∀ {n : ℕ} (w : Word n),
    (xorWord w).eval env = ∑ i : Fin n, w[i].eval env
  | 0, w => by simp [xorWord, Expression.eval]
  | n + 1, w => by
    rw [xorWord, Fin.sum_univ_castSucc]
    change w[n].eval env + (xorWord (vpop w)).eval env = _
    rw [xorWord_eval env (vpop w)]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp

theorem parity_masked (env : Environment K) {n : ℕ} (w : Word n)
    (j : Fin (n + 1)) (b : K)
    (hw : ∀ i : Fin n, w[i].eval env = if i.castSucc = j then b else 0) :
    b + (xorWord w).eval env = if Fin.last n = j then b else 0 := by
  rw [xorWord_eval]
  have h : (∑ i : Fin n, w[i].eval env) = ∑ i : Fin n, (if i.castSucc = j then b else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hw i
  rw [h]
  exact parity_last n j b

theorem maskWord_sound_pointwise (env : Environment K) : ∀ {n : ℕ} (s : Wire) (a : Word n),
    soundJudge env (maskWord s a) (fun out => ∀ i (hi : i < n),
      out[i].eval env = s.eval env * a[i].eval env)
  | 0, s, a => soundJudge.pure #v[] (by intro i hi; omega)
  | n + 1, s, a =>
    soundJudge.bind (maskWord_sound_pointwise env s (vpop a)) fun lo hlo =>
    soundJudge.bind (andGate_sound env s a[n]) fun hi hhi =>
    soundJudge.pure (lo.push hi) (by
      intro i hit
      by_cases h : i < n
      · rw [Vector.getElem_push_lt h, hlo i h]
        simp
      · have heq : i = n := by omega
        subst i
        rw [Vector.getElem_push_eq]
        exact hhi)

theorem maskWord_complete_pointwise (env : ProverEnvironment K) : ∀ {n : ℕ} (s : Wire) (a : Word n),
    completeJudge env (maskWord s a) (fun out => ∀ i (hi : i < n),
      out[i].eval env.toEnvironment = s.eval env.toEnvironment * a[i].eval env.toEnvironment)
  | 0, s, a => completeJudge.pure #v[] (by intro i hi; omega)
  | n + 1, s, a =>
    completeJudge.bind (maskWord_complete_pointwise env s (vpop a)) fun lo hlo =>
    completeJudge.bind (andGate_complete env s a[n]) fun hi hhi =>
    completeJudge.pure (lo.push hi) (by
      intro i hit
      by_cases h : i < n
      · rw [Vector.getElem_push_lt h, hlo i h]
        simp
      · have heq : i = n := by omega
        subst i
        rw [Vector.getElem_push_eq]
        exact hhi)

theorem split_last_eval (env : Environment K) {n : ℕ} (bit : Wire)
    (low : Word (n + 1)) (masked : Word n) (j : Fin (n + 1))
    (hlow : ∀ i : Fin (n + 1), low[i].eval env = if i = j then 1 else 0)
    (hm : ∀ i (hi : i < n), masked[i].eval env = bit.eval env * (vpop low)[i].eval env) :
    (bit + xorWord masked).eval env = bit.eval env * low[n].eval env := by
  change bit.eval env + (xorWord masked).eval env = _
  have hprefix : ∀ i : Fin n, masked[i].eval env = if i.castSucc = j then bit.eval env else 0 := by
    intro i
    have hh := hm i.val i.isLt
    have hl := hlow i.castSucc
    simp at hh
    change masked[i.val].eval env = _
    change low[i.val].eval env = _ at hl
    rw [hh, hl]
    split_ifs <;> simp_all
  rw [parity_masked env masked j (bit.eval env) hprefix]
  have hlast := hlow (Fin.last n)
  change low[n].eval env = _ at hlast
  rw [hlast]
  split_ifs <;> simp_all


theorem splitUpper_sound (env : Environment K) : ∀ {n : ℕ} (bit : Wire) (low : Word (n + 1)) (j : Fin (n + 1)),
    (∀ i : Fin (n + 1), low[i].eval env = if i = j then 1 else 0) →
    soundJudge env (splitUpper bit low) (fun out => ∀ i (hi : i < n + 1),
      out[i].eval env = bit.eval env * low[i].eval env)
  | 0, bit, low, j, hl => soundJudge.pure #v[bit] (by
      intro i hi
      have : i = 0 := by omega
      subst i
      have hj : j = 0 := Fin.eq_zero j
      subst j
      have h := hl 0
      simp at h
      simp [h])
  | n + 1, bit, low, j, hl =>
    soundJudge.bind (maskWord_sound_pointwise env bit (vpop low)) fun masked hm =>
    soundJudge.pure ((masked.push (bit + xorWord masked)).cast (by omega)) (by
      intro i hi
      simp only [Vector.getElem_cast]
      by_cases hip : i < n + 1
      · rw [Vector.getElem_push_lt hip, hm i hip]
        simp
      · have heq : i = n + 1 := by omega
        subst i
        rw [Vector.getElem_push_eq]
        exact split_last_eval env bit low masked j hl hm)

theorem splitUpper_complete (env : ProverEnvironment K) : ∀ {n : ℕ} (bit : Wire) (low : Word (n + 1)) (j : Fin (n + 1)),
    (∀ i : Fin (n + 1), low[i].eval env.toEnvironment = if i = j then 1 else 0) →
    completeJudge env (splitUpper bit low) (fun out => ∀ i (hi : i < n + 1),
      out[i].eval env.toEnvironment = bit.eval env.toEnvironment * low[i].eval env.toEnvironment)
  | 0, bit, low, j, hl => completeJudge.pure #v[bit] (by
      intro i hi
      have : i = 0 := by omega
      subst i
      have hj : j = 0 := Fin.eq_zero j
      subst j
      have h := hl 0
      simp at h
      simp [h])
  | n + 1, bit, low, j, hl =>
    completeJudge.bind (maskWord_complete_pointwise env bit (vpop low)) fun masked hm =>
    completeJudge.pure ((masked.push (bit + xorWord masked)).cast (by omega)) (by
      intro i hi
      simp only [Vector.getElem_cast]
      by_cases hip : i < n + 1
      · rw [Vector.getElem_push_lt hip, hm i hip]
        simp
      · have heq : i = n + 1 := by omega
        subst i
        rw [Vector.getElem_push_eq]
        exact split_last_eval env.toEnvironment bit low masked j hl hm)

private theorem fastDecode_step_eval (env : Environment K) {d : ℕ}
    (bits : Word (d + 1)) (low upper : Word (2 ^ d))
    (hlow : ∀ i (hi : i < 2 ^ d), low[i].eval env = if i = wordVal env (vpop bits) then 1 else 0)
    (hu : ∀ i (hi : i < 2 ^ d), upper[i].eval env = bits[d].eval env * low[i].eval env) :
    ∀ i (hi : i < 2 ^ (d + 1)),
      (((Vector.ofFn fun i : Fin (2 ^ d) => low[i] + upper[i]) ++ upper).cast
        (by rw [pow_succ', Nat.two_mul] : 2 ^ d + 2 ^ d = 2 ^ (d + 1)))[i].eval env =
        if i = wordVal env bits then 1 else 0 := by
  intro i hi
  simp only [Vector.getElem_cast]
  rw [wordVal_pop env bits]
  have hpop := wordVal_lt env (vpop bits)
  by_cases hlo : i < 2 ^ d
  · rw [Vector.getElem_append_left hlo]
    simp only [Vector.getElem_ofFn, Expression.eval]
    change low[i].eval env + upper[i].eval env = _
    rw [hu i hlo, hlow i hlo]
    rcases f2_cases (bits[d].eval env) with hb | hb
    · have hv : (bits[d].eval env).val = 0 := by rw [hb]; rfl
      simp [hb, hv]
    · have hv : (bits[d].eval env).val = 1 := by rw [hb]; decide
      have hn : i ≠ wordVal env (vpop bits) + 2 ^ d := by omega
      rw [hv, Nat.mul_one]
      simp [hb, hn, f2_add_self]
  · have hge : 2 ^ d ≤ i := by omega
    have hsub : i - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hi; omega
    rw [Vector.getElem_append_right (by rw [pow_succ'] at hi; omega) hge, hu _ hsub, hlow _ hsub]
    rcases f2_cases (bits[d].eval env) with hb | hb
    · have hv : (bits[d].eval env).val = 0 := by rw [hb]; rfl
      have hn : i ≠ wordVal env (vpop bits) := by omega
      simp [hb, hv, hn]
    · have hv : (bits[d].eval env).val = 1 := by rw [hb]; decide
      have heq : i - 2 ^ d = wordVal env (vpop bits) ↔ i = wordVal env (vpop bits) + 2 ^ d := by omega
      rw [hv, Nat.mul_one]
      simp [hb, heq]

theorem fastDecode_sound (env : Environment K) :
    ∀ {d : ℕ} (bits : Word d),
      soundJudge env (fastDecode bits) (fun out =>
        ∀ i (hlt : i < 2 ^ d),
          out[i].eval env = if i = wordVal env bits then 1 else 0)
  | 0, bits => soundJudge.pure #v[1] (by
      intro i hi
      have : i = 0 := by omega
      subst i
      rw [wordVal_zero_n]
      simp [Expression.eval])
  | d + 1, bits =>
    soundJudge.bind (fastDecode_sound env (vpop bits)) fun low hlow =>
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    have hm : 2 ^ d - 1 + 1 = 2 ^ d := by omega
    let low' : Word ((2 ^ d - 1) + 1) := low.cast hm.symm
    let j : Fin ((2 ^ d - 1) + 1) := ⟨wordVal env (vpop bits), by have := wordVal_lt env (vpop bits); omega⟩
    have hl : ∀ i : Fin ((2 ^ d - 1) + 1), low'[i].eval env = if i = j then 1 else 0 := by
      intro i
      have hh := hlow i.val (by omega)
      simpa [low', j, Fin.ext_iff] using hh
    soundJudge.bind (splitUpper_sound env bits[d] low' j hl) fun upper hu =>
    let upper' : Word (2 ^ d) := upper.cast hm
    have hu' : ∀ i (hi : i < 2 ^ d), upper'[i].eval env = bits[d].eval env * low[i].eval env := by
      intro i hi
      have h := hu i (by omega)
      change upper[i].eval env = bits[d].eval env * (low.cast hm.symm)[i].eval env at h
      simp only [Vector.getElem_cast] at h
      simpa only [upper', Vector.getElem_cast] using h
    soundJudge.pure _ (fastDecode_step_eval env bits low upper' hlow hu')

theorem fastDecode_complete (env : ProverEnvironment K) :
    ∀ {d : ℕ} (bits : Word d),
      completeJudge env (fastDecode bits) (fun out =>
        ∀ i (hlt : i < 2 ^ d),
          out[i].eval env.toEnvironment = if i = wordVal env.toEnvironment bits then 1 else 0)
  | 0, bits => completeJudge.pure #v[1] (by
      intro i hi
      have : i = 0 := by omega
      subst i
      rw [wordVal_zero_n]
      simp [Expression.eval])
  | d + 1, bits =>
    completeJudge.bind (fastDecode_complete env (vpop bits)) fun low hlow =>
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    have hm : 2 ^ d - 1 + 1 = 2 ^ d := by omega
    let low' : Word ((2 ^ d - 1) + 1) := low.cast hm.symm
    let j : Fin ((2 ^ d - 1) + 1) := ⟨wordVal env.toEnvironment (vpop bits), by have := wordVal_lt env.toEnvironment (vpop bits); omega⟩
    have hl : ∀ i : Fin ((2 ^ d - 1) + 1), low'[i].eval env.toEnvironment = if i = j then 1 else 0 := by
      intro i
      have hh := hlow i.val (by omega)
      simpa [low', j, Fin.ext_iff] using hh
    completeJudge.bind (splitUpper_complete env bits[d] low' j hl) fun upper hu =>
    let upper' : Word (2 ^ d) := upper.cast hm
    have hu' : ∀ i (hi : i < 2 ^ d), upper'[i].eval env.toEnvironment = bits[d].eval env.toEnvironment * low[i].eval env.toEnvironment := by
      intro i hi
      have h := hu i (by omega)
      change upper[i].eval env.toEnvironment = bits[d].eval env.toEnvironment * (low.cast hm.symm)[i].eval env.toEnvironment at h
      simp only [Vector.getElem_cast] at h
      simpa only [upper', Vector.getElem_cast] using h
    completeJudge.pure _ (fastDecode_step_eval env.toEnvironment bits low upper' hlow hu')

end Solution.BabyJubJubScalarMulFixedBaseGF2.FastDecoder
