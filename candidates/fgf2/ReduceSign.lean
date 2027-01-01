import Solution.BabyJubJubScalarMulFixedBaseGF2.FastDecoder
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.ReduceSign
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt

def low (w : Word 254) : Word 251 := zextWord (sliceWord w 0 247 (by decide)) 4
def top (w : Word 254) : Word 7 := sliceWord w 247 7 (by decide)
def residue (i : Fin 128) : ℕ :=
  (i.val * 2^247 + MontCurve.l_order - (MontCurve.l_order + 1) / 2 + 2^246) % MontCurve.l_order
def table (i : Fin 128) : ℕ :=
  if residue i ≤ MontCurve.l_order / 2 then 2^250 - 2^246 + residue i
  else 2^250 - 2^246 + residue i - MontCurve.l_order

def reduce (w : Word 254) : Circuit K (Word 250 × Wire) := do
  let oh ← FastDecoder.fastDecode (top w)
  let r ← rippleAddCin (low w) (selectConstTable 251 oh table) 0
  return (magWord r.1 0 251 (by decide) (by decide), (1 : Wire) + r.1[250])

def cost : ℕ := 371

theorem reduce_cost (w : Word 254) : CostIs (reduce w) ⟨cost, cost⟩ := by
  unfold reduce cost
  exact costIs_eq (CostIs.bind (FastDecoder.fastDecode_cost (top w)) fun oh =>
    CostIs.bind (rippleAddCin_cost (low w) (selectConstTable 251 oh table) 0) fun _ =>
    CostIs.pure _) (by decide)

theorem reduce_elab (w : Word 254) : ElabSpec (reduce w) cost := by
  unfold reduce cost
  exact (ElabSpec.bind (FastDecoder.fastDecode_elab (top w)) fun oh =>
    ElabSpec.bind (rippleAddCin_elab (low w) (selectConstTable 251 oh table) 0) fun _ =>
    ElabSpec.pure _).eq (by decide)

theorem reduce_checked {aff : Prop} (w : Word 254) (hw : aff → GF2Core.AffineW w) :
    Checked aff (reduce w) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2) := by
  unfold reduce
  exact Checked.bind (FastDecoder.fastDecode_checked (top w)
    (fun h => affine_sliceWord (hw h) 247 7 (by decide))) fun oh hoh =>
    Checked.bind (rippleAddCin_checked (low w) (selectConstTable 251 oh table) 0
      (fun h => affine_zextWord (affine_sliceWord (hw h) 0 247 (by decide)) 4)
      (fun h => affine_selectConstTable 251 (hoh h) table) (fun _ => affine_const 0)) fun r hr =>
    Checked.pure _ (fun h => ⟨affine_magWord (hr h).1 0 251 (by decide) (by decide),
      affine_add (affine_const 1) ((hr h).1 250 (by decide))⟩)

theorem reduce_safe {k : ℕ} (w : Word 254) (hw : ReadsW k w) :
    Safe k (reduce w) (fun k' r => ReadsW k' r.1 ∧ Reads k' r.2) := by
  unfold reduce
  exact Safe.bind (FastDecoder.fastDecode_safe (top w)
    (reads_sliceWord hw 247 7 (by decide))) fun k1 hk1 oh hoh =>
    Safe.bind (rippleAddCin_safe (low w) (selectConstTable 251 oh table) 0
      (reads_zextWord (reads_sliceWord (fun i hi => (hw i hi).mono hk1) 0 247 (by decide)) 4)
      (reads_selectConstTable 251 hoh table) (Reads.const k1 0)) fun _ _ r hr =>
    Safe.pure _ (fun _ hk => ⟨reads_magWord (fun i hi => (hr.1 i hi).mono hk) 0 251 (by decide) (by decide),
      Reads.add (Reads.const _ _) ((hr.1 250 (by decide)).mono hk)⟩)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 100000 in
theorem table_facts : ∀ i : Fin 128,
    table i + 2^247 < 2^251 ∧
    2^250 ≤ table i + 53566 * 2^234 ∧
    table i + 2^247 ≤ 2^250 + 53566 * 2^234 ∧
    (2 * table i + 1) % MontCurve.l_order =
      (2 * (i.val * 2^247 + 2^250)) % MontCurve.l_order := by
  decide

private theorem sign_bit (env : Environment K) (w : Word 251) :
    winSign (wordVal env w) 0 251 = decide ((w[250].eval env).val = 1) := by
  unfold winSign
  simp only [Nat.reduceSub, Nat.zero_add]
  rw [Nat.testBit_eq_decide_div_mod_eq, wordVal_pop env w,
    mul_comm (2 ^ 250), Nat.add_mul_div_right _ _ (Nat.two_pow_pos 250),
    Nat.div_eq_of_lt (wordVal_lt env (vpop w)), Nat.zero_add]
  have h1val : ((1 : K).val) = 1 := by decide
  rcases f2_cases (w[250].eval env) with h0 | h1
  · simp [h0, ZMod.val_zero]
  · simp [h1, h1val]

private theorem sign_coeff (env : Environment K) (w : Word 251) :
    (if ((1 : Wire) + w[250]).eval env = 1 then (-1 : ℤ) else 1) =
      (if winSign (wordVal env w) 0 251 then (1 : ℤ) else -1) := by
  rw [sign_bit]
  have h1val : ((1 : K).val) = 1 := by decide
  have h11 : (1 : K) + 1 = 0 := by decide
  rcases f2_cases (w[250].eval env) with hz | ho
  · simp [Expression.eval, hz, ZMod.val_zero]
  · simp [Expression.eval, ho, h1val, h11]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 100000 in
private theorem result_math (env : Environment K) (w : Word 254) (oh : Word 128)
    (r : Word 251 × Wire)
    (hoh : ∀ i (hi : i < 128), oh[i].eval env = if i = wordVal env (top w) then 1 else 0)
    (hr : wordVal env (low w) + wordVal env (selectConstTable 251 oh table) + ((0 : Wire).eval env).val =
      wordVal env r.1 + 2^251 * (r.2.eval env).val) :
    wordVal env w < 2^254 ∧
    wordVal env (magWord r.1 0 251 (by decide) (by decide)) < 53566 * 2^234 ∧
    (2 * (wordVal env w : ℤ)) ≡
      (if ((1 : Wire) + r.1[250]).eval env = 1 then -1 else 1) *
        (2 * (wordVal env (magWord r.1 0 251 (by decide) (by decide)) : ℤ) + 1)
      [ZMOD (MontCurve.l_order : ℤ)] := by
  have ht : wordVal env (top w) < 128 := wordVal_lt env (top w)
  let j : Fin 128 := ⟨wordVal env (top w), ht⟩
  have hf := table_facts j
  have hc : table j < 2^251 := by omega
  have hs := wordVal_selectConstTable env 251 oh table (wordVal env (top w)) ht hoh
  rw [Nat.mod_eq_of_lt hc] at hs
  have hl : wordVal env (low w) = wordVal env w % 2^247 := by
    simp [low, wordVal_zextWord, wordVal_sliceWord, sliceNat]
  have htop : wordVal env (top w) = wordVal env w / 2^247 := by
    rw [top, wordVal_sliceWord]
    simp only [sliceNat]
    apply Nat.mod_eq_of_lt
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^247)).2
    have hw := wordVal_lt env w
    norm_num at hw ⊢
    omega
  have hlo := Nat.mod_lt (wordVal env w) (by decide : 0 < 2^247)
  have heq := Nat.mod_add_div (wordVal env w) (2^247)
  have hr' : wordVal env (low w) + table j = wordVal env r.1 := by
    rw [hs] at hr
    simp [Expression.eval] at hr
    rw [hl]
    omega
  have hm : Nat.ModEq MontCurve.l_order (2 * wordVal env r.1 + 1)
      (2 * wordVal env w + 2^251) := by
    have hh := Nat.ModEq.add_left (2 * wordVal env (low w)) hf.2.2.2
    change (2 * wordVal env (low w) + (2 * table j + 1)) % MontCurve.l_order =
      (2 * wordVal env (low w) + 2 * (j.val * 2^247 + 2^250)) % MontCurve.l_order at hh
    have hleft : 2 * wordVal env (low w) + (2 * table j + 1) = 2 * wordVal env r.1 + 1 := by omega
    have hright : 2 * wordVal env (low w) + 2 * (j.val * 2^247 + 2^250) = 2 * wordVal env w + 2^251 := by
      simp only [j, hl, htop]
      omega
    rw [hleft, hright] at hh
    exact hh
  have hmz : ((2 * wordVal env r.1 + 1 : ℕ) : ℤ) ≡
      ((2 * wordVal env w + 2^251 : ℕ) : ℤ) [ZMOD (MontCurve.l_order : ℤ)] := by
    exact_mod_cast hm
  have hodd := signedOdd_eq (wordVal env r.1) 0 251 (by decide)
  have hval := wordVal_lt env r.1
  have hslice : sliceNat (wordVal env r.1) 0 251 = wordVal env r.1 := by
    simpa only [sliceNat, pow_zero, Nat.div_one] using Nat.mod_eq_of_lt hval
  rw [hslice] at hodd
  have hsign := sign_bit env r.1
  have hsgn := sign_coeff env r.1
  have hmag : wordVal env (magWord r.1 0 251 (by decide) (by decide)) < 53566 * 2^234 := by
    rw [wordVal_magWord]
    have hlow : 2^250 ≤ wordVal env r.1 + 53566 * 2^234 := by omega
    have hupp : wordVal env r.1 < 2^250 + 53566 * 2^234 := by omega
    cases h : winSign (wordVal env r.1) 0 251 <;> simp only [h, Bool.false_eq_true, if_false, if_true] at hodd <;> omega
  refine ⟨wordVal_lt env w, hmag, ?_⟩
  rw [hsgn, wordVal_magWord, hodd]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hmz
  have h := hmz.add_right (-(2^251 : ℤ))
  convert h.symm using 1 <;> ring

theorem reduce_sound (env : Environment K) (w : Word 254) :
    soundJudge env (reduce w) (fun r => wordVal env w < 2^254 ∧ wordVal env r.1 < 53566 * 2^234 ∧
      (2 * (wordVal env w : ℤ)) ≡
        (if r.2.eval env = 1 then -1 else 1) * (2 * (wordVal env r.1 : ℤ) + 1)
        [ZMOD (MontCurve.l_order : ℤ)]) := by
  unfold reduce
  apply soundJudge.bind (FastDecoder.fastDecode_sound env (top w))
  intro oh hoh
  apply soundJudge.bind (rippleAddCin_sound env (low w) (selectConstTable 251 oh table) 0)
  intro r hr
  apply soundJudge.pure
  apply result_math env w oh r
  · intro i hi
    simpa [Expression.eval] using hoh i hi
  · exact hr

theorem reduce_complete (env : ProverEnvironment K) (w : Word 254) :
    completeJudge env (reduce w) (fun r => wordVal env.toEnvironment w < 2^254 ∧ wordVal env.toEnvironment r.1 < 53566 * 2^234 ∧
      (2 * (wordVal env.toEnvironment w : ℤ)) ≡
        (if r.2.eval env.toEnvironment = 1 then -1 else 1) * (2 * (wordVal env.toEnvironment r.1 : ℤ) + 1)
        [ZMOD (MontCurve.l_order : ℤ)]) := by
  unfold reduce
  apply completeJudge.bind (FastDecoder.fastDecode_complete env (top w))
  intro oh hoh
  apply completeJudge.bind (rippleAddCin_complete env (low w) (selectConstTable 251 oh table) 0)
  intro r hr
  apply completeJudge.pure
  apply result_math env.toEnvironment w oh r
  · intro i hi
    simpa [Expression.eval] using hoh i hi
  · exact hr

end Solution.BabyJubJubScalarMulFixedBaseGF2.ReduceSign
