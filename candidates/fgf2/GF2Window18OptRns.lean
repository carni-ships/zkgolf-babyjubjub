import Solution.BabyJubJubScalarMulFixedBaseGF2.NineRows
import Solution.BabyJubJubScalarMulFixedBaseGF2.ReduceSign
import Solution.BabyJubJubScalarMulFixedBaseGF2.SignedPeriod
import Solution.BabyJubJubScalarMulFixedBaseGF2.ConditionalNeg
import Solution.BabyJubJubScalarMulFixedBaseGF2.MixedRows
import Solution.BabyJubJubScalarMulFixedBaseGF2.MixedDecoder
import Solution.BabyJubJubScalarMulFixedBaseGF2.FastDecoder
import Solution.BabyJubJubScalarMulFixedBaseGF2.EightRows
import Solution.BabyJubJubScalarMulFixedBaseGF2.RowLookup
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsComplete
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontFinalizeRns
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsF2
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsLookup
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsPre

/-!
# Non-Uniform (16 + 4×16 + 10×17) Signed-Odd Windowed Fixed-Base BabyJubJub Scalar Multiplication over GF(2) (RNS Engine)

Uses non-uniform signed-odd windowing (`16 + 4×16 + 10×17 = 250` bits) with 14 affine Montgomery
additions with fused chord checks and a final `montFinalizeRnsF`.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18OptRns

set_option maxRecDepth 8192

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Challenge.Instances.BabyJubJubScalarMulFixedBaseGF2.Interface
open Specs.BabyJubJub (q Fq Point base8 scalarBits OnCurve)
open Solution.BabyJubJubScalarMulFixedBaseGF2.GroupLaw
open Solution.BabyJubJubScalarMulFixedBaseGF2.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Mont
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontFinalizeRns
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsF2
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsLookup
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2MontRnsPre

attribute [local irreducible] selectConstTable muxWord muxRns montRnsInitPre montAddStepRnsPre montFinalizeRns montAddStepRnsSignedPre0F montAddStepRnsSignedPreF montFinalizeRnsF
  montAddStepRnsSignedPreCost montFinalizeRnsCost montAddStepRnsSignedPreElab montFinalizeRnsElab
  muxRnsCost muxRnsElab win0Table

private theorem wordVal_testBit (env : Environment K) {n : ℕ} (w : Word n) (i : ℕ) (hi : i < n) :
    (wordVal env w).testBit i = decide ((w[i].eval env).val = 1) := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    rw [wordVal_pop env w]
    have hlo : wordVal env (vpop w) < 2 ^ m := wordVal_lt env (vpop w)
    have h1val : ((1 : K).val) = 1 := by decide
    by_cases him : i < m
    · have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add]; congr 1; omega
      have hdvd : 2 ^ i ∣ 2 ^ m * (w[m].eval env).val := by
        rw [hpow, Nat.mul_assoc]; exact Nat.dvd_mul_right _ _
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_of_dvd_left hdvd]
      have hdiv_hi : (2 ^ m * (w[m].eval env).val / 2 ^ i) % 2 = 0 := by
        rw [hpow, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
        have h2 : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 (by omega)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2 _)
      rw [Nat.add_mod, hdiv_hi, Nat.add_zero, Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq]
      have hsub := ih (vpop w) i him
      simpa [vpop] using hsub
    · have hieq : i = m := by omega
      subst i
      rw [Nat.testBit_eq_decide_div_mod_eq, mul_comm (2 ^ m),
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hlo, Nat.zero_add]
      rcases f2_cases (w[m].eval env) with h0 | h1
      · simp [h0, ZMod.val_zero]
      · simp [h1, h1val]

private theorem sign_eq_one_iff_winSign (env : Environment K) (kBits : Word 250)
    (off len : ℕ) (hlen : 1 ≤ len) (h : off + len ≤ 250) :
    (kBits[off + (len - 1)]'(by omega)).eval env = 1 ↔ winSign (wordVal env kBits) off len = true := by
  unfold winSign
  rw [wordVal_testBit env kBits (off + (len - 1)) (by omega)]
  have h1val : ((1 : K).val) = 1 := by decide
  rcases f2_cases ((kBits[off + (len - 1)]'(by omega)).eval env) with h0 | h1
  · simp [h0]
  · simp [h1, h1val]

private theorem signedPoint_spec (sign : Bool) (mag e : ℕ) :
    zsmulG ((if sign then (1 : ℤ) else -1) * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ e) =
      if sign then smul ((2 * mag + 1) * 2 ^ e) G_half
      else edNeg (smul ((2 * mag + 1) * 2 ^ e) G_half) := by
  unfold zsmulG
  cases sign
  · have hneg : ¬ (0 ≤ (-1 : ℤ) * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ e) := by
      have : (0 : ℤ) < (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ e := by positivity
      linarith
    simp only [Bool.false_eq_true, ↓reduceIte, hneg]
    congr 2
    have hpos : -((-1 : ℤ) * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ e) = (((2 * mag + 1) * 2 ^ e : ℕ) : ℤ) := by
      push_cast; ring
    rw [hpos, Int.toNat_natCast]
  · have hpos : (0 : ℤ) ≤ (1 : ℤ) * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ e := by positivity
    simp only [↓reduceIte, hpos]
    congr 1
    have heq : (1 : ℤ) * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ e = (((2 * mag + 1) * 2 ^ e : ℕ) : ℤ) := by
      push_cast; ring
    rw [heq, Int.toNat_natCast]

private theorem montAdd_coset_subgroup {P Q : Point} (hP : InCosetP4 P) (hQ : InSubgroupG Q)
    (hQne : Q ≠ Specs.BabyJubJub.zero) :
    (edToMont P).u ≠ (edToMont Q).u ∧
    montAdd (edToMont P) (edToMont Q) = edToMont (Specs.BabyJubJub.add P Q) := by
  have hu_ne := coset_u_ne_subgroup hP hQ hQne
  have hPQ := coset_add_subgroup hP hQ
  exact ⟨hu_ne, (edToMont_add hP.1 hQ.1 (coset_y_ne_one hP) (coset_x_ne_zero hP)
    (subgroup_y_ne_one hQ hQne) (subgroup_x_ne_zero hQ hQne)
    (coset_y_ne_one hPQ) (coset_x_ne_zero hPQ) hu_ne).symm⟩

private theorem edNeg_ne_zero_of_ne_zero {Q : Point} (hQ : Q ≠ Specs.BabyJubJub.zero) :
    edNeg Q ≠ Specs.BabyJubJub.zero := by
  intro heq
  apply hQ
  have hx : -Q.x = 0 := congrArg Point.x heq
  have hy : Q.y = 1 := congrArg Point.y heq
  cases Q with
  | mk qx qy =>
    simp only at hx hy
    have hx0 : qx = 0 := neg_eq_zero.mp hx
    subst hx0; subst hy; rfl

private theorem state_reads_mono {m m' : ℕ} {st : MontRnsState} (hst : st.Reads m) (h : m ≤ m') :
    st.Reads m' :=
  ⟨GF2MontRns.readsW_mono hst.1 h, GF2RnsVec.rnsReads_mono h hst.2.1,
   GF2RnsVec.rnsReads_mono h hst.2.2.1,
   GF2MontRns.readsW_mono hst.2.2.2.1 h, GF2MontRns.readsW_mono hst.2.2.2.2 h⟩

private theorem count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; simp [Count.zero, count_add_mk]

private theorem count_add_sym (a : ℕ) (c : Count) :
    (⟨a, a⟩ : Count) + c = ⟨a + c.allocations, a + c.constraints⟩ := by cases c; rfl

/-! ## 1b. Direct RNS Table Lookups (`lookupWin0Rns`, `lookupSignedWinRns`) -/

open Solution.BabyJubJubScalarMulFixedBaseGF2.RowLookup

private def expandRow {m : ℕ} (f : Fin m → ℕ) (i : ℕ) : ℕ :=
  if hi : i < m then f ⟨i, hi⟩ else 0

private theorem expandRow_val (env : Environment K) {d : ℕ} (f : Fin (2^d) → ℕ) (b : Word d) :
    expandRow f (wordVal env b) = f ⟨wordVal env b, wordVal_lt env b⟩ :=
  dif_pos (wordVal_lt env b)

/-- The first two words are witness-program inputs; the RNS outputs are affine. -/
def lookupWin0Rns (bits16 : Word 16) : Circuit K ((Word 254 × Word 254) × (GF2RnsVec.RnsVal × GF2RnsVec.RnsVal)) := do
  let out ← MixedDecoder.decode bits16
  let u : NineRows.Ctl 6144 := ⟨out.1, out.2⟩
  let z ← NineRows.dual u bits16 (expandRow (fun i => (win0Table i).1)) (expandRow (fun i => (win0Table i).2))
  return ((z.1.1, z.2.1), (z.1.2, z.2.2))

def lookupWin0RnsCost : ℕ := 6156 + NineRows.dualCost

theorem lookupWin0Rns_cost (bits16 : Word 16) :
    CostIs (lookupWin0Rns bits16) ⟨lookupWin0RnsCost, lookupWin0RnsCost⟩ :=
  costIs_eq (CostIs.bind (MixedDecoder.decode_cost bits16) fun out =>
    CostIs.bind (NineRows.dual_cost ⟨out.1, out.2⟩ bits16 _ _) fun _ => CostIs.pure _)
    (by simp only [lookupWin0RnsCost, count_add_mk, Count.zero, Nat.add_zero])

theorem lookupWin0Rns_elab (bits16 : Word 16) :
    ElabSpec (lookupWin0Rns bits16) lookupWin0RnsCost :=
  ElabSpec.eq (ElabSpec.bind (MixedDecoder.decode_elab bits16) fun out =>
    ElabSpec.bind (NineRows.dual_elab ⟨out.1, out.2⟩ bits16 _ _) fun _ => ElabSpec.pure _)
    (by simp only [lookupWin0RnsCost, Nat.add_zero])

theorem lookupWin0Rns_checked {aff : Prop} (bits16 : Word 16) (hb : aff → GF2Core.AffineW bits16) :
    Checked aff (lookupWin0Rns bits16)
      (fun r => GF2RnsVec.RnsAffine r.2.1 ∧ GF2RnsVec.RnsAffine r.2.2) :=
  Checked.bind (MixedDecoder.decode_checked bits16 hb) fun out ho =>
  Checked.bind (NineRows.dual_checked ⟨out.1, out.2⟩ bits16 _ _ (fun a => ho a)) fun _ hz =>
  Checked.pure _ hz

theorem lookupWin0Rns_safe {m : ℕ} (bits16 : Word 16) (hb : ReadsW m bits16) :
    Safe m (lookupWin0Rns bits16)
      (fun k r => ReadsW k r.1.1 ∧ ReadsW k r.1.2 ∧ GF2RnsVec.RnsReads k r.2.1 ∧ GF2RnsVec.RnsReads k r.2.2) :=
  Safe.bind (MixedDecoder.decode_safe bits16 hb) fun _ h0 out ho =>
  Safe.bind (NineRows.dual_safe ⟨out.1, out.2⟩ bits16 _ _ ho (hb.mono h0)) fun _ _ _ hz =>
  Safe.pure _ fun _ h2 =>
    ⟨hz.1.1.mono h2, hz.2.1.mono h2,
      GF2RnsVec.rnsReads_mono h2 hz.1.2, GF2RnsVec.rnsReads_mono h2 hz.2.2⟩

private theorem initRowPost (env : Environment K) (bits16 : Word 16)
    (u v : Word 254 × GF2RnsVec.RnsVal)
    (hu : RowSpec env (win0Table ⟨wordVal env bits16, wordVal_lt env bits16⟩).1 u)
    (hv : RowSpec env (win0Table ⟨wordVal env bits16, wordVal_lt env bits16⟩).2 v) :
    let j : Fin 65536 := ⟨wordVal env bits16, wordVal_lt env bits16⟩
    wordVal env u.1 = (win0Table j).1 ∧ wordVal env v.1 = (win0Table j).2 ∧
      GF2RnsVec.RnsRepresents env u.2 (wordVal env u.1 : ℤ) ∧
      GF2RnsVec.RnsRepresents env v.2 (wordVal env v.1 : ℤ) := by
  have spec := win0Table_spec ⟨wordVal env bits16, wordVal_lt env bits16⟩
  have eu := hu.1.trans (Nat.mod_eq_of_lt (lt_trans spec.1 q_lt_254))
  have ev := hv.1.trans (Nat.mod_eq_of_lt (lt_trans spec.2.1 q_lt_254))
  exact ⟨eu, ev, by rw [eu]; exact hu.2, by rw [ev]; exact hv.2⟩

theorem lookupWin0Rns_sound (env : Environment K) (bits16 : Word 16)
    (hb : wordVal env bits16 < 53566) :
    soundJudge env (lookupWin0Rns bits16) (fun r =>
      let j : Fin 65536 := ⟨wordVal env bits16, wordVal_lt env bits16⟩
      wordVal env r.1.1 = (win0Table j).1 ∧ wordVal env r.1.2 = (win0Table j).2 ∧
      GF2RnsVec.RnsRepresents env r.2.1 (wordVal env r.1.1 : ℤ) ∧
      GF2RnsVec.RnsRepresents env r.2.2 (wordVal env r.1.2 : ℤ)) :=
  soundJudge.bind (MixedDecoder.decode_sound env bits16) fun out ho =>
  have hm : NineRows.Matches env ⟨out.1, out.2⟩ (wordVal env bits16) :=
    ⟨by omega, ho.1, ho.2⟩
  soundJudge.bind (NineRows.dual_sound env ⟨out.1, out.2⟩ bits16 (expandRow (fun i => (win0Table i).1)) (expandRow (fun i => (win0Table i).2)) hm) fun z hz => by
    simp only [expandRow_val (d := 16)] at hz
    exact soundJudge.pure _ (initRowPost env bits16 z.1 z.2 hz.1 hz.2)

theorem lookupWin0Rns_complete (env : ProverEnvironment K) (bits16 : Word 16)
    (hb : wordVal env.toEnvironment bits16 < 53566) :
    completeJudge env (lookupWin0Rns bits16) (fun r =>
      let j : Fin 65536 := ⟨wordVal env.toEnvironment bits16, wordVal_lt env.toEnvironment bits16⟩
      wordVal env.toEnvironment r.1.1 = (win0Table j).1 ∧ wordVal env.toEnvironment r.1.2 = (win0Table j).2 ∧
      GF2RnsVec.RnsRepresents env.toEnvironment r.2.1 (wordVal env.toEnvironment r.1.1 : ℤ) ∧
      GF2RnsVec.RnsRepresents env.toEnvironment r.2.2 (wordVal env.toEnvironment r.1.2 : ℤ)) :=
  completeJudge.bind (MixedDecoder.decode_complete env bits16) fun out ho =>
  have hm : NineRows.Matches env.toEnvironment ⟨out.1, out.2⟩ (wordVal env.toEnvironment bits16) :=
    ⟨by omega, ho.1, ho.2⟩
  completeJudge.bind (NineRows.dual_complete env ⟨out.1, out.2⟩ bits16 (expandRow (fun i => (win0Table i).1)) (expandRow (fun i => (win0Table i).2)) hm) fun z hz => by
    simp only [expandRow_val (d := 16)] at hz
    exact completeJudge.pure _ (initRowPost env.toEnvironment bits16 z.1 z.2 hz.1 hz.2)

private def initReady (s : MontRnsState) :=
  GF2RnsVec.RnsAffine s.xRns ∧ GF2RnsVec.RnsAffine s.yRns

private theorem initial_checked {aff : Prop} (x y : Word 254) (a b : GF2RnsVec.RnsVal)
    (h : aff → GF2RnsVec.RnsAffine a ∧ GF2RnsVec.RnsAffine b) :
    Checked aff (montRnsInitPre x y a b) initReady :=
  by unfold montRnsInitPre; apply Checked.pure; exact h

section
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Witgen Solution.BabyJubJubScalarMulFixedBaseGF2.GF2WitgenRns Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec

private theorem montAddStepLamSignedPreP30_init_checked {aff : Prop} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : GF2RnsVec.RnsVal)
    (hst : aff → initReady st) (hx2r : aff → RnsAffine x2Rns) (hy2r : aff → RnsAffine y2Rns) :
    Checked aff (montAddStepLamSignedPreP30 st x2 sign v negV x2Rns y2Rns)
      (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  Checked.bind (rnsSub_checked hx2r (fun h => (hst h).1)) fun dx1 hdx1 =>
  Checked.bind (witnessPair509_checked _ (isIR_divModQDeferredSignedP30IR st.x st.yWit x2 sign v negV)) fun lk1 hlk1 =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).1)) fun lamRns hlamr =>
  Checked.bind (toRns_checked (fun h => (hlk1 h).2)) fun k1Rns hk1r =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 30) (by decide) (by simp [pow2W]) (.mul lamRns dx1) [st.yRns] [y2Rns] k1Rns q ((2 ^ 254 : ℤ) * (q : ℤ) + SignedResidues.B)
    (fun h => ⟨hlamr h, hdx1 h⟩)
    (fun h x hx => by simp at hx; subst hx; exact (hst h).2)
    (fun h x hx => by simp at hx; subst hx; exact hy2r h) hk1r) fun _ _ =>
  Checked.pure _ fun h => ⟨(hlk1 h).1, hlamr h⟩

end

/-- Split the magnitude into a shared n-bit one-hot selector and three row bits. -/
def lookupSignedWinRns {n : ℕ} (sign : Wire) (magBits : Word (n+3))
    (table : Fin (2 ^ (n+3)) → ℕ × ℕ) :
    Circuit K ((Word 254 × Word 254 × Word 254) × (GF2RnsVec.RnsVal × GF2RnsVec.RnsVal)) := do
  let oh ← FastDecoder.fastDecode (lowDigits (n := n) 3 magBits)
  let z ← EightRows.dual oh magBits (expandRow (fun i => (table i).1)) (expandRow (fun i => (table i).2 + SignedResidues.B))
  let v := witRow oh 3 magBits (expandRow (fun i => (table i).2))
  let negV := witRow oh 3 magBits (expandRow (fun i => (q - (table i).2) % q))
  return ((z.1.1, v, negV), (z.1.2, SignedResidues.applySign sign z.2.2))

def lookupSignedWinRnsCost (n : ℕ) : ℕ := (2 ^ n - 1 - n) + EightRows.dualCost

theorem lookupSignedWinRns_cost {n : ℕ} (sign : Wire) (magBits : Word (n+3))
    (table : Fin (2 ^ (n+3)) → ℕ × ℕ) :
    CostIs (lookupSignedWinRns (n := n) sign magBits table)
      ⟨lookupSignedWinRnsCost n, lookupSignedWinRnsCost n⟩ :=
  costIs_eq
    (CostIs.bind (FastDecoder.fastDecode_cost (lowDigits (n := n) 3 magBits)) fun oh =>
     CostIs.bind (EightRows.dual_cost oh magBits _ _) fun _ => CostIs.pure _)
    (by simp only [lookupSignedWinRnsCost, count_add_mk, Count.zero, Nat.add_zero])

theorem lookupSignedWinRns_elab {n : ℕ} (sign : Wire) (magBits : Word (n+3))
    (table : Fin (2 ^ (n+3)) → ℕ × ℕ) :
    ElabSpec (lookupSignedWinRns (n := n) sign magBits table) (lookupSignedWinRnsCost n) :=
  ElabSpec.eq
    (ElabSpec.bind (FastDecoder.fastDecode_elab (lowDigits (n := n) 3 magBits)) fun oh =>
     ElabSpec.bind (EightRows.dual_elab oh magBits _ _) fun _ => ElabSpec.pure _)
    (by simp only [lookupSignedWinRnsCost, Nat.add_zero])

theorem lookupSignedWinRns_checked {aff : Prop} {n : ℕ} (sign : Wire) (magBits : Word (n+3))
    (table : Fin (2 ^ (n+3)) → ℕ × ℕ) (hs : aff → Affine sign) (hm : aff → GF2Core.AffineW magBits) :
    Checked aff (lookupSignedWinRns (n := n) sign magBits table)
      (fun r => GF2RnsVec.RnsAffine r.2.1 ∧ GF2RnsVec.RnsAffine r.2.2) :=
  Checked.bind (FastDecoder.fastDecode_checked (lowDigits (n := n) 3 magBits)
    (fun a => lowDigits_affine 3 magBits (hm a))) fun oh hoh =>
  Checked.bind (EightRows.dual_checked oh hoh magBits _ _ hm) fun _ hz =>
  Checked.pure _ (fun a => ⟨(hz a).1, SignedResidues.applySign_affine (hs a) (hz a).2⟩)

theorem lookupSignedWinRns_safe {m n : ℕ} (sign : Wire) (magBits : Word (n+3))
    (table : Fin (2 ^ (n+3)) → ℕ × ℕ) (hs : Reads m sign) (hm : ReadsW m magBits) :
    Safe m (lookupSignedWinRns (n := n) sign magBits table)
      (fun k r => ReadsW k r.1.1 ∧ ReadsW k r.1.2.1 ∧ ReadsW k r.1.2.2 ∧
        GF2RnsVec.RnsReads k r.2.1 ∧ GF2RnsVec.RnsReads k r.2.2) :=
  Safe.bind (FastDecoder.fastDecode_safe (lowDigits (n := n) 3 magBits)
    (lowDigits_reads 3 magBits hm)) fun _ h0 oh hoh =>
  Safe.bind (EightRows.dual_safe oh magBits _ _ hoh (hm.mono h0)) fun _ h1 _ hz =>
  Safe.pure _ fun _ h2 =>
    have hk := le_trans h1 h2
    have hk' := le_trans h0 hk
    have ho := hoh.mono hk
    have hb := hm.mono hk'
    ⟨hz.1.1.mono h2, witRow_reads oh 3 magBits _ ho hb, witRow_reads oh 3 magBits _ ho hb,
      GF2RnsVec.rnsReads_mono h2 hz.1.2,
      SignedResidues.applySign_reads (hs.mono hk') (GF2RnsVec.rnsReads_mono h2 hz.2.2)⟩

private theorem lookupSignedWinRns_post (env : Environment K) {d : ℕ} (sign : Wire) (magBits : Word d)
    (table : Fin (2 ^ d) → ℕ × ℕ) (htab : ∀ j, (table j).1 < q ∧ (table j).2 < q)
    (u v negV : Word 254) (uRns : GF2RnsVec.RnsVal)
    (hu : RowSpec env (table ⟨wordVal env magBits, wordVal_lt env magBits⟩).1 (u, uRns))
    (hv : wordVal env v = (table ⟨wordVal env magBits, wordVal_lt env magBits⟩).2 % 2^254)
    (hn : wordVal env negV = (q - (table ⟨wordVal env magBits, wordVal_lt env magBits⟩).2) % q % 2^254)
    (vOutRns : GF2RnsVec.RnsVal)
    (hvOutRns : SignedResidues.Represents env vOutRns
      (if sign.eval env = 1 then ((table ⟨wordVal env magBits, wordVal_lt env magBits⟩).2 : ℤ)
       else (((q - (table ⟨wordVal env magBits, wordVal_lt env magBits⟩).2) % q : ℕ) : ℤ))) :
    let j : Fin (2 ^ d) := ⟨wordVal env magBits, wordVal_lt env magBits⟩
    let vy2 := if (sign.eval env).val = 0 then wordVal env negV else wordVal env v
    wordVal env u < q ∧ wordVal env v < q ∧ wordVal env negV < q ∧
    GF2RnsVec.RnsRepresents env uRns (wordVal env u : ℤ) ∧
    SignedResidues.Represents env vOutRns
      (if (sign.eval env).val = 0 then (wordVal env negV : ℤ) else (wordVal env v : ℤ)) ∧
    (⟨(wordVal env u : Fq), (vy2 : Fq)⟩ : MontPoint) =
      if sign.eval env = 1 then ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩
      else montNeg ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩ := by
  have hlt : wordVal env magBits < 2 ^ d := wordVal_lt env magBits
  let j : Fin (2 ^ d) := ⟨wordVal env magBits, hlt⟩
  have hj := htab j
  have hneg_lt : (q - (table j).2) % q < q := Nat.mod_lt _ (by decide)
  have hu_eq : wordVal env u = (table j).1 :=
    hu.1.trans (Nat.mod_eq_of_lt (lt_trans hj.1 q_lt_254))
  have hv_eq : wordVal env v = (table j).2 :=
    hv.trans (Nat.mod_eq_of_lt (lt_trans hj.2 q_lt_254))
  have hnegv_eq : wordVal env negV = (q - (table j).2) % q :=
    hn.trans (Nat.mod_eq_of_lt (lt_trans hneg_lt q_lt_254))
  have hs_iff : (sign.eval env).val = 0 ↔ sign.eval env ≠ 1 := by
    rcases f2_cases (sign.eval env) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hneg_fq : (((q - (table j).2) % q : ℕ) : Fq) = -((table j).2 : Fq) := by
    have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
    by_cases hv0 : (table j).2 = 0
    · simp [hv0]
    · have hsub_lt : q - (table j).2 < q := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hadd : (q - (table j).2) + (table j).2 = q := by omega
      have hc := congrArg (Nat.cast : ℕ → Fq) hadd
      rw [Nat.cast_add, hq0] at hc
      linear_combination hc
  refine ⟨by rw [hu_eq]; exact hj.1, by rw [hv_eq]; exact hj.2, by rw [hnegv_eq]; exact hneg_lt, ?_, ?_, ?_⟩
  · rw [hu_eq]
    exact hu.2
  · rw [hv_eq, hnegv_eq]
    by_cases hs : sign.eval env = 1
    · have hs0 : (sign.eval env).val ≠ 0 := by intro h; exact (hs_iff.mp h) hs
      simpa [hs, hs0] using hvOutRns
    · have hs0 : (sign.eval env).val = 0 := hs_iff.mpr hs
      simpa [hs, hs0] using hvOutRns
  · rw [hu_eq, hv_eq, hnegv_eq]
    by_cases hs : sign.eval env = 1
    · have hs0 : (sign.eval env).val ≠ 0 := by intro h; exact (hs_iff.mp h) hs
      simp [j, hs]
    · have hs0 : (sign.eval env).val = 0 := hs_iff.mpr hs
      simp [j, hs, hs0, montNeg, hneg_fq]

theorem lookupSignedWinRns_sound (env : Environment K) {n : ℕ} (sign : Wire) (magBits : Word (n+3))
    (table : Fin (2 ^ (n+3)) → ℕ × ℕ) (htab : ∀ j, (table j).1 < q ∧ (table j).2 < q)
    (hnz : ∀ j, (table j).2 ≠ 0) :
    soundJudge env (lookupSignedWinRns (n := n) sign magBits table) (fun r =>
      let j : Fin (2 ^ (n+3)) := ⟨wordVal env magBits, wordVal_lt env magBits⟩
      let vy2 := if (sign.eval env).val = 0 then wordVal env r.1.2.2 else wordVal env r.1.2.1
      wordVal env r.1.1 < q ∧ wordVal env r.1.2.1 < q ∧ wordVal env r.1.2.2 < q ∧
      GF2RnsVec.RnsRepresents env r.2.1 (wordVal env r.1.1 : ℤ) ∧
      SignedResidues.Represents env r.2.2
        (if (sign.eval env).val = 0 then (wordVal env r.1.2.2 : ℤ) else (wordVal env r.1.2.1 : ℤ)) ∧
      (⟨(wordVal env r.1.1 : Fq), (vy2 : Fq)⟩ : MontPoint) =
        if sign.eval env = 1 then ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩
        else montNeg ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩) :=
  soundJudge.bind (FastDecoder.fastDecode_sound env (lowDigits (n := n) 3 magBits)) fun oh hoh =>
  have ho : ∀ i (hi : i < 2 ^ n), oh[i].eval env =
      if i = wordVal env (lowDigits (n := n) 3 magBits) then 1 else 0 := fun i hi => by
    simpa [Expression.eval] using hoh i hi
  soundJudge.bind (EightRows.dual_sound env oh magBits (expandRow (fun i => (table i).1)) (expandRow (fun i => (table i).2 + SignedResidues.B)) ho) fun z hz => by
    have hv := witRow_val env oh 3 magBits (expandRow (fun i => (table i).2)) ho
    have hn := witRow_val env oh 3 magBits (expandRow (fun i => (q - (table i).2) % q)) ho
    simp only [expandRow_val] at hz hv hn
    let j : Fin (2 ^ (n+3)) := ⟨wordVal env magBits, wordVal_lt env magBits⟩
    exact soundJudge.pure _ (lookupSignedWinRns_post env sign magBits table htab z.1.1 _ _ z.1.2 hz.1 hv hn _
      (SignedResidues.applySign_value env sign z.2.2 (table j).2 (htab j).2 (hnz j) hz.2.2))

theorem lookupSignedWinRns_complete (env : ProverEnvironment K) {n : ℕ} (sign : Wire) (magBits : Word (n+3))
    (table : Fin (2 ^ (n+3)) → ℕ × ℕ) (htab : ∀ j, (table j).1 < q ∧ (table j).2 < q)
    (hnz : ∀ j, (table j).2 ≠ 0) :
    completeJudge env (lookupSignedWinRns (n := n) sign magBits table) (fun r =>
      let j : Fin (2 ^ (n+3)) := ⟨wordVal env.toEnvironment magBits, wordVal_lt env.toEnvironment magBits⟩
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment r.1.2.2 else wordVal env.toEnvironment r.1.2.1
      wordVal env.toEnvironment r.1.1 < q ∧ wordVal env.toEnvironment r.1.2.1 < q ∧ wordVal env.toEnvironment r.1.2.2 < q ∧
      GF2RnsVec.RnsRepresents env.toEnvironment r.2.1 (wordVal env.toEnvironment r.1.1 : ℤ) ∧
      SignedResidues.Represents env.toEnvironment r.2.2
        (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment r.1.2.2 : ℤ) else (wordVal env.toEnvironment r.1.2.1 : ℤ)) ∧
      (⟨(wordVal env.toEnvironment r.1.1 : Fq), (vy2 : Fq)⟩ : MontPoint) =
        if sign.eval env.toEnvironment = 1 then ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩
        else montNeg ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩) :=
  completeJudge.bind (FastDecoder.fastDecode_complete env (lowDigits (n := n) 3 magBits)) fun oh hoh =>
  have ho : ∀ i (hi : i < 2 ^ n), oh[i].eval env.toEnvironment =
      if i = wordVal env.toEnvironment (lowDigits (n := n) 3 magBits) then 1 else 0 := fun i hi => by
    simpa [Expression.eval] using hoh i hi
  completeJudge.bind (EightRows.dual_complete env oh magBits (expandRow (fun i => (table i).1)) (expandRow (fun i => (table i).2 + SignedResidues.B)) ho) fun z hz => by
    have hv := witRow_val env.toEnvironment oh 3 magBits (expandRow (fun i => (table i).2)) ho
    have hn := witRow_val env.toEnvironment oh 3 magBits (expandRow (fun i => (q - (table i).2) % q)) ho
    simp only [expandRow_val] at hz hv hn
    let j : Fin (2 ^ (n+3)) := ⟨wordVal env.toEnvironment magBits, wordVal_lt env.toEnvironment magBits⟩
    exact completeJudge.pure _ (lookupSignedWinRns_post env.toEnvironment sign magBits table htab z.1.1 _ _ z.1.2 hz.1 hv hn _
      (SignedResidues.applySign_value env.toEnvironment sign z.2.2 (table j).2 (htab j).2 (hnz j) hz.2.2))

/-- A 16-bit address is a row and column in a padded 11 by 6144 table. -/
def lookupMixed (sign : Wire) (magBits : Word 16)
    (table : Fin (2 ^ 16) → ℕ × ℕ) :
    Circuit K ((Word 254 × Word 254 × Word 254) × (GF2RnsVec.RnsVal × GF2RnsVec.RnsVal)) := do
  let oh ← MixedDecoder.decode magBits
  let z ← MixedRows.dual ⟨oh.1, oh.2⟩ magBits (expandRow (fun i => (table i).1)) (expandRow (fun i => (table i).2 + SignedResidues.B))
  let v := MixedRows.fullWitness ⟨oh.1, oh.2⟩ magBits (expandRow (fun i => (table i).2))
  let negV := MixedRows.fullWitness ⟨oh.1, oh.2⟩ magBits (expandRow (fun i => (q - (table i).2) % q))
  return ((z.1.1, v, negV), (z.1.2, SignedResidues.applySign sign z.2.2))

def lookupMixedCost : ℕ := 6156 + MixedRows.dualCost

theorem lookupMixed_cost (sign : Wire) (magBits : Word 16)
    (table : Fin (2 ^ 16) → ℕ × ℕ) :
    CostIs (lookupMixed sign magBits table)
      ⟨lookupMixedCost, lookupMixedCost⟩ :=
  costIs_eq
    (CostIs.bind (MixedDecoder.decode_cost magBits) fun oh =>
     CostIs.bind (MixedRows.dual_cost ⟨oh.1, oh.2⟩ magBits _ _) fun _ => CostIs.pure _)
    (by simp only [lookupMixedCost, count_add_mk, Count.zero, Nat.add_zero])

theorem lookupMixed_elab (sign : Wire) (magBits : Word 16)
    (table : Fin (2 ^ 16) → ℕ × ℕ) :
    ElabSpec (lookupMixed sign magBits table) (lookupMixedCost) :=
  ElabSpec.eq
    (ElabSpec.bind (MixedDecoder.decode_elab magBits) fun oh =>
     ElabSpec.bind (MixedRows.dual_elab ⟨oh.1, oh.2⟩ magBits _ _) fun _ => ElabSpec.pure _)
    (by simp only [lookupMixedCost, Nat.add_zero])

theorem lookupMixed_checked {aff : Prop} (sign : Wire) (magBits : Word 16)
    (table : Fin (2 ^ 16) → ℕ × ℕ) (hs : aff → Affine sign) (hm : aff → GF2Core.AffineW magBits) :
    Checked aff (lookupMixed sign magBits table)
      (fun r => GF2RnsVec.RnsAffine r.2.1 ∧ GF2RnsVec.RnsAffine r.2.2) :=
  Checked.bind (MixedDecoder.decode_checked magBits
    hm) fun oh hoh =>
  Checked.bind (MixedRows.dual_checked ⟨oh.1, oh.2⟩ magBits _ _ hoh) fun _ hz =>
  Checked.pure _ (fun a => ⟨(hz a).1, SignedResidues.applySign_affine (hs a) (hz a).2⟩)

theorem lookupMixed_safe {m : ℕ} (sign : Wire) (magBits : Word 16)
    (table : Fin (2 ^ 16) → ℕ × ℕ) (hs : Reads m sign) (hm : ReadsW m magBits) :
    Safe m (lookupMixed sign magBits table)
      (fun k r => ReadsW k r.1.1 ∧ ReadsW k r.1.2.1 ∧ ReadsW k r.1.2.2 ∧
        GF2RnsVec.RnsReads k r.2.1 ∧ GF2RnsVec.RnsReads k r.2.2) :=
  Safe.bind (MixedDecoder.decode_safe magBits
    hm) fun _ h0 oh hoh =>
  Safe.bind (MixedRows.dual_safe ⟨oh.1, oh.2⟩ magBits _ _ hoh (hm.mono h0)) fun _ h1 _ hz =>
  Safe.pure _ fun _ h2 =>
    have hk := le_trans h1 h2
    have hk' := le_trans h0 hk
    have ho := MixedRows.Ok.mono (u := ⟨oh.1, oh.2⟩) hoh hk
    have hb := hm.mono hk'
    ⟨hz.1.1.mono h2, MixedRows.fullWitness_reads ⟨oh.1, oh.2⟩ magBits _ ho hb, MixedRows.fullWitness_reads ⟨oh.1, oh.2⟩ magBits _ ho hb,
      GF2RnsVec.rnsReads_mono h2 hz.1.2,
      SignedResidues.applySign_reads (hs.mono hk') (GF2RnsVec.rnsReads_mono h2 hz.2.2)⟩

theorem lookupMixed_sound (env : Environment K) (sign : Wire) (magBits : Word 16)
    (table : Fin (2 ^ 16) → ℕ × ℕ) (htab : ∀ j, (table j).1 < q ∧ (table j).2 < q)
    (hnz : ∀ j, (table j).2 ≠ 0) :
    soundJudge env (lookupMixed sign magBits table) (fun r =>
      let j : Fin (2 ^ 16) := ⟨wordVal env magBits, wordVal_lt env magBits⟩
      let vy2 := if (sign.eval env).val = 0 then wordVal env r.1.2.2 else wordVal env r.1.2.1
      wordVal env r.1.1 < q ∧ wordVal env r.1.2.1 < q ∧ wordVal env r.1.2.2 < q ∧
      GF2RnsVec.RnsRepresents env r.2.1 (wordVal env r.1.1 : ℤ) ∧
      SignedResidues.Represents env r.2.2
        (if (sign.eval env).val = 0 then (wordVal env r.1.2.2 : ℤ) else (wordVal env r.1.2.1 : ℤ)) ∧
      (⟨(wordVal env r.1.1 : Fq), (vy2 : Fq)⟩ : MontPoint) =
        if sign.eval env = 1 then ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩
        else montNeg ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩) :=
  soundJudge.bind (MixedDecoder.decode_sound env magBits) fun oh hoh =>
  have ho : MixedRows.Matches env (m := 6144) ⟨oh.1, oh.2⟩ (wordVal env magBits) :=
    ⟨lt_trans (wordVal_lt env magBits) (by decide), hoh⟩
  soundJudge.bind (MixedRows.dual_sound env ⟨oh.1, oh.2⟩ magBits (expandRow (fun i => (table i).1)) (expandRow (fun i => (table i).2 + SignedResidues.B)) ho) fun z hz => by
    have hv := MixedRows.fullWitness_val env ⟨oh.1, oh.2⟩ magBits (expandRow (fun i => (table i).2)) ho
    have hn := MixedRows.fullWitness_val env ⟨oh.1, oh.2⟩ magBits (expandRow (fun i => (q - (table i).2) % q)) ho
    simp only [expandRow_val] at hz hv hn
    let j : Fin (2 ^ 16) := ⟨wordVal env magBits, wordVal_lt env magBits⟩
    exact soundJudge.pure _ (lookupSignedWinRns_post env sign magBits table htab z.1.1 _ _ z.1.2 hz.1 hv hn _
      (SignedResidues.applySign_value env sign z.2.2 (table j).2 (htab j).2 (hnz j) hz.2.2))

theorem lookupMixed_complete (env : ProverEnvironment K) (sign : Wire) (magBits : Word 16)
    (table : Fin (2 ^ 16) → ℕ × ℕ) (htab : ∀ j, (table j).1 < q ∧ (table j).2 < q)
    (hnz : ∀ j, (table j).2 ≠ 0) :
    completeJudge env (lookupMixed sign magBits table) (fun r =>
      let j : Fin (2 ^ 16) := ⟨wordVal env.toEnvironment magBits, wordVal_lt env.toEnvironment magBits⟩
      let vy2 := if (sign.eval env.toEnvironment).val = 0 then wordVal env.toEnvironment r.1.2.2 else wordVal env.toEnvironment r.1.2.1
      wordVal env.toEnvironment r.1.1 < q ∧ wordVal env.toEnvironment r.1.2.1 < q ∧ wordVal env.toEnvironment r.1.2.2 < q ∧
      GF2RnsVec.RnsRepresents env.toEnvironment r.2.1 (wordVal env.toEnvironment r.1.1 : ℤ) ∧
      SignedResidues.Represents env.toEnvironment r.2.2
        (if (sign.eval env.toEnvironment).val = 0 then (wordVal env.toEnvironment r.1.2.2 : ℤ) else (wordVal env.toEnvironment r.1.2.1 : ℤ)) ∧
      (⟨(wordVal env.toEnvironment r.1.1 : Fq), (vy2 : Fq)⟩ : MontPoint) =
        if sign.eval env.toEnvironment = 1 then ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩
        else montNeg ⟨((table j).1 : Fq), ((table j).2 : Fq)⟩) :=
  completeJudge.bind (MixedDecoder.decode_complete env magBits) fun oh hoh =>
  have ho : MixedRows.Matches env.toEnvironment (m := 6144) ⟨oh.1, oh.2⟩ (wordVal env.toEnvironment magBits) :=
    ⟨lt_trans (wordVal_lt env.toEnvironment magBits) (by decide), hoh⟩
  completeJudge.bind (MixedRows.dual_complete env ⟨oh.1, oh.2⟩ magBits (expandRow (fun i => (table i).1)) (expandRow (fun i => (table i).2 + SignedResidues.B)) ho) fun z hz => by
    have hv := MixedRows.fullWitness_val env.toEnvironment ⟨oh.1, oh.2⟩ magBits (expandRow (fun i => (table i).2)) ho
    have hn := MixedRows.fullWitness_val env.toEnvironment ⟨oh.1, oh.2⟩ magBits (expandRow (fun i => (q - (table i).2) % q)) ho
    simp only [expandRow_val] at hz hv hn
    let j : Fin (2 ^ 16) := ⟨wordVal env.toEnvironment magBits, wordVal_lt env.toEnvironment magBits⟩
    exact completeJudge.pure _ (lookupSignedWinRns_post env.toEnvironment sign magBits table htab z.1.1 _ _ z.1.2 hz.1 hv hn _
      (SignedResidues.applySign_value env.toEnvironment sign z.2.2 (table j).2 (htab j).2 (hnz j) hz.2.2))

attribute [local irreducible] lookupWin0Rns lookupSignedWinRns lookupMixed

private theorem table_y_ne_zero {k u v : ℕ}
    (hn : smul k G_half ≠ Specs.BabyJubJub.zero)
    (he : edToMont (smul k G_half) = ⟨(u : Fq), (v : Fq)⟩) : v ≠ 0 := by
  have hg := smul_G_half_inSubgroup k
  have hv := edToMont_v_ne_zero hg.1 (subgroup_y_ne_one hg hn) (subgroup_x_ne_zero hg hn)
  intro h
  apply hv
  rw [he, h]
  simp

attribute [local irreducible] winTable14 winTable15 zsmulG edToMont foldCoeff wordVal

def winStep14Rns0F (kBits : Word 250) (st : MontRnsState) : Circuit K MontRnsStateF := do
  let off := 0
  let sign := kBits[off + 15]'(by decide)
  let mag : Word 15 := magWord kBits off 16 (by decide) (by decide)
  let pt ← lookupSignedWinRns (n := 12) sign mag (winTable14 ⟨0, by decide⟩)
  montAddStepRnsSignedPre0F st pt.1.1 sign pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2

def winStep14Rns0FCostA : ℕ := lookupSignedWinRnsCost 12 + montAddStepRnsPre0FCost.allocations
def winStep14Rns0FCostC : ℕ := lookupSignedWinRnsCost 12 + montAddStepRnsPre0FCost.constraints
def winStep14Rns0FElab : ℕ := lookupSignedWinRnsCost 12 + montAddStepRnsPre0FElab

def winStep14RnsF (kBits : Word 250) (i : Fin 4) (st : MontRnsStateF) : Circuit K MontRnsStateF := do
  let off := 16 * i.val
  let sign := kBits[off + 15]'(by have := i.isLt; omega)
  let mag : Word 15 := magWord kBits off 16 (by decide) (by have := i.isLt; omega)
  let pt ← lookupSignedWinRns (n := 12) sign mag (winTable14 i)
  montAddStepRnsSignedPreF st pt.1.1 sign pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2

def winStep14RnsFCostA : ℕ := lookupSignedWinRnsCost 12 + montAddStepRnsPreFCost.allocations
def winStep14RnsFCostC : ℕ := lookupSignedWinRnsCost 12 + montAddStepRnsPreFCost.constraints
def winStep14RnsFElab : ℕ := lookupSignedWinRnsCost 12 + montAddStepRnsPreFElab

def winStep15RnsF (kBits : Word 250) (i : Fin 10) (st : MontRnsStateF) : Circuit K MontRnsStateF := do
  let off := 64 + 17 * i.val
  let sign := kBits[off + 16]'(by have := i.isLt; omega)
  let mag : Word 16 := magWord kBits off 17 (by decide) (by have := i.isLt; omega)
  let pt ← lookupMixed sign mag (winTable15 i)
  montAddStepRnsSignedPreF st pt.1.1 sign pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2

def winStep15RnsFCostA : ℕ := lookupMixedCost + montAddStepRnsPreFCost.allocations
def winStep15RnsFCostC : ℕ := lookupMixedCost + montAddStepRnsPreFCost.constraints
def winStep15RnsFElab : ℕ := lookupMixedCost + montAddStepRnsPreFElab

private theorem stateF_reads_mono {m m' : ℕ} {st : MontRnsStateF} (hst : st.Reads m) (h : m ≤ m') :
    st.Reads m' :=
  ⟨GF2MontRns.readsW_mono hst.1 h, GF2RnsVec.rnsReads_mono h hst.2.1, GF2RnsVec.rnsReads_mono h hst.2.2.1,
   GF2RnsVec.rnsReads_mono h hst.2.2.2.1, GF2RnsVec.rnsReads_mono h hst.2.2.2.2.1,
   hst.2.2.2.2.2.mono h⟩

theorem winStep14Rns0F_cost (kBits : Word 250) (st : MontRnsState) :
    CostIs (winStep14Rns0F kBits st) ⟨winStep14Rns0FCostA, winStep14Rns0FCostC⟩ :=
  costIs_eq
    (CostIs.bind (lookupSignedWinRns_cost (n := 12) _ _ (winTable14 ⟨0, by decide⟩)) fun pt =>
     montAddStepRnsSignedPre0F_cost st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2)
    (count_add_sym _ _)

theorem winStep14Rns0F_elab (kBits : Word 250) (st : MontRnsState) :
    ElabSpec (winStep14Rns0F kBits st) winStep14Rns0FElab :=
  ElabSpec.eq
    (ElabSpec.bind (lookupSignedWinRns_elab (n := 12) _ _ (winTable14 ⟨0, by decide⟩)) fun pt =>
     montAddStepRnsSignedPre0F_elab st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2)
    rfl

private theorem montAddStepRnsSignedPre0F_init_checked {aff : Prop} (st : MontRnsState) (x2 : Word 254) (sign : Wire)
    (v negV : Word 254) (x2Rns y2Rns : GF2RnsVec.RnsVal)
    (hst : aff → initReady st) (hx2r : aff → GF2RnsVec.RnsAffine x2Rns) (hy2r : aff → GF2RnsVec.RnsAffine y2Rns) :
    Checked aff (montAddStepRnsSignedPre0F st x2 sign v negV x2Rns y2Rns) MontRnsStateF.Affine := by
  unfold montAddStepRnsSignedPre0F
  exact Checked.bind (montAddStepLamSignedPreP30_init_checked st x2 sign v negV x2Rns y2Rns hst hx2r hy2r) fun r hr =>
    montAddStepXYF_checked st.x st.xRns x2 sign v negV x2Rns y2Rns r.1 r.2
      (fun h => (hst h).1) hx2r hy2r (fun h => (hr h).1) (fun h => (hr h).2)

theorem winStep14Rns0F_checked {aff : Prop} (kBits : Word 250) (st : MontRnsState)
    (hk : aff → GF2Core.AffineW kBits) (hst : aff → initReady st) :
    Checked aff (winStep14Rns0F kBits st) MontRnsStateF.Affine :=
  Checked.bind (lookupSignedWinRns_checked (n := 12) _ _ (winTable14 ⟨0, by decide⟩)
    (fun h => hk h (0 + 15) (by decide))
    (fun h => affine_magWord (hk h) 0 16 (by decide) (by decide))) fun pt hpt =>
  montAddStepRnsSignedPre0F_init_checked st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst (fun h => (hpt h).1) (fun h => (hpt h).2)

theorem winStep14Rns0F_safe {m : ℕ} (kBits : Word 250) (st : MontRnsState)
    (hk : ReadsW m kBits) (hst : st.Reads m) :
    Safe m (winStep14Rns0F kBits st) (fun k st' => st'.Reads k) :=
  Safe.bind (lookupSignedWinRns_safe (n := 12) _ _ (winTable14 ⟨0, by decide⟩)
    (hk (0 + 15) (by decide))
    (reads_magWord hk 0 16 (by decide) (by decide))) fun _ hm1 pt hpt =>
  montAddStepRnsSignedPre0F_safe st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2
    (state_reads_mono hst hm1) hpt.1 ((hk (0 + 15) (by decide)).mono hm1) hpt.2.1 hpt.2.2.1 hpt.2.2.2.1 hpt.2.2.2.2

theorem winStep14RnsF_cost (kBits : Word 250) (i : Fin 4) (st : MontRnsStateF) :
    CostIs (winStep14RnsF kBits i st) ⟨winStep14RnsFCostA, winStep14RnsFCostC⟩ :=
  costIs_eq
    (CostIs.bind (lookupSignedWinRns_cost (n := 12) _ _ (winTable14 i)) fun pt =>
     montAddStepRnsSignedPreF_cost st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2)
    (count_add_sym _ _)

theorem winStep14RnsF_elab (kBits : Word 250) (i : Fin 4) (st : MontRnsStateF) :
    ElabSpec (winStep14RnsF kBits i st) winStep14RnsFElab :=
  ElabSpec.eq
    (ElabSpec.bind (lookupSignedWinRns_elab (n := 12) _ _ (winTable14 i)) fun pt =>
     montAddStepRnsSignedPreF_elab st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2)
    rfl

theorem winStep14RnsF_checked {aff : Prop} (kBits : Word 250) (i : Fin 4) (st : MontRnsStateF)
    (hk : aff → GF2Core.AffineW kBits) (hst : aff → st.Affine) :
    Checked aff (winStep14RnsF kBits i st) MontRnsStateF.Affine :=
  Checked.bind (lookupSignedWinRns_checked (n := 12) _ _ (winTable14 i)
    (fun h => hk h (16 * i.val + 15) (by have := i.isLt; omega))
    (fun h => affine_magWord (hk h) (16 * i.val) 16 (by decide) (by have := i.isLt; omega))) fun pt hpt =>
  montAddStepRnsSignedPreF_checked st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst (fun h => (hpt h).1) (fun h => (hpt h).2)

theorem winStep14RnsF_safe {m : ℕ} (kBits : Word 250) (i : Fin 4) (st : MontRnsStateF)
    (hk : ReadsW m kBits) (hst : st.Reads m) :
    Safe m (winStep14RnsF kBits i st) (fun k st' => st'.Reads k) :=
  Safe.bind (lookupSignedWinRns_safe (n := 12) _ _ (winTable14 i)
    (hk (16 * i.val + 15) (by have := i.isLt; omega))
    (reads_magWord hk (16 * i.val) 16 (by decide) (by have := i.isLt; omega))) fun _ hm1 pt hpt =>
  montAddStepRnsSignedPreF_safe st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2
    (stateF_reads_mono hst hm1) hpt.1 ((hk (16 * i.val + 15) (by have := i.isLt; omega)).mono hm1) hpt.2.1 hpt.2.2.1 hpt.2.2.2.1 hpt.2.2.2.2

theorem winStep15RnsF_cost (kBits : Word 250) (i : Fin 10) (st : MontRnsStateF) :
    CostIs (winStep15RnsF kBits i st) ⟨winStep15RnsFCostA, winStep15RnsFCostC⟩ :=
  costIs_eq
    (CostIs.bind (lookupMixed_cost _ _ (winTable15 i)) fun pt =>
     montAddStepRnsSignedPreF_cost st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2)
    (count_add_sym _ _)

theorem winStep15RnsF_elab (kBits : Word 250) (i : Fin 10) (st : MontRnsStateF) :
    ElabSpec (winStep15RnsF kBits i st) winStep15RnsFElab :=
  ElabSpec.eq
    (ElabSpec.bind (lookupMixed_elab _ _ (winTable15 i)) fun pt =>
     montAddStepRnsSignedPreF_elab st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2)
    rfl

theorem winStep15RnsF_checked {aff : Prop} (kBits : Word 250) (i : Fin 10) (st : MontRnsStateF)
    (hk : aff → GF2Core.AffineW kBits) (hst : aff → st.Affine) :
    Checked aff (winStep15RnsF kBits i st) MontRnsStateF.Affine :=
  Checked.bind (lookupMixed_checked _ _ (winTable15 i)
    (fun h => hk h (64 + 17 * i.val + 16) (by have := i.isLt; omega))
    (fun h => affine_magWord (hk h) (64 + 17 * i.val) 17 (by decide) (by have := i.isLt; omega))) fun pt hpt =>
  montAddStepRnsSignedPreF_checked st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst (fun h => (hpt h).1) (fun h => (hpt h).2)

theorem winStep15RnsF_safe {m : ℕ} (kBits : Word 250) (i : Fin 10) (st : MontRnsStateF)
    (hk : ReadsW m kBits) (hst : st.Reads m) :
    Safe m (winStep15RnsF kBits i st) (fun k st' => st'.Reads k) :=
  Safe.bind (lookupMixed_safe _ _ (winTable15 i)
    (hk (64 + 17 * i.val + 16) (by have := i.isLt; omega))
    (reads_magWord hk (64 + 17 * i.val) 17 (by decide) (by have := i.isLt; omega))) fun _ hm1 pt hpt =>
  montAddStepRnsSignedPreF_safe st pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2
    (stateF_reads_mono hst hm1) hpt.1 ((hk (64 + 17 * i.val + 16) (by have := i.isLt; omega)).mono hm1) hpt.2.1 hpt.2.2.1 hpt.2.2.2.1 hpt.2.2.2.2

theorem winStep14Rns0F_sound (env : Environment K) (kBits : Word 250) (st : MontRnsState)
    (hst : st.SoundInv env 0
      (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) 0)) P4)))
    (hx1Q : wordVal env st.x < q) :
    soundJudge env (winStep14Rns0F kBits st) (fun st' =>
      st'.SoundInvF env
        (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) 1)) P4))) := by
  unfold winStep14Rns0F
  set k := wordVal env kBits
  set off := 0
  let i : Fin 4 := ⟨0, by decide⟩
  have htab : ∀ j, (winTable14 i j).1 < q ∧ (winTable14 i j).2 < q := fun j =>
    ⟨(winTable14_spec i j).1, (winTable14_spec i j).2.1⟩
  refine soundJudge.bind (lookupSignedWinRns_sound env (n := 12)
    (kBits[off + 15]'(by decide))
    (magWord kBits off 16 (by decide) (by decide))
    (winTable14 i) htab
    (fun j => table_y_ne_zero (winTable14_spec i j).2.2.1 (winTable14_spec i j).2.2.2)) fun pt hpt => ?_
  have hmag : wordVal env (magWord kBits off 16 (by decide) (by decide)) = winMag k off 16 :=
    wordVal_magWord env kBits off 16 (by decide) (by decide)
  let j : Fin 32768 := ⟨winMag k off 16, winMag_lt k off 16⟩
  have hsp := winTable14_spec i j
  set delta : ℤ := (if winSign k off 16 then (1 : ℤ) else -1) * (2 * (winMag k off 16 : ℤ) + 1) * (2 : ℤ) ^ off
  have hQ_eq : zsmulG delta =
      if winSign k off 16 then smul ((2 * j.val + 1) * 2 ^ off) G_half
      else edNeg (smul ((2 * j.val + 1) * 2 ^ off) G_half) :=
    signedPoint_spec (winSign k off 16) (winMag k off 16) off
  have hQ_ne : zsmulG delta ≠ Specs.BabyJubJub.zero := by
    rw [hQ_eq]; split_ifs
    · exact hsp.2.2.1
    · exact edNeg_ne_zero_of_ne_zero hsp.2.2.1
  have hpt_M : (⟨(wordVal env pt.1.1 : Fq), ((if (kBits[off + 15].eval env).val = 0 then wordVal env pt.1.2.2 else wordVal env pt.1.2.1 : ℕ) : Fq)⟩ : MontPoint) = edToMont (zsmulG delta) := by
    have hpt2 := hpt.2.2.2.2.2
    have hj_eq : (⟨wordVal env (magWord kBits off 16 (by decide) (by decide)),
      wordVal_lt env _⟩ : Fin 32768) = j := Fin.ext hmag
    rw [hj_eq] at hpt2
    have hsign_iff := sign_eq_one_iff_winSign env kBits off 16 (by decide) (by decide)
    rw [hQ_eq]
    by_cases hs : winSign k off 16 = true
    · rw [if_pos hs, if_pos (hsign_iff.mpr hs)] at *
      exact hpt2.trans hsp.2.2.2.symm
    · rw [if_neg hs, if_neg (fun h => hs (hsign_iff.mp h))] at *
      have hsp' : edToMont (smul ((2 * ↑j + 1) * 2 ^ off) G_half) = { u := ↑(winTable14 i j).1, v := ↑(winTable14 i j).2 } := hsp.2.2.2
      rw [edToMont_edNeg, hsp']
      exact hpt2
  have hP_coset : InCosetP4 (Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4) := by
    rw [GroupLaw.add_comm]; exact coset_add_subgroup P4_inCoset (zsmulG_inSubgroup _)
  have ⟨hneM, haddM⟩ := montAdd_coset_subgroup hP_coset (zsmulG_inSubgroup delta) hQ_ne
  have hne : (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4)).u ≠ (wordVal env pt.1.1 : Fq) := by
    have h2 := congrArg MontPoint.u hpt_M
    change (wordVal env pt.1.1 : Fq) = _ at h2
    rw [h2]; exact hneM
  have hoff_eq : winOff 1 = off := by decide
  have hw_eq : winW 1 = 16 := by decide
  by_cases hs0 : (kBits[off + 15].eval env).val = 0
  · have hy2r' : SignedResidues.Represents env pt.2.2 (wordVal env pt.1.2.2) := by
      have h := hpt.2.2.2.2.1; rw [if_pos hs0] at h; exact h
    refine soundJudge.weaken (montAddStepRnsSignedPre0F_sound env 0 (by decide) _ st
      pt.1.1 pt.1.2.2 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst hx1Q hpt.1 hpt.2.2.2.1 hy2r' hne)
      fun st' hst' => ?_
    rw [if_pos hs0] at hpt_M
    rw [hpt_M, haddM, add_coset_zsmulG] at hst'
    simpa only [foldCoeff, hoff_eq, hw_eq] using hst'
  · have hy2r' : SignedResidues.Represents env pt.2.2 (wordVal env pt.1.2.1) := by
      have h := hpt.2.2.2.2.1; rw [if_neg hs0] at h; exact h
    refine soundJudge.weaken (montAddStepRnsSignedPre0F_sound env 0 (by decide) _ st
      pt.1.1 pt.1.2.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst hx1Q hpt.1 hpt.2.2.2.1 hy2r' hne)
      fun st' hst' => ?_
    rw [if_neg hs0] at hpt_M
    rw [hpt_M, haddM, add_coset_zsmulG] at hst'
    simpa only [foldCoeff, hoff_eq, hw_eq] using hst'

theorem winStep14Rns0F_complete (env : ProverEnvironment K) (kBits : Word 250) (st : MontRnsState)
    (hst : st.CompleteInv env.toEnvironment 0
      (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) 0)) P4))) :
    completeJudge env (winStep14Rns0F kBits st) (fun st' =>
      st'.CompleteInvF env.toEnvironment 1
        (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) 1)) P4))) := by
  unfold winStep14Rns0F
  let i : Fin 4 := ⟨0, by decide⟩
  have htab : ∀ j : Fin (2 ^ (12 + 3)), (winTable14 i j).1 < q ∧ (winTable14 i j).2 < q := fun j =>
    ⟨(winTable14_spec i j).1, (winTable14_spec i j).2.1⟩
  refine completeJudge.bind (lookupSignedWinRns_complete env (n := 12)
    (kBits[0 + 15]'(by decide))
    (magWord kBits 0 16 (by decide) (by decide))
    (winTable14 i) htab
    (fun j => table_y_ne_zero (winTable14_spec i j).2.2.1 (winTable14_spec i j).2.2.2)) fun pt hpt => ?_
  set k := wordVal env.toEnvironment kBits
  set off := 0
  have hmag : wordVal env.toEnvironment (magWord kBits off 16 (by decide) (by decide)) = winMag k off 16 :=
    wordVal_magWord env.toEnvironment kBits off 16 (by decide) (by decide)
  let j : Fin 32768 := ⟨winMag k off 16, winMag_lt k off 16⟩
  have hsp := winTable14_spec i j
  set delta : ℤ := (if winSign k off 16 then (1 : ℤ) else -1) * (2 * (winMag k off 16 : ℤ) + 1) * (2 : ℤ) ^ off
  have hQ_eq : zsmulG delta =
      if winSign k off 16 then smul ((2 * j.val + 1) * 2 ^ off) G_half
      else edNeg (smul ((2 * j.val + 1) * 2 ^ off) G_half) :=
    signedPoint_spec (winSign k off 16) (winMag k off 16) off
  have hQ_ne : zsmulG delta ≠ Specs.BabyJubJub.zero := by
    rw [hQ_eq]; split_ifs
    · exact hsp.2.2.1
    · exact edNeg_ne_zero_of_ne_zero hsp.2.2.1
  have hpt_M : (⟨(wordVal env.toEnvironment pt.1.1 : Fq),
      ((if (kBits[off + 15].eval env.toEnvironment).val = 0 then wordVal env.toEnvironment pt.1.2.2 else wordVal env.toEnvironment pt.1.2.1 : ℕ) : Fq)⟩ : MontPoint) =
      edToMont (zsmulG delta) := by
    have hpt2 := hpt.2.2.2.2.2
    have hj_eq : (⟨wordVal env.toEnvironment (magWord kBits off 16 (by decide) (by decide)),
      wordVal_lt env.toEnvironment _⟩ : Fin 32768) = j := Fin.ext hmag
    rw [hj_eq] at hpt2
    have hsign_iff := sign_eq_one_iff_winSign env.toEnvironment kBits off 16 (by decide) (by decide)
    rw [hQ_eq]
    by_cases hs : winSign k off 16 = true
    · rw [if_pos hs, if_pos (hsign_iff.mpr hs)] at *
      exact hpt2.trans hsp.2.2.2.symm
    · rw [if_neg hs, if_neg (fun h => hs (hsign_iff.mp h))] at *
      have hsp' : edToMont (smul ((2 * ↑j + 1) * 2 ^ off) G_half) = { u := ↑(winTable14 i j).1, v := ↑(winTable14 i j).2 } := hsp.2.2.2
      rw [edToMont_edNeg, hsp']
      exact hpt2
  have hP_coset : InCosetP4 (Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4) := by
    rw [GroupLaw.add_comm]; exact coset_add_subgroup P4_inCoset (zsmulG_inSubgroup _)
  have ⟨hneM, haddM⟩ := montAdd_coset_subgroup hP_coset (zsmulG_inSubgroup delta) hQ_ne
  have hne : (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4)).u ≠ (wordVal env.toEnvironment pt.1.1 : Fq) := by
    have h2 := congrArg MontPoint.u hpt_M
    change (wordVal env.toEnvironment pt.1.1 : Fq) = _ at h2
    rw [h2]; exact hneM
  have hoff_eq : winOff 1 = off := by decide
  have hw_eq : winW 1 = 16 := by decide
  refine completeJudge.weaken (montAddStepRnsSignedPre0F_complete env 0 (by decide) _ st
    pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst hpt.1 hpt.2.1 hpt.2.2.1 hpt.2.2.2.1 hpt.2.2.2.2.1 hne)
    fun st' hst' => ?_
  dsimp only at hst'
  rw [hpt_M, haddM, add_coset_zsmulG] at hst'
  simpa only [foldCoeff, hoff_eq, hw_eq] using hst'

theorem winStep14RnsF_sound (env : Environment K) (kBits : Word 250) (i : Fin 4) (st : MontRnsStateF)
    (hst : st.SoundInvF env
      (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) i.val)) P4))) :
    soundJudge env (winStep14RnsF kBits i st) (fun st' =>
      st'.SoundInvF env
        (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) (i.val + 1))) P4))) := by
  unfold winStep14RnsF
  set k := wordVal env kBits
  set off := 16 * i.val
  have htab : ∀ j, (winTable14 i j).1 < q ∧ (winTable14 i j).2 < q := fun j =>
    ⟨(winTable14_spec i j).1, (winTable14_spec i j).2.1⟩
  refine soundJudge.bind (lookupSignedWinRns_sound env (n := 12)
    (kBits[off + 15]'(by have := i.isLt; omega))
    (magWord kBits off 16 (by decide) (by have := i.isLt; omega))
    (winTable14 i) htab
    (fun j => table_y_ne_zero (winTable14_spec i j).2.2.1 (winTable14_spec i j).2.2.2)) fun pt hpt => ?_
  have hmag : wordVal env (magWord kBits off 16 (by decide) (by have := i.isLt; omega)) = winMag k off 16 :=
    wordVal_magWord env kBits off 16 (by decide) (by have := i.isLt; omega)
  let j : Fin 32768 := ⟨winMag k off 16, winMag_lt k off 16⟩
  have hsp := winTable14_spec i j
  set delta : ℤ := (if winSign k off 16 then (1 : ℤ) else -1) * (2 * (winMag k off 16 : ℤ) + 1) * (2 : ℤ) ^ off
  have hQ_eq : zsmulG delta =
      if winSign k off 16 then smul ((2 * j.val + 1) * 2 ^ off) G_half
      else edNeg (smul ((2 * j.val + 1) * 2 ^ off) G_half) :=
    signedPoint_spec (winSign k off 16) (winMag k off 16) off
  have hQ_ne : zsmulG delta ≠ Specs.BabyJubJub.zero := by
    rw [hQ_eq]; split_ifs
    · exact hsp.2.2.1
    · exact edNeg_ne_zero_of_ne_zero hsp.2.2.1
  have hpt_M : (⟨(wordVal env pt.1.1 : Fq), ((if (kBits[off + 15].eval env).val = 0 then wordVal env pt.1.2.2 else wordVal env pt.1.2.1 : ℕ) : Fq)⟩ : MontPoint) = edToMont (zsmulG delta) := by
    have hpt2 := hpt.2.2.2.2.2
    have hj_eq : (⟨wordVal env (magWord kBits off 16 (by decide) (by have := i.isLt; omega)),
      wordVal_lt env _⟩ : Fin 32768) = j := Fin.ext hmag
    rw [hj_eq] at hpt2
    have hsign_iff := sign_eq_one_iff_winSign env kBits off 16 (by decide) (by have := i.isLt; omega)
    rw [hQ_eq]
    by_cases hs : winSign k off 16 = true
    · rw [if_pos hs, if_pos (hsign_iff.mpr hs)] at *
      exact hpt2.trans hsp.2.2.2.symm
    · rw [if_neg hs, if_neg (fun h => hs (hsign_iff.mp h))] at *
      rw [edToMont_edNeg, hsp.2.2.2]
      exact hpt2
  have hP_coset : InCosetP4 (Specs.BabyJubJub.add (zsmulG (foldCoeff k i.val)) P4) := by
    rw [GroupLaw.add_comm]; exact coset_add_subgroup P4_inCoset (zsmulG_inSubgroup _)
  have ⟨hneM, haddM⟩ := montAdd_coset_subgroup hP_coset (zsmulG_inSubgroup delta) hQ_ne
  have hne : (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff k i.val)) P4)).u ≠ (wordVal env pt.1.1 : Fq) := by
    have h2 := congrArg MontPoint.u hpt_M
    change (wordVal env pt.1.1 : Fq) = _ at h2
    rw [h2]; exact hneM
  have hoff_eq : winOff (i.val + 1) = off := by change winOff (i.val + 1) = 16 * i.val; fin_cases i <;> decide
  have hw_eq : winW (i.val + 1) = 16 := by fin_cases i <;> decide
  by_cases hs0 : (kBits[off + 15].eval env).val = 0
  · have hy2r' : SignedResidues.Represents env pt.2.2 (wordVal env pt.1.2.2) := by
      have h := hpt.2.2.2.2.1; rw [if_pos hs0] at h; exact h
    refine soundJudge.weaken (montAddStepRnsSignedPreF_sound env _ st
      pt.1.1 pt.1.2.2 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst hpt.2.2.2.1 hy2r' hne)
      fun st' hst' => ?_
    rw [if_pos hs0] at hpt_M
    rw [hpt_M, haddM, add_coset_zsmulG] at hst'
    simpa only [foldCoeff, hoff_eq, hw_eq] using hst'
  · have hy2r' : SignedResidues.Represents env pt.2.2 (wordVal env pt.1.2.1) := by
      have h := hpt.2.2.2.2.1; rw [if_neg hs0] at h; exact h
    refine soundJudge.weaken (montAddStepRnsSignedPreF_sound env _ st
      pt.1.1 pt.1.2.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst hpt.2.2.2.1 hy2r' hne)
      fun st' hst' => ?_
    rw [if_neg hs0] at hpt_M
    rw [hpt_M, haddM, add_coset_zsmulG] at hst'
    simpa only [foldCoeff, hoff_eq, hw_eq] using hst'

theorem winStep14RnsF_complete (env : ProverEnvironment K) (kBits : Word 250) (i : Fin 4) (st : MontRnsStateF)
    (hst : st.CompleteInvF env.toEnvironment 1
      (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) i.val)) P4))) :
    completeJudge env (winStep14RnsF kBits i st) (fun st' =>
      st'.CompleteInvF env.toEnvironment 1
        (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) (i.val + 1))) P4))) := by
  unfold winStep14RnsF
  have htab : ∀ j : Fin (2 ^ (12 + 3)), (winTable14 i j).1 < q ∧ (winTable14 i j).2 < q := fun j =>
    ⟨(winTable14_spec i j).1, (winTable14_spec i j).2.1⟩
  refine completeJudge.bind (lookupSignedWinRns_complete env (n := 12)
    (kBits[16 * i.val + 15]'(by have := i.isLt; omega))
    (magWord kBits (16 * i.val) 16 (by decide) (by have := i.isLt; omega))
    (winTable14 i) htab
    (fun j => table_y_ne_zero (winTable14_spec i j).2.2.1 (winTable14_spec i j).2.2.2)) fun pt hpt => ?_
  set k := wordVal env.toEnvironment kBits
  set off := 16 * i.val
  have hmag : wordVal env.toEnvironment (magWord kBits off 16 (by decide) (by have := i.isLt; omega)) = winMag k off 16 :=
    wordVal_magWord env.toEnvironment kBits off 16 (by decide) (by have := i.isLt; omega)
  let j : Fin 32768 := ⟨winMag k off 16, winMag_lt k off 16⟩
  have hsp := winTable14_spec i j
  set delta : ℤ := (if winSign k off 16 then (1 : ℤ) else -1) * (2 * (winMag k off 16 : ℤ) + 1) * (2 : ℤ) ^ off
  have hQ_eq : zsmulG delta =
      if winSign k off 16 then smul ((2 * j.val + 1) * 2 ^ off) G_half
      else edNeg (smul ((2 * j.val + 1) * 2 ^ off) G_half) :=
    signedPoint_spec (winSign k off 16) (winMag k off 16) off
  have hQ_ne : zsmulG delta ≠ Specs.BabyJubJub.zero := by
    rw [hQ_eq]; split_ifs
    · exact hsp.2.2.1
    · exact edNeg_ne_zero_of_ne_zero hsp.2.2.1
  have hpt_M : (⟨(wordVal env.toEnvironment pt.1.1 : Fq),
      ((if (kBits[off + 15].eval env.toEnvironment).val = 0 then wordVal env.toEnvironment pt.1.2.2 else wordVal env.toEnvironment pt.1.2.1 : ℕ) : Fq)⟩ : MontPoint) =
      edToMont (zsmulG delta) := by
    have hpt2 := hpt.2.2.2.2.2
    have hj_eq : (⟨wordVal env.toEnvironment (magWord kBits off 16 (by decide) (by have := i.isLt; omega)),
      wordVal_lt env.toEnvironment _⟩ : Fin 32768) = j := Fin.ext hmag
    rw [hj_eq] at hpt2
    have hsign_iff := sign_eq_one_iff_winSign env.toEnvironment kBits off 16 (by decide) (by have := i.isLt; omega)
    rw [hQ_eq]
    by_cases hs : winSign k off 16 = true
    · rw [if_pos hs, if_pos (hsign_iff.mpr hs)] at *
      exact hpt2.trans hsp.2.2.2.symm
    · rw [if_neg hs, if_neg (fun h => hs (hsign_iff.mp h))] at *
      rw [edToMont_edNeg, hsp.2.2.2]
      exact hpt2
  have hP_coset : InCosetP4 (Specs.BabyJubJub.add (zsmulG (foldCoeff k i.val)) P4) := by
    rw [GroupLaw.add_comm]; exact coset_add_subgroup P4_inCoset (zsmulG_inSubgroup _)
  have ⟨hneM, haddM⟩ := montAdd_coset_subgroup hP_coset (zsmulG_inSubgroup delta) hQ_ne
  have hne : (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff k i.val)) P4)).u ≠ (wordVal env.toEnvironment pt.1.1 : Fq) := by
    have h2 := congrArg MontPoint.u hpt_M
    change (wordVal env.toEnvironment pt.1.1 : Fq) = _ at h2
    rw [h2]; exact hneM
  have hoff_eq : winOff (i.val + 1) = off := by change winOff (i.val + 1) = 16 * i.val; fin_cases i <;> decide
  have hw_eq : winW (i.val + 1) = 16 := by fin_cases i <;> decide
  refine completeJudge.weaken (montAddStepRnsSignedPreF_complete env 1 (by decide) _ st
    pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst hpt.1 hpt.2.1 hpt.2.2.1 hpt.2.2.2.1 hpt.2.2.2.2.1 hne)
    fun st' hst' => ?_
  dsimp only at hst'
  rw [hpt_M, haddM, add_coset_zsmulG] at hst'
  simpa only [foldCoeff, hoff_eq, hw_eq] using hst'

theorem winStep15RnsF_sound (env : Environment K) (kBits : Word 250) (i : Fin 10) (st : MontRnsStateF)
    (hst : st.SoundInvF env
      (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) (4 + i.val))) P4))) :
    soundJudge env (winStep15RnsF kBits i st) (fun st' =>
      st'.SoundInvF env
        (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) (4 + i.val + 1))) P4))) := by
  unfold winStep15RnsF
  set k := wordVal env kBits
  set off := 64 + 17 * i.val
  have htab : ∀ j, (winTable15 i j).1 < q ∧ (winTable15 i j).2 < q := fun j =>
    ⟨(winTable15_spec i j).1, (winTable15_spec i j).2.1⟩
  refine soundJudge.bind (lookupMixed_sound env
    (kBits[off + 16]'(by have := i.isLt; omega))
    (magWord kBits off 17 (by decide) (by have := i.isLt; omega))
    (winTable15 i) htab
    (fun j => table_y_ne_zero (winTable15_spec i j).2.2.1 (winTable15_spec i j).2.2.2)) fun pt hpt => ?_
  have hmag : wordVal env (magWord kBits off 17 (by decide) (by have := i.isLt; omega)) = winMag k off 17 :=
    wordVal_magWord env kBits off 17 (by decide) (by have := i.isLt; omega)
  let j : Fin 65536 := ⟨winMag k off 17, winMag_lt k off 17⟩
  have hsp := winTable15_spec i j
  set delta : ℤ := (if winSign k off 17 then (1 : ℤ) else -1) * (2 * (winMag k off 17 : ℤ) + 1) * (2 : ℤ) ^ off
  have hQ_eq : zsmulG delta =
      if winSign k off 17 then smul ((2 * j.val + 1) * 2 ^ off) G_half
      else edNeg (smul ((2 * j.val + 1) * 2 ^ off) G_half) :=
    signedPoint_spec (winSign k off 17) (winMag k off 17) off
  have hQ_ne : zsmulG delta ≠ Specs.BabyJubJub.zero := by
    rw [hQ_eq]; split_ifs
    · exact hsp.2.2.1
    · exact edNeg_ne_zero_of_ne_zero hsp.2.2.1
  have hpt_M : (⟨(wordVal env pt.1.1 : Fq), ((if (kBits[off + 16].eval env).val = 0 then wordVal env pt.1.2.2 else wordVal env pt.1.2.1 : ℕ) : Fq)⟩ : MontPoint) = edToMont (zsmulG delta) := by
    have hpt2 := hpt.2.2.2.2.2
    have hj_eq : (⟨wordVal env (magWord kBits off 17 (by decide) (by have := i.isLt; omega)),
      wordVal_lt env _⟩ : Fin 65536) = j := Fin.ext hmag
    rw [hj_eq] at hpt2
    have hsign_iff := sign_eq_one_iff_winSign env kBits off 17 (by decide) (by have := i.isLt; omega)
    rw [hQ_eq]
    by_cases hs : winSign k off 17 = true
    · rw [if_pos hs, if_pos (hsign_iff.mpr hs)] at *
      exact hpt2.trans hsp.2.2.2.symm
    · rw [if_neg hs, if_neg (fun h => hs (hsign_iff.mp h))] at *
      rw [edToMont_edNeg, hsp.2.2.2]
      exact hpt2
  have hP_coset : InCosetP4 (Specs.BabyJubJub.add (zsmulG (foldCoeff k (4 + i.val))) P4) := by
    rw [GroupLaw.add_comm]; exact coset_add_subgroup P4_inCoset (zsmulG_inSubgroup _)
  have ⟨hneM, haddM⟩ := montAdd_coset_subgroup hP_coset (zsmulG_inSubgroup delta) hQ_ne
  have hne : (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff k (4 + i.val))) P4)).u ≠ (wordVal env pt.1.1 : Fq) := by
    have h2 := congrArg MontPoint.u hpt_M
    change (wordVal env pt.1.1 : Fq) = _ at h2
    rw [h2]; exact hneM
  have hoff_eq : winOff (4 + i.val + 1) = off := by change winOff (4 + i.val + 1) = 64 + 17 * i.val; fin_cases i <;> decide
  have hw_eq : winW (4 + i.val + 1) = 17 := by fin_cases i <;> decide
  by_cases hs0 : (kBits[off + 16].eval env).val = 0
  · have hy2r' : SignedResidues.Represents env pt.2.2 (wordVal env pt.1.2.2) := by
      have h := hpt.2.2.2.2.1; rw [if_pos hs0] at h; exact h
    refine soundJudge.weaken (montAddStepRnsSignedPreF_sound env _ st
      pt.1.1 pt.1.2.2 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst hpt.2.2.2.1 hy2r' hne)
      fun st' hst' => ?_
    rw [if_pos hs0] at hpt_M
    rw [hpt_M, haddM, add_coset_zsmulG] at hst'
    simpa only [foldCoeff, hoff_eq, hw_eq] using hst'
  · have hy2r' : SignedResidues.Represents env pt.2.2 (wordVal env pt.1.2.1) := by
      have h := hpt.2.2.2.2.1; rw [if_neg hs0] at h; exact h
    refine soundJudge.weaken (montAddStepRnsSignedPreF_sound env _ st
      pt.1.1 pt.1.2.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst hpt.2.2.2.1 hy2r' hne)
      fun st' hst' => ?_
    rw [if_neg hs0] at hpt_M
    rw [hpt_M, haddM, add_coset_zsmulG] at hst'
    simpa only [foldCoeff, hoff_eq, hw_eq] using hst'

theorem winStep15RnsF_complete (env : ProverEnvironment K) (kBits : Word 250) (i : Fin 10) (st : MontRnsStateF)
    (hst : st.CompleteInvF env.toEnvironment 1
      (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) (4 + i.val))) P4))) :
    completeJudge env (winStep15RnsF kBits i st) (fun st' =>
      st'.CompleteInvF env.toEnvironment 1
        (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) (4 + i.val + 1))) P4))) := by
  unfold winStep15RnsF
  have htab : ∀ j : Fin (2 ^ (13 + 3)), (winTable15 i j).1 < q ∧ (winTable15 i j).2 < q := fun j =>
    ⟨(winTable15_spec i j).1, (winTable15_spec i j).2.1⟩
  refine completeJudge.bind (lookupMixed_complete env
    (kBits[64 + 17 * i.val + 16]'(by have := i.isLt; omega))
    (magWord kBits (64 + 17 * i.val) 17 (by decide) (by have := i.isLt; omega))
    (winTable15 i) htab
    (fun j => table_y_ne_zero (winTable15_spec i j).2.2.1 (winTable15_spec i j).2.2.2)) fun pt hpt => ?_
  set k := wordVal env.toEnvironment kBits
  set off := 64 + 17 * i.val
  have hmag : wordVal env.toEnvironment (magWord kBits off 17 (by decide) (by have := i.isLt; omega)) = winMag k off 17 :=
    wordVal_magWord env.toEnvironment kBits off 17 (by decide) (by have := i.isLt; omega)
  let j : Fin 65536 := ⟨winMag k off 17, winMag_lt k off 17⟩
  have hsp := winTable15_spec i j
  set delta : ℤ := (if winSign k off 17 then (1 : ℤ) else -1) * (2 * (winMag k off 17 : ℤ) + 1) * (2 : ℤ) ^ off
  have hQ_eq : zsmulG delta =
      if winSign k off 17 then smul ((2 * j.val + 1) * 2 ^ off) G_half
      else edNeg (smul ((2 * j.val + 1) * 2 ^ off) G_half) :=
    signedPoint_spec (winSign k off 17) (winMag k off 17) off
  have hQ_ne : zsmulG delta ≠ Specs.BabyJubJub.zero := by
    rw [hQ_eq]; split_ifs
    · exact hsp.2.2.1
    · exact edNeg_ne_zero_of_ne_zero hsp.2.2.1
  have hpt_M : (⟨(wordVal env.toEnvironment pt.1.1 : Fq),
      ((if (kBits[off + 16].eval env.toEnvironment).val = 0 then wordVal env.toEnvironment pt.1.2.2 else wordVal env.toEnvironment pt.1.2.1 : ℕ) : Fq)⟩ : MontPoint) =
      edToMont (zsmulG delta) := by
    have hpt2 := hpt.2.2.2.2.2
    have hj_eq : (⟨wordVal env.toEnvironment (magWord kBits off 17 (by decide) (by have := i.isLt; omega)),
      wordVal_lt env.toEnvironment _⟩ : Fin 65536) = j := Fin.ext hmag
    rw [hj_eq] at hpt2
    have hsign_iff := sign_eq_one_iff_winSign env.toEnvironment kBits off 17 (by decide) (by have := i.isLt; omega)
    rw [hQ_eq]
    by_cases hs : winSign k off 17 = true
    · rw [if_pos hs, if_pos (hsign_iff.mpr hs)] at *
      exact hpt2.trans hsp.2.2.2.symm
    · rw [if_neg hs, if_neg (fun h => hs (hsign_iff.mp h))] at *
      rw [edToMont_edNeg, hsp.2.2.2]
      exact hpt2
  have hP_coset : InCosetP4 (Specs.BabyJubJub.add (zsmulG (foldCoeff k (4 + i.val))) P4) := by
    rw [GroupLaw.add_comm]; exact coset_add_subgroup P4_inCoset (zsmulG_inSubgroup _)
  have ⟨hneM, haddM⟩ := montAdd_coset_subgroup hP_coset (zsmulG_inSubgroup delta) hQ_ne
  have hne : (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff k (4 + i.val))) P4)).u ≠ (wordVal env.toEnvironment pt.1.1 : Fq) := by
    have h2 := congrArg MontPoint.u hpt_M
    change (wordVal env.toEnvironment pt.1.1 : Fq) = _ at h2
    rw [h2]; exact hneM
  have hoff_eq : winOff (4 + i.val + 1) = off := by change winOff (4 + i.val + 1) = 64 + 17 * i.val; fin_cases i <;> decide
  have hw_eq : winW (4 + i.val + 1) = 17 := by fin_cases i <;> decide
  refine completeJudge.weaken (montAddStepRnsSignedPreF_complete env 1 (by decide) _ st
    pt.1.1 _ pt.1.2.1 pt.1.2.2 pt.2.1 pt.2.2 hst hpt.1 hpt.2.1 hpt.2.2.1 hpt.2.2.2.1 hpt.2.2.2.2.1 hne)
    fun st' hst' => ?_
  dsimp only at hst'
  rw [hpt_M, haddM, add_coset_zsmulG] at hst'
  simpa only [foldCoeff, hoff_eq, hw_eq] using hst'

def foldWindows14RnsF (kBits : Word 250) : (m : ℕ) → m ≤ 3 → MontRnsStateF → Circuit K MontRnsStateF
  | 0, _, st => pure st
  | m + 1, hm, st => do
    let st' ← foldWindows14RnsF kBits m (by omega) st
    winStep14RnsF kBits ⟨m + 1, by omega⟩ st'

theorem foldWindows14RnsF_cost (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 3) (st : MontRnsStateF),
      CostIs (foldWindows14RnsF kBits m hm st) ⟨m * winStep14RnsFCostA, m * winStep14RnsFCostC⟩
  | 0, _, st => costIs_eq (CostIs.pure st) rfl
  | m + 1, hm, st =>
    costIs_eq
      (CostIs.bind (foldWindows14RnsF_cost kBits m (by omega) st) fun st' =>
       winStep14RnsF_cost kBits ⟨m + 1, by omega⟩ st')
      (by simp only [count_add_mk, Nat.succ_mul])

theorem foldWindows14RnsF_elab (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 3) (st : MontRnsStateF),
      ElabSpec (foldWindows14RnsF kBits m hm st) (m * winStep14RnsFElab)
  | 0, _, st => by simpa [foldWindows14RnsF] using ElabSpec.pure st
  | m + 1, hm, st =>
    ElabSpec.eq
      (ElabSpec.bind (foldWindows14RnsF_elab kBits m (by omega) st) fun st' =>
       winStep14RnsF_elab kBits ⟨m + 1, by omega⟩ st')
      (by simp only [Nat.succ_mul])

theorem foldWindows14RnsF_checked {aff : Prop} (kBits : Word 250) (hk : aff → GF2Core.AffineW kBits) :
    ∀ (m : ℕ) (hm : m ≤ 3) (st : MontRnsStateF),
      (aff → st.Affine) →
      Checked aff (foldWindows14RnsF kBits m hm st) MontRnsStateF.Affine
  | 0, _, st, hst => Checked.pure st hst
  | m + 1, hm, st, hst =>
    Checked.bind (foldWindows14RnsF_checked kBits hk m (by omega) st hst) fun st' hst' =>
    winStep14RnsF_checked kBits ⟨m + 1, by omega⟩ st' hk hst'

theorem foldWindows14RnsF_safe (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 3) {s : ℕ} (st : MontRnsStateF),
      ReadsW s kBits → st.Reads s →
      Safe s (foldWindows14RnsF kBits m hm st) (fun k st' => st'.Reads k)
  | 0, _, _, st, _, hst => Safe.pure st fun _ hk => stateF_reads_mono hst hk
  | m + 1, hm, _, st, hk, hst =>
    Safe.bind (foldWindows14RnsF_safe kBits m (by omega) st hk hst) fun _ hs1 st' hst' =>
    winStep14RnsF_safe kBits ⟨m + 1, by omega⟩ st' (GF2MontRns.readsW_mono hk hs1) hst'

theorem foldWindows14RnsF_sound (env : Environment K) (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 3) (st : MontRnsStateF),
      st.SoundInvF env (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) 1)) P4)) →
      soundJudge env (foldWindows14RnsF kBits m hm st) (fun st' =>
        st'.SoundInvF env (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) (m + 1))) P4)))
  | 0, _, st, hst => soundJudge.pure st hst
  | m + 1, hm, st, hst =>
    soundJudge.bind (foldWindows14RnsF_sound env kBits m (by omega) st hst) fun st' hst' =>
    winStep14RnsF_sound env kBits ⟨m + 1, by omega⟩ st' hst'

theorem foldWindows14RnsF_complete (env : ProverEnvironment K) (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 3) (st : MontRnsStateF),
      st.CompleteInvF env.toEnvironment 1 (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) 1)) P4)) →
      completeJudge env (foldWindows14RnsF kBits m hm st) (fun st' =>
        st'.CompleteInvF env.toEnvironment 1 (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) (m + 1))) P4)))
  | 0, _, st, hst => completeJudge.pure st hst
  | m + 1, hm, st, hst =>
    completeJudge.bind (foldWindows14RnsF_complete env kBits m (by omega) st hst) fun st' hst' =>
    winStep14RnsF_complete env kBits ⟨m + 1, by omega⟩ st' hst'

def foldWindows15RnsF (kBits : Word 250) : (m : ℕ) → m ≤ 10 → MontRnsStateF → Circuit K MontRnsStateF
  | 0, _, st => pure st
  | m + 1, hm, st => do
    let st' ← foldWindows15RnsF kBits m (by omega) st
    winStep15RnsF kBits ⟨m, by omega⟩ st'

theorem foldWindows15RnsF_cost (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 10) (st : MontRnsStateF),
      CostIs (foldWindows15RnsF kBits m hm st) ⟨m * winStep15RnsFCostA, m * winStep15RnsFCostC⟩
  | 0, _, st => costIs_eq (CostIs.pure st) rfl
  | m + 1, hm, st =>
    costIs_eq
      (CostIs.bind (foldWindows15RnsF_cost kBits m (by omega) st) fun st' =>
       winStep15RnsF_cost kBits ⟨m, by omega⟩ st')
      (by simp only [count_add_mk, Nat.succ_mul])

theorem foldWindows15RnsF_elab (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 10) (st : MontRnsStateF),
      ElabSpec (foldWindows15RnsF kBits m hm st) (m * winStep15RnsFElab)
  | 0, _, st => by simpa [foldWindows15RnsF] using ElabSpec.pure st
  | m + 1, hm, st =>
    ElabSpec.eq
      (ElabSpec.bind (foldWindows15RnsF_elab kBits m (by omega) st) fun st' =>
       winStep15RnsF_elab kBits ⟨m, by omega⟩ st')
      (by simp only [Nat.succ_mul])

theorem foldWindows15RnsF_checked {aff : Prop} (kBits : Word 250) (hk : aff → GF2Core.AffineW kBits) :
    ∀ (m : ℕ) (hm : m ≤ 10) (st : MontRnsStateF),
      (aff → st.Affine) →
      Checked aff (foldWindows15RnsF kBits m hm st) MontRnsStateF.Affine
  | 0, _, st, hst => Checked.pure st hst
  | m + 1, hm, st, hst =>
    Checked.bind (foldWindows15RnsF_checked kBits hk m (by omega) st hst) fun st' hst' =>
    winStep15RnsF_checked kBits ⟨m, by omega⟩ st' hk hst'

theorem foldWindows15RnsF_safe (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 10) {s : ℕ} (st : MontRnsStateF),
      ReadsW s kBits → st.Reads s →
      Safe s (foldWindows15RnsF kBits m hm st) (fun k st' => st'.Reads k)
  | 0, _, _, st, _, hst => Safe.pure st fun _ hk => stateF_reads_mono hst hk
  | m + 1, hm, _, st, hk, hst =>
    Safe.bind (foldWindows15RnsF_safe kBits m (by omega) st hk hst) fun _ hs1 st' hst' =>
    winStep15RnsF_safe kBits ⟨m, by omega⟩ st' (GF2MontRns.readsW_mono hk hs1) hst'

theorem foldWindows15RnsF_sound (env : Environment K) (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 10) (st : MontRnsStateF),
      st.SoundInvF env (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) 4)) P4)) →
      soundJudge env (foldWindows15RnsF kBits m hm st) (fun st' =>
        st'.SoundInvF env (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env kBits) (4 + m))) P4)))
  | 0, _, st, hst => soundJudge.pure st hst
  | m + 1, hm, st, hst =>
    soundJudge.bind (foldWindows15RnsF_sound env kBits m (by omega) st hst) fun st' hst' =>
    winStep15RnsF_sound env kBits ⟨m, by omega⟩ st' hst'

theorem foldWindows15RnsF_complete (env : ProverEnvironment K) (kBits : Word 250) :
    ∀ (m : ℕ) (hm : m ≤ 10) (st : MontRnsStateF),
      st.CompleteInvF env.toEnvironment 1 (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) 4)) P4)) →
      completeJudge env (foldWindows15RnsF kBits m hm st) (fun st' =>
        st'.CompleteInvF env.toEnvironment 1 (edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff (wordVal env.toEnvironment kBits) (4 + m))) P4)))
  | 0, _, st, hst => completeJudge.pure st hst
  | m + 1, hm, st, hst =>
    completeJudge.bind (foldWindows15RnsF_complete env kBits m (by omega) st hst) fun st' hst' =>
    winStep15RnsF_complete env kBits ⟨m, by omega⟩ st' hst'

attribute [local irreducible] foldWindows14RnsF foldWindows15RnsF

def core (w : Word 250) : Circuit K (Var Output K) := do
  let kBits := w
  let acc0 ← lookupWin0Rns (sliceWord kBits 234 16 (by decide))
  let st0 ← montRnsInitPre acc0.1.1 acc0.1.2 acc0.2.1 acc0.2.2
  let st1 ← winStep14Rns0F kBits st0
  let st14 ← foldWindows14RnsF kBits 3 (le_refl 3) st1
  let st17 ← foldWindows15RnsF kBits 10 (le_refl 10) st14
  let (rx, ry) ← montFinalizeRnsF st17
  return ⟨rx, ry⟩

def coreAllocs : ℕ :=
  lookupWin0RnsCost + winStep14Rns0FCostA + 3 * winStep14RnsFCostA + 10 * winStep15RnsFCostA + montFinalizeRnsFCost.allocations

def coreConstraints : ℕ :=
  lookupWin0RnsCost + winStep14Rns0FCostC + 3 * winStep14RnsFCostC + 10 * winStep15RnsFCostC + montFinalizeRnsFCost.constraints

def coreElab : ℕ :=
  lookupWin0RnsCost + winStep14Rns0FElab + 3 * winStep14RnsFElab + 10 * winStep15RnsFElab + montFinalizeRnsFElab

theorem core_cost (w : Word 250) :
    CostIs (core w) ⟨coreAllocs, coreConstraints⟩ :=
  costIs_eq
    (CostIs.bind (lookupWin0Rns_cost _) fun acc0 =>
     CostIs.bind (montRnsInitPre_cost acc0.1.1 acc0.1.2 acc0.2.1 acc0.2.2) fun st0 =>
     CostIs.bind (winStep14Rns0F_cost w st0) fun st1 =>
     CostIs.bind (foldWindows14RnsF_cost w 3 (le_refl 3) st1) fun st14 =>
     CostIs.bind (foldWindows15RnsF_cost w 10 (le_refl 10) st14) fun st17 =>
     CostIs.bind (montFinalizeRnsF_cost st17) fun _ =>
     CostIs.pure _)
    (by
      rcases h2 : montFinalizeRnsFCost with ⟨a2, c2⟩
      simp only [coreAllocs, coreConstraints, h2, Count.zero, count_add_mk, Nat.zero_add, Nat.add_zero, Nat.add_assoc])

theorem core_elab (w : Word 250) :
    ElabSpec (core w) coreElab :=
  ElabSpec.eq
    (ElabSpec.bind (lookupWin0Rns_elab _) fun acc0 =>
     ElabSpec.bind (montRnsInitPre_elab acc0.1.1 acc0.1.2 acc0.2.1 acc0.2.2) fun st0 =>
     ElabSpec.bind (winStep14Rns0F_elab w st0) fun st1 =>
     ElabSpec.bind (foldWindows14RnsF_elab w 3 (le_refl 3) st1) fun st14 =>
     ElabSpec.bind (foldWindows15RnsF_elab w 10 (le_refl 10) st14) fun st17 =>
     ElabSpec.bind (montFinalizeRnsF_elab st17) fun _ =>
     ElabSpec.pure _)
    (by simp only [coreElab, Nat.zero_add, Nat.add_zero, Nat.add_assoc])

theorem core_checked {aff : Prop} (w : Word 250) (hk : aff → GF2Core.AffineW w) :
    Checked aff (core w) (fun out => GF2Core.AffineW out.x ∧ GF2Core.AffineW out.y) :=
  Checked.bind (lookupWin0Rns_checked _ (fun h => affine_sliceWord (hk h) 234 16 (by decide))) fun acc0 hacc0 =>
  Checked.bind (initial_checked acc0.1.1 acc0.1.2 acc0.2.1 acc0.2.2 hacc0) fun st0 hst0 =>
  Checked.bind (winStep14Rns0F_checked w st0 hk hst0) fun st1 hst1 =>
  Checked.bind (foldWindows14RnsF_checked w hk 3 (le_refl 3) st1 hst1) fun st14 hst14 =>
  Checked.bind (foldWindows15RnsF_checked w hk 10 (le_refl 10) st14 hst14) fun st17 hst17 =>
  Checked.bind (montFinalizeRnsF_checked st17 hst17) fun res hres =>
  Checked.pure (Output.mk res.1 res.2) hres

theorem core_safe {m : ℕ} (w : Word 250) (hk : ReadsW m w) :
    Safe m (core w) (fun k out => ReadsW k out.x ∧ ReadsW k out.y) :=
  Safe.bind (lookupWin0Rns_safe _ (reads_sliceWord hk 234 16 (by decide))) fun _ hm1 acc0 hacc0 =>
  Safe.bind (montRnsInitPre_safe acc0.1.1 acc0.1.2 acc0.2.1 acc0.2.2
    hacc0.1 hacc0.2.1 hacc0.2.2.1 hacc0.2.2.2) fun _ hm2 st0 hst0 =>
  have h12 := le_trans hm1 hm2
  Safe.bind (winStep14Rns0F_safe w st0 (GF2MontRns.readsW_mono hk h12) hst0) fun _ hm3 st1 hst1 =>
  have h13 := le_trans h12 hm3
  Safe.bind (foldWindows14RnsF_safe w 3 (le_refl 3) st1 (GF2MontRns.readsW_mono hk h13) hst1) fun _ hm4 st14 hst14 =>
  have h14 := le_trans h13 hm4
  Safe.bind (foldWindows15RnsF_safe w 10 (le_refl 10) st14 (GF2MontRns.readsW_mono hk h14) hst14) fun _ _ st17 hst17 =>
  Safe.bind (montFinalizeRnsF_safe st17 hst17) fun _ _ res hres =>
  Safe.pure (Output.mk res.1 res.2) fun _ hm => ⟨hres.1.mono hm, hres.2.mono hm⟩

theorem core_sound (env : Environment K) (w : Word 250)
    (hb : wordVal env w < 53566 * 2^234) :
    soundJudge env (core w) (fun out =>
      let R := zsmulG (2 * (wordVal env w : ℤ) + 1)
      wordVal env out.x = R.x.val ∧ wordVal env out.y = R.y.val) := by
  unfold core
  set k := wordVal env w
  have htop : wordVal env (sliceWord w 234 16 (by decide)) < 53566 := by
    rw [wordVal_sliceWord]
    unfold sliceNat
    exact lt_of_le_of_lt (Nat.mod_le _ _) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hb)
  refine soundJudge.bind (lookupWin0Rns_sound env _ htop) fun acc0 hacc0 => ?_
  have hsl0 : wordVal env (sliceWord w 234 16 (by decide)) = sliceNat k 234 16 :=
    wordVal_sliceWord env w 234 16 (by decide)
  let j0 : Fin 65536 := ⟨sliceNat k 234 16, Nat.mod_lt _ (by decide)⟩
  have hj0_eq : (⟨wordVal env (sliceWord w 234 16 (by decide)), wordVal_lt env _⟩ : Fin 65536) = j0 :=
    Fin.ext hsl0
  have hsp0 := win0Table_spec j0
  have hacc0_M : (⟨(wordVal env acc0.1.1 : Fq), (wordVal env acc0.1.2 : Fq)⟩ : MontPoint) =
      edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4) := by
    rw [hacc0.1, hacc0.2.1, hj0_eq, win0_point_eq k]
    exact hsp0.2.2.symm
  have hacc0xQ : wordVal env acc0.1.1 < q := by rw [hacc0.1, hj0_eq]; exact hsp0.1
  refine soundJudge.bind (montRnsInitPre_sound env acc0.1.1 acc0.1.2 acc0.2.1 acc0.2.2 _
    hacc0xQ hacc0.2.2.1 hacc0.2.2.2 hacc0_M) fun st0 hst0 => ?_
  refine soundJudge.bind (winStep14Rns0F_sound env w st0 hst0.1 hst0.2) fun st1 hst1 => ?_
  refine soundJudge.bind (foldWindows14RnsF_sound env w 3 (le_refl 3) st1 hst1) fun st14 hst14 => ?_
  refine soundJudge.bind (foldWindows15RnsF_sound env w 10 (le_refl 10) st14 hst14) fun st17 hst17 => ?_
  rw [finalCoeff_eq k (wordVal_lt env w)] at hst17
  have hR_sub := zsmulG_inSubgroup (2 * (k : ℤ) + 1)
  exact soundJudge.bind (montFinalizeRnsF_sound env st17 (zsmulG (2 * (k : ℤ) + 1)) hR_sub hst17) fun res hres =>
    soundJudge.pure (Output.mk res.1 res.2) hres

theorem core_complete (env : ProverEnvironment K) (w : Word 250)
    (hb : wordVal env.toEnvironment w < 53566 * 2^234) :
    completeJudge env (core w) (fun _ => True) := by
  unfold core
  set k := wordVal env.toEnvironment w
  have htop : wordVal env.toEnvironment (sliceWord w 234 16 (by decide)) < 53566 := by
    rw [wordVal_sliceWord]
    unfold sliceNat
    exact lt_of_le_of_lt (Nat.mod_le _ _) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hb)
  refine completeJudge.bind (lookupWin0Rns_complete env _ htop) fun acc0 hacc0 => ?_
  have hsl0 : wordVal env.toEnvironment (sliceWord w 234 16 (by decide)) = sliceNat k 234 16 :=
    wordVal_sliceWord env.toEnvironment w 234 16 (by decide)
  let j0 : Fin 65536 := ⟨sliceNat k 234 16, Nat.mod_lt _ (by decide)⟩
  have hj0_eq : (⟨wordVal env.toEnvironment (sliceWord w 234 16 (by decide)), wordVal_lt env.toEnvironment _⟩ : Fin 65536) = j0 :=
    Fin.ext hsl0
  have hsp0 := win0Table_spec j0
  have hacc0_u : wordVal env.toEnvironment acc0.1.1 < q := by rw [hacc0.1, hj0_eq]; exact hsp0.1
  have hacc0_v : wordVal env.toEnvironment acc0.1.2 < q := by rw [hacc0.2.1, hj0_eq]; exact hsp0.2.1
  have hacc0_M : (⟨(wordVal env.toEnvironment acc0.1.1 : Fq), (wordVal env.toEnvironment acc0.1.2 : Fq)⟩ : MontPoint) =
      edToMont (Specs.BabyJubJub.add (zsmulG (foldCoeff k 0)) P4) := by
    rw [hacc0.1, hacc0.2.1, hj0_eq, win0_point_eq k]
    exact hsp0.2.2.symm
  refine completeJudge.bind (montRnsInitPre_complete env acc0.1.1 acc0.1.2 acc0.2.1 acc0.2.2 _
    hacc0_u hacc0_v hacc0.2.2.1 hacc0.2.2.2 hacc0_M) fun st0 hst0 => ?_
  refine completeJudge.bind (winStep14Rns0F_complete env w st0 hst0) fun st1 hst1 => ?_
  refine completeJudge.bind (foldWindows14RnsF_complete env w 3 (le_refl 3) st1 hst1) fun st14 hst14 => ?_
  refine completeJudge.bind (foldWindows15RnsF_complete env w 10 (le_refl 10) st14 hst14) fun st17 hst17 => ?_
  rw [finalCoeff_eq k (wordVal_lt env.toEnvironment w)] at hst17
  have hR_sub := zsmulG_inSubgroup (2 * (k : ℤ) + 1)
  exact completeJudge.bind (montFinalizeRnsF_complete env st17 (zsmulG (2 * (k : ℤ) + 1)) hR_sub hst17) fun res _ =>
    completeJudge.pure (Output.mk res.1 res.2) trivial

attribute [local irreducible] core ReduceSign.reduce ConditionalNeg.condNeg

def fixedBaseCircuitRnsF (input : Var Input K) : Circuit K (Var Output K) := do
  let w ← ReduceSign.reduce input.k
  let r ← core w.1
  let x ← ConditionalNeg.condNeg w.2 r.x
  return Output.mk x r.y

def totalAllocsRnsF : ℕ := ReduceSign.cost + (coreAllocs + ConditionalNeg.cost)

def totalConstraintsRnsF : ℕ := ReduceSign.cost + (coreConstraints + ConditionalNeg.cost)

def totalElabRnsF : ℕ := ReduceSign.cost + (coreElab + ConditionalNeg.cost)

theorem fixedBaseCircuitRnsF_cost (input : Var Input K) :
    CostIs (fixedBaseCircuitRnsF input) ⟨totalAllocsRnsF, totalConstraintsRnsF⟩ :=
  CostIs.bind (ReduceSign.reduce_cost input.k) fun w =>
  CostIs.bind (core_cost w.1) fun r =>
  CostIs.bind (ConditionalNeg.condNeg_cost w.2 r.x) fun _ => CostIs.pure _

theorem fixedBaseCircuitRnsF_elab (input : Var Input K) :
    ElabSpec (fixedBaseCircuitRnsF input) totalElabRnsF :=
  ElabSpec.bind (ReduceSign.reduce_elab input.k) fun w =>
  ElabSpec.bind (core_elab w.1) fun r =>
  ElabSpec.bind (ConditionalNeg.condNeg_elab w.2 r.x) fun _ => ElabSpec.pure _

theorem fixedBaseCircuitRnsF_checked {aff : Prop} (input : Var Input K) (hk : aff → GF2Core.AffineW input.k) :
    Checked aff (fixedBaseCircuitRnsF input) (fun out => GF2Core.AffineW out.x ∧ GF2Core.AffineW out.y) :=
  Checked.bind (ReduceSign.reduce_checked input.k hk) fun w hw =>
  Checked.bind (core_checked w.1 (fun h => (hw h).1)) fun r hr =>
  Checked.bind (ConditionalNeg.condNeg_checked w.2 r.x (fun h => (hw h).2) (fun h => (hr h).1)) fun x hx =>
  Checked.pure (Output.mk x r.y) (fun h => ⟨hx h, (hr h).2⟩)

theorem fixedBaseCircuitRnsF_safe {m : ℕ} (input : Var Input K) (hk : ReadsW m input.k) :
    Safe m (fixedBaseCircuitRnsF input) (fun _ _ => True) :=
  Safe.bind (ReduceSign.reduce_safe input.k hk) fun _ _ w hw =>
  Safe.bind (core_safe w.1 hw.1) fun _ hm r hr =>
  Safe.bind (ConditionalNeg.condNeg_safe w.2 r.x (hw.2.mono hm) hr.1) fun _ _ _ _ =>
  Safe.pure _ fun _ _ => trivial

private theorem signed_coords (P : Point) (s : K) :
    (if s = 0 ∨ P.x.val = 0 then P.x.val else q - P.x.val) =
    (if s = 1 then edNeg P else P).x.val ∧ P.y.val =
    (if s = 1 then edNeg P else P).y.val := by
  rcases f2_cases s with hs | hs
  · simp [hs]
  · rw [if_pos hs, SignedPeriod.neg_x]
    by_cases hz : P.x.val = 0 <;> simp [hs, hz, edNeg]

private theorem signed_result (P T : Point) (s : K) (a b c : ℕ)
    (hr : a = P.x.val ∧ b = P.y.val)
    (hx : a < q → c = if s = 0 ∨ a = 0 then a else q - a)
    (hmul : T = if s = 1 then edNeg P else P) : c = T.x.val ∧ b = T.y.val := by
  obtain ⟨rfl', rfl''⟩ := hr
  subst a b T
  rw [hx P.x.val_lt]
  exact signed_coords P s

theorem fixedBaseCircuitRnsF_sound (env : Environment K) (input : Var Input K) :
    soundJudge env (fixedBaseCircuitRnsF input) (fun out =>
      let R := Specs.BabyJubJub.mul (wordVal env input.k) base8
      wordVal env out.x = R.x.val ∧ wordVal env out.y = R.y.val) :=
  soundJudge.bind (ReduceSign.reduce_sound env input.k) fun w hw =>
  soundJudge.bind (core_sound env w.1 hw.2.1) fun r hr =>
  soundJudge.bind (ConditionalNeg.condNeg_sound env w.2 r.x) fun x hx =>
  soundJudge.pure (Output.mk x r.y)
    (signed_result (zsmulG (2 * (wordVal env w.1 : ℤ) + 1))
      (Specs.BabyJubJub.mul (wordVal env input.k) base8) (w.2.eval env)
      (wordVal env r.x) (wordVal env r.y) (wordVal env x) hr hx
      (SignedPeriod.signed_base8 _ (wordVal env w.1) (w.2.eval env = 1) hw.1 hw.2.2))

theorem fixedBaseCircuitRnsF_complete (env : ProverEnvironment K) (input : Var Input K) :
    completeJudge env (fixedBaseCircuitRnsF input) (fun _ => True) :=
  completeJudge.bind (ReduceSign.reduce_complete env input.k) fun w hw =>
  completeJudge.bind (core_complete env w.1 hw.2.1) fun r _ =>
  completeJudge.bind (ConditionalNeg.condNeg_complete env w.2 r.x) fun _ _ =>
  completeJudge.pure _ trivial

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18OptRns
