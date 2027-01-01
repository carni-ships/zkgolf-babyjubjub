import Solution.BabyJubJubScalarMulFixedBaseBLS12381.CenteredBits
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13Base
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4FinalizeOdd

/-!
The centered scalar uses one unsigned 11-bit window, nineteen signed 12-bit
windows and one signed 15-bit window with three high magnitude bits zero.
Each table has 2048 points. The 20 Montgomery steps use adaptive carry widths.
Total ⟨13104, 13141⟩. Adapted from carni-ships's 62,558 circuit.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq Point base8 scalarBits OnCurve)
private abbrev q : ℕ := Specs.BabyJubJub.q
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.GroupLaw
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table11 (montToLimbs base8_inSubgroup)
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table13
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed12

/-! ### Helper lemmas -/

private theorem bit_sum_eq_mod_local (k off w : ℕ) :
    (∑ j ∈ Finset.range w, (k.testBit (off + j)).toNat * 2 ^ j) = sliceNat k off w := by
  unfold sliceNat
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih]
    have htb : (k.testBit (off + w)).toNat = (k / 2 ^ off / 2 ^ w) % 2 := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod,
          pow_add, Nat.div_div_eq_div_mul]
      cases hmod : (k / (2 ^ off * 2 ^ w)) % 2 with
      | zero => simp
      | succ n =>
        have hlt2 : (k / (2 ^ off * 2 ^ w)) % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [hmod] at hlt2
        have hn0 : n = 0 := by omega
        subst hn0; simp
    rw [htb, pow_succ, Nat.mod_mul, mul_comm (2 ^ w)]

private theorem xor_bit_sum_eq_winMag_local (k off w : ℕ) (hw : 1 ≤ w) :
    (∑ j ∈ Finset.range (w - 1), (xor (k.testBit (off + j)) (!(winSign k off w))).toNat * 2 ^ j) =
      winMag k off w := by
  unfold winMag
  cases hs : winSign k off w
  · simp only [Bool.not_false, Bool.xor_true, Bool.false_eq_true, ↓reduceIte]
    have hcomp : ∀ j, (!k.testBit (off + j)).toNat + (k.testBit (off + j)).toNat = 1 := by
      intro j; cases k.testBit (off + j) <;> rfl
    have hsum1 : (∑ j ∈ Finset.range (w - 1), (!k.testBit (off + j)).toNat * 2 ^ j) +
        (∑ j ∈ Finset.range (w - 1), (k.testBit (off + j)).toNat * 2 ^ j) = 2 ^ (w - 1) - 1 := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ j ∈ Finset.range (w - 1),
          (!k.testBit (off + j)).toNat * 2 ^ j + (k.testBit (off + j)).toNat * 2 ^ j = 2 ^ j := by
        intro j _; rw [← Nat.add_mul, hcomp j, one_mul]
      rw [Finset.sum_congr rfl h1]
      clear h1 hcomp hs
      induction (w - 1) with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have := Nat.two_pow_pos n; omega
    rw [bit_sum_eq_mod_local k off (w - 1)] at hsum1
    have hsum1' : (∑ j ∈ Finset.range (w - 1), (!k.testBit (off + j)).toNat * 2 ^ j) + (k / 2 ^ off % 2 ^ (w - 1)) = 2 ^ (w - 1) - 1 := by
      simpa [sliceNat] using hsum1
    omega
  · simp only [Bool.not_true, Bool.xor_false, ↓reduceIte]
    exact bit_sum_eq_mod_local k off (w - 1)

private theorem signed_point_spec {P : Point} {u v : ℕ} (hP_ne : P ≠ Specs.BabyJubJub.zero)
    (hv_lt : v < q) (hM : edToMont P = ⟨u, v⟩) (σ : Bool) :
    let Q := if σ then P else edNeg P
    let vy : ℤ := if σ then (v : ℤ) else -(v : ℤ)
    Q ≠ Specs.BabyJubJub.zero ∧ |vy| < q ∧
    (u : Fq) = (edToMont Q).u ∧ (vy : Fq) = (edToMont Q).v := by
  cases σ with
  | true =>
    refine ⟨hP_ne, ?_, by simp [hM], by simp [hM]⟩
    simp only [↓reduceIte]; rw [abs_of_nonneg (Nat.cast_nonneg v : (0 : ℤ) ≤ (v : ℤ))]; exact_mod_cast hv_lt
  | false =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; apply hP_ne
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      have h1 := congrArg edNeg h0
      cases P; simp only [edNeg, neg_neg, neg_zero, Specs.BabyJubJub.zero, Point.mk.injEq] at h1 ⊢; exact h1
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]; rw [abs_of_nonneg (Nat.cast_nonneg v : (0 : ℤ) ≤ (v : ℤ))]; exact_mod_cast hv_lt
    · simp [edToMont_edNeg, hM, montNeg]
    · simp [edToMont_edNeg, hM, montNeg]

private theorem win_zsmulG_eq (k off w : ℕ) :
    let σ := winSign k off w
    let mag := winMag k off w
    (if σ then smul ((2 * mag + 1) * 2 ^ off) G_half else edNeg (smul ((2 * mag + 1) * 2 ^ off) G_half)) =
      zsmulG ((if σ then (1 : ℤ) else -1) * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ off) := by
  dsimp only; unfold zsmulG
  generalize winSign k off w = σ; generalize winMag k off w = mag
  cases σ
  · have hneg : ¬ (0 : ℤ) ≤ (-1) * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ off := by
      have : (0 : ℤ) < (2 : ℤ) ^ off := by positivity
      nlinarith
    simp only [Bool.false_eq_true, ↓reduceIte, hneg]
    refine congrArg (fun n => edNeg (smul n G_half)) ?_
    have h1 : -((-1 : ℤ) * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ off) = (((2 * mag + 1) * 2 ^ off : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, Int.toNat_natCast]
  · have hpos : (0 : ℤ) ≤ 1 * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ off := by positivity
    simp only [↓reduceIte, hpos]
    refine congrArg (fun n => smul n G_half) ?_
    have h1 : (1 : ℤ) * (2 * (mag : ℤ) + 1) * (2 : ℤ) ^ off = (((2 * mag + 1) * 2 ^ off : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, Int.toNat_natCast]

private theorem add_coset_zsmulG (a b : ℤ) :
    Specs.BabyJubJub.add (Specs.BabyJubJub.add (zsmulG a) P4) (zsmulG b) =
      Specs.BabyJubJub.add (zsmulG (a + b)) P4 := by
  rw [add_assoc (zsmulG_inSubgroup a).1 P4_onCurve (zsmulG_inSubgroup b).1,
      GroupLaw.add_comm P4 (zsmulG b),
      ← add_assoc (zsmulG_inSubgroup a).1 (zsmulG_inSubgroup b).1 P4_onCurve,
      zsmulG_add]

private theorem fieldToBits_eval {m : Nat} (env : Environment Host) (bits : Vector Wire m) (v : Host)
    (h : Vector.map (Expression.eval env) bits = Utils.Bits.fieldToBits m v) :
    ∀ i : Fin m, bits[i].eval env = if v.val.testBit i.val then 1 else 0 := by
  intro i
  have hi := congrArg (fun u => u[i.val]) h
  simp only [Vector.getElem_map] at hi
  rw [Fin.getElem_fin, hi, Utils.Bits.getElem_fieldToBits]
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have hlt := Nat.mod_lt (v.val >>> i.val) (by decide : 0 < 2)
  rcases (show v.val >>> i.val % 2 = 0 ∨ v.val >>> i.val % 2 = 1 by omega) with h | h <;> simp [h]

private theorem smul_base8_inSubgroup (k : ℕ) : InSubgroupG (smul k base8) := by
  refine ⟨smul_onCurve base8_inSubgroup.1 k, ?_⟩
  rw [← smul_mul base8_inSubgroup.1, mul_comm, smul_mul base8_inSubgroup.1, base8_inSubgroup.2]
  induction k with | zero => rfl | succ n ih => simp [smul, ih, GroupLaw.add_zero]

private theorem wideIndex (k off w : ℕ) (hw : w = 12 ∨ w = 15)
    (hmag : winMag k off w < 2048) :
    let σ := winSign k off w
    (bits5Idx (xor (k.testBit (off + 6)) (!σ)) (xor (k.testBit (off + 7)) (!σ)) (xor (k.testBit (off + 8)) (!σ)) (xor (k.testBit (off + 9)) (!σ)) (xor (k.testBit (off + 10)) (!σ))).val * 64 + (bits6Idx (xor (k.testBit (off + 0)) (!σ)) (xor (k.testBit (off + 1)) (!σ)) (xor (k.testBit (off + 2)) (!σ)) (xor (k.testBit (off + 3)) (!σ)) (xor (k.testBit (off + 4)) (!σ)) (xor (k.testBit (off + 5)) (!σ))).val = winMag k off w := by
  intro σ
  have h := xor_bit_sum_eq_winMag_local k off w (by omega)
  have hb : ∀ (r : Fin 32) (c : Fin 64), r.val * 64 + c.val < 2048 := by
    intro r c; omega
  have hl := hb (bits5Idx (xor (k.testBit (off + 6)) (!σ)) (xor (k.testBit (off + 7)) (!σ)) (xor (k.testBit (off + 8)) (!σ)) (xor (k.testBit (off + 9)) (!σ)) (xor (k.testBit (off + 10)) (!σ))) (bits6Idx (xor (k.testBit (off + 0)) (!σ)) (xor (k.testBit (off + 1)) (!σ)) (xor (k.testBit (off + 2)) (!σ)) (xor (k.testBit (off + 3)) (!σ)) (xor (k.testBit (off + 4)) (!σ)) (xor (k.testBit (off + 5)) (!σ)))
  rcases hw with rfl | rfl <;>
    simp only [show (12 : ℕ) - 1 = 11 by rfl, show (15 : ℕ) - 1 = 14 by rfl,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, bits5Idx, bits6Idx, σ] at h hl ⊢ <;>
    omega

def winTab (i : Fin 20) (j : Fin 2048) : ℕ × ℕ :=
  match i.val with
  | 0 => tab1 j
  | 1 => tab2 j
  | 2 => tab3 j
  | 3 => tab4 j
  | 4 => tab5 j
  | 5 => tab6 j
  | 6 => tab7 j
  | 7 => tab8 j
  | 8 => tab9 j
  | 9 => tab10 j
  | 10 => tab11 j
  | 11 => tab12 j
  | 12 => tab13 j
  | 13 => tab14 j
  | 14 => tab15 j
  | 15 => tab16 j
  | 16 => tab17 j
  | 17 => tab18 j
  | 18 => tab19 j
  | _ => tab20 j

theorem winTab_spec (i : Fin 20) (j : Fin 2048) :
    (winTab i j).1 < q ∧ (winTab i j).2 < q ∧
    smul ((2 * j.val + 1) * 2 ^ (winOff i.val)) G_half ≠ Specs.BabyJubJub.zero ∧
    edToMont (smul ((2 * j.val + 1) * 2 ^ (winOff i.val)) G_half) = ⟨(winTab i j).1, (winTab i j).2⟩ := by
  obtain ⟨iv, hi⟩ := i
  interval_cases iv
  · exact tab1_spec j
  · exact tab2_spec j
  · exact tab3_spec j
  · exact tab4_spec j
  · exact tab5_spec j
  · exact tab6_spec j
  · exact tab7_spec j
  · exact tab8_spec j
  · exact tab9_spec j
  · exact tab10_spec j
  · exact tab11_spec j
  · exact tab12_spec j
  · exact tab13_spec j
  · exact tab14_spec j
  · exact tab15_spec j
  · exact tab16_spec j
  · exact tab17_spec j
  · exact tab18_spec j
  · exact tab19_spec j
  · exact tab20_spec j

/-! ### Running scalar `foldCoeff13` -/

def foldCoeff13 (k : ℕ) : ℕ → ℤ
  | 0 => ((2 ^ 254 - 2 ^ 11 : ℕ) : ℤ) + 2 * (sliceNat k 0 11 : ℤ)
  | m + 1 =>
    foldCoeff13 k m +
      (if winSign k (winOff m) (winWid m) then (1 : ℤ) else -1) *
        (2 * (winMag k (winOff m) (winWid m) : ℤ) + 1) * (2 : ℤ) ^ (winOff m)

theorem foldCoeff13_eq (k : ℕ) (m : ℕ) (hm : m ≤ 20) :
    foldCoeff13 k m = ((2 ^ 254 - 2 ^ (winOff m) : ℕ) : ℤ) + 2 * ((k % 2 ^ (winOff m)) : ℤ) := by
  induction m with
  | zero => unfold foldCoeff13 winOff sliceNat; simp
  | succ m ih =>
    unfold foldCoeff13
    have hw_pos := winWid_pos m
    have hoff_eq := winOff_add_wid m
    have hle1 : 2 ^ (winOff m) ≤ 2 ^ 254 :=
      Nat.pow_le_pow_right (by decide) (by unfold winOff; split <;> omega)
    have hle2 : 2 ^ (winOff (m + 1)) ≤ 2 ^ 254 :=
      Nat.pow_le_pow_right (by decide) (by unfold winOff; split <;> omega)
    rw [ih (by omega), signedOdd_eq k (winOff m) (winWid m) hw_pos]
    have hsplit : k % 2 ^ (winOff (m + 1)) = k % 2 ^ (winOff m) + sliceNat k (winOff m) (winWid m) * 2 ^ (winOff m) := by
      unfold sliceNat
      have hpow : 2 ^ (winOff (m + 1)) = 2 ^ (winOff m) * 2 ^ (winWid m) := by rw [← pow_add, hoff_eq]
      rw [hpow, Nat.mod_mul, mul_comm (2 ^ (winOff m))]
    have hpow2 : (2 : ℤ) ^ (winOff (m + 1)) = (2 : ℤ) ^ (winWid m) * (2 : ℤ) ^ (winOff m) := by
      rw [← pow_add, _root_.add_comm (winWid m) (winOff m), hoff_eq, show m + 1 = 1 + m by omega]
    have hsub1 : ((2 ^ 254 - 2 ^ (winOff m) : ℕ) : ℤ) = (2 : ℤ) ^ 254 - (2 : ℤ) ^ (winOff m) := by
      rw [Nat.cast_sub hle1]; push_cast; rfl
    have hsub2 : ((2 ^ 254 - 2 ^ (winOff (m + 1)) : ℕ) : ℤ) = (2 : ℤ) ^ 254 - (2 : ℤ) ^ (winOff (m + 1)) := by
      rw [Nat.cast_sub hle2]; push_cast; rfl
    have hsplitZ : ((k % 2 ^ (winOff (m + 1)) : ℕ) : ℤ) = ((k % 2 ^ (winOff m) : ℕ) : ℤ) + (sliceNat k (winOff m) (winWid m) : ℤ) * (2 : ℤ) ^ (winOff m) := by
      exact_mod_cast hsplit
    push_cast at hsplitZ
    rw [hsub1, hsub2, hsplitZ, hpow2]; ring

theorem finalCoeff13_eq (k : ℕ) (hk : k < 2 ^ 254) : foldCoeff13 k 20 = 2 * (k : ℤ) := by
  rw [foldCoeff13_eq k 20 (le_refl 20)]
  have h17 : winOff 20 = 254 := by rfl
  rw [h17, Nat.sub_self, Nat.cast_zero, _root_.zero_add]; exact congrArg (2 * ·) (by exact_mod_cast Nat.mod_eq_of_lt hk)

private theorem direct_sign (k off w : Nat)
    (hwin : ∃ i, i < 20 ∧ off = winOff i ∧ w = winWid i) :
    (recode k).testBit (off + (w - 1)) = winSign k off w := by
  obtain ⟨i, hi, rfl, rfl⟩ := hwin
  exact recode_sign k i hi

private theorem direct_bit (k off w j : Nat)
    (hwin : ∃ i, i < 20 ∧ off = winOff i ∧ w = winWid i) (hj : j < w - 1) :
    (recode k).testBit (off + j) = xor (k.testBit (off + j)) (!(winSign k off w)) := by
  obtain ⟨i, hi, rfl, rfl⟩ := hwin
  exact recode_bit k i j hi hj

open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

def wideLookup (last : Bool) (bits : Vector Wire 254) (off w : Nat) (hw : w = 12 ∨ w = 15) (hoff : off + (w - 1) < 254)
    (tab : Fin 2048 → ℕ × ℕ) : Circuit Host (Paired.LiftX × Paired.LiftY × Last.Four) := do
  let s := bits[off + (w - 1)]
  let mBits ← directBits s (fun j => if h : off + j < 254 then bits[off + j] else constWire 0) 11
  let indC ← ind6 mBits[0] mBits[1] mBits[2] mBits[3] mBits[4] mBits[5]
  let indR ← split5 mBits[6] mBits[7] mBits[8] mBits[9] mBits[10]
  let grid : Fin 32 → Fin 64 → ℕ × ℕ := fun r c => tab ⟨r.val * 64 + c.val, by have := r.isLt; have := c.isLt; omega⟩
  packedPoint last s indC indR grid

instance wideLookupCost (last : Bool) (bits : Vector Wire 254) (off w : Nat) (hw : w = 12 ∨ w = 15) (hoff : off + (w - 1) < 254) (tab : Fin 2048 → ℕ × ℕ) :
    Cost.HasCost (wideLookup last bits off w hw hoff tab) ⟨if last then 192 else 142, if last then 192 else 142⟩ := by
  cases last <;> unfold wideLookup <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance wideLookupMeta (last : Bool) (bits : Vector Wire 254) (off w : Nat) (hw : w = 12 ∨ w = 15) (hoff : off + (w - 1) < 254) (tab : Fin 2048 → ℕ × ℕ) :
    Metadata.Facts (wideLookup last bits off w hw hoff tab) := by
  unfold wideLookup; infer_instance

private theorem wideLookup_checked (last : Bool) {aff : Prop} (bits : Vector Wire 254) (off w : Nat) (hw : w = 12 ∨ w = 15) (hoff : off + (w - 1) < 254)
    (tab : Fin 2048 → ℕ × ℕ) (hb : ∀ j : Fin 254, aff → Affine bits[j]) :
    Shape.Checked aff (wideLookup last bits off w hw hoff tab) (fun res => Limb4Affine res.1.1 ∧ H2Affine res.2.1.1 ∧ ∀ i, Affine (res.2.2 i)) := by
  unfold wideLookup
  apply Shape.Checked.bind (directBits_checked _ _ 11 (hb ⟨off + (w - 1), hoff⟩) fun j hj h => by
    have hj' : off + j < 254 := by omega
    simp only [dif_pos hj']; exact hb ⟨_, hj'⟩ h); intro mBits hm
  apply Shape.Checked.bind (ind6_checked _ _ _ _ _ _ (fun h => hm h ⟨0, by decide⟩) (fun h => hm h ⟨1, by decide⟩)
    (fun h => hm h ⟨2, by decide⟩) (fun h => hm h ⟨3, by decide⟩) (fun h => hm h ⟨4, by decide⟩) (fun h => hm h ⟨5, by decide⟩)); intro indC hC
  apply Shape.Checked.bind (split5_checked _ _ _ _ _ (fun h => hm h ⟨6, by decide⟩) (fun h => hm h ⟨7, by decide⟩)
    (fun h => hm h ⟨8, by decide⟩) (fun h => hm h ⟨9, by decide⟩) (fun h => hm h ⟨10, by decide⟩)); intro indR hR
  exact packedPoint_checked last _ indC indR _ (hb ⟨off + (w - 1), hoff⟩) hC hR

private theorem wideLookup_safe (last : Bool) {n : Nat} {bits : Vector Wire 254} (off w : Nat) (hw : w = 12 ∨ w = 15) (hoff : off + (w - 1) < 254)
    (tab : Fin 2048 → ℕ × ℕ) (hb : ∀ j : Fin 254, Access.Reads n bits[j]) :
    Access.Safe n (wideLookup last bits off w hw hoff tab) (fun k res => Paired.LiftXReads k res.1 ∧ Paired.LiftYReads k res.2.1 ∧ ∀ i, Access.Reads k (res.2.2 i)) := by
  unfold wideLookup
  apply Access.Safe.bind (directBits_safe _ _ 11 (hb ⟨off + (w - 1), hoff⟩) fun j hj => by
    have hj' : off + j < 254 := by omega
    simp only [dif_pos hj']; exact hb ⟨_, hj'⟩); intro k1 hk1 mBits hm
  apply Access.Safe.bind (ind6_safe (hm ⟨0, by decide⟩) (hm ⟨1, by decide⟩) (hm ⟨2, by decide⟩)
    (hm ⟨3, by decide⟩) (hm ⟨4, by decide⟩) (hm ⟨5, by decide⟩)); intro k2 hk2 indC hC
  apply Access.Safe.bind (split5_safe (Access.readsLater (hm ⟨6, by decide⟩) hk2)
    (Access.readsLater (hm ⟨7, by decide⟩) hk2) (Access.readsLater (hm ⟨8, by decide⟩) hk2)
    (Access.readsLater (hm ⟨9, by decide⟩) hk2) (Access.readsLater (hm ⟨10, by decide⟩) hk2)); intro k3 hk3 indR hR
  exact packedPoint_safe last _ (Access.readsLater (hb ⟨off + (w - 1), hoff⟩)
    (hk1.trans (hk2.trans hk3))) (fun c => Access.readsLater (hC c) hk3) hR

private theorem wideLookup_sound (last : Bool) (env : Environment Host) (bits : Vector Wire 254) (k off w : ℕ)
    (hw : w = 12 ∨ w = 15) (hoff : off + (w - 1) < 254) (tab : Fin 2048 → ℕ × ℕ)
    (htab : ∀ j : Fin 2048, (tab j).1 < q ∧ (tab j).2 < q ∧
      smul ((2 * j.val + 1) * 2 ^ off) G_half ≠ Specs.BabyJubJub.zero ∧
      edToMont (smul ((2 * j.val + 1) * 2 ^ off) G_half) = ⟨(tab j).1, (tab j).2⟩)
    (hwin : ∃ i, i < 20 ∧ off = winOff i ∧ w = winWid i)
    (hmag : winMag k off w < 2048)
    (hb : ∀ j : Fin 254, bits[j].eval env = if (recode k).testBit j.val then 1 else 0) :
    let Q := zsmulG ((if winSign k off w then (1 : ℤ) else -1) * (2 * (winMag k off w : ℤ) + 1) * (2 : ℤ) ^ off)
    let mag : Fin 2048 := ⟨winMag k off w, hmag⟩
    let vy : ℤ := if winSign k off w then ((tab mag).2 : ℤ) else -((tab mag).2 : ℤ)
    soundJudge env (wideLookup last bits off w hw hoff tab) (fun res =>
      Q ≠ Specs.BabyJubJub.zero ∧ |vy| < q ∧
      Paired.LiftXAt env res.1 (tab mag).1 ∧ ((tab mag).1 : Fq) = (edToMont Q).u ∧
      Paired.LiftYAt env res.2.1 vy ∧ (vy : Fq) = (edToMont Q).v ∧
      (last = true → Parts env res.2.2 88 (vy:Fq))) := by
  intro Q mag vy
  unfold wideLookup
  have hs : bits[off + (w - 1)].eval env = if winSign k off w then 1 else 0 := by
    rw [← direct_sign k off w hwin]; exact hb ⟨off + (w - 1), hoff⟩
  apply soundJudge.bind (directBits_sound env bits[off + (w - 1)] _ 11 (winSign k off w) (fun j => k.testBit (off + j)) hs
    fun j hj => by
      have hj' : off + j < 254 := by omega
      rw [dif_pos hj', ← direct_bit k off w j hwin (by omega)]; exact hb ⟨off + j, hj'⟩)
  intro mBits hm
  apply soundJudge.bind (ind6_sound env _ _ _ _ _ _ _ _ _ _ _ _
    (hm ⟨0, by decide⟩) (hm ⟨1, by decide⟩) (hm ⟨2, by decide⟩)
    (hm ⟨3, by decide⟩) (hm ⟨4, by decide⟩) (hm ⟨5, by decide⟩)); intro indC hC
  apply soundJudge.bind (split5_sound env _ _ _ _ _ _ _ _ _ _
    (hm ⟨6, by decide⟩) (hm ⟨7, by decide⟩) (hm ⟨8, by decide⟩) (hm ⟨9, by decide⟩) (hm ⟨10, by decide⟩)); intro indR hR
  set σ := winSign k off w
  set c0 := bits6Idx (xor (k.testBit (off + 0)) (!σ)) (xor (k.testBit (off + 1)) (!σ))
                     (xor (k.testBit (off + 2)) (!σ)) (xor (k.testBit (off + 3)) (!σ))
                     (xor (k.testBit (off + 4)) (!σ)) (xor (k.testBit (off + 5)) (!σ))
  set r0 := bits5Idx (xor (k.testBit (off + 6)) (!σ)) (xor (k.testBit (off + 7)) (!σ))
                     (xor (k.testBit (off + 8)) (!σ)) (xor (k.testBit (off + 9)) (!σ))
                     (xor (k.testBit (off + 10)) (!σ))
  have hgrid : tab ⟨r0.val * 64 + c0.val, by have := r0.isLt; have := c0.isLt; omega⟩ = tab mag := by
    congr 1; apply Fin.ext; exact wideIndex k off w hw hmag
  have ⟨hu_lt, hv_lt, hPne, hPM⟩ := htab mag
  apply soundJudge.weaken (packedPoint_sound env last bits[off + (w - 1)] indC indR
    (fun r c => tab ⟨r.val * 64 + c.val, by have := r.isLt; have := c.isLt; omega⟩)
    σ c0 r0 hC hR (hgrid ▸ hu_lt) (hgrid ▸ hv_lt) hs)
  intro pt hpt
  rw [hgrid] at hpt
  have hsp := signed_point_spec hPne hv_lt hPM σ
  have hQeq := win_zsmulG_eq k off w
  dsimp only [Q, vy, σ] at hsp hQeq ⊢
  rw [hQeq] at hsp
  exact ⟨hsp.1, hsp.2.1, hpt.1, hsp.2.2.1, hpt.2.1, hsp.2.2.2, hpt.2.2⟩

private theorem wideLookup_complete (last : Bool) (env : ProverEnvironment Host) (bits : Vector Wire 254) (k off w : ℕ)
    (hw : w = 12 ∨ w = 15) (hoff : off + (w - 1) < 254) (tab : Fin 2048 → ℕ × ℕ)
    (htab : ∀ j : Fin 2048, (tab j).1 < q ∧ (tab j).2 < q ∧
      smul ((2 * j.val + 1) * 2 ^ off) G_half ≠ Specs.BabyJubJub.zero ∧
      edToMont (smul ((2 * j.val + 1) * 2 ^ off) G_half) = ⟨(tab j).1, (tab j).2⟩)
    (hwin : ∃ i, i < 20 ∧ off = winOff i ∧ w = winWid i)
    (hmag : winMag k off w < 2048)
    (hb : ∀ j : Fin 254, bits[j].eval env.toEnvironment = if (recode k).testBit j.val then 1 else 0) :
    let Q := zsmulG ((if winSign k off w then (1 : ℤ) else -1) * (2 * (winMag k off w : ℤ) + 1) * (2 : ℤ) ^ off)
    let mag : Fin 2048 := ⟨winMag k off w, hmag⟩
    let vy : ℤ := if winSign k off w then ((tab mag).2 : ℤ) else -((tab mag).2 : ℤ)
    completeJudge env (wideLookup last bits off w hw hoff tab) (fun res =>
      Q ≠ Specs.BabyJubJub.zero ∧ |vy| < q ∧
      Paired.LiftXAt env.toEnvironment res.1 (tab mag).1 ∧ ((tab mag).1 : Fq) = (edToMont Q).u ∧
      Paired.LiftYAt env.toEnvironment res.2.1 vy ∧ (vy : Fq) = (edToMont Q).v ∧
      (last = true → Parts env.toEnvironment res.2.2 88 (vy:Fq))) := by
  intro Q mag vy
  unfold wideLookup
  have hs : bits[off + (w - 1)].eval env.toEnvironment = if winSign k off w then 1 else 0 := by
    rw [← direct_sign k off w hwin]; exact hb ⟨off + (w - 1), hoff⟩
  apply completeJudge.bind (directBits_complete env bits[off + (w - 1)] _ 11 (winSign k off w) (fun j => k.testBit (off + j)) hs
    fun j hj => by
      have hj' : off + j < 254 := by omega
      rw [dif_pos hj', ← direct_bit k off w j hwin (by omega)]; exact hb ⟨off + j, hj'⟩)
  intro mBits hm
  apply completeJudge.bind (ind6_complete env _ _ _ _ _ _ _ _ _ _ _ _
    (hm ⟨0, by decide⟩) (hm ⟨1, by decide⟩) (hm ⟨2, by decide⟩)
    (hm ⟨3, by decide⟩) (hm ⟨4, by decide⟩) (hm ⟨5, by decide⟩)); intro indC hC
  apply completeJudge.bind (split5_complete env _ _ _ _ _ _ _ _ _ _
    (hm ⟨6, by decide⟩) (hm ⟨7, by decide⟩) (hm ⟨8, by decide⟩) (hm ⟨9, by decide⟩) (hm ⟨10, by decide⟩)); intro indR hR
  set σ := winSign k off w
  set c0 := bits6Idx (xor (k.testBit (off + 0)) (!σ)) (xor (k.testBit (off + 1)) (!σ))
                     (xor (k.testBit (off + 2)) (!σ)) (xor (k.testBit (off + 3)) (!σ))
                     (xor (k.testBit (off + 4)) (!σ)) (xor (k.testBit (off + 5)) (!σ))
  set r0 := bits5Idx (xor (k.testBit (off + 6)) (!σ)) (xor (k.testBit (off + 7)) (!σ))
                     (xor (k.testBit (off + 8)) (!σ)) (xor (k.testBit (off + 9)) (!σ))
                     (xor (k.testBit (off + 10)) (!σ))
  have hgrid : tab ⟨r0.val * 64 + c0.val, by have := r0.isLt; have := c0.isLt; omega⟩ = tab mag := by
    congr 1; apply Fin.ext; exact wideIndex k off w hw hmag
  have ⟨hu_lt, hv_lt, hPne, hPM⟩ := htab mag
  apply completeJudge.weaken (packedPoint_complete env last bits[off + (w - 1)] indC indR
    (fun r c => tab ⟨r.val * 64 + c.val, by have := r.isLt; have := c.isLt; omega⟩)
    σ c0 r0 hC hR (hgrid ▸ hu_lt) (hgrid ▸ hv_lt) hs)
  intro pt hpt
  rw [hgrid] at hpt
  have hsp := signed_point_spec hPne hv_lt hPM σ
  have hQeq := win_zsmulG_eq k off w
  dsimp only [Q, vy, σ] at hsp hQeq ⊢
  rw [hQeq] at hsp
  exact ⟨hsp.1, hsp.2.1, hpt.1, hsp.2.2.1, hpt.2.1, hsp.2.2.2, hpt.2.2⟩

private theorem widthCases (i : Nat) : winWid i = 12 ∨ winWid i = 15 := by
  unfold winWid; split <;> simp

private theorem smallMag (k : Nat) (i : Fin 20) (hmag : winMag k 239 15 < 2048) :
    winMag k (winOff i.val) (winWid i.val) < 2048 := by
  by_cases h : i.val = 19
  · rw [h]; exact hmag
  · rw [show winWid i.val = 12 by simp [winWid, h]]
    exact winMag_lt k (winOff i.val) 12

def winCost (i : Nat) : Nat := if decide (i+1=20) then 192 else 142

def winILookup13 (bits : Vector Wire 254) (i : Fin 20) : Circuit Host (Paired.LiftX × Paired.LiftY × Last.Four) :=
  wideLookup (decide (i.val+1=20)) bits (winOff i.val) (winWid i.val) (widthCases _) (winOff_lt_254 i.val i.isLt) (winTab i)

instance winILookup13Cost (bits : Vector Wire 254) (i : Fin 20) :
    Cost.HasCost (winILookup13 bits i) ⟨winCost i.val, winCost i.val⟩ := by
  unfold winILookup13 winCost; infer_instance

instance winILookup13Meta (bits : Vector Wire 254) (i : Fin 20) :
    Metadata.Facts (winILookup13 bits i) := by
  unfold winILookup13; infer_instance

theorem winILookup13_checked {aff : Prop} (bits : Vector Wire 254) (i : Fin 20)
    (hb : ∀ j : Fin 254, aff → Affine bits[j]) :
    Shape.Checked aff (winILookup13 bits i) (fun res => Limb4Affine res.1.1 ∧ H2Affine res.2.1.1 ∧ ∀ i, Affine (res.2.2 i)) := by
  exact wideLookup_checked (decide (i.val+1=20)) bits _ _ (widthCases _) (winOff_lt_254 i.val i.isLt) (winTab i) hb

theorem winILookup13_safe {n : Nat} {bits : Vector Wire 254} (i : Fin 20)
    (hb : ∀ j : Fin 254, Access.Reads n bits[j]) :
    Access.Safe n (winILookup13 bits i) (fun k res => Paired.LiftXReads k res.1 ∧ Paired.LiftYReads k res.2.1 ∧ ∀ i, Access.Reads k (res.2.2 i)) := by
  exact wideLookup_safe (decide (i.val+1=20)) _ _ (widthCases _) (winOff_lt_254 i.val i.isLt) (winTab i) hb

theorem winILookup13_sound (env : Environment Host) (bits : Vector Wire 254) (k : ℕ) (i : Fin 20)
    (hmag : winMag k 239 15 < 2048)
    (hb : ∀ j : Fin 254, bits[j].eval env = if (recode k).testBit j.val then 1 else 0) :
    let off := winOff i.val
    let w := winWid i.val
    let Q := zsmulG ((if winSign k off w then (1 : ℤ) else -1) * (2 * (winMag k off w : ℤ) + 1) * (2 : ℤ) ^ off)
    let mag : Fin 2048 := ⟨winMag k off w, smallMag k i hmag⟩
    let vy : ℤ := if winSign k off w then ((winTab i mag).2 : ℤ) else -((winTab i mag).2 : ℤ)
    soundJudge env (winILookup13 bits i) (fun res =>
      Q ≠ Specs.BabyJubJub.zero ∧ |vy| < q ∧
      Paired.LiftXAt env res.1 (winTab i mag).1 ∧ ((winTab i mag).1 : Fq) = (edToMont Q).u ∧
      Paired.LiftYAt env res.2.1 vy ∧ (vy : Fq) = (edToMont Q).v ∧
      (decide (i.val+1=20) = true → Parts env res.2.2 88 (vy:Fq))) := by
  exact wideLookup_sound (decide (i.val+1=20)) env bits k _ _ (widthCases _) (winOff_lt_254 i.val i.isLt)
    (winTab i) (winTab_spec i) ⟨i.val, i.isLt, rfl, rfl⟩ (smallMag k i hmag) hb

theorem winILookup13_complete (env : ProverEnvironment Host) (bits : Vector Wire 254) (k : ℕ) (i : Fin 20)
    (hmag : winMag k 239 15 < 2048)
    (hb : ∀ j : Fin 254, bits[j].eval env.toEnvironment = if (recode k).testBit j.val then 1 else 0) :
    let off := winOff i.val
    let w := winWid i.val
    let Q := zsmulG ((if winSign k off w then (1 : ℤ) else -1) * (2 * (winMag k off w : ℤ) + 1) * (2 : ℤ) ^ off)
    let mag : Fin 2048 := ⟨winMag k off w, smallMag k i hmag⟩
    let vy : ℤ := if winSign k off w then ((winTab i mag).2 : ℤ) else -((winTab i mag).2 : ℤ)
    completeJudge env (winILookup13 bits i) (fun res =>
      Q ≠ Specs.BabyJubJub.zero ∧ |vy| < q ∧
      Paired.LiftXAt env.toEnvironment res.1 (winTab i mag).1 ∧ ((winTab i mag).1 : Fq) = (edToMont Q).u ∧
      Paired.LiftYAt env.toEnvironment res.2.1 vy ∧ (vy : Fq) = (edToMont Q).v ∧
      (decide (i.val+1=20) = true → Parts env.toEnvironment res.2.2 88 (vy:Fq))) := by
  exact wideLookup_complete (decide (i.val+1=20)) env bits k _ _ (widthCases _) (winOff_lt_254 i.val i.isLt)
    (winTab i) (winTab_spec i) ⟨i.val, i.isLt, rfl, rfl⟩ (smallMag k i hmag) hb

/-! ### Fold over windows 1..20 -/


def stepCBits (m : Nat) : Nat :=
  if m ≤ 1 then 70 else if m ≤ 5 then 71 else if m ≤ 13 then 72 else 73

private theorem stepCBits_lt_p (m : Nat) : 2 ^ stepCBits m < scalarPrime := by
  unfold stepCBits; split_ifs <;> decide

private theorem stepCBits_lo (m : Nat) : 1 ≤ stepCBits m := by
  unfold stepCBits; split_ifs <;> omega

private theorem stepCBits_hi (m : Nat) : stepCBits m ≤ 80 := by
  unfold stepCBits; split_ifs <;> omega

private theorem stepCBits_num0 (m : Nat) (hm : m ≤ 19) :
    (67 * 2 ^ 193 : ℤ) + 2 ^ 132 + (m : ℤ) * (67 * 2 ^ 193) + 2 ^ 132 + 67 * 2 ^ 193 < 2 ^ (132 + stepCBits m - 1) := by
  unfold stepCBits
  split_ifs with h0 h1 h2
  · interval_cases m <;> norm_num
  · have : (m : ℤ) ≤ 5 := by exact_mod_cast h1
    have hconst : (67 * 2 ^ 193 : ℤ) + 2 ^ 132 + 5 * (67 * 2 ^ 193) + 2 ^ 132 + 67 * 2 ^ 193 < 2 ^ (132 + 71 - 1) := by norm_num
    linarith
  · have : (m : ℤ) ≤ 13 := by exact_mod_cast h2
    have hconst : (67 * 2 ^ 193 : ℤ) + 2 ^ 132 + 13 * (67 * 2 ^ 193) + 2 ^ 132 + 67 * 2 ^ 193 < 2 ^ (132 + 72 - 1) := by norm_num
    linarith
  · have : (m : ℤ) ≤ 19 := by exact_mod_cast hm
    have hconst : (67 * 2 ^ 193 : ℤ) + 2 ^ 132 + 19 * (67 * 2 ^ 193) + 2 ^ 132 + 67 * 2 ^ 193 < 2 ^ (132 + 73 - 1) := by norm_num
    linarith

private theorem stepCBits_num1 (m : Nat) (hm : m ≤ 19) :
    (67 * 2 ^ 193 : ℤ) + 2 ^ 122 + (m : ℤ) * (67 * 2 ^ 193) + 2 ^ 122 + 67 * 2 ^ 193 + 2 ^ 127 + 2 ^ (stepCBits m - 1) < 2 ^ (132 + stepCBits m - 1) := by
  unfold stepCBits
  split_ifs with h0 h1 h2
  · interval_cases m <;> norm_num
  · have : (m : ℤ) ≤ 5 := by exact_mod_cast h1
    have hconst : (67 * 2 ^ 193 : ℤ) + 2 ^ 122 + 5 * (67 * 2 ^ 193) + 2 ^ 122 + 67 * 2 ^ 193 + 2 ^ 127 + 2 ^ (71 - 1) < 2 ^ (132 + 71 - 1) := by norm_num
    linarith
  · have : (m : ℤ) ≤ 13 := by exact_mod_cast h2
    have hconst : (67 * 2 ^ 193 : ℤ) + 2 ^ 122 + 13 * (67 * 2 ^ 193) + 2 ^ 122 + 67 * 2 ^ 193 + 2 ^ 127 + 2 ^ (72 - 1) < 2 ^ (132 + 72 - 1) := by norm_num
    linarith
  · have : (m : ℤ) ≤ 19 := by exact_mod_cast hm
    have hconst : (67 * 2 ^ 193 : ℤ) + 2 ^ 122 + 19 * (67 * 2 ^ 193) + 2 ^ 122 + 67 * 2 ^ 193 + 2 ^ 127 + 2 ^ (73 - 1) < 2 ^ (132 + 73 - 1) := by norm_num
    linarith

def foldWin1to20Alloc : Nat → Nat
  | 0 => 0
  | m + 1 => foldWin1to20Alloc m + winCost m + ((if decide (m % 2 = 0) then 311 else 558) + (if decide (m+1=20) then 88 else 0))

def foldWin1to20Constr : Nat → Nat
  | 0 => 0
  | m + 1 => foldWin1to20Constr m + winCost m + ((if decide (m % 2 = 0) then 311 else 561) + (if decide (m+1=20) then 88 else 0))

def foldWin1to20 (bits : Vector Wire 254) : (m : Nat) → m ≤ 20 → PairedAcc → Circuit Host PairedAcc
  | 0, _, acc => return acc
  | m + 1, hm, acc => do
    let acc1 ← foldWin1to20 bits m (by omega) acc
    let (xQ, yQ, yt) ← winILookup13 bits ⟨m, by omega⟩
    montStepB (stepCBits m) (stepCBits_lt_p m) (decide (m % 2 = 0)) (decide (m+1=20)) acc1 xQ yQ yt

instance foldWin1to20Cost (bits : Vector Wire 254) (m : Nat) (hm : m ≤ 20) (acc : PairedAcc) :
    Cost.HasCost (foldWin1to20 bits m hm acc) ⟨foldWin1to20Alloc m, foldWin1to20Constr m⟩ := by
  induction m with
  | zero => unfold foldWin1to20 foldWin1to20Alloc foldWin1to20Constr; infer_instance
  | succ m ih =>
    refine ⟨?_⟩
    unfold foldWin1to20
    have heq : (⟨foldWin1to20Alloc (m + 1), foldWin1to20Constr (m + 1)⟩ : Count) =
        ⟨foldWin1to20Alloc m, foldWin1to20Constr m⟩ + (⟨winCost m, winCost m⟩ + ⟨(if decide (m % 2 = 0) then 311 else 558) + (if decide (m+1=20) then 88 else 0), (if decide (m % 2 = 0) then 311 else 561) + (if decide (m+1=20) then 88 else 0)⟩) := by
      change Count.mk (foldWin1to20Alloc m + winCost m + ((if decide (m % 2 = 0) then 311 else 558) + (if decide (m+1=20) then 88 else 0)))
                      (foldWin1to20Constr m + winCost m + ((if decide (m % 2 = 0) then 311 else 561) + (if decide (m+1=20) then 88 else 0))) =
             Count.mk (foldWin1to20Alloc m + (winCost m + ((if decide (m % 2 = 0) then 311 else 558) + (if decide (m+1=20) then 88 else 0))))
                      (foldWin1to20Constr m + (winCost m + ((if decide (m % 2 = 0) then 311 else 561) + (if decide (m+1=20) then 88 else 0))))
      congr 1 <;> omega
    rw [heq]
    exact CostIs.bind (ih (by omega)).count fun _ =>
      CostIs.bind (winILookup13Cost bits ⟨m, by omega⟩).count fun _ =>
        (montStepBCost (stepCBits m) (stepCBits_lt_p m) _ _ _ _ _ _).count

instance foldWin1to20Meta (bits : Vector Wire 254) (m : Nat) (hm : m ≤ 20) (acc : PairedAcc) :
    Metadata.Facts (foldWin1to20 bits m hm acc) := by
  induction m with
  | zero => unfold foldWin1to20; infer_instance
  | succ m ih => unfold foldWin1to20; have := ih (by omega); infer_instance

theorem foldWin1to20_checked {aff : Prop} (bits : Vector Wire 254)
    (hb : ∀ j : Fin 254, aff → Affine bits[j])
    (m : Nat) (hm : m ≤ 20) (acc : PairedAcc) (hacc : aff → PairedAffine false acc) :
    Shape.Checked aff (foldWin1to20 bits m hm acc) (PairedAffine (decide (m=20))) := by
  induction m with
  | zero => unfold foldWin1to20; exact Shape.Checked.pure _ hacc
  | succ m ih =>
    unfold foldWin1to20
    apply Shape.Checked.bind (ih (by omega)); intro acc1 hacc1
    apply Shape.Checked.bind (winILookup13_checked bits ⟨m, by omega⟩ hb); intro pt hpt
    exact montStepB_checked (stepCBits m) (stepCBits_lt_p m) (decide (m % 2 = 0)) (decide (m+1=20)) acc1 pt.1 pt.2.1 pt.2.2 (fun h => (hacc1 h).loose) (fun h => (hpt h).1) (fun h => (hpt h).2.1) (fun h => (hpt h).2.2)

theorem foldWin1to20_safe {n : Nat} {bits : Vector Wire 254}
    (hb : ∀ j : Fin 254, Access.Reads n bits[j])
    (m : Nat) (hm : m ≤ 20) {acc : PairedAcc} (hacc : PairedReads n acc) :
    Access.Safe n (foldWin1to20 bits m hm acc) PairedReads := by
  induction m with
  | zero => unfold foldWin1to20; exact Access.Safe.pure _ fun _ h => PairedReads_later hacc h
  | succ m ih =>
    unfold foldWin1to20
    apply Access.Safe.bind (ih (by omega)); intro k1 hk1 acc1 hacc1
    apply Access.Safe.bind (winILookup13_safe ⟨m, by omega⟩ fun j => Access.readsLater (hb j) hk1)
    intro k2 hk2 pt hpt
    exact montStepB_safe (stepCBits m) (stepCBits_lt_p m) (decide (m % 2 = 0)) (decide (m+1=20)) (PairedReads_later hacc1 hk2) hpt.1 hpt.2.1 hpt.2.2

theorem foldWin1to20_sound (env : Environment Host) (bits : Vector Wire 254) (k : ℕ)
    (hmag : winMag k 239 15 < 2048)
    (hb : ∀ j : Fin 254, bits[j].eval env = if (recode k).testBit j.val then 1 else 0)
    (m : Nat) (hm : m ≤ 20) (acc : PairedAcc) (y0_nat : ℕ)
    (hacc : PairedAt env acc 0 (Specs.BabyJubJub.add (zsmulG (foldCoeff13 k 0)) P4) y0_nat) :
    soundJudge env (foldWin1to20 bits m hm acc) (fun accOut =>
      PairedAt env accOut m (Specs.BabyJubJub.add (zsmulG (foldCoeff13 k m)) P4) y0_nat) := by
  induction m with
  | zero =>
    unfold foldWin1to20
    exact soundJudge.pure _ hacc
  | succ m ih =>
    unfold foldWin1to20
    apply soundJudge.bind (ih (by omega)); intro acc1 hacc1
    apply soundJudge.bind (winILookup13_sound env bits k ⟨m, by omega⟩ hmag hb)
    intro pt ⟨hQne, hvy_abs, hxQ, hxQ_eq, hyQ, hyQ_eq,hyt⟩
    have hpt_eq : Specs.BabyJubJub.add (Specs.BabyJubJub.add (zsmulG (foldCoeff13 k m)) P4)
        (zsmulG ((if winSign k (winOff m) (winWid m) then (1 : ℤ) else -1) *
          (2 * (winMag k (winOff m) (winWid m) : ℤ) + 1) * (2 : ℤ) ^ (winOff m))) =
        Specs.BabyJubJub.add (zsmulG (foldCoeff13 k (m + 1))) P4 := by
      rw [add_coset_zsmulG]; rfl
    have hstep := montStepB_sound env (stepCBits m) (stepCBits_lt_p m) (stepCBits_lo m) (stepCBits_hi m) (decide (m % 2 = 0)) (decide (m+1=20)) acc1 pt.1 pt.2.1 pt.2.2 m (by omega) rfl rfl (stepCBits_num0 m (by omega)) (stepCBits_num1 m (by omega))
      (Specs.BabyJubJub.add (zsmulG (foldCoeff13 k m)) P4) _ y0_nat hacc1
      (zsmulG_inSubgroup _) hQne _ hxQ hxQ_eq _ hvy_abs hyQ hyQ_eq hyt
    exact soundJudge.weaken hstep fun accOut h => hpt_eq ▸ h

theorem foldWin1to20_complete (env : ProverEnvironment Host) (bits : Vector Wire 254) (k : ℕ)
    (hmag : winMag k 239 15 < 2048)
    (hb : ∀ j : Fin 254, bits[j].eval env.toEnvironment = if (recode k).testBit j.val then 1 else 0)
    (m : Nat) (hm : m ≤ 20) (acc : PairedAcc) (y0_nat : ℕ)
    (hacc : PairStrong env.toEnvironment acc 0 (Specs.BabyJubJub.add (zsmulG (foldCoeff13 k 0)) P4) y0_nat) :
    completeJudge env (foldWin1to20 bits m hm acc) (fun accOut =>
      PairStrong env.toEnvironment accOut m (Specs.BabyJubJub.add (zsmulG (foldCoeff13 k m)) P4) y0_nat) := by
  induction m with
  | zero =>
    unfold foldWin1to20
    exact completeJudge.pure _ hacc
  | succ m ih =>
    unfold foldWin1to20
    apply completeJudge.bind (ih (by omega)); intro acc1 hacc1
    apply completeJudge.bind (winILookup13_complete env bits k ⟨m, by omega⟩ hmag hb)
    intro pt ⟨hQne, hvy_abs, hxQ, hxQ_eq, hyQ, hyQ_eq,hyt⟩
    have hpt_eq : Specs.BabyJubJub.add (Specs.BabyJubJub.add (zsmulG (foldCoeff13 k m)) P4)
        (zsmulG ((if winSign k (winOff m) (winWid m) then (1 : ℤ) else -1) *
          (2 * (winMag k (winOff m) (winWid m) : ℤ) + 1) * (2 : ℤ) ^ (winOff m))) =
        Specs.BabyJubJub.add (zsmulG (foldCoeff13 k (m + 1))) P4 := by
      rw [add_coset_zsmulG]; rfl
    have hstep := montStepB_complete env (stepCBits m) (stepCBits_lt_p m) (stepCBits_lo m) (stepCBits_hi m) (decide (m % 2 = 0)) (decide (m+1=20)) acc1 pt.1 pt.2.1 pt.2.2 m (by omega) rfl rfl (stepCBits_num0 m (by omega)) (stepCBits_num1 m (by omega))
      (Specs.BabyJubJub.add (zsmulG (foldCoeff13 k m)) P4) _ y0_nat hacc1
      (zsmulG_inSubgroup _) hQne _ hxQ hxQ_eq _ hvy_abs hyQ hyQ_eq hyt
    exact completeJudge.weaken hstep fun accOut h => hpt_eq ▸ h

/-! ### Complete circuit `fixedBaseScalarMul` (`⟨13104, 13141⟩`) -/

def fixedBaseScalarMul (k : Wire) : Circuit Host (Wire × Wire) := do
  let bits ← centeredBits k
  let acc0 ← win0Init bits
  let acc20 ← foldWin1to20 bits 20 (le_refl 20) (toPair acc0)
  Crt4FinalizeOdd.montFinalize acc20.toWideAcc acc20.tube

instance fixedBaseScalarMulCost (k : Wire) :
    Cost.HasCost (fixedBaseScalarMul k) ⟨13104, 13141⟩ := by
  unfold fixedBaseScalarMul
  have h1 : (⟨275, 276⟩ : Count) + (⟨155, 155⟩ + (⟨foldWin1to20Alloc 20, foldWin1to20Constr 20⟩ + ⟨1006, 1012⟩)) = ⟨13104, 13141⟩ := by
    decide
  refine ⟨?_⟩
  rw [← h1]
  exact CostIs.bind (centeredBitsCost k).count fun _ =>
    CostIs.bind (win0InitCost _).count fun _ =>
      CostIs.bind (foldWin1to20Cost _ 20 (le_refl 20) _).count fun _ =>
        (Crt4FinalizeOdd.montFinalizeCost _ _).count

instance fixedBaseScalarMulMeta (k : Wire) :
    Metadata.Facts (fixedBaseScalarMul k) := by
  unfold fixedBaseScalarMul
  infer_instance

theorem fixedBaseScalarMul_checked {aff : Prop} (k : Wire) (hk : aff → Affine k) :
    Shape.Checked aff (fixedBaseScalarMul k) (fun R => Affine R.1 ∧ Affine R.2) := by
  unfold fixedBaseScalarMul
  apply Shape.Checked.bind (centeredBits_checked k hk); intro bits hbits
  apply Shape.Checked.bind (win0Init_checked bits fun i h => hbits h i); intro acc0 hacc0
  apply Shape.Checked.bind (foldWin1to20_checked bits (fun i h => hbits h i) 20 (le_refl 20) (toPair acc0) (fun h => toPair_affine (hacc0 h)))
  intro acc20 hacc20
  exact Crt4FinalizeOdd.montFinalize_checked acc20.toWideAcc acc20.tube (fun h => (hacc20 h).1.1.1) (fun h => (hacc20 h).2.2.2)

theorem fixedBaseScalarMulSafe {n : Nat} {k : Wire} (hk : Access.Reads n k) :
    Access.Safe n (fixedBaseScalarMul k) (fun m R => Access.Reads m R.1 ∧ Access.Reads m R.2) := by
  unfold fixedBaseScalarMul
  apply Access.Safe.bind (centeredBits_safe hk); intro k1 _ bits hbits
  apply Access.Safe.bind (win0Init_safe hbits); intro k2 hk2 acc0 hacc0
  apply Access.Safe.bind (foldWin1to20_safe (fun i => Access.readsLater (hbits i) hk2) 20 (le_refl 20) (toPair_reads hacc0))
  intro k3 _ acc20 hacc20
  exact Crt4FinalizeOdd.montFinalize_safe hacc20.1 hacc20.2.2.2

private theorem final_point_eq13 (k : ℕ) (hk : k < 2 ^ 254) :
    Specs.BabyJubJub.add (zsmulG (foldCoeff13 k 20)) P4 =
      Specs.BabyJubJub.add (smul k base8) P4 := by
  rw [finalCoeff13_eq k hk]
  congr 1
  unfold zsmulG
  have hnn : (0 : ℤ) ≤ 2 * (k : ℤ) := by omega
  simp only [hnn, ↓reduceIte]
  have hto : (2 * (k : ℤ)).toNat = 2 * k := by omega
  rw [hto, mul_comm, smul_mul G_half_onCurve,
      show smul 2 G_half = Specs.BabyJubJub.add G_half G_half by simp [smul, GroupLaw.zero_add], add_G_half_self]

theorem fixedBaseScalarMul_sound (env : Environment Host) (k : Wire)
    (hk : (k.eval env).val < 2^254) :
    soundJudge env (fixedBaseScalarMul k) (fun R =>
      (R.1.eval env).val = (Specs.BabyJubJub.mul (k.eval env).val base8).x.val ∧
      (R.2.eval env).val = (Specs.BabyJubJub.mul (k.eval env).val base8).y.val) := by
  unfold fixedBaseScalarMul
  apply soundJudge.bind (centeredBits_sound env k hk)
  intro bits ⟨kv, hklt, hsame, hmag, hbits⟩
  apply soundJudge.bind (win0Init_sound env bits (recode kv) hbits); intro acc0 hacc0
  have heq : foldCoeff (recode kv) 0 = foldCoeff kv 0 := by
    unfold foldCoeff sliceNat; simp only [pow_zero, Nat.div_one, recode_head]
  rw [heq] at hacc0
  apply soundJudge.bind (foldWin1to20_sound env bits kv hmag hbits 20 (le_refl 20) (toPair acc0) _ (toPair_at hacc0).1)
  intro acc20 ⟨X,Y,E,hx,hy,he,h0,hTube,hlegal⟩
  obtain ⟨_,hY,S20,S0_20,S1_20,hacc20⟩ := hlegal (h0 rfl)
  rw [hY] at hTube
  rw [final_point_eq13 kv hklt] at hacc20 hTube
  exact soundJudge.weaken (Crt4FinalizeOdd.montFinalize_sound_le env acc20.toWideAcc acc20.tube 20 (by omega) rfl (smul kv base8) (smul_base8_inSubgroup kv) _ S20 S0_20 S1_20 hacc20 (hTube rfl))
    fun out ⟨houtx, houty⟩ => by
      have hq_lt_p : q < scalarPrime := by decide
      have hmul : Specs.BabyJubJub.mul (k.eval env).val base8 = smul kv base8 :=
        (mul_eq_smul base8_onCurve hk).trans hsame
      rw [hmul, houtx, houty,
          ZMod.val_natCast_of_lt (lt_trans (smul kv base8).x.val_lt hq_lt_p),
          ZMod.val_natCast_of_lt (lt_trans (smul kv base8).y.val_lt hq_lt_p)]
      exact ⟨rfl, rfl⟩

theorem fixedBaseScalarMul_complete (env : ProverEnvironment Host) (k : Wire)
    (hk : (k.eval env.toEnvironment).val < 2 ^ scalarBits) :
    completeJudge env (fixedBaseScalarMul k) (fun _ => True) := by
  unfold fixedBaseScalarMul
  apply completeJudge.bind (centeredBits_complete env k hk)
  intro bits ⟨kv, hklt, hmag, hbits⟩
  apply completeJudge.bind (win0Init_complete env bits (recode kv) hbits); intro acc0 hacc0
  have heq : foldCoeff (recode kv) 0 = foldCoeff kv 0 := by
    unfold foldCoeff sliceNat; simp only [pow_zero, Nat.div_one, recode_head]
  rw [heq] at hacc0
  apply completeJudge.bind (foldWin1to20_complete env bits kv hmag hbits 20 (le_refl 20) (toPair acc0) _ (toPair_at hacc0).2)
  intro acc20 ⟨S20, S0_20, S1_20, hacc20, hS20_tight, _, _, hTube⟩
  rw [final_point_eq13 kv hklt] at hacc20 hTube
  exact Crt4FinalizeOdd.montFinalize_complete_le env acc20.toWideAcc acc20.tube 20 (by omega) rfl (smul kv base8) (smul_base8_inSubgroup kv) _ S20 S0_20 S1_20 hacc20
    (le_trans hS20_tight (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))) (by decide) (hTube rfl)

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13
