import Solution.BabyJubJubScalarMulFixedBaseGF2.BitOneCheck
import Solution.BabyJubJubScalarMulFixedBaseGF2.OneProductCheck
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.SlotCheck
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsNaf GF2RnsKara GF2RnsVec

def good (w c : ℕ) : Prop := Combo.good w c ∧
  (Joint.base w (Combo.high w c)).testBit 0 = false ∧
  (Joint.alt w (Combo.high w c)).testBit 0 = false
instance (w c : ℕ) : Decidable (good w c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def oneBase (w : ℕ) : ℕ := if w = 13 then 0 else 17944

def check {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) : Circuit K Unit :=
  match bits with
  | [] => jointCheck hw c a b k rs bits bias
  | h :: tail => if good w c then BitOne.check hw c h a b k rs tail bias
                  else if hg : OneProduct.good w (oneBase w) c then
                    OneProduct.check hg.1 (oneBase w) c h a b k rs tail bias
                  else jointCheck hw c a b k rs bits bias

def cost (w c n t : ℕ) (bias : ℤ) : Count :=
  if good w c ∧ 0 < t then jointCheckCost w c n (t-1) bias
  else if OneProduct.good w (oneBase w) c ∧ 0 < t then
    ⟨1,1⟩ + jointCheckCost w c n (t-1) (bias + oneBase w - Joint.base w (Combo.high w c))
  else jointCheckCost w c n t bias

def elabCount (w c n t : ℕ) : ℕ :=
  if good w c ∧ 0 < t then jointCheckElab w c n (t-1)
  else if OneProduct.good w (oneBase w) c ∧ 0 < t then 1 + jointCheckElab w c n (t-1)
  else jointCheckElab w c n t

theorem check_cost {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) :
    CostIs (check hw c a b k rs bits bias) (cost w c rs.length bits.length bias) := by
  cases bits with
  | nil => simpa [check, cost] using jointCheck_cost hw c a b k rs [] bias
  | cons h tail =>
    by_cases hg : good w c
    · simpa [check, cost, hg] using BitOne.check_cost hw c h a b k rs tail bias
    · by_cases hg2 : OneProduct.good w (oneBase w) c
      · simpa [check, cost, hg, hg2] using OneProduct.check_cost hg2.1 (oneBase w) c h a b k rs tail bias
      · simpa [check, cost, hg, hg2] using jointCheck_cost hw c a b k rs (h :: tail) bias

theorem check_elab {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) :
    ElabSpec (check hw c a b k rs bits bias) (elabCount w c rs.length bits.length) := by
  cases bits with
  | nil => simpa [check, elabCount] using jointCheck_elab hw c a b k rs [] bias
  | cons h tail =>
    by_cases hg : good w c
    · simpa [check, elabCount, hg] using BitOne.check_elab hw c h a b k rs tail bias
    · by_cases hg2 : OneProduct.good w (oneBase w) c
      · simpa [check, elabCount, hg, hg2] using OneProduct.check_elab hg2.1 (oneBase w) c h a b k rs tail bias
      · simpa [check, elabCount, hg, hg2] using jointCheck_elab hw c a b k rs (h :: tail) bias

theorem check_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hk : aff → GF2Core.AffineW k)
    (hrs : aff → ∀ x ∈ rs, GF2Core.AffineW x) (hbits : aff → ∀ b ∈ bits, Affine b) :
    Checked aff (check hw c a b k rs bits bias) (fun _ => True) := by
  cases bits with
  | nil => exact jointCheck_checked hw c a b k rs [] bias ha hb hk hrs hbits
  | cons h tail =>
    by_cases hg : good w c
    · simp only [check, if_pos hg]
      exact BitOne.check_checked hw c h a b k rs tail bias (fun hf => hbits hf h (by simp)) ha hb hk hrs
        (fun hf x hx => hbits hf x (by simp [hx]))
    · by_cases hg2 : OneProduct.good w (oneBase w) c
      · simp only [check, if_neg hg, dif_pos hg2]
        exact OneProduct.check_checked hg2.1 (oneBase w) c h a b k rs tail bias (fun hf => hbits hf h (by simp)) ha hb hk hrs
          (fun hf x hx => hbits hf x (by simp [hx]))
      · simpa [check, hg, hg2] using jointCheck_checked hw c a b k rs (h :: tail) bias ha hb hk hrs hbits

theorem check_safe {n w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ)
    (ha : ReadsW n a) (hb : ReadsW n b) (hk : ReadsW n k)
    (hrs : ∀ x ∈ rs, ReadsW n x) (hbits : ∀ b ∈ bits, Reads n b) :
    Safe n (check hw c a b k rs bits bias) (fun _ _ => True) := by
  cases bits with
  | nil => exact jointCheck_safe hw c a b k rs [] bias ha hb hk hrs hbits
  | cons h tail =>
    by_cases hg : good w c
    · simp only [check, if_pos hg]
      exact BitOne.check_safe hw c h a b k rs tail bias (hbits h (by simp)) ha hb hk hrs
        (fun x hx => hbits x (by simp [hx]))
    · by_cases hg2 : OneProduct.good w (oneBase w) c
      · simp only [check, if_neg hg, dif_pos hg2]
        exact OneProduct.check_safe hg2.1 (oneBase w) c h a b k rs tail bias (hbits h (by simp)) ha hb hk hrs
          (fun x hx => hbits x (by simp [hx]))
      · simpa [check, hg, hg2] using jointCheck_safe hw c a b k rs (h :: tail) bias ha hb hk hrs hbits

theorem check_sound (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias va vb : ℤ)
    (ha : (wordVal e a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge e (check hw c a b k rs bits bias) (fun _ => (modVal .ferm w : ℤ) ∣
      (va*vb + listWordSum e rs + listWordSum e (nafFermRows c k) + (wireListVal e bits : ℤ) - bias)) := by
  cases bits with
  | nil => exact jointCheck_sound e hw c a b k rs [] bias va vb ha hb
  | cons h tail =>
    by_cases hg : good w c
    · simp only [check, if_pos hg]
      have hs := BitOne.check_sound e hw hg.1 hg.2.1 hg.2.2 h a b k rs tail bias va vb ha hb
      simpa only [wireListVal, List.map_cons, List.sum_cons, Nat.cast_add, add_assoc] using hs
    · by_cases hg2 : OneProduct.good w (oneBase w) c
      · simp only [check, if_neg hg, dif_pos hg2]
        have hs := OneProduct.check_sound e hg2 h a b k rs tail bias va vb ha hb
        simpa only [wireListVal, List.map_cons, List.sum_cons, Nat.cast_add, add_assoc] using hs
      · simpa [check, hg, hg2] using jointCheck_sound e hw c a b k rs (h :: tail) bias va vb ha hb

theorem check_complete (e : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias va vb : ℤ)
    (ha : (wordVal e.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hd : (modVal .ferm w : ℤ) ∣ (va*vb + listWordSum e.toEnvironment rs +
      listWordSum e.toEnvironment (nafFermRows c k) + (wireListVal e.toEnvironment bits : ℤ) - bias)) :
    completeJudge e (check hw c a b k rs bits bias) (fun _ => True) := by
  cases bits with
  | nil => exact jointCheck_complete e hw c a b k rs [] bias va vb ha hb hd
  | cons h tail =>
    by_cases hg : good w c
    · simp only [check, if_pos hg]
      apply BitOne.check_complete e hw hg.1 hg.2.1 hg.2.2 h a b k rs tail bias va vb ha hb
      simpa only [wireListVal, List.map_cons, List.sum_cons, Nat.cast_add, add_assoc] using hd
    · by_cases hg2 : OneProduct.good w (oneBase w) c
      · simp only [check, if_neg hg, dif_pos hg2]
        apply OneProduct.check_complete e hg2 h a b k rs tail bias va vb ha hb
        simpa only [wireListVal, List.map_cons, List.sum_cons, Nat.cast_add, add_assoc] using hd
      · simpa [check, hg, hg2] using jointCheck_complete e hw c a b k rs (h :: tail) bias va vb ha hb hd
end Solution.BabyJubJubScalarMulFixedBaseGF2.SlotCheck
