import Solution.BabyJubJubScalarMulFixedBaseGF2.OneProductValue
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsNaf GF2RnsKara GF2RnsVec

def check {w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) : Circuit K Unit := do
  let qr ← comboWith hw D c h a b k
  assertZeroModRowsFermTop (by omega) (qr ++ rs) bits (Combo.comboBias w c + (bias + D - Joint.base w (Combo.high w c)))

theorem check_cost {w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) :
    CostIs (check hw D c h a b k rs bits bias) (⟨1,1⟩ + jointCheckCost w c rs.length bits.length (bias + D - Joint.base w (Combo.high w c))) := by
  have hc : CostIs (check hw D c h a b k rs bits bias)
      ((Combo.comboCost w c + ⟨1,1⟩) + assertZeroModRowsFermTopCost w (Combo.comboCount w c + rs.length) bits.length
        (Combo.comboBias w c + (bias + D - Joint.base w (Combo.high w c)))) := by
    unfold check
    refine costIs_bind_pred (comboWith_cost hw D c h a b k) (comboWith_len hw D c h a b k)
      fun qr hqr => costIs_eq (exposedFermTopCost (by omega) _ bits _) ?_
    rw [List.length_append, hqr]
  apply costIs_eq hc
  unfold jointCheckCost
  cases Combo.comboCost w c with | mk a b =>
  cases assertZeroModRowsFermTopCost w (Combo.comboCount w c + rs.length) bits.length (Combo.comboBias w c + (bias + ↑D - ↑(Joint.base w (Combo.high w c)))) with | mk x y =>
  change Count.mk (a+1+x) (b+1+y) = Count.mk (1+(a+x)) (1+(b+y))
  congr 1 <;> omega

theorem check_elab {w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) :
    ElabSpec (check hw D c h a b k rs bits bias) (1 + jointCheckElab w c rs.length bits.length) := by
  have hc : ElabSpec (check hw D c h a b k rs bits bias)
      ((Combo.comboElab w c + 1) + assertZeroModRowsFermTopElab w (Combo.comboCount w c + rs.length) bits.length) := by
    unfold check
    refine elabSpec_bind_pred (comboWith_elab hw D c h a b k) (comboWith_len hw D c h a b k)
      fun qr hqr => ElabSpec.eq (exposedFermTopElab (by omega) _ bits _) ?_
    rw [List.length_append, hqr]
  apply ElabSpec.eq hc
  simp only [jointCheckElab]
  omega

theorem check_checked {aff : Prop} {w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) (hh : aff → Affine h)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hk : aff → GF2Core.AffineW k)
    (hrs : aff → ∀ x ∈ rs, GF2Core.AffineW x) (hbits : aff → ∀ b ∈ bits, Affine b) :
    Checked aff (check hw D c h a b k rs bits bias) (fun _ => True) := by
  refine Checked.bind (comboWith_checked hw D c h a b k hh ha hb hk) fun qr hqr =>
    exposedFermTopChecked (by omega) _ bits _ (fun hs x hx => ?_) hbits
  rcases List.mem_append.mp hx with hx | hx
  · exact hqr hs x hx
  · exact hrs hs x hx

theorem check_safe {n w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) (hh : Reads n h)
    (ha : ReadsW n a) (hb : ReadsW n b) (hk : ReadsW n k) (hrs : ∀ x ∈ rs, ReadsW n x) (hbits : ∀ b ∈ bits, Reads n b) :
    Safe n (check hw D c h a b k rs bits bias) (fun _ _ => True) := by
  refine Safe.bind (comboWith_safe hw D c h a b k hh ha hb hk) fun m hm qr hqr =>
    exposedFermTopSafe (by omega) _ bits _ (fun x hx => ?_) (fun v hv => (hbits v hv).mono hm)
  rcases List.mem_append.mp hx with hx | hx
  · exact hqr x hx
  · exact (hrs x hx).mono hm

private theorem congr (e : Environment K) {w : ℕ} (D c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs qr : List (Word w)) (bits : List Wire) (bias va vb : ℤ)
    (ha : (wordVal e a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hqr : listWordSum e qr ≡ (wordVal e a : ℤ) * wordVal e b +
      listWordSum e (nafFermRows c k) + Combo.comboBias w c + D - Joint.base w (Combo.high w c) + ((h.eval e).val : ℤ) [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum e (qr ++ rs) + (wireListVal e bits : ℤ) - (Combo.comboBias w c + (bias + D - Joint.base w (Combo.high w c))) ≡
      va*vb + listWordSum e rs + listWordSum e (nafFermRows c k) + ((h.eval e).val : ℤ) + (wireListVal e bits : ℤ) - bias
      [ZMOD (modVal .ferm w : ℤ)] := by
  rw [listWordSum_append]
  have hx := hqr.trans ((((((ha.mul hb).add_right _).add_right _).add_right _).sub_right _).add_right _)
  convert hx.add_right (listWordSum e rs + (wireListVal e bits : ℤ) - (Combo.comboBias w c + bias + D - Joint.base w (Combo.high w c))) using 1 <;> ring

theorem check_sound (e : Environment K) {w D c : ℕ} (hg : good w D c)
    (h : Wire) (a b k : Word (w+1)) (rs : List (Word w)) (bits : List Wire) (bias va vb : ℤ)
    (ha : (wordVal e a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge e (check hg.1 D c h a b k rs bits bias) (fun _ => (modVal .ferm w : ℤ) ∣
      (va*vb + listWordSum e rs + listWordSum e (nafFermRows c k) + ((h.eval e).val : ℤ) + (wireListVal e bits : ℤ) - bias)) := by
  have hw := hg.1
  refine soundJudge.bind (comboWith_sound e hg h a b k) fun qr hqr =>
    soundJudge.weaken (exposedFermTopSound e (by omega) _ bits _) fun _ hd => ?_
  exact Int.modEq_zero_iff_dvd.mp ((congr e D c h a b k rs qr bits bias va vb ha hb hqr).symm.trans
    (Int.modEq_zero_iff_dvd.mpr hd))

theorem check_complete (e : ProverEnvironment K) {w D c : ℕ} (hg : good w D c)
    (h : Wire) (a b k : Word (w+1)) (rs : List (Word w)) (bits : List Wire) (bias va vb : ℤ)
    (ha : (wordVal e.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hd : (modVal .ferm w : ℤ) ∣ (va*vb + listWordSum e.toEnvironment rs +
      listWordSum e.toEnvironment (nafFermRows c k) + ((h.eval e.toEnvironment).val : ℤ) + (wireListVal e.toEnvironment bits : ℤ) - bias)) :
    completeJudge e (check hg.1 D c h a b k rs bits bias) (fun _ => True) := by
  have hw := hg.1
  refine completeJudge.bind (comboWith_complete e hg h a b k) fun qr hqr =>
    exposedFermTopComplete e (by omega) _ bits _ ?_
  exact Int.modEq_zero_iff_dvd.mp ((congr e.toEnvironment D c h a b k rs qr bits bias va vb ha hb hqr).trans
    (Int.modEq_zero_iff_dvd.mpr hd))
end Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct
