import Solution.BabyJubJubScalarMulGF2.BitOneProof
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD


section


namespace Solution.BabyJubJubScalarMulGF2.BitOne
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec

theorem zeroThird_append (e : Environment K) {w : ℕ} (hw : 2 ≤ w) (rs ts : List (Word w))
    (h : zeroThird e hw rs) : zeroThird e hw (rs ++ ts) := by
  obtain ⟨a,b,c,rest,rfl,h⟩ := h
  exact ⟨a,b,c,rest ++ ts,rfl,h⟩

theorem combo_shape_sound (e : Environment K) {w c : ℕ} (hw : 2 ≤ w) (hg : Combo.good w c)
    (hb : (Joint.base w (Combo.high w c)).testBit 1 = false)
    (ha : (Joint.alt w (Combo.high w c)).testBit 1 = false) (a b k : Word (w+1)) :
    soundJudge e (Combo.comboRows c a b k) (zeroThird e hw) := by
  unfold Combo.comboRows
  refine soundJudge.bind (Combo.aux_sound e (by omega) c k) fun z hz => ?_
  rw [if_pos hg]
  exact soundJudge.bind (mixed_shape_sound e hw hg.1 hb ha _ a b) fun rs hr =>
    soundJudge.pure _ (zeroThird_append e hw rs _ hr.1)

theorem combo_shape_complete (e : ProverEnvironment K) {w c : ℕ} (hw : 2 ≤ w) (hg : Combo.good w c)
    (hb : (Joint.base w (Combo.high w c)).testBit 1 = false)
    (ha : (Joint.alt w (Combo.high w c)).testBit 1 = false) (a b k : Word (w+1)) :
    completeJudge e (Combo.comboRows c a b k) (zeroThird e.toEnvironment hw) := by
  unfold Combo.comboRows
  refine completeJudge.bind (Combo.aux_complete e (by omega) c k) fun z hz => ?_
  rw [if_pos hg]
  exact completeJudge.bind (mixed_shape_complete e hw hg.1 hb ha _ a b) fun rs hr =>
    completeJudge.pure _ (zeroThird_append e.toEnvironment hw rs _ hr.1)

def comboWith {w : ℕ} (c : ℕ) (h : Wire) (a b k : Word (w+1)) : Circuit K (List (Word w)) := do
  let rs ← Combo.comboRows c a b k
  return put h rs

theorem comboWith_len {w : ℕ} (c : ℕ) (h : Wire) (a b k : Word (w+1)) (n : ℕ) :
    ((comboWith c h a b k).output n).length = Combo.comboCount w c := by
  simp only [comboWith, Circuit.bind_output_eq, Circuit.pure_output_eq, put_length, Combo.comboRows_output_len]

theorem comboWith_cost {w : ℕ} (c : ℕ) (h : Wire) (a b k : Word (w+1)) :
    CostIs (comboWith c h a b k) (Combo.comboCost w c) := by
  have hc : CostIs (comboWith c h a b k) (Combo.comboCost w c + Count.zero) :=
    CostIs.bind (Combo.comboRows_cost c a b k) fun _ => CostIs.pure _
  exact costIs_eq hc (by cases hcost : Combo.comboCost w c; rfl)

theorem comboWith_elab {w : ℕ} (c : ℕ) (h : Wire) (a b k : Word (w+1)) :
    ElabSpec (comboWith c h a b k) (Combo.comboElab w c) := by
  have hc : ElabSpec (comboWith c h a b k) (Combo.comboElab w c + 0) :=
    ElabSpec.bind (Combo.comboRows_elab c a b k) fun _ => ElabSpec.pure _
  simpa using hc

theorem comboWith_checked {aff : Prop} {w : ℕ} (c : ℕ) (h : Wire) (a b k : Word (w+1))
    (hh : aff → Affine h) (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hk : aff → GF2Core.AffineW k) :
    Checked aff (comboWith c h a b k) (fun rs => ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (Combo.comboRows_checked c a b k ha hb hk) fun rs hr =>
  Checked.pure _ fun hs => put_affine (hh hs) rs (hr hs)

theorem comboWith_safe {w n : ℕ} (c : ℕ) (h : Wire) (a b k : Word (w+1)) (hh : Reads n h)
    (ha : ReadsW n a) (hb : ReadsW n b) (hk : ReadsW n k) :
    Safe n (comboWith c h a b k) (fun m rs => ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (Combo.comboRows_safe c a b k ha hb hk) fun m hm rs hr =>
  Safe.pure _ fun j hj => put_reads (hh.mono (hm.trans hj)) rs (fun x hx => (hr x hx).mono hj)

theorem comboWith_sound (e : Environment K) {w c : ℕ} (hw : 2 ≤ w) (hg : Combo.good w c)
    (hb : (Joint.base w (Combo.high w c)).testBit 1 = false)
    (ha : (Joint.alt w (Combo.high w c)).testBit 1 = false) (h : Wire) (a b k : Word (w+1)) :
    soundJudge e (comboWith c h a b k) (fun rs => listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b +
      listWordSum e (nafFermRows c k) + Combo.comboBias w c + 2 * ((h.eval e).val : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hs := combo_shape_sound e hw hg hb ha a b k
  have hv := Combo.comboRows_sound e (by omega) c a b k
  have both : soundJudge e (Combo.comboRows c a b k) (fun rs => zeroThird e hw rs ∧
      listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b + listWordSum e (nafFermRows c k) + Combo.comboBias w c [ZMOD (modVal .ferm w : ℤ)]) :=
    fun n hn => ⟨⟨(hs n hn).1, (hv n hn).1⟩, (hs n hn).2⟩
  exact soundJudge.bind both fun rs hr => soundJudge.pure _ (by rw [put_zeroThird e hw h rs hr.1]; exact hr.2.add_right _)

theorem comboWith_complete (e : ProverEnvironment K) {w c : ℕ} (hw : 2 ≤ w) (hg : Combo.good w c)
    (hb : (Joint.base w (Combo.high w c)).testBit 1 = false)
    (ha : (Joint.alt w (Combo.high w c)).testBit 1 = false) (h : Wire) (a b k : Word (w+1)) :
    completeJudge e (comboWith c h a b k) (fun rs => listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b +
      listWordSum e.toEnvironment (nafFermRows c k) + Combo.comboBias w c + 2 * ((h.eval e.toEnvironment).val : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hs := combo_shape_complete e hw hg hb ha a b k
  have hv := Combo.comboRows_complete e (by omega) c a b k
  have both : completeJudge e (Combo.comboRows c a b k) (fun rs => zeroThird e.toEnvironment hw rs ∧
      listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b + listWordSum e.toEnvironment (nafFermRows c k) + Combo.comboBias w c [ZMOD (modVal .ferm w : ℤ)]) :=
    fun n hn => ⟨⟨(hs n hn).1, (hv n hn).1⟩, (hs n hn).2⟩
  exact completeJudge.bind both fun rs hr => completeJudge.pure _ (by rw [put_zeroThird e.toEnvironment hw h rs hr.1]; exact hr.2.add_right _)
end Solution.BabyJubJubScalarMulGF2.BitOne

end

section

namespace Solution.BabyJubJubScalarMulGF2.BitOne
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsNaf GF2RnsKara GF2RnsVec

def check {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bias : ℤ) : Circuit K Unit := do
  let qr ← comboWith c h a b k
  assertZeroModRows .ferm hw (qr ++ rs) (Combo.comboBias w c + bias)

theorem check_cost {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bias : ℤ) :
    CostIs (check hw c h a b k rs bias) (jointCheckCost w c rs.length 0 bias) := by
  unfold check jointCheckCost
  refine costIs_bind_pred (comboWith_cost c h a b k) (comboWith_len c h a b k)
    fun qr hqr => costIs_eq (assertZeroModRows_cost .ferm hw _ _) ?_
  rw [List.length_append, hqr]
  rfl

theorem check_elab {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bias : ℤ) :
    ElabSpec (check hw c h a b k rs bias) (jointCheckElab w c rs.length 0) := by
  unfold check jointCheckElab
  refine elabSpec_bind_pred (comboWith_elab c h a b k) (comboWith_len c h a b k)
    fun qr hqr => ElabSpec.eq (assertZeroModRows_elab .ferm hw _ _) ?_
  rw [List.length_append, hqr]
  rfl

theorem check_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bias : ℤ) (hh : aff → Affine h)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hk : aff → GF2Core.AffineW k)
    (hrs : aff → ∀ x ∈ rs, GF2Core.AffineW x) :
    Checked aff (check hw c h a b k rs bias) (fun _ => True) := by
  refine Checked.bind (comboWith_checked c h a b k hh ha hb hk) fun qr hqr =>
    assertZeroModRows_checked .ferm hw _ _ (fun hs x hx => ?_)
  rcases List.mem_append.mp hx with hx | hx
  · exact hqr hs x hx
  · exact hrs hs x hx

theorem check_safe {n w : ℕ} (hw : 1 ≤ w) (c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs : List (Word w)) (bias : ℤ) (hh : Reads n h)
    (ha : ReadsW n a) (hb : ReadsW n b) (hk : ReadsW n k) (hrs : ∀ x ∈ rs, ReadsW n x) :
    Safe n (check hw c h a b k rs bias) (fun _ _ => True) := by
  refine Safe.bind (comboWith_safe c h a b k hh ha hb hk) fun m hm qr hqr =>
    assertZeroModRows_safe .ferm hw _ _ (fun x hx => ?_)
  rcases List.mem_append.mp hx with hx | hx
  · exact hqr x hx
  · exact (hrs x hx).mono hm

private theorem congr (e : Environment K) {w : ℕ} (c : ℕ) (h : Wire) (a b k : Word (w+1))
    (rs qr : List (Word w)) (bias va vb : ℤ)
    (ha : (wordVal e a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hqr : listWordSum e qr ≡ (wordVal e a : ℤ) * wordVal e b +
      listWordSum e (nafFermRows c k) + Combo.comboBias w c + 2 * ((h.eval e).val : ℤ) [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum e (qr ++ rs) - (Combo.comboBias w c + bias) ≡
      va*vb + listWordSum e rs + listWordSum e (nafFermRows c k) + 2 * ((h.eval e).val : ℤ) - bias
      [ZMOD (modVal .ferm w : ℤ)] := by
  rw [listWordSum_append]
  have hx := hqr.trans ((((ha.mul hb).add_right _).add_right _).add_right _)
  convert hx.add_right (listWordSum e rs - (Combo.comboBias w c + bias)) using 1 <;> ring

theorem check_sound (e : Environment K) {w c : ℕ} (hw : 2 ≤ w) (hg : Combo.good w c)
    (hz1 : (Joint.base w (Combo.high w c)).testBit 1 = false)
    (hz2 : (Joint.alt w (Combo.high w c)).testBit 1 = false)
    (h : Wire) (a b k : Word (w+1)) (rs : List (Word w)) (bias va vb : ℤ)
    (ha : (wordVal e a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge e (check (by omega) c h a b k rs bias) (fun _ => (modVal .ferm w : ℤ) ∣
      (va*vb + listWordSum e rs + listWordSum e (nafFermRows c k) + 2 * ((h.eval e).val : ℤ) - bias)) := by
  refine soundJudge.bind (comboWith_sound e hw hg hz1 hz2 h a b k) fun qr hqr =>
    soundJudge.weaken (assertZeroModRows_sound .ferm e (by omega) _ _) fun _ hd => ?_
  exact Int.modEq_zero_iff_dvd.mp ((congr e c h a b k rs qr bias va vb ha hb hqr).symm.trans
    (Int.modEq_zero_iff_dvd.mpr hd))

theorem check_complete (e : ProverEnvironment K) {w c : ℕ} (hw : 2 ≤ w) (hg : Combo.good w c)
    (hz1 : (Joint.base w (Combo.high w c)).testBit 1 = false)
    (hz2 : (Joint.alt w (Combo.high w c)).testBit 1 = false)
    (h : Wire) (a b k : Word (w+1)) (rs : List (Word w)) (bias va vb : ℤ)
    (ha : (wordVal e.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hd : (modVal .ferm w : ℤ) ∣ (va*vb + listWordSum e.toEnvironment rs +
      listWordSum e.toEnvironment (nafFermRows c k) + 2 * ((h.eval e.toEnvironment).val : ℤ) - bias)) :
    completeJudge e (check (by omega) c h a b k rs bias) (fun _ => True) := by
  refine completeJudge.bind (comboWith_complete e hw hg hz1 hz2 h a b k) fun qr hqr =>
    assertZeroModRows_complete .ferm e (by omega) _ _ ?_
  exact Int.modEq_zero_iff_dvd.mp ((congr e.toEnvironment c h a b k rs qr bias va vb ha hb hqr).trans
    (Int.modEq_zero_iff_dvd.mpr hd))
end Solution.BabyJubJubScalarMulGF2.BitOne

end
