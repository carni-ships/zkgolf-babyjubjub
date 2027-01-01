import Solution.BabyJubJubScalarMulFixedBaseGF2.OneProductSound
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec

def tableGood (w D C : ℕ) : Prop :=
  reduced w D < 2^w ∧ reduced w (D+C) < 2^w ∧
  reduced w (D+8) < 2^w ∧ reduced w (D+C+8) < 2^w ∧
  (reduced w D).testBit 0 = false ∧ (reduced w (D+C)).testBit 0 = false ∧
  (reduced w (D+8)).testBit 0 = false ∧ (reduced w (D+C+8)).testBit 0 = false

instance (w D C : ℕ) : Decidable (tableGood w D C) := by
  unfold tableGood
  infer_instance

private theorem natCast_mod_modEq_int (a m : ℕ) :
    ((a % m : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD (m : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨((a / m : ℕ) : ℤ), ?_⟩
  have h : (m : ℤ) * ((a / m : ℕ) : ℤ) + ((a % m : ℕ) : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a m
  linarith

theorem replace_value (e : Environment K) {w D C : ℕ} (hw : 4 ≤ w)
    (hc : Joint.valid w C) (hg : tableGood w D C)
    (hb : (Joint.base w C).testBit 3 = false) (ha : (Joint.alt w C).testBit 3 = false)
    (v h t : Wire) (rs : List (Word w)) (shape : lookupShape C v rs)
    (ht : t.eval e = (selector hw rs).eval e * v.eval e) :
    listWordSum e (replace hw D C v h t rs) ≡
      listWordSum e rs + (D : ℤ) - Joint.base w C + ((h.eval e).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
  obtain ⟨a,b,u,tail,rfl⟩ := shape
  obtain ⟨v0,v1,v2,v3,b0,b1,b2,b3⟩ := hg
  have hu := old_lut_u e hw hb ha u v
  have hn := lut_value e (by omega) v0 v1 v2 v3 b0 b1 b2 b3 _ v h t (by simpa [selector] using ht)
  rw [hu] at hn
  have ho := Joint.exposedLutVal e hc u v
  rw [wordVal_bitScaleWord, Nat.mod_eq_of_lt hc.1] at ho
  simp only [replace, listWordSum]
  push_cast at hn ho ⊢
  have hv := ho.add_right ((wordVal e a : ℤ) + (wordVal e b : ℤ) + listWordSum e tail)
  rw [hn]
  have hm := natCast_mod_modEq_int (D + (v.eval e).val * C + (u.eval e).val * 8) (2^w+1)
  change ((reduced w (D + (v.eval e).val * C + (u.eval e).val * 8) : ℕ) : ℤ) ≡ _
    [ZMOD (modVal .ferm w : ℤ)] at hm
  have first :
      (reduced w (D + (v.eval e).val * C + (u.eval e).val * 8) : ℤ) +
          ((h.eval e).val : ℤ) + ((wordVal e a : ℤ) + wordVal e b + listWordSum e tail) ≡
      ((u.eval e).val : ℤ) * 8 + ((v.eval e).val : ℤ) * C + Joint.base w C +
          ((wordVal e a : ℤ) + wordVal e b + listWordSum e tail) +
          ((D : ℤ) - Joint.base w C + ((h.eval e).val : ℤ))
      [ZMOD (modVal .ferm w : ℤ)] := by
    convert hm.add_right (((h.eval e).val : ℤ) + (wordVal e a : ℤ) + wordVal e b + listWordSum e tail) using 1 <;> push_cast <;> ring
  have final := first.trans
    (hv.symm.add_right ((D : ℤ) - Joint.base w C + ((h.eval e).val : ℤ)))
  convert final using 1 <;> push_cast <;> ring

end Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec

def good (w D c : ℕ) : Prop :=
  4 ≤ w ∧ Combo.good w c ∧ tableGood w D (Combo.high w c) ∧
 (Joint.base w (Combo.high w c)).testBit 3 = false ∧
 (Joint.alt w (Combo.high w c)).testBit 3 = false

instance (w D c : ℕ) : Decidable (good w D c) := by
  unfold good
  infer_instance

theorem comboWith_sound (e : Environment K) {w D c : ℕ} (hg : good w D c)
    (h : Wire) (a b k : Word (w+1)) :
    soundJudge e (comboWith hg.1 D c h a b k) (fun rs => listWordSum e rs ≡
      (wordVal e a : ℤ) * wordVal e b + listWordSum e (nafFermRows c k) + Combo.comboBias w c +
      (D : ℤ) - Joint.base w (Combo.high w c) + ((h.eval e).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)]) := by
  obtain ⟨hw,hg,htable,hb,ha⟩ := hg
  have hs := combo_shape_sound e (w := w) (c := c) (by omega) hg a b k
  have hv := Combo.comboRows_sound e (by omega) c a b k
  have both : soundJudge e (Combo.comboRows c a b k) (fun rs => lookupShape (Combo.high w c) k[w] rs ∧
      listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b + listWordSum e (nafFermRows c k) + Combo.comboBias w c [ZMOD (modVal .ferm w : ℤ)]) :=
    fun n hn => ⟨⟨(hs n hn).1, (hv n hn).1⟩, (hs n hn).2⟩
  refine soundJudge.bind both fun rs hr => ?_
  refine soundJudge.bind (andGate_sound e (selector hw rs) k[w]) fun t ht => ?_
  apply soundJudge.pure
  have hr' := replace_value e hw hg.1 htable hb ha k[w] h t rs hr.1 ht
  exact hr'.trans (hr.2.add_right _ |>.add_right _ |>.add_right _)

theorem comboWith_complete (e : ProverEnvironment K) {w D c : ℕ} (hg : good w D c)
    (h : Wire) (a b k : Word (w+1)) :
    completeJudge e (comboWith hg.1 D c h a b k) (fun rs => listWordSum e.toEnvironment rs ≡
      (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b + listWordSum e.toEnvironment (nafFermRows c k) + Combo.comboBias w c +
      (D : ℤ) - Joint.base w (Combo.high w c) + ((h.eval e.toEnvironment).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)]) := by
  obtain ⟨hw,hg,htable,hb,ha⟩ := hg
  have hs := combo_shape_complete e (w := w) (c := c) (by omega) hg a b k
  have hv := Combo.comboRows_complete e (by omega) c a b k
  have both : completeJudge e (Combo.comboRows c a b k) (fun rs => lookupShape (Combo.high w c) k[w] rs ∧
      listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b + listWordSum e.toEnvironment (nafFermRows c k) + Combo.comboBias w c [ZMOD (modVal .ferm w : ℤ)]) :=
    fun n hn => ⟨⟨(hs n hn).1, (hv n hn).1⟩, (hs n hn).2⟩
  refine completeJudge.bind both fun rs hr => ?_
  refine completeJudge.bind (andGate_complete e (selector hw rs) k[w]) fun t ht => ?_
  apply completeJudge.pure
  have hr' := replace_value e.toEnvironment hw hg.1 htable hb ha k[w] h t rs hr.1 ht
  exact hr'.trans (hr.2.add_right _ |>.add_right _ |>.add_right _)
end Solution.BabyJubJubScalarMulFixedBaseGF2.OneProduct
