import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.OneProductRows


section

namespace Solution.BabyJubJubScalarMulGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec LowWordTarget

def lookupShape {w : ℕ} (C : ℕ) (v : Wire) (rs : List (Word w)) : Prop :=
  ∃ a b u tail, rs = a :: b :: Joint.exposedLut w C u v :: tail

theorem mixed_shape_sound (e : Environment K) {w C : ℕ} (hw : 1 ≤ w)
    (v : Wire) (a b : Word (w+1)) :
    soundJudge e (Joint.mixedRows C v a b) (lookupShape C v) := by
  unfold Joint.mixedRows
  refine soundJudge.bind (Joint.exposedNormalizeFSound e hw a) fun z _ => ?_
  refine soundJudge.bind (Joint.exposedNormalizeFSound e hw b) fun q _ => ?_
  apply soundJudge.pure
  obtain ⟨x,y,tail,ht⟩ := Joint.exposed_partial_exact v z q
  exact ⟨x,y,1+z.2+q.2,tail,ht⟩

theorem mixed_shape_complete (e : ProverEnvironment K) {w C : ℕ} (hw : 1 ≤ w)
    (v : Wire) (a b : Word (w+1)) :
    completeJudge e (Joint.mixedRows C v a b) (lookupShape C v) := by
  unfold Joint.mixedRows
  refine completeJudge.bind (Joint.exposedNormalizeFComplete e hw a) fun z _ => ?_
  refine completeJudge.bind (Joint.exposedNormalizeFComplete e hw b) fun q _ => ?_
  apply completeJudge.pure
  obtain ⟨x,y,tail,ht⟩ := Joint.exposed_partial_exact v z q
  exact ⟨x,y,1+z.2+q.2,tail,ht⟩

theorem combo_shape_sound (e : Environment K) {w c : ℕ} (hw : 1 ≤ w) (hg : Combo.good w c)
    (a b k : Word (w+1)) : soundJudge e (Combo.comboRows c a b k) (lookupShape (Combo.high w c) k[w]) := by
  unfold Combo.comboRows
  refine soundJudge.bind (Combo.aux_sound e hw c k) fun z _ => ?_
  rw [if_pos hg]
  refine soundJudge.bind (mixed_shape_sound e hw k[w] a b) fun rs hrs => ?_
  obtain ⟨x,y,u,tail,rfl⟩ := hrs
  exact soundJudge.pure _ ⟨x,y,u,tail ++ (Combo.coeffRows c k z).tail,rfl⟩

theorem combo_shape_complete (e : ProverEnvironment K) {w c : ℕ} (hw : 1 ≤ w) (hg : Combo.good w c)
    (a b k : Word (w+1)) : completeJudge e (Combo.comboRows c a b k) (lookupShape (Combo.high w c) k[w]) := by
  unfold Combo.comboRows
  refine completeJudge.bind (Combo.aux_complete e hw c k) fun z _ => ?_
  rw [if_pos hg]
  refine completeJudge.bind (mixed_shape_complete e hw k[w] a b) fun rs hrs => ?_
  obtain ⟨x,y,u,tail,rfl⟩ := hrs
  exact completeJudge.pure _ ⟨x,y,u,tail ++ (Combo.coeffRows c k z).tail,rfl⟩

end Solution.BabyJubJubScalarMulGF2.OneProduct

end

section

namespace Solution.BabyJubJubScalarMulGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec LowWordTarget

theorem replace_value (e : Environment K) {w D C : ℕ} (hw : 4 ≤ w)
    (hc : Joint.valid w C) (bound : D+C+8 < 2^w)
    (hb : (Joint.base w C).testBit 3 = false) (ha : (Joint.alt w C).testBit 3 = false)
    (b0 : D.testBit 1 = false) (b1 : (D+C).testBit 1 = false)
    (b2 : (D+8).testBit 1 = false) (b3 : (D+C+8).testBit 1 = false)
    (v h t : Wire) (rs : List (Word w)) (shape : lookupShape C v rs)
    (ht : t.eval e = (selector hw rs).eval e * v.eval e) :
    listWordSum e (replace hw D C v h t rs) ≡
      listWordSum e rs + (D : ℤ) - Joint.base w C + 2 * ((h.eval e).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
  obtain ⟨a,b,u,tail,rfl⟩ := shape
  have hu := old_lut_u e hw hb ha u v
  have hn := lut_value e (by omega) bound b0 b1 b2 b3 _ v h t (by simpa [selector] using ht)
  rw [hu] at hn
  have ho := Joint.exposedLutVal e hc u v
  rw [wordVal_bitScaleWord, Nat.mod_eq_of_lt hc.1] at ho
  simp only [replace, listWordSum]
  push_cast at hn ho ⊢
  have hv := ho.add_right ((wordVal e a : ℤ) + (wordVal e b : ℤ) + listWordSum e tail)
  rw [hn]
  convert hv.symm.add_right ((D : ℤ) - Joint.base w C + 2 * ((h.eval e).val : ℤ)) using 1 <;> push_cast <;> ring

end Solution.BabyJubJubScalarMulGF2.OneProduct

namespace Solution.BabyJubJubScalarMulGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec LowWordTarget

def good (w D c : ℕ) : Prop :=
  4 ≤ w ∧ Combo.good w c ∧ D + Combo.high w c + 8 < 2^w ∧
 (Joint.base w (Combo.high w c)).testBit 3 = false ∧
 (Joint.alt w (Combo.high w c)).testBit 3 = false ∧
 D.testBit 1 = false ∧ (D + Combo.high w c).testBit 1 = false ∧
 (D+8).testBit 1 = false ∧ (D + Combo.high w c + 8).testBit 1 = false

theorem comboWith_sound (e : Environment K) {w D c : ℕ} (hg : good w D c)
    (h : Wire) (a b k : Word (w+1)) :
    soundJudge e (comboWith hg.1 D c h a b k) (fun rs => listWordSum e rs ≡
      (wordVal e a : ℤ) * wordVal e b + listWordSum e (nafFermRows c k) + Combo.comboBias w c +
      (D : ℤ) - Joint.base w (Combo.high w c) + 2 * ((h.eval e).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)]) := by
  obtain ⟨hw,hg,hbound,hb,ha,b0,b1,b2,b3⟩ := hg
  have hs := combo_shape_sound e (w := w) (c := c) (by omega) hg a b k
  have hv := Combo.comboRows_sound e (by omega) c a b k
  have both : soundJudge e (Combo.comboRows c a b k) (fun rs => lookupShape (Combo.high w c) k[w] rs ∧
      listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b + listWordSum e (nafFermRows c k) + Combo.comboBias w c [ZMOD (modVal .ferm w : ℤ)]) :=
    fun n hn => ⟨⟨(hs n hn).1, (hv n hn).1⟩, (hs n hn).2⟩
  refine soundJudge.bind both fun rs hr => ?_
  refine soundJudge.bind (andGate_sound e (selector hw rs) k[w]) fun t ht => ?_
  apply soundJudge.pure
  have hr' := replace_value e hw hg.1 hbound hb ha b0 b1 b2 b3 k[w] h t rs hr.1 ht
  exact hr'.trans (hr.2.add_right _ |>.add_right _ |>.add_right _)

theorem comboWith_complete (e : ProverEnvironment K) {w D c : ℕ} (hg : good w D c)
    (h : Wire) (a b k : Word (w+1)) :
    completeJudge e (comboWith hg.1 D c h a b k) (fun rs => listWordSum e.toEnvironment rs ≡
      (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b + listWordSum e.toEnvironment (nafFermRows c k) + Combo.comboBias w c +
      (D : ℤ) - Joint.base w (Combo.high w c) + 2 * ((h.eval e.toEnvironment).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)]) := by
  obtain ⟨hw,hg,hbound,hb,ha,b0,b1,b2,b3⟩ := hg
  have hs := combo_shape_complete e (w := w) (c := c) (by omega) hg a b k
  have hv := Combo.comboRows_complete e (by omega) c a b k
  have both : completeJudge e (Combo.comboRows c a b k) (fun rs => lookupShape (Combo.high w c) k[w] rs ∧
      listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b + listWordSum e.toEnvironment (nafFermRows c k) + Combo.comboBias w c [ZMOD (modVal .ferm w : ℤ)]) :=
    fun n hn => ⟨⟨(hs n hn).1, (hv n hn).1⟩, (hs n hn).2⟩
  refine completeJudge.bind both fun rs hr => ?_
  refine completeJudge.bind (andGate_complete e (selector hw rs) k[w]) fun t ht => ?_
  apply completeJudge.pure
  have hr' := replace_value e.toEnvironment hw hg.1 hbound hb ha b0 b1 b2 b3 k[w] h t rs hr.1 ht
  exact hr'.trans (hr.2.add_right _ |>.add_right _ |>.add_right _)
end Solution.BabyJubJubScalarMulGF2.OneProduct

end
