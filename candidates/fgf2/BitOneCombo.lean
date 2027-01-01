import Solution.BabyJubJubScalarMulFixedBaseGF2.BitOneProof
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.BitOne
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec

theorem zeroThird_append (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (rs ts : List (Word w))
    (h : zeroThird e hw rs) : zeroThird e hw (rs ++ ts) := by
  obtain ⟨a,b,c,rest,rfl,h⟩ := h
  exact ⟨a,b,c,rest ++ ts,rfl,h⟩

theorem combo_shape_sound (e : Environment K) {w c : ℕ} (hw : 1 ≤ w) (hg : Combo.good w c)
    (hb : (Joint.base w (Combo.high w c)).testBit 0 = false)
    (ha : (Joint.alt w (Combo.high w c)).testBit 0 = false) (a b k : Word (w+1)) :
    soundJudge e (Combo.comboRows c a b k) (zeroThird e hw) := by
  unfold Combo.comboRows
  refine soundJudge.bind (Combo.aux_sound e (by omega) c k) fun z hz => ?_
  rw [if_pos hg]
  exact soundJudge.bind (mixed_shape_sound e hw hg.1 hb ha _ a b) fun rs hr =>
    soundJudge.pure _ (zeroThird_append e hw rs _ hr.1)

theorem combo_shape_complete (e : ProverEnvironment K) {w c : ℕ} (hw : 1 ≤ w) (hg : Combo.good w c)
    (hb : (Joint.base w (Combo.high w c)).testBit 0 = false)
    (ha : (Joint.alt w (Combo.high w c)).testBit 0 = false) (a b k : Word (w+1)) :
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

theorem comboWith_sound (e : Environment K) {w c : ℕ} (hw : 1 ≤ w) (hg : Combo.good w c)
    (hb : (Joint.base w (Combo.high w c)).testBit 0 = false)
    (ha : (Joint.alt w (Combo.high w c)).testBit 0 = false) (h : Wire) (a b k : Word (w+1)) :
    soundJudge e (comboWith c h a b k) (fun rs => listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b +
      listWordSum e (nafFermRows c k) + Combo.comboBias w c + ((h.eval e).val : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hs := combo_shape_sound e hw hg hb ha a b k
  have hv := Combo.comboRows_sound e (by omega) c a b k
  have both : soundJudge e (Combo.comboRows c a b k) (fun rs => zeroThird e hw rs ∧
      listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b + listWordSum e (nafFermRows c k) + Combo.comboBias w c [ZMOD (modVal .ferm w : ℤ)]) :=
    fun n hn => ⟨⟨(hs n hn).1, (hv n hn).1⟩, (hs n hn).2⟩
  exact soundJudge.bind both fun rs hr => soundJudge.pure _ (by rw [put_zeroThird e hw h rs hr.1]; exact hr.2.add_right _)

theorem comboWith_complete (e : ProverEnvironment K) {w c : ℕ} (hw : 1 ≤ w) (hg : Combo.good w c)
    (hb : (Joint.base w (Combo.high w c)).testBit 0 = false)
    (ha : (Joint.alt w (Combo.high w c)).testBit 0 = false) (h : Wire) (a b k : Word (w+1)) :
    completeJudge e (comboWith c h a b k) (fun rs => listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b +
      listWordSum e.toEnvironment (nafFermRows c k) + Combo.comboBias w c + ((h.eval e.toEnvironment).val : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hs := combo_shape_complete e hw hg hb ha a b k
  have hv := Combo.comboRows_complete e (by omega) c a b k
  have both : completeJudge e (Combo.comboRows c a b k) (fun rs => zeroThird e.toEnvironment hw rs ∧
      listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b + listWordSum e.toEnvironment (nafFermRows c k) + Combo.comboBias w c [ZMOD (modVal .ferm w : ℤ)]) :=
    fun n hn => ⟨⟨(hs n hn).1, (hv n hn).1⟩, (hs n hn).2⟩
  exact completeJudge.bind both fun rs hr => completeJudge.pure _ (by rw [put_zeroThird e.toEnvironment hw h rs hr.1]; exact hr.2.add_right _)
end Solution.BabyJubJubScalarMulFixedBaseGF2.BitOne
