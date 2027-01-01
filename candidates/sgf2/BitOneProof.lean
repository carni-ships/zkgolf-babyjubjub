import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsKara
import Solution.BabyJubJubScalarMulGF2.LowWordTarget
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
namespace Solution.BabyJubJubScalarMulGF2.BitOne
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsKara LowWordTarget

def put {w : ℕ} (h : Wire) : List (Word w) → List (Word w)
  | a :: b :: c :: rest => a :: b :: setBit c 1 h :: rest
  | rs => rs

theorem lut_zero (e : Environment K) {w C : ℕ} (hw : 2 ≤ w)
    (hb : (Joint.base w C).testBit 1 = false)
    (ha : (Joint.alt w C).testBit 1 = false) (u v : Wire) :
    ((Joint.exposedLut w C u v)[1]'(by omega)).eval e = 0 := by
  exact Joint.exposed_lut_zero e hw hb ha u v

theorem put_val (e : Environment K) {w : ℕ} (hw : 2 ≤ w)
    (h : Wire) (a b c : Word w) (rest : List (Word w))
    (hz : (c[1]'(by omega)).eval e = 0) :
    listWordSum e (put h (a :: b :: c :: rest)) =
      listWordSum e (a :: b :: c :: rest) + 2 * ((h.eval e).val : ℤ) := by
  have ht := wordVal_setBit e (w := w) (j := 1) (by omega) c h
  rw [hz] at ht
  simp only [show (0 : K).val = 0 by decide, Nat.zero_mul, Nat.add_zero, pow_one] at ht
  simp only [put, listWordSum]
  zify at ht
  push_cast at ht
  omega
theorem put_length {w : ℕ} (h : Wire) (rs : List (Word w)) :
    (put h rs).length = rs.length := by
  cases rs with
  | nil => rfl
  | cons a rs => cases rs with
    | nil => rfl
    | cons b rs => cases rs with
      | nil => rfl
      | cons c rs => rfl

theorem put_affine {w : ℕ} {h : Wire} (hh : Affine h) (rs : List (Word w))
    (hrs : ∀ x ∈ rs, GF2Core.AffineW x) : ∀ x ∈ put h rs, GF2Core.AffineW x := by
  cases rs with
  | nil => simpa [put] using hrs
  | cons a rs => cases rs with
    | nil => simpa [put] using hrs
    | cons b rs => cases rs with
      | nil => simpa [put] using hrs
      | cons c rs =>
        intro x hx
        simp only [put, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact hrs x (by simp)
        · exact hrs x (by simp)
        · exact affine_setBit (hrs c (by simp)) hh
        · exact hrs x (by simp [hx])

theorem put_reads {n w : ℕ} {h : Wire} (hh : Reads n h) (rs : List (Word w))
    (hrs : ∀ x ∈ rs, ReadsW n x) : ∀ x ∈ put h rs, ReadsW n x := by
  cases rs with
  | nil => simpa [put] using hrs
  | cons a rs => cases rs with
    | nil => simpa [put] using hrs
    | cons b rs => cases rs with
      | nil => simpa [put] using hrs
      | cons c rs =>
        intro x hx
        simp only [put, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact hrs x (by simp)
        · exact hrs x (by simp)
        · exact reads_setBit (hrs c (by simp)) hh
        · exact hrs x (by simp [hx])

def zeroThird (e : Environment K) {w : ℕ} (hw : 2 ≤ w) (rs : List (Word w)) : Prop :=
  ∃ a b c tail, rs = a :: b :: c :: tail ∧ (c[1]'(by omega)).eval e = 0

theorem mixed_shape_sound (e : Environment K) {w C : ℕ} (hw : 2 ≤ w)
    (hc : Joint.valid w C) (hb : (Joint.base w C).testBit 1 = false)
    (ha : (Joint.alt w C).testBit 1 = false) (v : Wire) (a b : Word (w+1)) :
    soundJudge e (Joint.mixedRows C v a b) (fun rs => zeroThird e hw rs ∧
      listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b + signedMulFermBias w +
        wordVal e (bitScaleWord w v C) + Joint.adjust w C [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold Joint.mixedRows
  refine soundJudge.bind (Joint.exposedNormalizeFSound e (by omega) a) fun z hz => ?_
  refine soundJudge.bind (Joint.exposedNormalizeFSound e (by omega) b) fun q hq => ?_
  apply soundJudge.pure
  exact ⟨Joint.exposed_partial_shape e hw hb ha v z q,
    (Joint.exposedPartialVal e (by omega) hc v z q).trans
      (((((hz.mul hq).add_right _).add_right _).add_right _).symm)⟩

theorem mixed_shape_complete (e : ProverEnvironment K) {w C : ℕ} (hw : 2 ≤ w)
    (hc : Joint.valid w C) (hb : (Joint.base w C).testBit 1 = false)
    (ha : (Joint.alt w C).testBit 1 = false) (v : Wire) (a b : Word (w+1)) :
    completeJudge e (Joint.mixedRows C v a b) (fun rs => zeroThird e.toEnvironment hw rs ∧
      listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b + signedMulFermBias w +
        wordVal e.toEnvironment (bitScaleWord w v C) + Joint.adjust w C [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold Joint.mixedRows
  refine completeJudge.bind (Joint.exposedNormalizeFComplete e (by omega) a) fun z hz => ?_
  refine completeJudge.bind (Joint.exposedNormalizeFComplete e (by omega) b) fun q hq => ?_
  apply completeJudge.pure
  exact ⟨Joint.exposed_partial_shape e.toEnvironment hw hb ha v z q,
    (Joint.exposedPartialVal e.toEnvironment (by omega) hc v z q).trans
      (((((hz.mul hq).add_right _).add_right _).add_right _).symm)⟩

def mixedWith {w : ℕ} (C : ℕ) (v h : Wire) (a b : Word (w+1)) : Circuit K (List (Word w)) := do
  let rs ← Joint.mixedRows C v a b
  return put h rs

theorem mixedWith_len {w : ℕ} (C : ℕ) (v h : Wire) (a b : Word (w+1)) (n : ℕ) :
    ((mixedWith C v h a b).output n).length = signedMulFermRowCount w := by
  simp only [mixedWith, Circuit.bind_output_eq, Circuit.pure_output_eq, put_length, Joint.mixedRows_output_len]

theorem mixedWith_cost {w : ℕ} (C : ℕ) (v h : Wire) (a b : Word (w+1)) :
    CostIs (mixedWith C v h a b) ⟨4,4⟩ :=
  CostIs.bind (Joint.mixedRows_cost C v a b) fun _ => CostIs.pure _

theorem mixedWith_elab {w : ℕ} (C : ℕ) (v h : Wire) (a b : Word (w+1)) :
    ElabSpec (mixedWith C v h a b) 4 :=
  ElabSpec.bind (Joint.mixedRows_elab C v a b) fun _ => ElabSpec.pure _

theorem mixedWith_checked {aff : Prop} {w : ℕ} (C : ℕ) (v h : Wire) (a b : Word (w+1))
    (hv : aff → Affine v) (hh : aff → Affine h) (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) :
    Checked aff (mixedWith C v h a b) (fun rs => rs.length = signedMulFermRowCount w ∧ ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (Joint.mixedRows_checked C v a b hv ha hb) fun rs hr =>
  Checked.pure _ fun hs => ⟨by rw [put_length, (hr hs).1], put_affine (hh hs) rs (hr hs).2⟩

theorem mixedWith_safe {w n : ℕ} (C : ℕ) (v h : Wire) (a b : Word (w+1)) (hv : Reads n v) (hh : Reads n h)
    (ha : ReadsW n a) (hb : ReadsW n b) :
    Safe n (mixedWith C v h a b) (fun m rs => rs.length = signedMulFermRowCount w ∧ ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (Joint.mixedRows_safe C v a b hv ha hb) fun m hm rs hr =>
  Safe.pure _ fun j hj => ⟨by rw [put_length, hr.1], put_reads (hh.mono (hm.trans hj)) rs (fun x hx => (hr.2 x hx).mono hj)⟩

theorem put_zeroThird (e : Environment K) {w : ℕ} (hw : 2 ≤ w) (h : Wire) (rs : List (Word w))
    (hz : zeroThird e hw rs) :
    listWordSum e (put h rs) = listWordSum e rs + 2 * ((h.eval e).val : ℤ) := by
  obtain ⟨a,b,c,tail,rfl,hc⟩ := hz
  exact put_val e hw h a b c tail hc

theorem mixedWith_sound (e : Environment K) {w C : ℕ} (hw : 2 ≤ w)
    (hc : Joint.valid w C) (hb : (Joint.base w C).testBit 1 = false)
    (ha : (Joint.alt w C).testBit 1 = false) (v h : Wire) (a b : Word (w+1)) :
    soundJudge e (mixedWith C v h a b) (fun rs =>
      listWordSum e rs ≡ (wordVal e a : ℤ) * wordVal e b + signedMulFermBias w +
        wordVal e (bitScaleWord w v C) + Joint.adjust w C + 2 * ((h.eval e).val : ℤ)
        [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (mixed_shape_sound e hw hc hb ha v a b) fun rs hr =>
  soundJudge.pure _ (by rw [put_zeroThird e hw h rs hr.1]; exact hr.2.add_right _)

theorem mixedWith_complete (e : ProverEnvironment K) {w C : ℕ} (hw : 2 ≤ w)
    (hc : Joint.valid w C) (hb : (Joint.base w C).testBit 1 = false)
    (ha : (Joint.alt w C).testBit 1 = false) (v h : Wire) (a b : Word (w+1)) :
    completeJudge e (mixedWith C v h a b) (fun rs =>
      listWordSum e.toEnvironment rs ≡ (wordVal e.toEnvironment a : ℤ) * wordVal e.toEnvironment b + signedMulFermBias w +
        wordVal e.toEnvironment (bitScaleWord w v C) + Joint.adjust w C + 2 * ((h.eval e.toEnvironment).val : ℤ)
        [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (mixed_shape_complete e hw hc hb ha v a b) fun rs hr =>
  completeJudge.pure _ (by rw [put_zeroThird e.toEnvironment hw h rs hr.1]; exact hr.2.add_right _)

end Solution.BabyJubJubScalarMulGF2.BitOne
