import Solution.BabyJubJubScalarMulGF2.BitOneCombo
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.OneProductLut

namespace Solution.BabyJubJubScalarMulGF2.OneProduct
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open GF2Core GF2Arith GF2RnsMod GF2RnsOps GF2RnsMul GF2RnsNaf GF2RnsKara GF2RnsVec LowWordTarget

def selector {w : ℕ} (hw : 4 ≤ w) : List (Word w) → Wire
  | _ :: _ :: c :: _ => c[3]'(by omega)
  | _ => 0

def replace {w : ℕ} (hw : 4 ≤ w) (D C : ℕ) (v h t : Wire) : List (Word w) → List (Word w)
  | a :: b :: c :: rest => a :: b :: lut w D C (c[3]'(by omega)) v h t :: rest
  | rs => rs

theorem replace_length {w : ℕ} (hw : 4 ≤ w) (D C : ℕ) (v h t : Wire) (rs : List (Word w)) :
    (replace hw D C v h t rs).length = rs.length := by
  cases rs with
  | nil => rfl
  | cons a rs => cases rs with
    | nil => rfl
    | cons b rs => cases rs with
      | nil => rfl
      | cons c rs => rfl

theorem selector_affine {w : ℕ} (hw : 4 ≤ w) (rs : List (Word w))
    (hrs : ∀ x ∈ rs, GF2Core.AffineW x) : Affine (selector hw rs) := by
  cases rs with
  | nil => exact affine_const _
  | cons a rs => cases rs with
    | nil => exact affine_const _
    | cons b rs => cases rs with
      | nil => exact affine_const _
      | cons c rs => exact hrs c (by simp) 3 (by omega)

theorem selector_reads {n w : ℕ} (hw : 4 ≤ w) (rs : List (Word w))
    (hrs : ∀ x ∈ rs, ReadsW n x) : Reads n (selector hw rs) := by
  cases rs with
  | nil => exact Reads.const n _
  | cons a rs => cases rs with
    | nil => exact Reads.const n _
    | cons b rs => cases rs with
      | nil => exact Reads.const n _
      | cons c rs => exact hrs c (by simp) 3 (by omega)

theorem replace_affine {w : ℕ} (hw : 4 ≤ w) (D C : ℕ) (v h t : Wire)
    (hv : Affine v) (hh : Affine h) (ht : Affine t) (rs : List (Word w))
    (hrs : ∀ x ∈ rs, GF2Core.AffineW x) : ∀ x ∈ replace hw D C v h t rs, GF2Core.AffineW x := by
  cases rs with
  | nil => simpa [replace] using hrs
  | cons a rs => cases rs with
    | nil => simpa [replace] using hrs
    | cons b rs => cases rs with
      | nil => simpa [replace] using hrs
      | cons c rs =>
        intro x hx
        simp only [replace, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact hrs x (by simp)
        · exact hrs x (by simp)
        · exact lut_affine (hrs c (by simp) 3 (by omega)) hv hh ht
        · exact hrs x (by simp [hx])

theorem replace_reads {n w : ℕ} (hw : 4 ≤ w) (D C : ℕ) (v h t : Wire)
    (hv : Reads n v) (hh : Reads n h) (ht : Reads n t) (rs : List (Word w))
    (hrs : ∀ x ∈ rs, ReadsW n x) : ∀ x ∈ replace hw D C v h t rs, ReadsW n x := by
  cases rs with
  | nil => simpa [replace] using hrs
  | cons a rs => cases rs with
    | nil => simpa [replace] using hrs
    | cons b rs => cases rs with
      | nil => simpa [replace] using hrs
      | cons c rs =>
        intro x hx
        simp only [replace, List.mem_cons] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact hrs x (by simp)
        · exact hrs x (by simp)
        · exact lut_reads (hrs c (by simp) 3 (by omega)) hv hh ht
        · exact hrs x (by simp [hx])

def comboWith {w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1)) : Circuit K (List (Word w)) := do
  let rs ← Combo.comboRows c a b k
  let t ← andGate (selector hw rs) k[w]
  return replace hw D (Combo.high w c) k[w] h t rs

theorem comboWith_len {w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1)) (n : ℕ) :
    ((comboWith hw D c h a b k).output n).length = Combo.comboCount w c := by
  simp only [comboWith, Circuit.bind_output_eq, Circuit.pure_output_eq, replace_length, Combo.comboRows_output_len]

theorem comboWith_cost {w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1)) :
    CostIs (comboWith hw D c h a b k) (Combo.comboCost w c + ⟨1,1⟩) := by
  have hc : CostIs (comboWith hw D c h a b k) (Combo.comboCost w c + (⟨1,1⟩ + Count.zero)) :=
    CostIs.bind (Combo.comboRows_cost c a b k) fun rs =>
    CostIs.bind (andGate_cost (selector hw rs) k[w]) fun t => CostIs.pure (replace hw D (Combo.high w c) k[w] h t rs)
  exact costIs_eq hc (by cases hcost : Combo.comboCost w c; rfl)

theorem comboWith_elab {w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1)) :
    ElabSpec (comboWith hw D c h a b k) (Combo.comboElab w c + 1) := by
  have hc : ElabSpec (comboWith hw D c h a b k) (Combo.comboElab w c + (1 + 0)) :=
    ElabSpec.bind (Combo.comboRows_elab c a b k) fun rs =>
    ElabSpec.bind (andGate_elab (selector hw rs) k[w]) fun t => ElabSpec.pure (replace hw D (Combo.high w c) k[w] h t rs)
  simpa using hc

theorem comboWith_checked {aff : Prop} {w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1))
    (hh : aff → Affine h) (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hk : aff → GF2Core.AffineW k) :
    Checked aff (comboWith hw D c h a b k) (fun rs => ∀ x ∈ rs, GF2Core.AffineW x) :=
  Checked.bind (Combo.comboRows_checked c a b k ha hb hk) fun rs hr =>
  Checked.bind (andGate_checked (selector hw rs) k[w]
    (fun hs => selector_affine hw rs (hr hs)) (fun hs => hk hs w (by omega))) fun t ht =>
  Checked.pure _ fun hs => replace_affine hw D (Combo.high w c) k[w] h t
    (hk hs w (by omega)) (hh hs) (ht hs) rs (hr hs)

theorem comboWith_safe {n w : ℕ} (hw : 4 ≤ w) (D c : ℕ) (h : Wire) (a b k : Word (w+1))
    (hh : Reads n h) (ha : ReadsW n a) (hb : ReadsW n b) (hk : ReadsW n k) :
    Safe n (comboWith hw D c h a b k) (fun m rs => ∀ x ∈ rs, ReadsW m x) :=
  Safe.bind (Combo.comboRows_safe c a b k ha hb hk) fun m hm rs hr =>
  Safe.bind (andGate_safe (selector hw rs) k[w] (selector_reads hw rs hr) ((hk w (by omega)).mono hm)) fun j hj t ht =>
  Safe.pure _ fun q hq => replace_reads hw D (Combo.high w c) k[w] h t
    ((hk w (by omega)).mono (hm.trans (hj.trans hq))) (hh.mono (hm.trans (hj.trans hq))) (ht.mono hq)
    rs (fun x hx => (hr x hx).mono (hj.trans hq))

end Solution.BabyJubJubScalarMulGF2.OneProduct
