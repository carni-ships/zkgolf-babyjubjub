import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.OddGF2ScalarSelector
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2OddTransfer
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch GF2BatchTileTree WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem recodeRunRel_length (e : Environment K) (xs : List FourWire) (c : Wire)
    (ds : List DigitOut) (last : Wire) (h : RecodeRunRel e xs c ds last) : ds.length = xs.length := by
  induction xs generalizing c ds with
  | nil => simp [RecodeRunRel] at h; simp [h.1]
  | cons x xs ih =>
    rcases x with ⟨lo,hi,p,q⟩
    rcases h with ⟨key,sign,carry,rest,rfl,hr,ht⟩
    simp only [List.length_cons]
    rw [ih carry rest ht]

theorem recodeRunRel_onehot (e : Environment K) (xs : List FourWire) (c : Wire)
    (ds : List DigitOut) (last : Wire) (h : RecodeRunRel e xs c ds last) :
    ∀ d ∈ ds, ∃ k : Fin 8, ∀ i (hi : i < 8), d.1[i].eval e = if i = k.val then 1 else 0 := by
  induction xs generalizing c ds with
  | nil =>
    simp only [RecodeRunRel] at h
    simp [h.1]
  | cons x xs ih =>
    rcases x with ⟨lo,hi,p,q⟩
    rcases h with ⟨key,sign,carry,rest,rfl,hr,ht⟩
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · let l := lo.eval e
      let h := hi.eval e
      let a := p.eval e
      let b := q.eval e
      let z := c.eval e
      let x := a+z
      let j := b+a*z+(1+h)*x
      have hl := (1+l+h).val_lt
      have hx := x.val_lt
      have hj := j.val_lt
      change (1+l+h).val < 2 at hl
      change x.val < 2 at hx
      change j.val < 2 at hj
      have hb : (1+l+h).val + 2*x.val + 4*j.val < 8 := by omega
      refine ⟨⟨_,hb⟩, ?_⟩
      exact hr.1
    · exact ih carry rest ht d hd

theorem scalarSelector_lower_onehot (e : Environment K) (a b : Word 126) (top : Word 8)
    (ds : List DigitOut) (last : Wire) (h : RecodeRunRel e (scalarDigits a b) 0 ds last)
    (r : Fin 63) (hr : 0 < r.val) :
    ∃ k : Fin 8, ∀ i (hi : i < 8), (scalarFlags top ds)[r.val][i].eval e = if i = k.val then 1 else 0 := by
  have hl : ds.length = 62 := by
    rw [recodeRunRel_length e _ _ _ _ h]
    simp [scalarDigits]
  have hm : ds[62-r.val]'(by omega) ∈ ds := List.getElem_mem (by omega)
  have hh := recodeRunRel_onehot e _ _ _ _ h _ hm
  have hr0 : r ≠ 0 := by intro h0; have := congrArg Fin.val h0; simp at this; omega
  simpa [scalarFlags, scalarRequest, hr0, show r.val ≠ 0 by omega, show 62-r.val < ds.length by omega] using hh
theorem scalarSelector_lower_selected (e : Environment K) (T : Eight63Table)
    (a b : Word 126) (top : Word 8)
    (out : (List DigitOut × Wire) × Vector (Word 1134) 63)
    (h : ScalarSelectorFacts e T a b top out) (r : Fin 63) (hr : 0 < r.val) :
    ∃ k : Fin 8, ∀ c (hc : c < 1100), (out.2[r.val][c]).eval e =
      (T[k.val][c]).eval e + (if 550 ≤ c ∧ c < 1100 then (scalarSigns top out.1.1)[r.val].eval e else 0) := by
  obtain ⟨k,hk⟩ := scalarSelector_lower_onehot e a b top out.1.1 out.1.2 h.1 r hr
  exact ⟨k, fun c hc => h.2 r.val c k.val r.isLt hc k.isLt hk⟩
end GF2OddTransfer
