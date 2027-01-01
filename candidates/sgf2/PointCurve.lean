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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.PointField

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open GF2Core WitgenBigNat MontIR MontFermat GF2Witgen GF2WitgenRns
open Montgomery.Native64x8

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Specs.BabyJubJub (a d Point OnCurve zero step)
open GroupLaw

/-- Extended twisted Edwards coordinates. T stores Z times affine xy. -/
structure Extended (α : Type) where
  X : α
  Y : α
  Z : α
  T : α

/-- A mixed addition only needs these four constants from the input point. -/
structure Input (α : Type) where
  x : α
  y : α
  ax : α
  dt : α

abbrev Ext := Extended Fq
abbrev Base := Input Fq

def prepare (p : Point) : Base := ⟨p.x, p.y, a * p.x, d * (p.x * p.y)⟩

def identity : Ext := ⟨0, 1, 1, 0⟩

def finishExt (e f g h : Fq) : Ext := ⟨e*f, g*h, f*g, e*h⟩

def mixed (w : Ext) (b : Base) : Ext :=
  let c := w.T * b.dt
  let e := w.X * b.y + w.Y * b.x
  let h := w.Y * b.y - w.X * b.ax
  finishExt e (w.Z - c) (w.Z + c) h

def twice (w : Ext) : Ext :=
  let xx := w.X * w.X
  let yy := w.Y * w.Y
  let zz := w.Z * w.Z
  let xy := w.X * w.Y
  let axx := a * xx
  let g := axx + yy
  finishExt (xy + xy) ((zz + zz) - g) g (yy - axx)

def affine (w : Ext) : Point := ⟨w.X * w.Z⁻¹, w.Y * w.Z⁻¹⟩

structure Represents (w : Ext) (p : Point) : Prop where
  curve : OnCurve p
  nz : w.Z ≠ 0
  x : w.X = w.Z * p.x
  y : w.Y = w.Z * p.y
  t : w.T = w.Z * (p.x * p.y)

theorem represents_identity : Represents identity zero :=
  ⟨zero_onCurve, one_ne_zero, by simp [identity, zero], by simp [identity, zero],
    by simp [identity, zero]⟩

theorem Represents.affine_eq {w : Ext} {p : Point} (h : Represents w p) : affine w = p := by
  rw [affine, h.x, h.y, mul_comm _ p.x, mul_comm _ p.y,
    mul_inv_cancel_right₀ h.nz, mul_inv_cancel_right₀ h.nz]

private theorem finish_rep {p r : Point} (hp : OnCurve p) (hr : OnCurve r)
    {e f g h u : Fq} (hu : u ≠ 0)
    (he : e = u * (p.x * r.y + p.y * r.x))
    (hf : f = u * (1 - d * p.x * r.x * p.y * r.y))
    (hg : g = u * (1 + d * p.x * r.x * p.y * r.y))
    (hh : h = u * (p.y * r.y - a * p.x * r.x)) :
    Represents (finishExt e f g h) (Specs.BabyJubJub.add p r) := by
  obtain ⟨hplus, hminus⟩ := add_denom_ne_zero hp hr
  have hfn : f ≠ 0 := hf.symm ▸ mul_ne_zero hu hminus
  have hgn : g ≠ 0 := hg.symm ▸ mul_ne_zero hu hplus
  have e' : e = g * (Specs.BabyJubJub.add p r).x := by
    rw [he, hg]
    dsimp only [Specs.BabyJubJub.add]
    rw [mul_assoc u, mul_left_comm (1 + _) (_ + _) (_⁻¹), mul_inv_cancel₀ hplus, mul_one]
  have h' : h = f * (Specs.BabyJubJub.add p r).y := by
    rw [hh, hf]
    dsimp only [Specs.BabyJubJub.add]
    rw [mul_assoc u, mul_left_comm (1 - _) (_ - _) (_⁻¹), mul_inv_cancel₀ hminus, mul_one]
  refine ⟨add_onCurve hp hr, mul_ne_zero hfn hgn, ?_, ?_, ?_⟩
  · dsimp only [finishExt]; rw [e']; ring
  · dsimp only [finishExt]; rw [h']; ring
  · dsimp only [finishExt]; rw [e',h']; ring

theorem Represents.mixed {w : Ext} {p r : Point} (hw : Represents w p) (hr : OnCurve r) :
    Represents (Short.mixed w (prepare r)) (Specs.BabyJubJub.add p r) := by
  apply finish_rep hw.curve hr hw.nz <;> dsimp only [prepare] <;>
    simp only [hw.x, hw.y, hw.t] <;> ring

theorem Represents.twice {w : Ext} {p : Point} (hw : Represents w p) :
    Represents (Short.twice w) (Specs.BabyJubJub.add p p) := by
  have hc := hw.curve
  unfold OnCurve at hc
  apply finish_rep hw.curve hw.curve (mul_ne_zero hw.nz hw.nz)
  · rw [hw.x, hw.y]; ring
  · rw [hw.x, hw.y]; linear_combination -(w.Z ^ 2) * hc
  · rw [hw.x, hw.y]; linear_combination w.Z ^ 2 * hc
  · rw [hw.x, hw.y]; ring

def projectiveStep (k : ℕ) (b : Base) (acc : Ext) (i : ℕ) : Ext :=
  let dbl := twice acc
  if k.testBit i then mixed dbl b else dbl

theorem Represents.step {w : Ext} {p r : Point} (hw : Represents w p) (hr : OnCurve r)
    (k i : ℕ) :
    Represents (projectiveStep k (prepare r) w i) (Specs.BabyJubJub.step k r p i) := by
  dsimp only [projectiveStep, Specs.BabyJubJub.step]
  split
  · exact hw.twice.mixed hr
  · exact hw.twice

theorem Represents.fold {w : Ext} {p r : Point} (hw : Represents w p) (hr : OnCurve r)
    (k : ℕ) (is : List ℕ) :
    Represents (is.foldl (projectiveStep k (prepare r)) w)
      (is.foldl (Specs.BabyJubJub.step k r) p) := by
  induction is generalizing w p with
  | nil => exact hw
  | cons i is ih => exact ih (hw.step hr k i)

def projectiveMul (k : ℕ) (r : Point) : Ext :=
  (List.range 254).reverse.foldl (projectiveStep k (prepare r)) identity

theorem affine_projectiveMul (k : ℕ) {r : Point} (hr : OnCurve r) :
    affine (projectiveMul k r) = Specs.BabyJubJub.mul k r :=
  (represents_identity.fold hr k (List.range 254).reverse).affine_eq

end Solution.BabyJubJubScalarMulGF2.Short
