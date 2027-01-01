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
import Solution.BabyJubJubScalarMulGF2.PointCurve

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open GF2Core WitgenBigNat MontIR MontFermat GF2Witgen GF2WitgenRns
open Montgomery.Native64x8

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Specs.BabyJubJub (Point a d)

abbrev ExtIR := Extended (L8 K)
abbrev BaseIR := Input (L8 K)

def EvalsExt (S : Steps) (w : ExtIR) (p : PE → Ext) : Prop :=
  EvalsField S w.X (fun env => (p env).X) ∧ EvalsField S w.Y (fun env => (p env).Y) ∧
  EvalsField S w.Z (fun env => (p env).Z) ∧ EvalsField S w.T (fun env => (p env).T)

def EvalsBase (S : Steps) (w : BaseIR) (p : PE → Base) : Prop :=
  EvalsField S w.x (fun env => (p env).x) ∧ EvalsField S w.y (fun env => (p env).y) ∧
  EvalsField S w.ax (fun env => (p env).ax) ∧ EvalsField S w.dt (fun env => (p env).dt)

abbrev ComputesExt := Computes EvalsExt
abbrev ComputesBase := Computes EvalsBase

variable {S S' : Steps} {w v : ExtIR} {p r : PE → Ext} {b : BaseIR} {t : PE → Base}

theorem EvalsExt.mono (h : EvalsExt S w p) (hs : S.toList <+: S'.toList) :
    EvalsExt S' w p :=
  let ⟨hx, hy, hz, ht⟩ := h
  ⟨hx.mono hs, hy.mono hs, hz.mono hs, ht.mono hs⟩

theorem EvalsBase.mono (h : EvalsBase S b t) (hs : S.toList <+: S'.toList) :
    EvalsBase S' b t :=
  let ⟨hx, hy, ha, hd⟩ := h
  ⟨hx.mono hs, hy.mono hs, ha.mono hs, hd.mono hs⟩

theorem EvalsExt.congr (h : EvalsExt S w p) (he : ∀ env, p env = r env) :
    EvalsExt S w r := funext he ▸ h

open Lean Meta Elab Tactic in
/-- Lift each word, point and field hypothesis at the state the prefix `hS`
starts from to the state it ends at. Lifted facts move to the end of the context, so the
facts of one proof need distinct names. -/
local elab "lift_evals " hS:term : tactic => withMainContext do
  let hS ← elabTerm hS none
  let mut lifted : Array Hypothesis := #[]
  let mut old : Array FVarId := #[]
  for d in ← getLCtx do
    let some n := (← instantiateMVars d.type).getAppFn.constName? | continue
    if d.isImplementationDetail || !([``EvalsW, ``EvalsField, ``EvalsExt, ``EvalsBase].contains n) then continue
    if let some pf ← observing? (mkAppM (n ++ `mono) #[d.toExpr, hS]) then
      lifted := lifted.push { userName := d.userName, type := ← inferType pf, value := pf }
      old := old.push d.fvarId
  let (_, g) ← (← getMainGoal).assertHypotheses lifted
  replaceMainGoal [← g.tryClearMany old]

/-- `bindC x hx := h`: run the builder `h` is about, call its result `x` and the fact about
it `hx`, and lift every other fact to the new state. -/
local macro "bindC " x:ident hx:ident " := " h:term : tactic =>
  `(tactic| (refine Computes.bind $h fun _ $x hS $hx => ?_; lift_evals hS))



def inputPoint (u v : Word 254) (env : PE) : Point :=
  ⟨wordVal env.toEnvironment u, wordVal env.toEnvironment v⟩

def identityIR : ExtIR := ⟨constant 0, constant 1, constant 1, constant 0⟩

theorem evalsExt_identityIR : EvalsExt S identityIR (fun _ => identity) :=
  ⟨evalsField_constant 0, evalsField_constant 1, evalsField_constant 1, evalsField_constant 0⟩

def prepareP (u v : Word 254) : M K BaseIR := do
  let x ← fromWordP u
  let y ← fromWordP v
  let ax ← productP (constant a) x
  let xy ← productP x y
  let dt ← productP (constant d) xy
  return ⟨x, y, ax, dt⟩

theorem computesBase_prepareP (u v : Word 254) :
    ComputesBase S (prepareP u v) (fun env => prepare (inputPoint u v env)) := by
  bindC x hx := computesField_fromWordP (S := S) u
  bindC y hy := computesField_fromWordP v
  bindC ax ha := computesField_productP (evalsField_constant a) hx
  bindC xy hxy := computesField_productP hx hy
  bindC dt hd := computesField_productP (evalsField_constant d) hxy
  exact Computes.pure ⟨hx, hy, ha, hd⟩

def finishP (e f g h : L8 K) : M K ExtIR := do
  let x ← productP e f
  let y ← productP g h
  let z ← productP f g
  let t ← productP e h
  return ⟨x, y, z, t⟩

theorem computesExt_finishP {e f g h : L8 K} {E F G H}
    (he : EvalsField S e E) (hf : EvalsField S f F)
    (hg : EvalsField S g G) (hh : EvalsField S h H) :
    ComputesExt S (finishP e f g h) (fun env => finishExt (E env) (F env) (G env) (H env)) := by
  bindC x hx := computesField_productP he hf
  bindC y hy := computesField_productP hg hh
  bindC z hz := computesField_productP hf hg
  bindC t ht := computesField_productP he hh
  exact Computes.pure ⟨hx, hy, hz, ht⟩

def mixedP (w : ExtIR) (b : BaseIR) : M K ExtIR := do
  let c ← productP w.T b.dt
  let xy ← productP w.X b.y
  let yx ← productP w.Y b.x
  let yy ← productP w.Y b.y
  let axx ← productP w.X b.ax
  let e ← plusP xy yx
  let f ← minusP w.Z c
  let g ← plusP w.Z c
  let h ← minusP yy axx
  finishP e f g h

theorem computesExt_mixedP (hw : EvalsExt S w p) (hb : EvalsBase S b t) :
    ComputesExt S (mixedP w b) (fun env => mixed (p env) (t env)) := by
  obtain ⟨hX, hY, hZ, hT⟩ := hw
  obtain ⟨hx, hy, hax, hdt⟩ := hb
  bindC c hc := computesField_productP hT hdt
  bindC xy hxy := computesField_productP hX hy
  bindC yx hyx := computesField_productP hY hx
  bindC yy hyy := computesField_productP hY hy
  bindC axx haxx := computesField_productP hX hax
  bindC e he := computesField_plusP hxy hyx
  bindC f hf := computesField_minusP hZ hc
  bindC g hg := computesField_plusP hZ hc
  bindC h hh := computesField_minusP hyy haxx
  exact computesExt_finishP he hf hg hh

def twiceP (w : ExtIR) : M K ExtIR := do
  let xx ← productP w.X w.X
  let yy ← productP w.Y w.Y
  let zz ← productP w.Z w.Z
  let xy ← productP w.X w.Y
  let axx ← productP (constant a) xx
  let g ← plusP axx yy
  let e ← plusP xy xy
  let zz' ← plusP zz zz
  let f ← minusP zz' g
  let h ← minusP yy axx
  finishP e f g h

theorem computesExt_twiceP (hw : EvalsExt S w p) :
    ComputesExt S (twiceP w) (fun env => twice (p env)) := by
  obtain ⟨hX, hY, hZ, _⟩ := hw
  bindC xx hxx := computesField_productP hX hX
  bindC yy hyy := computesField_productP hY hY
  bindC zz hzz := computesField_productP hZ hZ
  bindC xy hxy := computesField_productP hX hY
  bindC axx haxx := computesField_productP (evalsField_constant a) hxx
  bindC g hg := computesField_plusP haxx hyy
  bindC e he := computesField_plusP hxy hxy
  bindC zz' hzz' := computesField_plusP hzz hzz
  bindC f hf := computesField_minusP hzz' hg
  bindC h hh := computesField_minusP hyy haxx
  exact computesExt_finishP he hf hg hh

def selectP (bit : U64Expr K) (w v : ExtIR) : M K ExtIR := do
  let x ← bindL8 (select8 bit w.X v.X)
  let y ← bindL8 (select8 bit w.Y v.Y)
  let z ← bindL8 (select8 bit w.Z v.Z)
  let t ← bindL8 (select8 bit w.T v.T)
  return ⟨x, y, z, t⟩

theorem computesExt_selectP {bit : U64Expr K} {B}
    (hb : EvalsW S bit B) (hw : EvalsExt S w p) (hv : EvalsExt S v r) :
    ComputesExt S (selectP bit w v) (fun env => if B env = 0 then p env else r env) := by
  obtain ⟨hX, hY, hZ, hT⟩ := hw
  obtain ⟨hx, hy, hz, ht⟩ := hv
  bindC x ox := computesField_select8 hb hX hx
  bindC y oy := computesField_select8 hb hY hy
  bindC z oz := computesField_select8 hb hZ hz
  bindC l ol := computesField_select8 hb hT ht
  exact Computes.pure ⟨by simp only [apply_ite Extended.X]; exact ox,
    by simp only [apply_ite Extended.Y]; exact oy,
    by simp only [apply_ite Extended.Z]; exact oz,
    by simp only [apply_ite Extended.T]; exact ol⟩

end Solution.BabyJubJubScalarMulGF2.Short
