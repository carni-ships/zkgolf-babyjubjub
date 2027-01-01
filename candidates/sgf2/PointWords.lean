import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
import Solution.BabyJubJubScalarMulGF2.GroupLaw
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open GF2Core WitgenBigNat MontIR MontFermat GF2Witgen GF2WitgenRns
open Montgomery.Native64x8

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/- Eight-word addition and subtraction in the witness IR. Each carry is bound
once and every output limb is bound before it can be reused by a product. -/

open Lean Meta Elab Tactic in
/-- Lift every `EvalsW`, `EvalsL8` and `EvalsS9` hypothesis at the state the prefix `hS`
starts from to the state it ends at. Lifted facts move to the end of the context, so the
facts of one proof need distinct names. -/
local elab "lift_evals " hS:term : tactic => withMainContext do
  let hS ← elabTerm hS none
  let mut lifted : Array Hypothesis := #[]
  let mut old : Array FVarId := #[]
  for d in ← getLCtx do
    let some n := (← instantiateMVars d.type).getAppFn.constName? | continue
    if d.isImplementationDetail || !([``EvalsW, ``EvalsL8, ``EvalsS9].contains n) then continue
    if let some pf ← observing? (mkAppM (n ++ `mono) #[d.toExpr, hS]) then
      lifted := lifted.push { userName := d.userName, type := ← inferType pf, value := pf }
      old := old.push d.fvarId
  let (_, g) ← (← getMainGoal).assertHypotheses lifted
  replaceMainGoal [← g.tryClearMany old]

/-- `bindC x hx := h`: run the builder `h` is about, call its result `x` and the fact about
it `hx`, and lift every other fact to the new state. -/
local macro "bindC " x:ident hx:ident " := " h:term : tactic =>
  `(tactic| (refine Computes.bind $h fun _ $x hS $hx => ?_; lift_evals hS))

/-- `letW x hx := h`: the same for binding with `letU` the expression `h` is about. -/
local macro "letW " x:ident hx:ident " := " h:term : tactic =>
  `(tactic| bindC $x $hx := ComputesW.letU $h)



def subtractE (x y b : U64Expr K) : U64Expr K :=
  .add x (.mul (.const (-1)) (.add y b))

theorem evalsW_subtractE {S : Array (Step K)} {x y b : U64Expr K} {X Y B}
    (hx : EvalsW S x X) (hy : EvalsW S y Y) (hb : EvalsW S b B) :
    EvalsW S (subtractE x y b) (fun env => X env - Y env - B env) :=
  (hx.add ((EvalsW.const (-1)).mul (hy.add hb))).congr fun env => by grind

def select8 (b : U64Expr K) (x y : L8 K) : L8 K :=
  ⟨.ite (.neq b (.const 0)) x.l0 y.l0,
   .ite (.neq b (.const 0)) x.l1 y.l1,
   .ite (.neq b (.const 0)) x.l2 y.l2,
   .ite (.neq b (.const 0)) x.l3 y.l3,
   .ite (.neq b (.const 0)) x.l4 y.l4,
   .ite (.neq b (.const 0)) x.l5 y.l5,
   .ite (.neq b (.const 0)) x.l6 y.l6,
   .ite (.neq b (.const 0)) x.l7 y.l7⟩

theorem evalsL8_select8 {S : Array (Step K)} {x y : L8 K} {b : U64Expr K} {X Y B}
    (hb : EvalsW S b B) (hx : EvalsL8 S x X) (hy : EvalsL8 S y Y) :
    EvalsL8 S (select8 b x y) (fun env => if B env = 0 then X env else Y env) := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7⟩ := hx
  obtain ⟨y0,y1,y2,y3,y4,y5,y6,y7⟩ := hy
  exact ⟨(hb.iteEq (.const 0) x0 y0).congr fun env => (apply_ite Limbs8.l0 _ _ _).symm,
    (hb.iteEq (.const 0) x1 y1).congr fun env => (apply_ite Limbs8.l1 _ _ _).symm,
    (hb.iteEq (.const 0) x2 y2).congr fun env => (apply_ite Limbs8.l2 _ _ _).symm,
    (hb.iteEq (.const 0) x3 y3).congr fun env => (apply_ite Limbs8.l3 _ _ _).symm,
    (hb.iteEq (.const 0) x4 y4).congr fun env => (apply_ite Limbs8.l4 _ _ _).symm,
    (hb.iteEq (.const 0) x5 y5).congr fun env => (apply_ite Limbs8.l5 _ _ _).symm,
    (hb.iteEq (.const 0) x6 y6).congr fun env => (apply_ite Limbs8.l6 _ _ _).symm,
    (hb.iteEq (.const 0) x7 y7).congr fun env => (apply_ite Limbs8.l7 _ _ _).symm⟩

def add8P (x y : L8 K) : M K (L8 K) := do
  let c0 ← letU (.add (.add x.l0 y.l0) (.const 0))
  let c1 ← letU (.add (.add x.l1 y.l1) (hiE c0))
  let c2 ← letU (.add (.add x.l2 y.l2) (hiE c1))
  let c3 ← letU (.add (.add x.l3 y.l3) (hiE c2))
  let c4 ← letU (.add (.add x.l4 y.l4) (hiE c3))
  let c5 ← letU (.add (.add x.l5 y.l5) (hiE c4))
  let c6 ← letU (.add (.add x.l6 y.l6) (hiE c5))
  let c7 ← letU (.add (.add x.l7 y.l7) (hiE c6))
  return ⟨loE c0, loE c1, loE c2, loE c3, loE c4, loE c5, loE c6, loE c7⟩

theorem computesL8_add8P {S : Array (Step K)} {x y : L8 K} {X Y}
    (hx : EvalsL8 S x X) (hy : EvalsL8 S y Y) :
    ComputesL8 S (add8P x y) (fun env => addLimbs (X env) (Y env)) := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7⟩ := hx
  obtain ⟨y0,y1,y2,y3,y4,y5,y6,y7⟩ := hy
  letW c0 h0 := (x0.add y0).add (.const 0)
  letW c1 h1 := (x1.add y1).add h0.hi
  letW c2 h2 := (x2.add y2).add h1.hi
  letW c3 h3 := (x3.add y3).add h2.hi
  letW c4 h4 := (x4.add y4).add h3.hi
  letW c5 h5 := (x5.add y5).add h4.hi
  letW c6 h6 := (x6.add y6).add h5.hi
  letW c7 h7 := (x7.add y7).add h6.hi
  exact Computes.pure ⟨h0.lo, h1.lo, h2.lo, h3.lo, h4.lo, h5.lo, h6.lo, h7.lo⟩

def plusP (x y : L8 K) : M K (L8 K) := do
  condSubP qLimbs (← add8P x y)

theorem computesL8_plusP {S : Array (Step K)} {x y : L8 K} {X Y}
    (hx : EvalsL8 S x X) (hy : EvalsL8 S y Y) :
    ComputesL8 S (plusP x y) (fun env => add qLimbs (X env) (Y env)) :=
  Computes.bind (computesL8_add8P hx hy) fun _ _ _ h => computesL8_condSubP qLimbs h

def minusP (x y : L8 K) : M K (L8 K) := do
  let d0 ← letU (subtractE x.l0 y.l0 (.const 0))
  let d1 ← letU (subtractE x.l1 y.l1 (boE d0))
  let d2 ← letU (subtractE x.l2 y.l2 (boE d1))
  let d3 ← letU (subtractE x.l3 y.l3 (boE d2))
  let d4 ← letU (subtractE x.l4 y.l4 (boE d3))
  let d5 ← letU (subtractE x.l5 y.l5 (boE d4))
  let d6 ← letU (subtractE x.l6 y.l6 (boE d5))
  let d7 ← letU (subtractE x.l7 y.l7 (boE d6))
  let low : L8 K := ⟨loE d0, loE d1, loE d2, loE d3, loE d4, loE d5, loE d6, loE d7⟩
  let high ← add8P low (L8.const qLimbs)
  bindL8 (select8 (boE d7) low high)

theorem computesL8_minusP {S : Array (Step K)} {x y : L8 K} {X Y}
    (hx : EvalsL8 S x X) (hy : EvalsL8 S y Y) :
    ComputesL8 S (minusP x y) (fun env => sub qLimbs (X env) (Y env)) := by
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7⟩ := hx
  obtain ⟨y0,y1,y2,y3,y4,y5,y6,y7⟩ := hy
  letW d0 h0 := evalsW_subtractE x0 y0 (.const 0)
  letW d1 h1 := evalsW_subtractE x1 y1 h0.bo
  letW d2 h2 := evalsW_subtractE x2 y2 h1.bo
  letW d3 h3 := evalsW_subtractE x3 y3 h2.bo
  letW d4 h4 := evalsW_subtractE x4 y4 h3.bo
  letW d5 h5 := evalsW_subtractE x5 y5 h4.bo
  letW d6 h6 := evalsW_subtractE x6 y6 h5.bo
  letW d7 h7 := evalsW_subtractE x7 y7 h6.bo
  have low : EvalsL8 _ (⟨loE d0, loE d1, loE d2, loE d3, loE d4, loE d5, loE d6,
      loE d7⟩ : L8 K) (fun env => subLimbs (X env) (Y env)) :=
    ⟨h0.lo, h1.lo, h2.lo, h3.lo, h4.lo, h5.lo, h6.lo, h7.lo⟩
  bindC high hhigh := computesL8_add8P low (evalsL8_const qLimbs)
  have h := computesL8_bindL8 (evalsL8_select8 h7.bo low hhigh)
  have hs : (fun env => sub qLimbs (X env) (Y env)) =
      (fun env => if subBorrow (X env) (Y env) = 0 then subLimbs (X env) (Y env)
                else addLimbs (subLimbs (X env) (Y env)) qLimbs) := by
    funext env
    simp only [sub, beq_iff_eq]
  rw [hs]
  exact h

end Solution.BabyJubJubScalarMulGF2.Short
