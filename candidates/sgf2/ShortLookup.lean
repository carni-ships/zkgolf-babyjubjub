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
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.ShortMath
import Solution.BabyJubJubScalarMulGF2.WeierTable17

namespace Solution.BabyJubJubScalarMulGF2.Short

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve add zero mul scalarBits order)
open GroupLaw MontCurve MontComplete GF2Core GF2Arith GF2MontHelpers GF2MontComplete
open GF2RnsVec GF2MontHelpersRns GF2MontRnsStep WeierCurve WeierRnsStep WeierRnsAdd
open WeierTable17 WeierTable17.PairTree

set_option maxHeartbeats 1600000

/- Table index a+4b stores [a]P+[b]Q. We give the extra leaf indexed
   by 16 the neutral point, so a zero digit needs no special case. -/

def JointCells (e : Environment K) (P Q : Point) (T : WeierTable17) : Prop :=
  WeierWireValid e (joint P Q 0 0) T.t16 ∧
  WeierWireValid e (joint P Q 1 0) T.base.t1 ∧
  WeierWireValid e (joint P Q 2 0) T.base.t2 ∧
  WeierWireValid e (joint P Q 3 0) T.base.t3 ∧
  WeierWireValid e (joint P Q 0 1) T.base.t4 ∧
  WeierWireValid e (joint P Q 1 1) T.base.t5 ∧
  WeierWireValid e (joint P Q 2 1) T.base.t6 ∧
  WeierWireValid e (joint P Q 3 1) T.base.t7 ∧
  WeierWireValid e (joint P Q 0 2) T.base.t8 ∧
  WeierWireValid e (joint P Q 1 2) T.base.t9 ∧
  WeierWireValid e (joint P Q 2 2) T.base.t10 ∧
  WeierWireValid e (joint P Q 3 2) T.base.t11 ∧
  WeierWireValid e (joint P Q 0 3) T.base.t12 ∧
  WeierWireValid e (joint P Q 1 3) T.base.t13 ∧
  WeierWireValid e (joint P Q 2 3) T.base.t14 ∧
  WeierWireValid e (joint P Q 3 3) T.base.t15

def JointValid (e : Environment K) (P Q : Point) (T : Cached17) : Prop :=
  JointCells e P Q T.table ∧
    ∀ i (hi : i < 509), T.mask[i].eval e = (asTree T.table).key e i hi

def pairIndex (a b : Word 2) : ℕ → Wire := digits4 a[0] a[1] b[0] b[1]

theorem two_bits (e : Environment K) (a : Word 2) :
    wordVal e a = (a[0].eval e).val + 2 * (a[1].eval e).val := by
  rw [wordVal_eq_sum]
  simp [Finset.sum_range_succ]
  omega

theorem pairIndex_valid {e : Environment K} {P Q : Point} {T : WeierTable17}
    (a b : Word 2) (hT : JointCells e P Q T) :
    WeierWireValid e (joint P Q (wordVal e a) (wordVal e b))
      ((asTree T).pick e (pairIndex a b)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hT
  simp only [two_bits, asTree, pick, pairIndex, digits4]
  rcases f2_cases (b[1].eval e) with e3 | e3 <;>
    rcases f2_cases (b[0].eval e) with e2 | e2 <;>
    rcases f2_cases (a[1].eval e) with e1 | e1 <;>
    rcases f2_cases (a[0].eval e) with e0 | e0 <;>
    simp only [e0, e1, e2, e3, ZMod.val_zero, ZMod.val_one,
      if_neg (by decide : (0 : K) ≠ 1)]
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

def restorePair (w m : Word 509) : MontWire :=
  let r := xorWord w m
  fromColumns r r[508]

def jointMux (a b : Word 2) (T : Cached17) : Circuit K MontWire := do
  let w ← (asTree T.table).walk (pairIndex a b) 1
  pure (restorePair w T.mask)

theorem jointMux_cost (a b : Word 2) (T : Cached17) :
    CostIs (jointMux a b T) ⟨pairCharges, pairCharges⟩ :=
  CostIs.bind (asTree_cost (pairIndex a b) T.table 1) fun w =>
    CostIs.pure (restorePair w T.mask)

theorem jointMux_elab (a b : Word 2) (T : Cached17) :
    ElabSpec (jointMux a b T) pairCharges :=
  ElabSpec.bind (l₁ := pairCharges) (l₂ := 0) (asTree_elab (pairIndex a b) T.table 1) fun w =>
    ElabSpec.pure (restorePair w T.mask)

theorem jointMux_checked {aff : Prop} (a b : Word 2) (T : Cached17)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hT : aff → AffineC17 T) :
    Checked aff (jointMux a b T) AffineM :=
  Checked.bind (walk_checked (pairIndex a b) (asTree T.table) 1
    (fun h => digits4_ok (ha h 0 (by decide)) (ha h 1 (by decide))
      (hb h 0 (by decide)) (hb h 1 (by decide)))
    (fun h => asTree_checked (hT h).1) (fun _ => affine_const 1)) fun w hw =>
    let hr := fun h => affine_xorWord (hw h) (hT h).2
    Checked.pure (restorePair w T.mask) fun h => fromColumns_checked (hr h) (hr h 508 (by decide))

theorem jointMux_safe {n : ℕ} (a b : Word 2) (T : Cached17)
    (ha : ReadsW n a) (hb : ReadsW n b) (hT : ReadsC17 n T) :
    Safe n (jointMux a b T) ReadsM :=
  Safe.bind (walk_safe (pairIndex a b) (asTree T.table) 1
    (digits4_ok (ha 0 (by decide)) (ha 1 (by decide)) (hb 0 (by decide)) (hb 1 (by decide)))
    (asTree_reads hT.1) (Reads.const n 1)) fun _ h1 w hw =>
    let hr := reads_xorWord hw (readsW_mono hT.2 h1)
    Safe.pure (restorePair w T.mask) fun _ h2 =>
      fromColumns_safe (readsW_mono hr h2) ((hr 508 (by decide)).mono h2)

end Solution.BabyJubJubScalarMulGF2.Short
