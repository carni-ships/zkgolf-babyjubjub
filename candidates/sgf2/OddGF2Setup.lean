import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulGF2.GroupLaw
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
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
import Solution.BabyJubJubScalarMulGF2.OddGF2GridJudge
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.WeierCurve
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2RnsVec GF2RnsOps GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep NineRow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def oddSetup (g : OddGridOutput) : Circuit K (Vector (RnsVal × RnsVal) 8) := do
  let c := constRns offset
  let y10 ← rnsAdd g.a10.2.2.2.2 c
  let y30 ← rnsAdd g.a30.2.2.2.2 c
  let y11 ← rnsAdd g.a11.2.2.2.2 c
  let y31 ← rnsAdd g.a31.2.2.2.2 c
  let y12 ← rnsAdd g.a12.2.2.2.2 c
  let y32 ← rnsAdd g.a32.2.2.2.2 c
  let y13 ← rnsAdd g.a13.2.2.2.2 c
  let y33 ← rnsAdd g.a33.2.2.2.2 c
  pure #v[(g.a10.2.2.2.1, y10), (g.a30.2.2.2.1, y30), (g.a11.2.2.2.1, y11), (g.a31.2.2.2.1, y31), (g.a12.2.2.2.1, y12), (g.a32.2.2.2.1, y32), (g.a13.2.2.2.1, y13), (g.a33.2.2.2.1, y33)]

def oddSetupCost : Count := rnsAddCost + rnsAddCost + rnsAddCost + rnsAddCost + rnsAddCost + rnsAddCost + rnsAddCost + rnsAddCost

private theorem count_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_zero (c : Count) : c + Count.zero = c := by cases c; rfl

theorem oddSetup_cost (g : OddGridOutput) : CostIs (oddSetup g) oddSetupCost := by
  exact costIs_eq
    (CostIs.bind (rnsAdd_cost _ _) fun y10 =>
     CostIs.bind (rnsAdd_cost _ _) fun y30 =>
     CostIs.bind (rnsAdd_cost _ _) fun y11 =>
     CostIs.bind (rnsAdd_cost _ _) fun y31 =>
     CostIs.bind (rnsAdd_cost _ _) fun y12 =>
     CostIs.bind (rnsAdd_cost _ _) fun y32 =>
     CostIs.bind (rnsAdd_cost _ _) fun y13 =>
     CostIs.bind (rnsAdd_cost _ _) fun y33 =>
     CostIs.pure _)
    (by simp [oddSetupCost, count_zero, count_assoc])

def OddSetupFacts (e : Environment K) (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8) : Prop :=
  ∃ (y10 : RnsVal) (y30 : RnsVal) (y11 : RnsVal) (y31 : RnsVal) (y12 : RnsVal) (y32 : RnsVal) (y13 : RnsVal) (y33 : RnsVal),
    RnsRepresents e y10 ((wordVal e g.a10.2.1 : ℤ) + (offset : ℤ)) ∧
    RnsRepresents e y30 ((wordVal e g.a30.2.1 : ℤ) + (offset : ℤ)) ∧
    RnsRepresents e y11 ((wordVal e g.a11.2.1 : ℤ) + (offset : ℤ)) ∧
    RnsRepresents e y31 ((wordVal e g.a31.2.1 : ℤ) + (offset : ℤ)) ∧
    RnsRepresents e y12 ((wordVal e g.a12.2.1 : ℤ) + (offset : ℤ)) ∧
    RnsRepresents e y32 ((wordVal e g.a32.2.1 : ℤ) + (offset : ℤ)) ∧
    RnsRepresents e y13 ((wordVal e g.a13.2.1 : ℤ) + (offset : ℤ)) ∧
    RnsRepresents e y33 ((wordVal e g.a33.2.1 : ℤ) + (offset : ℤ)) ∧
    T = #v[(g.a10.2.2.2.1, y10), (g.a30.2.2.2.1, y30), (g.a11.2.2.2.1, y11), (g.a31.2.2.2.1, y31), (g.a12.2.2.2.1, y12), (g.a32.2.2.2.1, y32), (g.a13.2.2.2.1, y13), (g.a33.2.2.2.1, y33)]

theorem oddSetup_sound (e : Environment K) (P Q Qorig : Point) (g : OddGridOutput)
    (hg : OddGridValid e P Q Qorig g) :
    soundJudge e (oddSetup g) (OddSetupFacts e g) := by
  have ⟨h10,h30,h11,h31,h12,h32,h13,h33,hp,hq⟩ := hg
  unfold oddSetup
  refine soundJudge.bind (rnsAdd_sound e h10.2.2.2.2 (constRns_represents e offset)) fun y10 hy10 => ?_
  refine soundJudge.bind (rnsAdd_sound e h30.2.2.2.2 (constRns_represents e offset)) fun y30 hy30 => ?_
  refine soundJudge.bind (rnsAdd_sound e h11.2.2.2.2 (constRns_represents e offset)) fun y11 hy11 => ?_
  refine soundJudge.bind (rnsAdd_sound e h31.2.2.2.2 (constRns_represents e offset)) fun y31 hy31 => ?_
  refine soundJudge.bind (rnsAdd_sound e h12.2.2.2.2 (constRns_represents e offset)) fun y12 hy12 => ?_
  refine soundJudge.bind (rnsAdd_sound e h32.2.2.2.2 (constRns_represents e offset)) fun y32 hy32 => ?_
  refine soundJudge.bind (rnsAdd_sound e h13.2.2.2.2 (constRns_represents e offset)) fun y13 hy13 => ?_
  refine soundJudge.bind (rnsAdd_sound e h33.2.2.2.2 (constRns_represents e offset)) fun y33 hy33 => ?_
  apply soundJudge.pure
  exact ⟨y10, y30, y11, y31, y12, y32, y13, y33, hy10, hy30, hy11, hy31, hy12, hy32, hy13, hy33, rfl⟩

theorem oddSetup_complete (e : ProverEnvironment K) (P Q Qorig : Point) (g : OddGridOutput)
    (hg : OddGridValid e.toEnvironment P Q Qorig g) :
    completeJudge e (oddSetup g) (OddSetupFacts e.toEnvironment g) := by
  have ⟨h10,h30,h11,h31,h12,h32,h13,h33,hp,hq⟩ := hg
  unfold oddSetup
  refine completeJudge.bind (rnsAdd_complete e h10.2.2.2.2 (constRns_represents e.toEnvironment offset)) fun y10 hy10 => ?_
  refine completeJudge.bind (rnsAdd_complete e h30.2.2.2.2 (constRns_represents e.toEnvironment offset)) fun y30 hy30 => ?_
  refine completeJudge.bind (rnsAdd_complete e h11.2.2.2.2 (constRns_represents e.toEnvironment offset)) fun y11 hy11 => ?_
  refine completeJudge.bind (rnsAdd_complete e h31.2.2.2.2 (constRns_represents e.toEnvironment offset)) fun y31 hy31 => ?_
  refine completeJudge.bind (rnsAdd_complete e h12.2.2.2.2 (constRns_represents e.toEnvironment offset)) fun y12 hy12 => ?_
  refine completeJudge.bind (rnsAdd_complete e h32.2.2.2.2 (constRns_represents e.toEnvironment offset)) fun y32 hy32 => ?_
  refine completeJudge.bind (rnsAdd_complete e h13.2.2.2.2 (constRns_represents e.toEnvironment offset)) fun y13 hy13 => ?_
  refine completeJudge.bind (rnsAdd_complete e h33.2.2.2.2 (constRns_represents e.toEnvironment offset)) fun y33 hy33 => ?_
  apply completeJudge.pure
  exact ⟨y10, y30, y11, y31, y12, y32, y13, y33, hy10, hy30, hy11, hy31, hy12, hy32, hy13, hy33, rfl⟩


end GF2BatchTileTree
