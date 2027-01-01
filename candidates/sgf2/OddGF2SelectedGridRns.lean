import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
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
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedPort
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.WeierCurve
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def oddGridCells (g : OddGridOutput) : Vector MontRnsWire 8 :=
  #v[g.a10, g.a30, g.a11, g.a31, g.a12, g.a32, g.a13, g.a33]

theorem oddGridSetup_row_representations (e : Environment K) (P Q Qorig : Point)
    (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8)
    (hg : OddGridValid e P Q Qorig g) (ht : OddSetupFacts e g T) (d : Fin 8) :
    RnsRepresents e T[d].1 (wordVal e (oddGridCells g)[d].1 : ℤ) ∧
    RnsRepresents e T[d].2 ((wordVal e (oddGridCells g)[d].2.1 : ℤ) + (offset : ℤ)) := by
  rcases hg with ⟨h10,h30,h11,h31,h12,h32,h13,h33,_,_⟩
  rcases ht with ⟨y10,y30,y11,y31,y12,y32,y13,y33,hy10,hy30,hy11,hy31,hy12,hy32,hy13,hy33,rfl⟩
  fin_cases d
  · exact ⟨h10.2.2.2.1, hy10⟩
  · exact ⟨h30.2.2.2.1, hy30⟩
  · exact ⟨h11.2.2.2.1, hy11⟩
  · exact ⟨h31.2.2.2.1, hy31⟩
  · exact ⟨h12.2.2.2.1, hy12⟩
  · exact ⟨h32.2.2.2.1, hy32⟩
  · exact ⟨h13.2.2.2.1, hy13⟩
  · exact ⟨h33.2.2.2.1, hy33⟩

theorem oddSelectedGrid_rns (e : Environment K) (P Q Qorig : Point)
    (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8)
    (f : Eight63Flags) (signs : Word 63) (out : Vector (Word 1134) 63)
    (hg : OddGridValid e P Q Qorig g) (ht : OddSetupFacts e g T)
    (h : Eight63PortFacts e (oddPackedTable g T) f signs out)
    (r d : ℕ) (hr : r < 63) (hd : d < 8)
    (hf : ∀ p (hp : p < 8), (f[r][p]).eval e = if p = d then 1 else 0)
    (negative : Bool) (hsign : signs[r].eval e = if negative then 1 else 0) :
    RnsRepresents e (unpackRnsFields (sliceWord 0 549 out[r]))
      (wordVal e (oddGridCells g)[d].1 : ℤ) ∧
    RnsRepresents e (unpackRnsFields (sliceWord 550 549 out[r]))
      ((if negative then (Specs.BabyJubJub.q : ℤ) - (wordVal e (oddGridCells g)[d].2.1 : ℤ)
        else (wordVal e (oddGridCells g)[d].2.1 : ℤ)) + (offset : ℤ)) := by
  have hrep := oddGridSetup_row_representations e P Q Qorig g T hg ht ⟨d,hd⟩
  exact ⟨oddSelectedPort_x_rep e g T f signs out h r d hr hd hf _ hrep.1,
    oddSelectedPort_y_rep e g T f signs out h r d hr hd hf negative hsign _ hrep.2⟩
end GF2BatchTileTree

end

section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2RnsVec GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def oddGridPoints (P Q : Point) : Vector Point 8 :=
  #v[tagAt P Q 1 0, tagAt P Q 3 0, tagAt P Q 1 1, tagAt P Q 3 1,
     tagAt P Q 1 2, tagAt P Q 3 2, tagAt P Q 1 3, tagAt P Q 3 3]

theorem oddGridCells_valid (e : Environment K) (P Q Qorig : Point)
    (g : OddGridOutput) (hg : OddGridValid e P Q Qorig g) (d : Fin 8) :
    WeierRnsWireValid e (oddGridPoints P Q)[d] (oddGridCells g)[d] := by
  rcases hg with ⟨h10,h30,h11,h31,h12,h32,h13,h33,_,_⟩
  fin_cases d
  · exact h10
  · exact h30
  · exact h11
  · exact h31
  · exact h12
  · exact h32
  · exact h13
  · exact h33
end GF2BatchTileTree

end
