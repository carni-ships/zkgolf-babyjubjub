import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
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
import Solution.BabyJubJubScalarMulGF2.SparseGrid
import Solution.BabyJubJubScalarMulGF2.SparseRowProof


section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
attribute [local irreducible] sparsePairTile innerRequestCorrection innerTableCorrection




end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

abbrev Eight63Table := Vector (Word 1134) 8
abbrev Eight63Flags := Vector (Word 8) 63

def eight63Reqs (flags : Eight63Flags) : Vector SparsePair 16 :=
  Vector.ofFn fun g =>
    (Vector.ofFn fun i =>
      if h : 4*g.val+i.val/4 < 63 then flags[4*g.val+i.val/4][i.val%4]'(by omega) else 0,
     Vector.ofFn fun i =>
      if h : 4*g.val+i.val/4 < 63 ∧ i.val%4 < 3 then flags[4*g.val+i.val/4][4+i.val%4]'(by omega) else 0)

def eight63Tables (T : Eight63Table) : Vector SparsePair 284 :=
  Vector.ofFn fun g =>
    (Vector.ofFn fun i =>
      if h : 4*g.val+i.val%4 < 1134 then
        (T[i.val/4]'(by omega))[4*g.val+i.val%4] + T[7][4*g.val+i.val%4]
      else 0,
     Vector.ofFn fun i =>
      if h : i.val/4 < 3 ∧ 4*g.val+i.val%4 < 1134 then
        (T[4+i.val/4]'(by omega))[4*g.val+i.val%4] + T[7][4*g.val+i.val%4]
      else 0)

def eight63Lookup (T : Eight63Table) (flags : Eight63Flags) :=
  sparseFullGrid (eight63Tables T) (eight63Reqs flags)

theorem eight63Lookup_cost (T : Eight63Table) (flags : Eight63Flags) :
    CostIs (eight63Lookup T flags) ⟨225268,225268⟩ := by
  exact sparseFullGrid_cost _ _

theorem eight63Reqs_zero (e : Environment K) (flags : Eight63Flags) (g : Fin 16) :
    sparseReqZeros e (eight63Reqs flags)[g.val] := by
  intro i hi hz
  simp [eight63Reqs, hz, Expression.eval]

theorem eight63Tables_zero (e : Environment K) (T : Eight63Table) (g : Fin 284) :
    sparseTabZeros e (eight63Tables T)[g.val] := by
  intro i hi hz
  simp [eight63Tables, Expression.eval, show ¬ i / 4 < 3 by omega]




end GF2BatchTileTree

end
