import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.WindowCompress

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith

/-- An affine XOR rectangle, indexed by its output bit weight. `skip` omits
    the lowest diagonals; it is part of the arithmetic approximation error. -/
def rectangleColumn (a b : List Wire) (h skip k : ℕ) : List Wire :=
  (List.range a.length).flatMap fun i =>
    (List.range b.length).filterMap fun j =>
      if i+j = h+k ∧ i+j ≥ h+skip then some (a.getD i 0 + b.getD j 0) else none

def rectangleBuckets (a b : List Wire) (h skip width : ℕ) : List (List Wire) :=
  (List.range width).map (rectangleColumn a b h skip)

/-- A square uses one copy of each off-diagonal affine XOR. -/
def triangleColumn (a : List Wire) (h k : ℕ) : List Wire :=
  (List.range a.length).flatMap fun i =>
    (List.range a.length).filterMap fun j =>
      if i < j ∧ i+j = h+k then some (a.getD i 0 + a.getD j 0) else none

def triangleBuckets (a : List Wire) (h width : ℕ) : List (List Wire) :=
  (List.range width).map (triangleColumn a h)

@[simp] theorem rectangleBuckets_length (a b : List Wire) (h skip width : ℕ) :
    (rectangleBuckets a b h skip width).length = width := by simp [rectangleBuckets]

@[simp] theorem triangleBuckets_length (a : List Wire) (h width : ℕ) :
    (triangleBuckets a h width).length = width := by simp [triangleBuckets]

end GF2BatchTileTree.HighWindow
