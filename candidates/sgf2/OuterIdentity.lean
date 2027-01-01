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
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.Rank47Bridges
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The two-by-two Strassen recombination, evaluated at one inner coordinate.
    Each term stands for the corresponding output of the existing mixed tile. -/
def outerProducts (a b x y : Fin 4 → K) : Fin 7 → K
  | 0 => (a 0+a 3)*(x 0+x 3)+(b 0+b 3)*(y 0+y 3)
  | 1 => (a 2+a 3)*x 0+(b 2+b 3)*y 0
  | 2 => a 0*(x 1+x 3)+b 0*(y 1+y 3)
  | 3 => a 3*(x 0+x 2)+b 3*(y 0+y 2)
  | 4 => (a 0+a 1)*x 3+(b 0+b 1)*y 3
  | 5 => (a 0+a 2)*(x 0+x 1)+(b 0+b 2)*(y 0+y 1)
  | 6 => (a 1+a 3)*(x 2+x 3)+(b 1+b 3)*(y 2+y 3)

theorem outer_identity (a b x y : Fin 4 → K) :
    let p := outerProducts a b x y
    p 0+p 3+p 4+p 6 = a 0*x 0+a 1*x 2+b 0*y 0+b 1*y 2 ∧
    p 2+p 4 = a 0*x 1+a 1*x 3+b 0*y 1+b 1*y 3 ∧
    p 1+p 3 = a 2*x 0+a 3*x 2+b 2*y 0+b 3*y 2 ∧
    p 0+p 1+p 2+p 5 = a 2*x 1+a 3*x 3+b 2*y 1+b 3*y 3 := by
  simp only [outerProducts]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals ring_nf
  all_goals simp only [show (2 : K) = 0 by decide, mul_zero, zero_add, add_zero]
/-- Apply the outer identity independently to all four inner positions of a
    four-by-four tile. The seven values are the scalar tile outputs. -/
def outerProducts4 (a b x y : Fin 4 → Fin 4 → K) (j : Fin 7) : K :=
  outerProducts (a 0) (b 0) (x 0) (y 0) j +
  outerProducts (a 1) (b 1) (x 1) (y 1) j +
  outerProducts (a 2) (b 2) (x 2) (y 2) j +
  outerProducts (a 3) (b 3) (x 3) (y 3) j

theorem outer_identity4 (a b x y : Fin 4 → Fin 4 → K) :
    let p := outerProducts4 a b x y
    p 0+p 3+p 4+p 6 =
      (a 0 0*x 0 0+a 0 1*x 0 2+b 0 0*y 0 0+b 0 1*y 0 2) +
      (a 1 0*x 1 0+a 1 1*x 1 2+b 1 0*y 1 0+b 1 1*y 1 2) +
      (a 2 0*x 2 0+a 2 1*x 2 2+b 2 0*y 2 0+b 2 1*y 2 2) +
      (a 3 0*x 3 0+a 3 1*x 3 2+b 3 0*y 3 0+b 3 1*y 3 2) ∧
    p 2+p 4 =
      (a 0 0*x 0 1+a 0 1*x 0 3+b 0 0*y 0 1+b 0 1*y 0 3) +
      (a 1 0*x 1 1+a 1 1*x 1 3+b 1 0*y 1 1+b 1 1*y 1 3) +
      (a 2 0*x 2 1+a 2 1*x 2 3+b 2 0*y 2 1+b 2 1*y 2 3) +
      (a 3 0*x 3 1+a 3 1*x 3 3+b 3 0*y 3 1+b 3 1*y 3 3) ∧
    p 1+p 3 =
      (a 0 2*x 0 0+a 0 3*x 0 2+b 0 2*y 0 0+b 0 3*y 0 2) +
      (a 1 2*x 1 0+a 1 3*x 1 2+b 1 2*y 1 0+b 1 3*y 1 2) +
      (a 2 2*x 2 0+a 2 3*x 2 2+b 2 2*y 2 0+b 2 3*y 2 2) +
      (a 3 2*x 3 0+a 3 3*x 3 2+b 3 2*y 3 0+b 3 3*y 3 2) ∧
    p 0+p 1+p 2+p 5 =
      (a 0 2*x 0 1+a 0 3*x 0 3+b 0 2*y 0 1+b 0 3*y 0 3) +
      (a 1 2*x 1 1+a 1 3*x 1 3+b 1 2*y 1 1+b 1 3*y 1 3) +
      (a 2 2*x 2 1+a 2 3*x 2 3+b 2 2*y 2 1+b 2 3*y 2 3) +
      (a 3 2*x 3 1+a 3 3*x 3 3+b 3 2*y 3 1+b 3 3*y 3 3) := by
  simp only [outerProducts4, outerProducts]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals ring_nf
  all_goals simp only [show (2 : K) = 0 by decide, mul_zero, zero_add, add_zero]

def tileIndex (i j : Fin 4) : Fin 16 := ⟨4 * i.val + j.val, by omega⟩

theorem tileResult_at (env : Environment K) (A B X Y out : Word 16)
    (h : tileResult env A B X Y out) (i j : Fin 4) :
    out[tileIndex i j].eval env =
      (A[tileIndex i 0].eval env * X[tileIndex 0 j].eval env + B[tileIndex i 0].eval env * Y[tileIndex 0 j].eval env) +
      (A[tileIndex i 1].eval env * X[tileIndex 1 j].eval env + B[tileIndex i 1].eval env * Y[tileIndex 1 j].eval env) +
      (A[tileIndex i 2].eval env * X[tileIndex 2 j].eval env + B[tileIndex i 2].eval env * Y[tileIndex 2 j].eval env) +
      (A[tileIndex i 3].eval env * X[tileIndex 3 j].eval env + B[tileIndex i 3].eval env * Y[tileIndex 3 j].eval env) := by
  simp only [tileResult] at h
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  fin_cases i <;> fin_cases j <;> simp_all [tileIndex]

/-- Outer Strassen forms applied componentwise to the existing 4×4 words. -/
def outerLeft (a : Fin 4 → Word 16) (j : Fin 7) : Word 16 := Vector.ofFn fun i =>
  if j = 0 then (a 0)[i.val] + (a 3)[i.val]
  else if j = 1 then (a 2)[i.val] + (a 3)[i.val]
  else if j = 2 then (a 0)[i.val]
  else if j = 3 then (a 3)[i.val]
  else if j = 4 then (a 0)[i.val] + (a 1)[i.val]
  else if j = 5 then (a 0)[i.val] + (a 2)[i.val]
  else (a 1)[i.val] + (a 3)[i.val]

def outerRight (a : Fin 4 → Word 16) (j : Fin 7) : Word 16 := Vector.ofFn fun i =>
  if j = 0 then (a 0)[i.val] + (a 3)[i.val]
  else if j = 1 then (a 0)[i.val]
  else if j = 2 then (a 1)[i.val] + (a 3)[i.val]
  else if j = 3 then (a 0)[i.val] + (a 2)[i.val]
  else if j = 4 then (a 3)[i.val]
  else if j = 5 then (a 0)[i.val] + (a 1)[i.val]
  else (a 2)[i.val] + (a 3)[i.val]

theorem outer_tile_at (env : Environment K) (A B X Y : Fin 4 → Word 16)
    (out : Fin 7 → Word 16)
    (h : ∀ j, tileResult env (outerLeft A j) (outerLeft B j)
      (outerRight X j) (outerRight Y j) (out j))
    (i k : Fin 4) (j : Fin 7) :
    (out j)[tileIndex i k].eval env =
      outerProducts4 (fun t z => (A z)[tileIndex i t].eval env)
        (fun t z => (B z)[tileIndex i t].eval env)
        (fun t z => (X z)[tileIndex t k].eval env)
        (fun t z => (Y z)[tileIndex t k].eval env) j := by
  have ht := tileResult_at env _ _ _ _ _ (h j) i k
  fin_cases j <;>
    simpa [outerLeft, outerRight, outerProducts4, outerProducts, Expression.eval] using ht

def outerRecombine (p : Fin 7 → K) : Fin 4 → K
  | 0 => p 0+p 3+p 4+p 6
  | 1 => p 2+p 4
  | 2 => p 1+p 3
  | 3 => p 0+p 1+p 2+p 5

def outerExpected (a b x y : Fin 4 → Fin 4 → K) : Fin 4 → K
  | 0 => (a 0 0*x 0 0+a 0 1*x 0 2+b 0 0*y 0 0+b 0 1*y 0 2) +
    (a 1 0*x 1 0+a 1 1*x 1 2+b 1 0*y 1 0+b 1 1*y 1 2) +
    (a 2 0*x 2 0+a 2 1*x 2 2+b 2 0*y 2 0+b 2 1*y 2 2) +
    (a 3 0*x 3 0+a 3 1*x 3 2+b 3 0*y 3 0+b 3 1*y 3 2)
  | 1 => (a 0 0*x 0 1+a 0 1*x 0 3+b 0 0*y 0 1+b 0 1*y 0 3) +
    (a 1 0*x 1 1+a 1 1*x 1 3+b 1 0*y 1 1+b 1 1*y 1 3) +
    (a 2 0*x 2 1+a 2 1*x 2 3+b 2 0*y 2 1+b 2 1*y 2 3) +
    (a 3 0*x 3 1+a 3 1*x 3 3+b 3 0*y 3 1+b 3 1*y 3 3)
  | 2 => (a 0 2*x 0 0+a 0 3*x 0 2+b 0 2*y 0 0+b 0 3*y 0 2) +
    (a 1 2*x 1 0+a 1 3*x 1 2+b 1 2*y 1 0+b 1 3*y 1 2) +
    (a 2 2*x 2 0+a 2 3*x 2 2+b 2 2*y 2 0+b 2 3*y 2 2) +
    (a 3 2*x 3 0+a 3 3*x 3 2+b 3 2*y 3 0+b 3 3*y 3 2)
  | 3 => (a 0 2*x 0 1+a 0 3*x 0 3+b 0 2*y 0 1+b 0 3*y 0 3) +
    (a 1 2*x 1 1+a 1 3*x 1 3+b 1 2*y 1 1+b 1 3*y 1 3) +
    (a 2 2*x 2 1+a 2 3*x 2 3+b 2 2*y 2 1+b 2 3*y 2 3) +
    (a 3 2*x 3 1+a 3 3*x 3 3+b 3 2*y 3 1+b 3 3*y 3 3)

theorem outer_recombine_tiles (env : Environment K) (A B X Y : Fin 4 → Word 16)
    (out : Fin 7 → Word 16)
    (h : ∀ j, tileResult env (outerLeft A j) (outerLeft B j)
      (outerRight X j) (outerRight Y j) (out j))
    (i k : Fin 4) :
    outerRecombine (fun j => (out j)[tileIndex i k].eval env) =
    outerExpected (fun t z => (A z)[tileIndex i t].eval env)
      (fun t z => (B z)[tileIndex i t].eval env)
      (fun t z => (X z)[tileIndex t k].eval env)
      (fun t z => (Y z)[tileIndex t k].eval env) := by
  have hp : (fun j => (out j)[tileIndex i k].eval env) =
      outerProducts4 (fun t z => (A z)[tileIndex i t].eval env)
        (fun t z => (B z)[tileIndex i t].eval env)
        (fun t z => (X z)[tileIndex t k].eval env)
        (fun t z => (Y z)[tileIndex t k].eval env) := by
    funext j
    exact outer_tile_at env A B X Y out h i k j
  rw [hp]
  have ht := outer_identity4 (fun t z => (A z)[tileIndex i t].eval env)
    (fun t z => (B z)[tileIndex i t].eval env)
    (fun t z => (X z)[tileIndex t k].eval env)
    (fun t z => (Y z)[tileIndex t k].eval env)
  funext j
  fin_cases j
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2.1
  · exact ht.2.2.2
end GF2BatchTileTree
