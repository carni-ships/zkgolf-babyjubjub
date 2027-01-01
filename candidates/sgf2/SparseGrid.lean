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
import Solution.BabyJubJubScalarMulGF2.NineRowCorrection
import Solution.BabyJubJubScalarMulGF2.SparseTileHeader

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
attribute [local irreducible] sparsePairTile innerRequestCorrection innerTableCorrection

abbrev SparsePair := Word 16 × Word 16

def sparseCorrections (f : Word 16 → Word 16 → Circuit K (Word 39)) : {n : Nat} →
    Vector SparsePair n → Circuit K (Vector (Word 39) n)
  | 0, _ => pure #v[]
  | n+1, xs => do
    let lo ← sparseCorrections f xs.pop
    let hi ← f xs[n].1 xs[n].2
    pure (lo.push hi)

theorem sparseCorrections_cost (f : Word 16 → Word 16 → Circuit K (Word 39))
    (hf : ∀ x y, CostIs (f x y) ⟨39,39⟩) : ∀ {n : Nat} (xs : Vector SparsePair n),
    CostIs (sparseCorrections f xs) ⟨39*n,39*n⟩
  | 0, _ => CostIs.pure _
  | n+1, xs => costIs_eq
    (CostIs.bind (sparseCorrections_cost f hf xs.pop) fun _ =>
      CostIs.bind (hf xs[n].1 xs[n].2) fun _ => CostIs.pure _) (by
      change (⟨39*n,39*n⟩ : Count) + (⟨39,39⟩ + ⟨0,0⟩) = ⟨39*(n+1),39*(n+1)⟩
      simp only [count_add_mk]; congr 1 <;> omega)

def sparseRow (u : SparsePair) (r : Word 39) : {n : Nat} →
    Vector SparsePair n → Vector (Word 39) n → Circuit K (Vector (Word 16) n)
  | 0, _, _ => pure #v[]
  | n+1, xs, ss => do
    let lo ← sparseRow u r xs.pop ss.pop
    let hi ← sparsePairTile u.1 u.2 xs[n].1 xs[n].2 r ss[n]
    pure (lo.push hi)

theorem sparseRow_cost (u : SparsePair) (r : Word 39) : ∀ {n : Nat}
    (xs : Vector SparsePair n) (ss : Vector (Word 39) n),
    CostIs (sparseRow u r xs ss) ⟨47*n,47*n⟩
  | 0, _, _ => CostIs.pure _
  | n+1, xs, ss => costIs_eq
    (CostIs.bind (sparseRow_cost u r xs.pop ss.pop) fun _ =>
      CostIs.bind (sparsePairTile_cost _ _ _ _ _ _) fun _ => CostIs.pure _) (by
      change (⟨47*n,47*n⟩ : Count) + (⟨47,47⟩ + ⟨0,0⟩) = ⟨47*(n+1),47*(n+1)⟩
      simp only [count_add_mk]; congr 1 <;> omega)

def sparseGrid {n : Nat} (xs : Vector SparsePair n) (ss : Vector (Word 39) n) : {m : Nat} →
    Vector SparsePair m → Vector (Word 39) m → Circuit K (Vector (Vector (Word 16) n) m)
  | 0, _, _ => pure #v[]
  | m+1, us, rs => do
    let lo ← sparseGrid xs ss us.pop rs.pop
    let hi ← sparseRow us[m] rs[m] xs ss
    pure (lo.push hi)

theorem sparseGrid_cost {n : Nat} (xs : Vector SparsePair n) (ss : Vector (Word 39) n) : ∀ {m : Nat}
    (us : Vector SparsePair m) (rs : Vector (Word 39) m),
    CostIs (sparseGrid xs ss us rs) ⟨47*n*m,47*n*m⟩
  | 0, _, _ => CostIs.pure _
  | m+1, us, rs => costIs_eq
    (CostIs.bind (sparseGrid_cost xs ss us.pop rs.pop) fun _ =>
      CostIs.bind (sparseRow_cost us[m] rs[m] xs ss) fun _ => CostIs.pure _) (by
      change (⟨47*n*m,47*n*m⟩ : Count) + (⟨47*n,47*n⟩ + ⟨0,0⟩) = ⟨47*n*(m+1),47*n*(m+1)⟩
      simp only [count_add_mk, Nat.mul_succ, Nat.add_zero])

def sparseFullGrid {n m : Nat} (xs : Vector SparsePair n) (us : Vector SparsePair m) := do
  let ss ← sparseCorrections innerTableCorrection xs
  let rs ← sparseCorrections innerRequestCorrection us
  sparseGrid xs ss us rs

theorem sparseFullGrid_cost {n m : Nat} (xs : Vector SparsePair n) (us : Vector SparsePair m) :
    CostIs (sparseFullGrid xs us) ⟨39*n+39*m+47*n*m,39*n+39*m+47*n*m⟩ := by
  unfold sparseFullGrid
  apply costIs_eq (CostIs.bind (sparseCorrections_cost _ innerTableCorrection_cost xs) fun ss =>
    CostIs.bind (sparseCorrections_cost _ innerRequestCorrection_cost us) fun rs => sparseGrid_cost xs ss us rs)
  simp only [count_add_mk, Nat.add_assoc]

end GF2BatchTileTree
