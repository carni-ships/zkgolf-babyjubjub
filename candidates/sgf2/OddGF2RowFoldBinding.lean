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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTop
import Solution.BabyJubJubScalarMulGF2.OddGF2TopInclusiveFold


section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Batch WeierTable17 GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Two indices giving the same one-hot flag word must be equal. -/
theorem oddOneHot_unique (e : Environment K) (w : Word 8) (d f : Fin 8)
    (hd : ∀ i (hi : i < 8), w[i].eval e = if i = d.val then 1 else 0)
    (hf : ∀ i (hi : i < 8), w[i].eval e = if i = f.val then 1 else 0) : d = f := by
  have h := (hd d.val d.isLt).symm.trans (hf d.val d.isLt)
  by_contra hn
  have hn' : d.val ≠ f.val := by intro he; exact hn (Fin.ext he)
  simp [hn'] at h

end GF2BatchTileTree

end

section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- Two row functions specified by the same one-hot flag words coincide. -/
theorem oddOneHot_rows_unique (e : Environment K) (flags : Fin 63 → Word 8)
    (r s : Fin 63 → Fin 8)
    (hr : ∀ j : Fin 63, ∀ i (hi : i < 8), (flags j)[i].eval e = if i = (r j).val then 1 else 0)
    (hs : ∀ j : Fin 63, ∀ i (hi : i < 8), (flags j)[i].eval e = if i = (s j).val then 1 else 0) :
    r = s := by
  funext j
  exact oddOneHot_unique e (flags j) (r j) (s j) (hr j) (hs j)

/-- For a lower selector request, the semantic row and folded list row
    coincide when both describe the same one-hot flag word. -/
theorem oddOneHot_fold_row (e : Environment K) (w : Word 8) (row : Fin 8)
    (rows : List (Fin 8 × Wire)) (hlen : rows.length = 62) (r : Fin 63) (hp : 0 < r.val)
    (hr : ∀ i (hi : i < 8), w[i].eval e = if i = row.val then 1 else 0)
    (hf : ∀ i (hi : i < 8), w[i].eval e = if i = (rows[62-r.val]'(by omega)).1.val then 1 else 0) :
    row = (rows[62-r.val]'(by omega)).1 :=
  oddOneHot_unique e w row (rows[62-r.val]'(by omega)).1 hr hf
end GF2BatchTileTree

end
