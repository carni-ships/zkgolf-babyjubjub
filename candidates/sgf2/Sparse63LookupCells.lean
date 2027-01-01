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
import Solution.BabyJubJubScalarMulGF2.OuterIdentity
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.SparseGrid


section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem eight63Reqs_first_cell (f : Eight63Flags) (r k : ℕ) (hr : r < 63) (hk : k < 4) :
    ((eight63Reqs f)[r/4].1)[4*(r%4)+k]'(by omega) = f[r][k] := by
  have hd : (4*(r%4)+k)/4 = r%4 := by omega
  have hm : (4*(r%4)+k)%4 = k := by omega
  have he : 4*(r/4)+r%4 = r := by omega
  simp [eight63Reqs, hd, hm, he, hr]

theorem eight63Reqs_second_cell (f : Eight63Flags) (r k : ℕ) (hr : r < 63) (hk : k < 3) :
    ((eight63Reqs f)[r/4].2)[4*(r%4)+k]'(by omega) = f[r][4+k] := by
  have hd : (4*(r%4)+k)/4 = r%4 := by omega
  have hm : (4*(r%4)+k)%4 = k := by omega
  have he : 4*(r/4)+r%4 = r := by omega
  simp [eight63Reqs, hd, hm, he, hr, hk]

theorem eight63Reqs_second_pad (f : Eight63Flags) (r : ℕ) (hr : r < 63) :
    ((eight63Reqs f)[r/4].2)[4*(r%4)+3]'(by omega) = 0 := by
  have hm : (4*(r%4)+3)%4 = 3 := by omega
  simp [eight63Reqs, hm]

theorem eight63Tables_first_cell (T : Eight63Table) (c k : ℕ) (hc : c < 1134) (hk : k < 4) :
    ((eight63Tables T)[c/4].1)[4*k+c%4]'(by omega) = T[k][c] + T[7][c] := by
  have hd : (4*k+c%4)/4 = k := by omega
  have hm : (4*k+c%4)%4 = c%4 := by omega
  have he : 4*(c/4)+c%4 = c := by omega
  simp [eight63Tables, hd, hm, he, hc]

theorem eight63Tables_second_cell (T : Eight63Table) (c k : ℕ) (hc : c < 1134) (hk : k < 3) :
    ((eight63Tables T)[c/4].2)[4*k+c%4]'(by omega) = T[4+k][c] + T[7][c] := by
  have hd : (4*k+c%4)/4 = k := by omega
  have hm : (4*k+c%4)%4 = c%4 := by omega
  have he : 4*(c/4)+c%4 = c := by omega
  simp [eight63Tables, hd, hm, he, hc, hk]

theorem eight63Tables_second_pad (T : Eight63Table) (c : ℕ) (hc : c < 1134) :
    ((eight63Tables T)[c/4].2)[12+c%4]'(by omega) = 0 := by
  have hd : (12+c%4)/4 = 3 := by omega
  simp [eight63Tables, hd]
end GF2BatchTileTree

end

section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2
open GF2Batch GF2Core WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def eight63SelectedCell (T : Eight63Table) (out : Vector (Vector (Word 16) 284) 16)
    (r c : ℕ) (hr : r < 63) (hc : c < 1134) : Wire :=
  ((out[r/4]'(by omega))[c/4]'(by omega))[4*(r%4)+c%4]'(by omega) + T[7][c]

theorem eight63SelectedCell_result (e : Environment K) (T : Eight63Table) (f : Eight63Flags)
    (out : Vector (Vector (Word 16) 284) 16)
    (h : sparseGridResult e (eight63Tables T) (eight63Reqs f) out)
    (r c : ℕ) (hr : r < 63) (hc : c < 1134) :
    (eight63SelectedCell T out r c hr hc).eval e =
      ((f[r][0]).eval e * (T[0][c] + T[7][c]).eval e + (f[r][4]).eval e * (T[4][c] + T[7][c]).eval e) +
      ((f[r][1]).eval e * (T[1][c] + T[7][c]).eval e + (f[r][5]).eval e * (T[5][c] + T[7][c]).eval e) +
      ((f[r][2]).eval e * (T[2][c] + T[7][c]).eval e + (f[r][6]).eval e * (T[6][c] + T[7][c]).eval e) +
      (f[r][3]).eval e * (T[3][c] + T[7][c]).eval e + (T[7][c]).eval e := by
  have hh := tileResult_at e _ _ _ _ _ (h (r/4) (by omega) (c/4) (by omega)) ⟨r%4, by omega⟩ ⟨c%4, by omega⟩
  have a0 := eight63Reqs_first_cell f r 0 hr (by omega)
  have a1 := eight63Reqs_first_cell f r 1 hr (by omega)
  have a2 := eight63Reqs_first_cell f r 2 hr (by omega)
  have a3 := eight63Reqs_first_cell f r 3 hr (by omega)
  have b0 := eight63Reqs_second_cell f r 0 hr (by omega)
  have b1 := eight63Reqs_second_cell f r 1 hr (by omega)
  have b2 := eight63Reqs_second_cell f r 2 hr (by omega)
  have bp := eight63Reqs_second_pad f r hr
  have x0 := eight63Tables_first_cell T c 0 hc (by omega)
  have x1 := eight63Tables_first_cell T c 1 hc (by omega)
  have x2 := eight63Tables_first_cell T c 2 hc (by omega)
  have x3 := eight63Tables_first_cell T c 3 hc (by omega)
  have y0 := eight63Tables_second_cell T c 0 hc (by omega)
  have y1 := eight63Tables_second_cell T c 1 hc (by omega)
  have y2 := eight63Tables_second_cell T c 2 hc (by omega)
  have yp := eight63Tables_second_pad T c hc
  simp only [tileIndex, Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.isValue, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero, Nat.zero_add] at hh a0 a1 a2 a3 b0 b1 b2 bp x0 x1 x2 x3 y0 y1 y2 yp
  simp only [Fin.getElem_fin, Fin.val_ofNat] at hh
  norm_num at hh
  simp only [eight63SelectedCell, Expression.eval]
  rw [hh, a0, b0, x0, y0, a1, b1, x1, y1, a2, b2, x2, y2, a3, bp, x3, yp]
  simp [Expression.eval]
end GF2BatchTileTree

end
