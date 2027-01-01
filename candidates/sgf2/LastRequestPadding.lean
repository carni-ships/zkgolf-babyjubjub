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
import Solution.BabyJubJubScalarMulGF2.OddGF2PackedPort
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
import Solution.BabyJubJubScalarMulGF2.SparseGrid
import Solution.BabyJubJubScalarMulGF2.Tile4Pilot

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem oddPackedTable_pad549 (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8) (d : Fin 8) :
    (oddPackedTable g T)[d.val][549] = 0 := by
  simp [oddPackedTable, oddPack, oddPairPack, oddRnsPack]

theorem oddPackedTable_pad1099 (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8) (d : Fin 8) :
    (oddPackedTable g T)[d.val][1099] = 0 := by
  simp [oddPackedTable, oddPack, oddPairPack, oddRnsPack]

theorem eight63Reqs_last_row_zero (e : Environment K) (flags : Eight63Flags) (i : Fin 16)
    (hi : 12 ≤ i.val) :
    Expression.eval e ((eight63Reqs flags)[15].1[i.val]) = 0 ∧
    Expression.eval e ((eight63Reqs flags)[15].2[i.val]) = 0 := by
  simp [eight63Reqs, Expression.eval, show ¬ 4 * 15 + i.val / 4 < 63 by omega]

theorem eight63Tables_last_padding (e : Environment K) (T : Eight63Table)
    (i : Fin 16) (hi : 2 ≤ i.val % 4) :
    Expression.eval e ((eight63Tables T)[283].1[i.val]) = 0 ∧
    Expression.eval e ((eight63Tables T)[283].2[i.val]) = 0 := by
  simp [eight63Tables, Expression.eval, show ¬ 4 * 283 + i.val % 4 < 1134 by omega]

theorem eight63Tables_pad549 (e : Environment K) (T : Eight63Table)
    (h : ∀ d : Fin 8, T[d.val][549] = 0) (i : Fin 16) (hi : i.val % 4 = 1) :
    Expression.eval e ((eight63Tables T)[137].1[i.val]) = 0 ∧
    Expression.eval e ((eight63Tables T)[137].2[i.val]) = 0 := by
  have hrow (d : Nat) (hd : d < 8) : T[d][549] = 0 := h ⟨d, hd⟩
  have h0 : T[i.val / 4][549] = 0 := hrow _ (by have := i.isLt; omega)
  have h1 : T[4 + i.val / 4][549] = 0 := hrow _ (by have := i.isLt; omega)
  have h7 : T[7][549] = 0 := hrow _ (by omega)
  simp only [eight63Tables, Vector.getElem_ofFn, hi, show 4 * 137 + 1 = 549 by rfl,
    show 549 < 1134 by omega, dite_true]
  split <;> simp_all [Expression.eval]

theorem eight63Tables_pad1099 (e : Environment K) (T : Eight63Table)
    (h : ∀ d : Fin 8, T[d.val][1099] = 0) (i : Fin 16) (hi : i.val % 4 = 3) :
    Expression.eval e ((eight63Tables T)[274].1[i.val]) = 0 ∧
    Expression.eval e ((eight63Tables T)[274].2[i.val]) = 0 := by
  have hrow (d : Nat) (hd : d < 8) : T[d][1099] = 0 := h ⟨d, hd⟩
  have h0 : T[i.val / 4][1099] = 0 := hrow _ (by have := i.isLt; omega)
  have h1 : T[4 + i.val / 4][1099] = 0 := hrow _ (by have := i.isLt; omega)
  have h7 : T[7][1099] = 0 := hrow _ (by omega)
  simp only [eight63Tables, Vector.getElem_ofFn, hi, show 4 * 274 + 3 = 1099 by rfl,
    show 1099 < 1134 by omega, dite_true]
  split <;> simp_all [Expression.eval]

theorem oddPackedTables_pad549 (e : Environment K) (g : OddGridOutput)
    (T : Vector (RnsVal × RnsVal) 8) (i : Fin 16) (hi : i.val % 4 = 1) :
    Expression.eval e ((eight63Tables (oddPackedTable g T))[137].1[i.val]) = 0 ∧
    Expression.eval e ((eight63Tables (oddPackedTable g T))[137].2[i.val]) = 0 :=
  eight63Tables_pad549 e _ (oddPackedTable_pad549 g T) i hi

theorem oddPackedTables_pad1099 (e : Environment K) (g : OddGridOutput)
    (T : Vector (RnsVal × RnsVal) 8) (i : Fin 16) (hi : i.val % 4 = 3) :
    Expression.eval e ((eight63Tables (oddPackedTable g T))[274].1[i.val]) = 0 ∧
    Expression.eval e ((eight63Tables (oddPackedTable g T))[274].2[i.val]) = 0 :=
  eight63Tables_pad1099 e _ (oddPackedTable_pad1099 g T) i hi

theorem lastRequest_correction_zero (e : Environment K) (flags : Eight63Flags) :
    ∀ j : Fin 47, j.val = 13 ∨ j.val = 14 ∨ j.val = 22 ∨ j.val = 40 →
    Expression.eval e ((r47Left (eight63Reqs flags)[15].1)[j.val]) *
      Expression.eval e ((r47Left (eight63Reqs flags)[15].2)[j.val]) = 0 := by
  intro j hj
  have h12 := (eight63Reqs_last_row_zero e flags 12 (by decide)).1
  have h13 := (eight63Reqs_last_row_zero e flags 13 (by decide)).1
  have h14 := (eight63Reqs_last_row_zero e flags 14 (by decide)).1
  have h15 := (eight63Reqs_last_row_zero e flags 15 (by decide)).1
  have hb3 : Expression.eval e ((eight63Reqs flags)[15].2[3]) = 0 := by
    simp [eight63Reqs, Expression.eval]
  have hb12 := (eight63Reqs_last_row_zero e flags 12 (by decide)).2
  have hb14 := (eight63Reqs_last_row_zero e flags 14 (by decide)).2
  have hb15 := (eight63Reqs_last_row_zero e flags 15 (by decide)).2
  change Expression.eval e ((eight63Reqs flags)[15].1[12]) = 0 at h12
  change Expression.eval e ((eight63Reqs flags)[15].1[14]) = 0 at h14
  change Expression.eval e ((eight63Reqs flags)[15].2[12]) = 0 at hb12
  change Expression.eval e ((eight63Reqs flags)[15].2[14]) = 0 at hb14
  change Expression.eval e ((eight63Reqs flags)[15].2[15]) = 0 at hb15
  rcases hj with h | h | h | h <;>
    simp (config := { decide := true }) only [h, r47Left, Vector.getElem_ofFn, ↓reduceIte, Expression.eval,
      h12, h13, h14, h15, hb3, hb12, hb14, hb15, zero_add, add_zero, zero_mul, mul_zero]

theorem table137_correction_zero (e : Environment K) (T : Eight63Table) (h : ∀ d : Fin 8, T[d.val][549] = 0) :
    ∀ j : Fin 47, (j.val = 14 ∨ j.val = 18 ∨ j.val = 28 ∨ j.val = 46) →
    Expression.eval e ((r47Right (eight63Tables T)[137].1)[j.val]) *
      Expression.eval e ((r47Right (eight63Tables T)[137].2)[j.val]) = 0 := by
  intro j hj
  have x1 := (eight63Tables_pad549 e T h 1 (by decide)).1
  change Expression.eval e ((eight63Tables T)[137].1[1]) = 0 at x1
  have y1 := (eight63Tables_pad549 e T h 1 (by decide)).2
  change Expression.eval e ((eight63Tables T)[137].2[1]) = 0 at y1
  have x5 := (eight63Tables_pad549 e T h 5 (by decide)).1
  change Expression.eval e ((eight63Tables T)[137].1[5]) = 0 at x5
  have y5 := (eight63Tables_pad549 e T h 5 (by decide)).2
  change Expression.eval e ((eight63Tables T)[137].2[5]) = 0 at y5
  have x9 := (eight63Tables_pad549 e T h 9 (by decide)).1
  change Expression.eval e ((eight63Tables T)[137].1[9]) = 0 at x9
  have y9 := (eight63Tables_pad549 e T h 9 (by decide)).2
  change Expression.eval e ((eight63Tables T)[137].2[9]) = 0 at y9
  have x13 := (eight63Tables_pad549 e T h 13 (by decide)).1
  change Expression.eval e ((eight63Tables T)[137].1[13]) = 0 at x13
  have y13 := (eight63Tables_pad549 e T h 13 (by decide)).2
  change Expression.eval e ((eight63Tables T)[137].2[13]) = 0 at y13
  have y12 : Expression.eval e ((eight63Tables T)[137].2[12]) = 0 := by
    simp [eight63Tables, Expression.eval]
  have y14 : Expression.eval e ((eight63Tables T)[137].2[14]) = 0 := by
    simp [eight63Tables, Expression.eval]
  have y15 : Expression.eval e ((eight63Tables T)[137].2[15]) = 0 := by
    simp [eight63Tables, Expression.eval]
  rcases hj with hidx | hidx | hidx | hidx <;>
    simp (config := { decide := true }) only [hidx, r47Right, Vector.getElem_ofFn, ↓reduceIte, Expression.eval,
      x1, y1, x5, y5, x9, y9, x13, y13, y12, y14, y15, zero_add, add_zero, zero_mul, mul_zero]

theorem table274_correction_zero (e : Environment K) (T : Eight63Table) (h : ∀ d : Fin 8, T[d.val][1099] = 0) :
    ∀ j : Fin 47, (j.val = 27 ∨ j.val = 31 ∨ j.val = 35 ∨ j.val = 42) →
    Expression.eval e ((r47Right (eight63Tables T)[274].1)[j.val]) *
      Expression.eval e ((r47Right (eight63Tables T)[274].2)[j.val]) = 0 := by
  intro j hj
  have x3 := (eight63Tables_pad1099 e T h 3 (by decide)).1
  change Expression.eval e ((eight63Tables T)[274].1[3]) = 0 at x3
  have y3 := (eight63Tables_pad1099 e T h 3 (by decide)).2
  change Expression.eval e ((eight63Tables T)[274].2[3]) = 0 at y3
  have x7 := (eight63Tables_pad1099 e T h 7 (by decide)).1
  change Expression.eval e ((eight63Tables T)[274].1[7]) = 0 at x7
  have y7 := (eight63Tables_pad1099 e T h 7 (by decide)).2
  change Expression.eval e ((eight63Tables T)[274].2[7]) = 0 at y7
  have x11 := (eight63Tables_pad1099 e T h 11 (by decide)).1
  change Expression.eval e ((eight63Tables T)[274].1[11]) = 0 at x11
  have y11 := (eight63Tables_pad1099 e T h 11 (by decide)).2
  change Expression.eval e ((eight63Tables T)[274].2[11]) = 0 at y11
  have x15 := (eight63Tables_pad1099 e T h 15 (by decide)).1
  change Expression.eval e ((eight63Tables T)[274].1[15]) = 0 at x15
  have y15 := (eight63Tables_pad1099 e T h 15 (by decide)).2
  change Expression.eval e ((eight63Tables T)[274].2[15]) = 0 at y15
  have y12 : Expression.eval e ((eight63Tables T)[274].2[12]) = 0 := by
    simp [eight63Tables, Expression.eval]
  have y13 : Expression.eval e ((eight63Tables T)[274].2[13]) = 0 := by
    simp [eight63Tables, Expression.eval]
  have y14 : Expression.eval e ((eight63Tables T)[274].2[14]) = 0 := by
    simp [eight63Tables, Expression.eval]
  rcases hj with hidx | hidx | hidx | hidx <;>
    simp (config := { decide := true }) only [hidx, r47Right, Vector.getElem_ofFn, ↓reduceIte, Expression.eval,
      x3, y3, x7, y7, x11, y11, x15, y15, y12, y13, y14, zero_add, add_zero, zero_mul, mul_zero]

theorem table283_correction_zero (e : Environment K) (T : Eight63Table) :
    ∀ j : Fin 47, (j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 27 ∨ j.val = 31 ∨ j.val = 33 ∨ j.val = 35 ∨ j.val = 41 ∨ j.val = 42 ∨ j.val = 43) →
    Expression.eval e ((r47Right (eight63Tables T)[283].1)[j.val]) *
      Expression.eval e ((r47Right (eight63Tables T)[283].2)[j.val]) = 0 := by
  intro j hj
  have x2 := (eight63Tables_last_padding e T 2 (by decide)).1
  change Expression.eval e ((eight63Tables T)[283].1[2]) = 0 at x2
  have y2 := (eight63Tables_last_padding e T 2 (by decide)).2
  change Expression.eval e ((eight63Tables T)[283].2[2]) = 0 at y2
  have x3 := (eight63Tables_last_padding e T 3 (by decide)).1
  change Expression.eval e ((eight63Tables T)[283].1[3]) = 0 at x3
  have y3 := (eight63Tables_last_padding e T 3 (by decide)).2
  change Expression.eval e ((eight63Tables T)[283].2[3]) = 0 at y3
  have x6 := (eight63Tables_last_padding e T 6 (by decide)).1
  change Expression.eval e ((eight63Tables T)[283].1[6]) = 0 at x6
  have y6 := (eight63Tables_last_padding e T 6 (by decide)).2
  change Expression.eval e ((eight63Tables T)[283].2[6]) = 0 at y6
  have x7 := (eight63Tables_last_padding e T 7 (by decide)).1
  change Expression.eval e ((eight63Tables T)[283].1[7]) = 0 at x7
  have y7 := (eight63Tables_last_padding e T 7 (by decide)).2
  change Expression.eval e ((eight63Tables T)[283].2[7]) = 0 at y7
  have x10 := (eight63Tables_last_padding e T 10 (by decide)).1
  change Expression.eval e ((eight63Tables T)[283].1[10]) = 0 at x10
  have y10 := (eight63Tables_last_padding e T 10 (by decide)).2
  change Expression.eval e ((eight63Tables T)[283].2[10]) = 0 at y10
  have x11 := (eight63Tables_last_padding e T 11 (by decide)).1
  change Expression.eval e ((eight63Tables T)[283].1[11]) = 0 at x11
  have y11 := (eight63Tables_last_padding e T 11 (by decide)).2
  change Expression.eval e ((eight63Tables T)[283].2[11]) = 0 at y11
  have x14 := (eight63Tables_last_padding e T 14 (by decide)).1
  change Expression.eval e ((eight63Tables T)[283].1[14]) = 0 at x14
  have y14 := (eight63Tables_last_padding e T 14 (by decide)).2
  change Expression.eval e ((eight63Tables T)[283].2[14]) = 0 at y14
  have x15 := (eight63Tables_last_padding e T 15 (by decide)).1
  change Expression.eval e ((eight63Tables T)[283].1[15]) = 0 at x15
  have y15 := (eight63Tables_last_padding e T 15 (by decide)).2
  change Expression.eval e ((eight63Tables T)[283].2[15]) = 0 at y15
  have y12 : Expression.eval e ((eight63Tables T)[283].2[12]) = 0 := by
    simp [eight63Tables, Expression.eval]
  have y13 : Expression.eval e ((eight63Tables T)[283].2[13]) = 0 := by
    simp [eight63Tables, Expression.eval]
  rcases hj with hidx | hidx | hidx | hidx | hidx | hidx | hidx | hidx | hidx | hidx | hidx <;>
    simp (config := { decide := true }) only [hidx, r47Right, Vector.getElem_ofFn, ↓reduceIte, Expression.eval,
      x2, y2, x3, y3, x6, y6, x7, y7, x10, y10, x11, y11, x14, y14, x15, y15, y12, y13, zero_add, add_zero, zero_mul, mul_zero]

theorem oddPackedTable137_correction_zero (e : Environment K) (g : OddGridOutput)
    (T : Vector (RnsVal × RnsVal) 8) (j : Fin 47)
    (hj : j.val = 14 ∨ j.val = 18 ∨ j.val = 28 ∨ j.val = 46) :
    Expression.eval e ((r47Right (eight63Tables (oddPackedTable g T))[137].1)[j.val]) *
      Expression.eval e ((r47Right (eight63Tables (oddPackedTable g T))[137].2)[j.val]) = 0 :=
  table137_correction_zero e _ (oddPackedTable_pad549 g T) j hj

theorem oddPackedTable274_correction_zero (e : Environment K) (g : OddGridOutput)
    (T : Vector (RnsVal × RnsVal) 8) (j : Fin 47)
    (hj : j.val = 27 ∨ j.val = 31 ∨ j.val = 35 ∨ j.val = 42) :
    Expression.eval e ((r47Right (eight63Tables (oddPackedTable g T))[274].1)[j.val]) *
      Expression.eval e ((r47Right (eight63Tables (oddPackedTable g T))[274].2)[j.val]) = 0 :=
  table274_correction_zero e _ (oddPackedTable_pad1099 g T) j hj

theorem lastRequest_correction_duplicates (e : Environment K) (flags : Eight63Flags) :
    let A := (eight63Reqs flags)[15].1
    let B := (eight63Reqs flags)[15].2
    let r := fun j : Fin 47 => Expression.eval e ((r47Left A)[j.val]) *
      Expression.eval e ((r47Left B)[j.val])
    r 8 = r 38 ∧ r 9 = r 38 ∧ r 10 = r 38 ∧ r 18 = r 28 ∧ r 21 = r 33 := by
  dsimp only
  have h1_12 := (eight63Reqs_last_row_zero e flags 12 (by decide)).1
  change Expression.eval e ((eight63Reqs flags)[15].1[12]) = 0 at h1_12
  have h1_13 := (eight63Reqs_last_row_zero e flags 13 (by decide)).1
  change Expression.eval e ((eight63Reqs flags)[15].1[13]) = 0 at h1_13
  have h1_14 := (eight63Reqs_last_row_zero e flags 14 (by decide)).1
  change Expression.eval e ((eight63Reqs flags)[15].1[14]) = 0 at h1_14
  have h1_15 := (eight63Reqs_last_row_zero e flags 15 (by decide)).1
  change Expression.eval e ((eight63Reqs flags)[15].1[15]) = 0 at h1_15
  have h2_12 := (eight63Reqs_last_row_zero e flags 12 (by decide)).2
  change Expression.eval e ((eight63Reqs flags)[15].2[12]) = 0 at h2_12
  have h2_13 := (eight63Reqs_last_row_zero e flags 13 (by decide)).2
  change Expression.eval e ((eight63Reqs flags)[15].2[13]) = 0 at h2_13
  have h2_14 := (eight63Reqs_last_row_zero e flags 14 (by decide)).2
  change Expression.eval e ((eight63Reqs flags)[15].2[14]) = 0 at h2_14
  have h2_15 := (eight63Reqs_last_row_zero e flags 15 (by decide)).2
  change Expression.eval e ((eight63Reqs flags)[15].2[15]) = 0 at h2_15
  have hb3 : Expression.eval e ((eight63Reqs flags)[15].2[3]) = 0 := by
    simp [eight63Reqs, Expression.eval]
  have hb7 : Expression.eval e ((eight63Reqs flags)[15].2[7]) = 0 := by
    simp [eight63Reqs, Expression.eval]
  have hb11 : Expression.eval e ((eight63Reqs flags)[15].2[11]) = 0 := by
    simp [eight63Reqs, Expression.eval]
  simp (config := { decide := true }) only [r47Left, Vector.getElem_ofFn, ↓reduceIte,
    Expression.eval, h1_12, h1_13, h1_14, h1_15, h2_12, h2_13, h2_14, h2_15,
    hb3, hb7, hb11, zero_add, add_zero]

end GF2BatchTileTree
