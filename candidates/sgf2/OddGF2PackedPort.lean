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
import Solution.BabyJubJubScalarMulGF2.NineComplementFinal
import Solution.BabyJubJubScalarMulGF2.OddGF2SetupMetadata
import Solution.BabyJubJubScalarMulGF2.Sparse63SelectedSlices
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def oddXs (g : OddGridOutput) : Vector (Word 254) 8 :=
  #v[g.a10.1,g.a30.1,g.a11.1,g.a31.1,g.a12.1,g.a32.1,g.a13.1,g.a33.1]

def oddRnsPack (x : RnsVal) : Word 550 :=
  Vector.ofFn fun i => if h : i.val < 549 then (packRnsFields x)[i.val] else 0

theorem oddRnsPack_unpad (x : RnsVal) : sliceWord 0 549 (oddRnsPack x) = packRnsFields x := by
  apply Vector.ext
  intro i hi
  simp [sliceWord, oddRnsPack, hi, show i < 550 by omega]

def oddPairPack (x y : RnsVal) : Word 1100 :=
  Vector.ofFn fun i => if h : i.val < 550 then (oddRnsPack x)[i.val] else (oddRnsPack y)[i.val - 550]'(by omega)

def oddPack (p : RnsVal × RnsVal) (x : Word 254) : Word 1134 :=
  Vector.ofFn fun i => if h : i.val < 1100 then (oddPairPack p.1 p.2)[i.val] else x[i.val-880]'(by omega)

def oddPackedTable (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8) : Eight63Table :=
  Vector.ofFn fun i => oddPack T[i] (oddXs g)[i]

theorem oddPack_x (p : RnsVal × RnsVal) (x : Word 254) :
    sliceWord 0 550 (oddPack p x) = oddRnsPack p.1 := by
  apply Vector.ext
  intro i hi
  simp [sliceWord, oddPack, oddPairPack, show i < 1134 by omega, show i < 1100 by omega, hi]

theorem oddPack_y (p : RnsVal × RnsVal) (x : Word 254) :
    sliceWord 550 550 (oddPack p x) = oddRnsPack p.2 := by
  apply Vector.ext
  intro i hi
  simp [sliceWord, oddPack, oddPairPack, show 550 + i < 1100 by omega, show 550 + i < 1134 by omega,
    show ¬ 550 + i < 550 by omega]

theorem oddPack_high (p : RnsVal × RnsVal) (x : Word 254) :
    sliceWord 1100 34 (oddPack p x) = sliceWord 220 34 x := by
  apply Vector.ext
  intro i hi
  simp [sliceWord, oddPack, show ¬ 1100 + i < 1100 by omega, show 1100 + i < 1134 by omega,
    show 1100 + i - 880 = 220 + i by omega, show 220 + i < 254 by omega]

theorem oddPackedTable_x (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8)
    (d : ℕ) (hd : d < 8) :
    sliceWord 0 550 (oddPackedTable g T)[d] = oddRnsPack T[d].1 := by
  simp [oddPackedTable, oddPack_x]

theorem oddPackedTable_y (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8)
    (d : ℕ) (hd : d < 8) :
    sliceWord 550 550 (oddPackedTable g T)[d] = oddRnsPack T[d].2 := by
  simp [oddPackedTable, oddPack_y]

theorem oddPackedTable_high (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8)
    (d : ℕ) (hd : d < 8) :
    sliceWord 1100 34 (oddPackedTable g T)[d] = sliceWord 220 34 (oddXs g)[d] := by
  simp [oddPackedTable, oddPack_high]

end GF2BatchTileTree
