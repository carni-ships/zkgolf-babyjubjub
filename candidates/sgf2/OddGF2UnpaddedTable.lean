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
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core GF2Arith NineRow GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem oddPackedTable_x549 (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8)
    (d : ℕ) (hd : d < 8) :
    sliceWord 0 549 (oddPackedTable g T)[d] = packRnsFields T[d].1 := by
  have hp := congrArg (sliceWord 0 549) (oddPackedTable_x g T d hd)
  rw [oddRnsPack_unpad] at hp
  apply Vector.ext
  intro i hi
  have he := congrArg (fun (w : Word 549) => w[i]) hp
  simpa only [sliceWord, Vector.getElem_ofFn, dif_pos (show i < 550 by omega), dif_pos (show i < 1134 by omega),
    dif_pos (show 0+i < 550 by omega),
    dif_pos (show 0+i < 1134 by omega), Nat.zero_add] using he

theorem oddPackedTable_y549 (g : OddGridOutput) (T : Vector (RnsVal × RnsVal) 8)
    (d : ℕ) (hd : d < 8) :
    sliceWord 550 549 (oddPackedTable g T)[d] = packRnsFields T[d].2 := by
  have hp := congrArg (sliceWord 0 549) (oddPackedTable_y g T d hd)
  rw [oddRnsPack_unpad] at hp
  apply Vector.ext
  intro i hi
  have he := congrArg (fun (w : Word 549) => w[i]) hp
  simpa only [sliceWord, Vector.getElem_ofFn, dif_pos (show i < 550 by omega), dif_pos (show i < 1134 by omega),
    dif_pos (show 0+i < 550 by omega),
    dif_pos (show 550+i < 1134 by omega), Nat.zero_add] using he
end GF2BatchTileTree
