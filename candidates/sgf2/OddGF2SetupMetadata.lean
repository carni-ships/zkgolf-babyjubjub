import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.GF2Core
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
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
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
import Solution.BabyJubJubScalarMulGF2.OddGF2Setup


section



namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2MontHelpers GF2Core GF2RnsVec GF2RnsOps GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsStep NineRow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def OddGridProp (Q : RnsVal → Prop) (T : Vector (RnsVal × RnsVal) 8) : Prop :=
  ∀ i : Fin 8, Q T[i].1 ∧ Q T[i].2

def OddSetupAffine (g : OddGridOutput) : Prop :=
  AffineMR g.a10 ∧ AffineMR g.a30 ∧ AffineMR g.a11 ∧ AffineMR g.a31 ∧ AffineMR g.a12 ∧ AffineMR g.a32 ∧ AffineMR g.a13 ∧ AffineMR g.a33

def OddSetupReads (n : ℕ) (g : OddGridOutput) : Prop :=
  ReadsMR n g.a10 ∧ ReadsMR n g.a30 ∧ ReadsMR n g.a11 ∧ ReadsMR n g.a31 ∧ ReadsMR n g.a12 ∧ ReadsMR n g.a32 ∧ ReadsMR n g.a13 ∧ ReadsMR n g.a33

def oddSetupElab : ℕ := 8 * rnsAddElab

theorem oddSetup_elab (g : OddGridOutput) : ElabSpec (oddSetup g) oddSetupElab := by
  unfold oddSetup
  exact (ElabSpec.bind (rnsAdd_elab _ _) fun y10 =>
    ElabSpec.bind (rnsAdd_elab _ _) fun y30 =>
    ElabSpec.bind (rnsAdd_elab _ _) fun y11 =>
    ElabSpec.bind (rnsAdd_elab _ _) fun y31 =>
    ElabSpec.bind (rnsAdd_elab _ _) fun y12 =>
    ElabSpec.bind (rnsAdd_elab _ _) fun y32 =>
    ElabSpec.bind (rnsAdd_elab _ _) fun y13 =>
    ElabSpec.bind (rnsAdd_elab _ _) fun y33 =>
    ElabSpec.pure _).eq (by unfold oddSetupElab; omega)

theorem oddSetup_checked {aff : Prop} (g : OddGridOutput) (hg : aff → OddSetupAffine g) :
    Checked aff (oddSetup g) (OddGridProp RnsAffine) := by
  unfold oddSetup
  refine Checked.bind (rnsAdd_checked (fun h => (hg h).1.2.2.2.2) (fun _ => constRns_affine _)) fun y10 hy10 => ?_
  refine Checked.bind (rnsAdd_checked (fun h => (hg h).2.1.2.2.2.2) (fun _ => constRns_affine _)) fun y30 hy30 => ?_
  refine Checked.bind (rnsAdd_checked (fun h => (hg h).2.2.1.2.2.2.2) (fun _ => constRns_affine _)) fun y11 hy11 => ?_
  refine Checked.bind (rnsAdd_checked (fun h => (hg h).2.2.2.1.2.2.2.2) (fun _ => constRns_affine _)) fun y31 hy31 => ?_
  refine Checked.bind (rnsAdd_checked (fun h => (hg h).2.2.2.2.1.2.2.2.2) (fun _ => constRns_affine _)) fun y12 hy12 => ?_
  refine Checked.bind (rnsAdd_checked (fun h => (hg h).2.2.2.2.2.1.2.2.2.2) (fun _ => constRns_affine _)) fun y32 hy32 => ?_
  refine Checked.bind (rnsAdd_checked (fun h => (hg h).2.2.2.2.2.2.1.2.2.2.2) (fun _ => constRns_affine _)) fun y13 hy13 => ?_
  refine Checked.bind (rnsAdd_checked (fun h => (hg h).2.2.2.2.2.2.2.2.2.2.2) (fun _ => constRns_affine _)) fun y33 hy33 => ?_
  apply Checked.pure
  intro h i
  rcases hg h with ⟨h10,h30,h11,h31,h12,h32,h13,h33⟩
  fin_cases i <;> simp_all [Vector.getElem_mk]
  all_goals first | exact h10.2.2.2.1 | exact h30.2.2.2.1 | exact h11.2.2.2.1 | exact h31.2.2.2.1 | exact h12.2.2.2.1 | exact h32.2.2.2.1 | exact h13.2.2.2.1 | exact h33.2.2.2.1

theorem oddSetup_safe {k : ℕ} (g : OddGridOutput) (hg : OddSetupReads k g) :
    Safe k (oddSetup g) (fun m T => OddGridProp (RnsReads m) T) := by
  rcases hg with ⟨h10,h30,h11,h31,h12,h32,h13,h33⟩
  unfold oddSetup
  refine Safe.bind (rnsAdd_safe ((readsMR_mono h10 (by omega)).2.2.2.2) (constRns_reads _ _)) fun m1 hm1 y10 hy10 => ?_
  refine Safe.bind (rnsAdd_safe ((readsMR_mono h30 (by omega)).2.2.2.2) (constRns_reads _ _)) fun m2 hm2 y30 hy30 => ?_
  refine Safe.bind (rnsAdd_safe ((readsMR_mono h11 (by omega)).2.2.2.2) (constRns_reads _ _)) fun m3 hm3 y11 hy11 => ?_
  refine Safe.bind (rnsAdd_safe ((readsMR_mono h31 (by omega)).2.2.2.2) (constRns_reads _ _)) fun m4 hm4 y31 hy31 => ?_
  refine Safe.bind (rnsAdd_safe ((readsMR_mono h12 (by omega)).2.2.2.2) (constRns_reads _ _)) fun m5 hm5 y12 hy12 => ?_
  refine Safe.bind (rnsAdd_safe ((readsMR_mono h32 (by omega)).2.2.2.2) (constRns_reads _ _)) fun m6 hm6 y32 hy32 => ?_
  refine Safe.bind (rnsAdd_safe ((readsMR_mono h13 (by omega)).2.2.2.2) (constRns_reads _ _)) fun m7 hm7 y13 hy13 => ?_
  refine Safe.bind (rnsAdd_safe ((readsMR_mono h33 (by omega)).2.2.2.2) (constRns_reads _ _)) fun m8 hm8 y33 hy33 => ?_
  apply Safe.pure
  intro m hm i
  have h10 := readsMR_mono h10 (by omega : k ≤ m)
  have h30 := readsMR_mono h30 (by omega : k ≤ m)
  have h11 := readsMR_mono h11 (by omega : k ≤ m)
  have h31 := readsMR_mono h31 (by omega : k ≤ m)
  have h12 := readsMR_mono h12 (by omega : k ≤ m)
  have h32 := readsMR_mono h32 (by omega : k ≤ m)
  have h13 := readsMR_mono h13 (by omega : k ≤ m)
  have h33 := readsMR_mono h33 (by omega : k ≤ m)
  have hy10 := rnsReads_mono (by omega : m1 ≤ m) hy10
  have hy30 := rnsReads_mono (by omega : m2 ≤ m) hy30
  have hy11 := rnsReads_mono (by omega : m3 ≤ m) hy11
  have hy31 := rnsReads_mono (by omega : m4 ≤ m) hy31
  have hy12 := rnsReads_mono (by omega : m5 ≤ m) hy12
  have hy32 := rnsReads_mono (by omega : m6 ≤ m) hy32
  have hy13 := rnsReads_mono (by omega : m7 ≤ m) hy13
  have hy33 := rnsReads_mono (by omega : m8 ≤ m) hy33
  fin_cases i <;> simp_all [Vector.getElem_mk]
  all_goals first | exact h10.2.2.2.1 | exact h30.2.2.2.1 | exact h11.2.2.2.1 | exact h31.2.2.2.1 | exact h12.2.2.2.1 | exact h32.2.2.2.1 | exact h13.2.2.2.1 | exact h33.2.2.2.1
end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2MontHelpers GF2RnsVec GF2RnsOps GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep NineRow
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000












end GF2BatchTileTree

end
