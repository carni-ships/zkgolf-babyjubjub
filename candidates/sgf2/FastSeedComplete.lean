import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FastSeedDef
import Solution.BabyJubJubScalarMulGF2.FastSeedFinite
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
import Solution.BabyJubJubScalarMulGF2.OddGF2GridBoundTopRows
import Solution.BabyJubJubScalarMulGF2.OddGF2Mux8Coordinates
import Solution.BabyJubJubScalarMulGF2.OddGF2SeedStartSound
import Solution.BabyJubJubScalarMulGF2.OddGF2SelectedGridRns
import Solution.BabyJubJubScalarMulGF2.OddGF2SignedRowTag
import Solution.BabyJubJubScalarMulGF2.SparseFullGridProof

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsOps GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsAdd WeierRnsStep NineRow
open GF2Batch WeierTable17 Solution.BabyJubJubScalarMulGF2.GF2MontHelpers GF2OddTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem soundJudge_and {env : Environment K} {α : Type} {c : Circuit K α}
    {p q : α → Prop} (hp : soundJudge env c p) (hq : soundJudge env c q) :
    soundJudge env c (fun a => p a ∧ q a) := by
  intro n h
  obtain ⟨hpv, hpr⟩ := hp n h
  obtain ⟨hqv, _⟩ := hq n h
  exact ⟨⟨hpv, hqv⟩, hpr⟩

private theorem completeJudge_and {env : ProverEnvironment K} {α : Type} {c : Circuit K α}
    {p q : α → Prop} (hp : completeJudge env c p) (hq : completeJudge env c q) :
    completeJudge env c (fun a => p a ∧ q a) := by
  intro n h
  obtain ⟨hpv, hpr⟩ := hp n h
  obtain ⟨hqv, _⟩ := hq n h
  exact ⟨⟨hpv, hqv⟩, hpr⟩

private theorem oddSeedSelect_coords_sound (e : Environment K) (out : OddGridBoundTopOutput) :
    soundJudge e (oddSeedSelectZero out)
      (fun raw => muxCoords e raw
        (mux8Chosen e (oddSeedFlagBits ((scalarFlags out.2.1.1 out.2.2.1.1)[0]))
          (Vector.ofFn fun i => project (oddGridCells out.1.1)[i]))) := by
  simpa only [oddSeedSelectZero, oddSeedBits] using
    mux8CoordsZero_sound e (oddSeedBits out)
      (Vector.ofFn fun i => project (oddGridCells out.1.1)[i])

private theorem oddSeedSelect_coords_complete (e : ProverEnvironment K) (out : OddGridBoundTopOutput) :
    completeJudge e (oddSeedSelectZero out)
      (fun raw => muxCoords e.toEnvironment raw
        (mux8Chosen e.toEnvironment (oddSeedFlagBits ((scalarFlags out.2.1.1 out.2.2.1.1)[0]))
          (Vector.ofFn fun i => project (oddGridCells out.1.1)[i]))) := by
  simpa only [oddSeedSelectZero, oddSeedBits] using
    mux8CoordsZero_complete e (oddSeedBits out)
      (Vector.ofFn fun i => project (oddGridCells out.1.1)[i])

theorem oddSelectedSeedStartFast_valid_complete (e : ProverEnvironment K) (P Q Qorig : Point)
    (a b : Word 126) (out : OddGridBoundTopOutput)
    (h : OddGridBoundTopFacts e.toEnvironment P Q Qorig a b out) (hP : OnCurve P) (hQ : OnCurve Q)
    (ann : TagAnn) :
    completeJudge e (oddSelectedSeedStartFast out) (fun start => ∃ d : Fin 8,
      (∀ i (hi : i < 8), (scalarFlags out.2.1.1 out.2.2.1.1)[0][i].eval e.toEnvironment =
        if i = d.val then 1 else 0) ∧
      ∃ B, Tagged (joint P Q (1 + 2 * (d.val % 2)) (d.val / 2)) B ∧
        WeierRnsWireValid e.toEnvironment B start) := by
  obtain ⟨d, hd⟩ := oddGridBoundTop_onehot e.toEnvironment P Q Qorig a b out h ⟨0, by decide⟩
  have hv : ∀ k : Fin 8, WeierWireValid e.toEnvironment (oddGridPoints P Q)[k] (project (oddGridCells out.1.1)[k]) :=
    fun k => project_valid (oddGridCells_valid e.toEnvironment P Q Qorig out.1.1 h.1 k)
  have hcells : ∀ k : Fin 8, WeierWireValid e.toEnvironment (oddGridPoints P Q)[k]
      ((Vector.ofFn fun i => project (oddGridCells out.1.1)[i])[k]) := by
    intro k; simpa using hv k
  have hinf : ∀ k : Fin 8, (project (oddGridCells out.1.1)[k]).2.2.eval e.toEnvironment = 0 :=
    fun k => weierWireValid_inf_zero (oddGridPoints_ne_zero P Q hP hQ ann k) (hv k)
  have hinfCells : ∀ k : Fin 8,
      ((Vector.ofFn fun i => project (oddGridCells out.1.1)[i])[k]).2.2.eval e.toEnvironment = 0 := by
    intro k; simpa using hinf k
  have hmuxValid : completeJudge e (oddSeedSelectZero out)
      (WeierWireValid e.toEnvironment (oddSeedMuxPoint e.toEnvironment (oddSeedBits out) (fun k => (oddGridPoints P Q)[k]))) := by
    simpa only [oddSeedSelectZero] using oddSeedMuxZero_complete e (oddSeedBits out)
      (Vector.ofFn fun i => project (oddGridCells out.1.1)[i])
      (fun k => (oddGridPoints P Q)[k]) hcells hinfCells
  have hmuxPoint : oddSeedMuxPoint e.toEnvironment (oddSeedBits out) (fun k => (oddGridPoints P Q)[k]) =
      (oddGridPoints P Q)[d] := by
    simpa only [oddSeedBits] using
      oddSeedMuxPoint_row e.toEnvironment ((scalarFlags out.2.1.1 out.2.2.1.1)[0]) d
        (fun k => (oddGridPoints P Q)[k]) hd
  have hvalid : completeJudge e (oddSeedSelectZero out) (WeierWireValid e.toEnvironment (oddGridPoints P Q)[d]) := by
    refine hmuxValid.weaken ?_
    intro raw hr
    simpa only [hmuxPoint] using hr
  have hcoords : completeJudge e (oddSeedSelectZero out)
      (fun raw => wordVal e.toEnvironment raw.1 = wordVal e.toEnvironment (project (oddGridCells out.1.1)[d]).1 ∧
        wordVal e.toEnvironment raw.2.1 = wordVal e.toEnvironment (project (oddGridCells out.1.1)[d]).2.1) := by
    refine (oddSeedSelect_coords_complete e out).weaken ?_
    intro raw hc
    have hchosen := mux8Chosen_onehot e.toEnvironment ((scalarFlags out.2.1.1 out.2.2.1.1)[0])
      (Vector.ofFn fun i => project (oddGridCells out.1.1)[i]) d hd
    unfold muxCoords at hc
    rw [hchosen] at hc
    simpa using hc
  have hsel : completeJudge e (oddSeedSelectZero out)
      (fun raw => WeierWireValid e.toEnvironment (oddGridPoints P Q)[d] raw ∧
        wordVal e.toEnvironment raw.1 = wordVal e.toEnvironment (project (oddGridCells out.1.1)[d]).1 ∧
        wordVal e.toEnvironment raw.2.1 = wordVal e.toEnvironment (project (oddGridCells out.1.1)[d]).2.1) :=
    completeJudge_and hvalid hcoords
  unfold oddSelectedSeedStartFast
  refine completeJudge.bind hsel fun raw hraw => ?_
  have hsign : (scalarSigns out.2.1.1 out.2.2.1.1)[0].eval e.toEnvironment = if false then 1 else 0 := by
    simp [scalarSigns, scalarRequest, Expression.eval]
  have hslice := oddSelectedGrid_rns e.toEnvironment P Q Qorig out.1.1 out.1.2
    (scalarFlags out.2.1.1 out.2.2.1.1) (scalarSigns out.2.1.1 out.2.2.1.1)
    out.2.2.2 h.1 h.2.1 h.2.2.2.2 0 d.val (by decide) d.isLt hd false hsign
  have hxRep : RnsRepresents e.toEnvironment (unpackRnsFields (sliceWord 0 549 out.2.2.2[0]))
      (wordVal e.toEnvironment (oddGridCells out.1.1)[d].1 : ℤ) := hslice.1
  have hyOffRep : RnsRepresents e.toEnvironment (unpackRnsFields (sliceWord 550 549 out.2.2.2[0]))
      ((wordVal e.toEnvironment (oddGridCells out.1.1)[d].2.1 : ℤ) + (offset : ℤ)) := by
    simpa only [Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] using hslice.2
  refine completeJudge.bind (rnsSubRightConstOpt_offset_complete e _ _ hyOffRep) fun yRns hyRep => ?_
  apply completeJudge.pure
  refine ⟨d, hd, _, oddGridPoints_row_tagged P Q hP hQ d, ?_⟩
  have hyVal : ((wordVal e.toEnvironment (oddGridCells out.1.1)[d].2.1 : ℤ) + (offset : ℤ)) - (offset : ℤ) =
      (wordVal e.toEnvironment (oddGridCells out.1.1)[d].2.1 : ℤ) := by ring
  have hyRep' : RnsRepresents e.toEnvironment yRns (wordVal e.toEnvironment (oddGridCells out.1.1)[d].2.1 : ℤ) := by
    have h := hyRep
    rw [hyVal] at h
    exact h
  have hxRep' : RnsRepresents e.toEnvironment (unpackRnsFields (sliceWord 0 549 out.2.2.2[0]))
      (wordVal e.toEnvironment raw.1) := by
    rw [hraw.2.1]
    exact hxRep
  have hyRep'' : RnsRepresents e.toEnvironment yRns (wordVal e.toEnvironment raw.2.1) := by
    rw [hraw.2.2]
    exact hyRep'
  refine ⟨hraw.1.1, hraw.1.2.1, hraw.1.2.2, hxRep', hyRep''⟩


end GF2BatchTileTree
