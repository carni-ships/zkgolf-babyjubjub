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
import Solution.BabyJubJubScalarMulGF2.RnsPackFields
import Solution.BabyJubJubScalarMulGF2.RnsPackGroup1
import Solution.BabyJubJubScalarMulGF2.RnsPackGroup2
import Solution.BabyJubJubScalarMulGF2.RnsPackGroup3
import Solution.BabyJubJubScalarMulGF2.RnsPackGroup4


section





namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem pair_eta {w : ℕ} {ws : List ℕ} (p : PairVec (w :: ws)) :
    PairVec.cons (pairHeadM p) (pairHeadF p) (pairTail p) = p := by cases p; rfl

theorem ferm_eta {w : ℕ} {ws : List ℕ} (p : FermVec (w :: ws)) :
    FermVec.cons (fermHead p) (fermTail p) = p := by cases p; rfl

theorem rns_ext (a b : RnsVal) (h1 : a.p2 = b.p2) (h2 : a.pairs = b.pairs) (h3 : a.ferms = b.ferms) : a = b := by
  cases a
  cases b
  simp_all

theorem pack_fields_roundtrip (v : RnsVal) : unpackRnsFields (packRnsFields v) = v := by
  apply rns_ext
  · exact pack_fields_p2 v
  · simp only [unpackRnsFields, pack_m7, pack_f7, pack_m9, pack_f9, pack_m11, pack_f11, pack_m13, pack_f13, pack_m19, pack_f19, pack_m23, pack_f23, pack_m17, pack_f17, pack_m25, pack_f25, pack_m29, pack_f29, pack_m31, pack_f31]
    have hnil : (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))))) = PairVec.nil := by cases (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail (pairTail v.pairs)))))))))); rfl
    rw [← hnil]
    repeat' rw [pair_eta]
  · simp only [unpackRnsFields, pack_g14, pack_g18, pack_g22, pack_g26, pack_g16, pack_g24, pack_g12]
    have hnil : (fermTail (fermTail (fermTail (fermTail (fermTail (fermTail (fermTail v.ferms))))))) = FermVec.nil := by cases (fermTail (fermTail (fermTail (fermTail (fermTail (fermTail (fermTail v.ferms))))))); rfl
    rw [← hnil]
    repeat' rw [ferm_eta]
end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2RnsVec GF2RnsOps GF2Core
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem slice_val_eq (env : Environment K) (a b : Word 549)
    (h : ∀ i (hi : i < 549), (a[i]).eval env = (b[i]).eval env)
    (off w : ℕ) :
    wordVal env (sliceWord off w a) = wordVal env (sliceWord off w b) := by
  apply wordVal_ext
  intro i hi
  simp only [sliceWord, Vector.getElem_ofFn]
  split_ifs with H
  · exact h (off+i) H
  · rfl

theorem unpack_rep_congr (env : Environment K) (a b : Word 549) (x : ℤ)
    (h : ∀ i (hi : i < 549), (a[i]).eval env = (b[i]).eval env) :
    RnsRepresents env (unpackRnsFields a) x ↔ RnsRepresents env (unpackRnsFields b) x := by
  have h0 : wordVal env (unpackRnsFields a).p2 = wordVal env (unpackRnsFields b).p2 := by
    exact slice_val_eq env a b h 0 32
  simp only [RnsRepresents]
  rw [h0]
  simp only [unpackRnsFields, PairRepresents, FermRepresents, slice_val_eq env a b h]
theorem unpack_selected_rep (env : Environment K) (a : Word 549) (v : RnsVal) (x : ℤ)
    (h : ∀ i (hi : i < 549), (a[i]).eval env = ((packRnsFields v)[i]).eval env)
    (hv : RnsRepresents env v x) : RnsRepresents env (unpackRnsFields a) x := by
  apply (unpack_rep_congr env a (packRnsFields v) x h).mpr
  rw [pack_fields_roundtrip]
  exact hv
end GF2BatchTileTree

end
