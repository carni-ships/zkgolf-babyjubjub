import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

/-! ## Retained representations that ignore one pair Fermat slot -/

def PairRepresentsSkip (skip : ℕ) (env : Environment K) : {ws : List ℕ} → PairVec ws → ℤ → Prop
  | [], .nil, _ => True
  | w :: _, .cons m f rest, x =>
      (wordVal env m : ℤ) ≡ x [ZMOD (modVal .mers w : ℤ)] ∧
      (w = skip ∨ (wordVal env f : ℤ) ≡ x [ZMOD (modVal .ferm w : ℤ)]) ∧
      PairRepresentsSkip skip env rest x

theorem pairRepresents_skip (skip : ℕ) (env : Environment K) :
    ∀ {ws : List ℕ} {a : PairVec ws} {x : ℤ}, PairRepresents env a x → PairRepresentsSkip skip env a x
  | [], .nil, _, _ => trivial
  | _ :: _, .cons _ _ _, _, h => ⟨h.1, Or.inr h.2.1, pairRepresents_skip skip env h.2.2⟩

def PairQuadRepresentsSkip (skip : ℕ) (env : Environment K) : {ws : List ℕ} → PairQuad ws → ℤ → Prop
  | _, .empty, v => v = 0
  | _, .mul a b, v => ∃ va vb, PairRepresentsSkip skip env a va ∧ PairRepresentsSkip skip env b vb ∧ v = va * vb
  | _, .sqr a, v => ∃ va, PairRepresentsSkip skip env a va ∧ v = va * va

theorem pairQuadRepresents_skip (skip : ℕ) (env : Environment K) :
    ∀ {ws : List ℕ} {q : PairQuad ws} {v : ℤ}, PairQuadRepresents env q v → PairQuadRepresentsSkip skip env q v
  | _, .empty, _, h => h
  | _, .mul a b, _, h => by
      rcases h with ⟨va, vb, ha, hb, rfl⟩
      exact ⟨va, vb, pairRepresents_skip skip env ha, pairRepresents_skip skip env hb, rfl⟩
  | _, .sqr a, _, h => by
      rcases h with ⟨va, ha, rfl⟩
      exact ⟨va, pairRepresents_skip skip env ha, rfl⟩

def RnsRepresentsSkip (skip : ℕ) (env : Environment K) (v : RnsVal) (x : ℤ) : Prop :=
  (wordVal env v.p2 : ℤ) ≡ x [ZMOD (modVal .pow2 pow2W : ℤ)] ∧
  PairRepresentsSkip skip env v.pairs x ∧
  FermRepresents env v.ferms x

theorem rnsRepresents_skip (skip : ℕ) (env : Environment K) {v : RnsVal} {x : ℤ}
    (h : RnsRepresents env v x) : RnsRepresentsSkip skip env v x :=
  ⟨h.1, pairRepresents_skip skip env h.2.1, h.2.2⟩

def RnsQuadRepresentsSkip (skip : ℕ) (env : Environment K) : RnsQuad → ℤ → Prop
  | .empty, v => v = 0
  | .mul a b, v => ∃ va vb, RnsRepresentsSkip skip env a va ∧ RnsRepresentsSkip skip env b vb ∧ v = va * vb
  | .sqr a, v => ∃ va, RnsRepresentsSkip skip env a va ∧ v = va * va

theorem rnsQuadRepresents_skip (skip : ℕ) (env : Environment K) :
    ∀ {q : RnsQuad} {v : ℤ}, RnsQuadRepresents env q v → RnsQuadRepresentsSkip skip env q v
  | .empty, _, h => h
  | .mul a b, _, h => by
      rcases h with ⟨va, vb, ha, hb, rfl⟩
      exact ⟨va, vb, rnsRepresents_skip skip env ha, rnsRepresents_skip skip env hb, rfl⟩
  | .sqr a, _, h => by
      rcases h with ⟨va, ha, rfl⟩
      exact ⟨va, rnsRepresents_skip skip env ha, rfl⟩

end GF2BatchTileTree.HighWindow
